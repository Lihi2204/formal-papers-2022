module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06637.MonotonicityConvergenceCauchy
public import Papers.arxiv_2208_06637.StrongMaximumPrinciples
public import Papers.arxiv_2208_06637.EllipticMonotone

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Applications to KPP and Allen–Cahn Cauchy Problems on Graphs (`arxiv-2208.06637`)

Long-time behavior for the discrete Fisher–KPP and Allen–Cahn semilinear parabolic Cauchy problems
$u_t - \Delta_V u = f(u)$ on finite connected weighted graphs $G = (V, E)$, together with the
associated elliptic steady-state uniqueness and extinction lemmas, formalized under standard Lean
axioms.

## Main declarations

- **Graph Laplacian helper**: `graphIntegral_laplacianV_eq_zero`.
- **Extinction under negative reaction**:
  `cauchy_extinction_of_neg_on_Ioc`, `cauchy_extinction_of_neg_on_Ioc_locallyLipschitz`.
- **Allen–Cahn comparison slope and Cauchy dichotomy**:
  `allenCahnSlope`, `allenCahnSlope_def`, `allenCahnSlope_pos`, `le_allenCahnSlope_mul_max`,
  `le_allenCahnSlope_mul_max_of_nonneg`, `cauchy_allenCahn_global_exists_unique`,
  `cauchy_allenCahn_global_exists_unique_Icc`, `cauchy_allenCahn_extinction_heatKernel`,
  `cauchy_allenCahn_extinction_pointwise`, `cauchy_allenCahn_propagation`,
  `cauchy_allenCahn_global_dichotomy`, `cauchy_allenCahn_global_dichotomy_Icc`.
- **KPP Cauchy problem and steady state**:
  `cauchy_kpp_elliptic_unique_pos`, `cauchy_kpp_global_convergence`,
  `cauchy_kpp_global_convergence_Icc`.

## Source correspondence

Section 5.2.2 (Theorem `\label{51b}` at L1813–1881, Lemma `\label{55}` at L1891–1899, Definition
`\eqref{54}` at L1901–1905, and the Allen–Cahn Cauchy theorem `\label{2c,zcz}` at L1907–1965) of
`sx1f.tex`.

## Formalization Notes

1. In Theorem `\label{51b}` and the Allen–Cahn Cauchy theorem (`sx1f.tex`, L1813–1965), conditions
   `\eqref{11}`, `\eqref{52}`, and `\eqref{b}` only specify $f$ on $[0, 1]$, yet the statements
   allow arbitrary nonnegative initial data $u_0 \ge 0$ (possibly exceeding $1$) and assert
   uniqueness of the positive equilibrium $u_s \equiv 1$ and convergence to $1$. Extending $u_0$
   beyond $1$ requires $f \in C^1[0, \infty)$ together with $f(r) < 0$ (or $f(r) \le 0$ for global
   existence/extinction) on $(1, \infty)$; we formalize both the repaired $[0, \infty)$ statements
   and exact $[0, 1]$-range counterparts requiring no assumption on $f$ outside $[0, 1]$.
2. In the Allen–Cahn extinction criterion `\eqref{2c}` (`sx1f.tex`, L1910, L1941–1944), the
   bound $e^{1/2} \sum_y p(x, y, 1 / (2s)) [u_0(y) - \rho]^+ \mu(y) \le e^{1/2} [u_0(x) - \rho]^+
   \mu(x)$ is invalid because the heat kernel distributes mass across vertices and sums to $1$
   (without an extra $\mu(x)$ factor). We formalize the sharp heat-kernel condition
   `cauchy_allenCahn_extinction_heatKernel` directly from L1941 and the corrected pointwise
   condition `cauchy_allenCahn_extinction_pointwise` without the spurious $\mu(x)$ factor.
-/

public section

namespace Papers.arxiv_2208_06637

open SimpleGraph
open scoped Topology

/-! ### 1. Shared Graph-Integral, Lipschitz, and Comparison Helpers -/

section SharedHelpers

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- The integral of the global graph Laplacian vanishes: $\int_V \Delta_V v \, d\mu = 0$. -/
theorem graphIntegral_laplacianV_eq_zero (hG : IsWeightedGraph G ω μ) (v : V → ℝ) :
    graphIntegral μ Finset.univ (laplacianV ω μ v) = 0 := by
  have h := graphIntegral_mul_laplacianV_eq_neg_gradForm hG v (fun _ ↦ 1)
  have h1 : (fun x ↦ (1 : ℝ) * laplacianV ω μ v x) = laplacianV ω μ v := funext fun _ ↦ one_mul _
  have h2 : gradForm ω μ v (fun _ ↦ 1) = 0 := funext fun _ ↦ by simp [gradForm_def]
  rw [h1, h2] at h
  simpa [graphIntegral_def] using h

private lemma lipschitz_of_hasDerivWithinAt_Icc {a b : ℝ} {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Icc a b, HasDerivWithinAt f (f' r) (Set.Icc a b) r)
    (hf'_cont : ContinuousOn f' (Set.Icc a b)) :
    ∃ M : ℝ, 0 < M ∧ ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b,
      |f r₁ - f r₂| ≤ M * |r₁ - r₂| := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_cont
  refine ⟨max C 0 + 1, by linarith [le_max_right C 0], fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  have hbound : ∀ r ∈ Set.Icc a b, ‖f' r‖ ≤ max C 0 + 1 := fun r hr ↦
    (hC r hr).trans (by linarith [le_max_left C 0])
  simpa [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hf_deriv hbound hr₂ hr₁

private lemma continuousOn_of_lipschitzOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hlip : ∃ M : ℝ, 0 < M ∧ ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b,
      |f r₁ - f r₂| ≤ M * |r₁ - r₂|) : ContinuousOn f (Set.Icc a b) := by
  obtain ⟨M, hM, hM_lip⟩ := hlip
  rw [Metric.continuousOn_iff]
  intro r hr ε hε
  refine ⟨ε / M, div_pos hε hM, fun x hx hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |f x - f r| ≤ M * |x - r| := hM_lip x hx r hr
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma lipschitz_on_Icc_of_Ici_sub {a b : ℝ} (ha : 0 ≤ a) {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' r) (Set.Ici 0) r)
    (hf'_cont : ContinuousOn f' (Set.Ici 0)) :
    ∃ M : ℝ, 0 < M ∧ ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b,
      |f r₁ - f r₂| ≤ M * |r₁ - r₂| :=
  lipschitz_of_hasDerivWithinAt_Icc (a := a) (b := b)
    (fun r hr ↦ (hf_deriv r (ha.trans hr.1)).mono fun _ hs ↦ ha.trans hs.1)
    (hf'_cont.mono fun _ hs ↦ ha.trans hs.1)

private lemma isGlobalParabolicCauchySol_shift {f : V → ℝ → ℝ} {u₀ : V → ℝ}
    {u u' : V → ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hsol : IsGlobalParabolicCauchySol ω μ (fun x _ r ↦ f x r) u₀ u u') :
    IsGlobalParabolicCauchySol ω μ (fun x _ r ↦ f x r) (fun x ↦ u x t₀)
      (fun x t ↦ u x (t + t₀)) (fun x t ↦ u' x (t + t₀)) := by
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ τ + t₀) (Set.Ici 0) (Set.Ici 0) :=
    fun τ hτ ↦ add_nonneg hτ ht₀
  refine ⟨⟨fun x _ t ht ↦ ?_, fun x _ ↦ ?_⟩, fun x t ht ↦ hsol.2.1 x (t + t₀) (by linarith),
    fun x ↦ by simp⟩
  · have hadd : HasDerivWithinAt (fun r : ℝ ↦ r + t₀) 1 (Set.Ici 0) t :=
      (hasDerivWithinAt_id t (Set.Ici 0)).add_const t₀
    have hd : HasDerivWithinAt (fun r : ℝ ↦ u x (r + t₀)) (u' x (t + t₀) * 1) (Set.Ici 0) t :=
      (hsol.1.hasDerivWithinAt (Finset.mem_univ x) (hmaps ht)).comp t hadd hmaps
    rwa [mul_one] at hd
  · exact (hsol.1.continuousOn_deriv (Finset.mem_univ x)).comp
      (continuousOn_id.add continuousOn_const) hmaps

private lemma tendsto_sup_squeeze {hne : (Finset.univ : Finset V).Nonempty}
    {u v₁ v₂ : V → ℝ → ℝ} {L : ℝ}
    (hbnd : ∀ x : V, ∀ t : ℝ, 0 ≤ t → v₁ x t ≤ u x t ∧ u x t ≤ v₂ x t)
    (hv₁ : Filter.Tendsto (fun t ↦ Finset.univ.sup' hne (fun x ↦ |v₁ x t - L|))
      Filter.atTop (nhds 0))
    (hv₂ : Filter.Tendsto (fun t ↦ Finset.univ.sup' hne (fun x ↦ |v₂ x t - L|))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t ↦ Finset.univ.sup' hne (fun x ↦ |u x t - L|))
      Filter.atTop (nhds 0) := by
  have hmax : Filter.Tendsto (fun t ↦ max (Finset.univ.sup' hne (fun x ↦ |v₁ x t - L|))
      (Finset.univ.sup' hne (fun x ↦ |v₂ x t - L|))) Filter.atTop (nhds 0) := by
    simpa only [max_self] using hv₁.max hv₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax
    (Filter.Eventually.of_forall fun t ↦ by
      obtain ⟨x₀, hx₀⟩ := hne
      exact (abs_nonneg _).trans (Finset.le_sup' (fun x ↦ |u x t - L|) hx₀)) ?_
  filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
  refine Finset.sup'_le hne _ fun x hx ↦ abs_le.mpr ⟨?_, ?_⟩
  · have := (abs_le.mp (Finset.le_sup' (fun y ↦ |v₁ y t - L|) hx)).1
    linarith [(hbnd x t ht).1, le_max_left (Finset.univ.sup' hne (fun y ↦ |v₁ y t - L|))
      (Finset.univ.sup' hne (fun y ↦ |v₂ y t - L|))]
  · have := (abs_le.mp (Finset.le_sup' (fun y ↦ |v₂ y t - L|) hx)).2
    linarith [(hbnd x t ht).2, le_max_right (Finset.univ.sup' hne (fun y ↦ |v₁ y t - L|))
      (Finset.univ.sup' hne (fun y ↦ |v₂ y t - L|))]

private lemma tendsto_of_tendsto_shift {g : ℝ → ℝ} {t₀ L : ℝ}
    (h : Filter.Tendsto (fun t ↦ g (t + t₀)) Filter.atTop (nhds L)) :
    Filter.Tendsto g Filter.atTop (nhds L) :=
  (h.comp (Filter.tendsto_atTop_add_const_right Filter.atTop (-t₀) Filter.tendsto_id)).congr
    fun _ ↦ by simp only [Function.comp_def, id_eq, neg_add_cancel_right]

private lemma cauchy_exists_const_bounds
    (hG : IsWeightedGraph G ω μ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfa : 0 ≤ f a) (hfb : f b ≤ 0)
    (hf_lip : ∃ L : ℝ, 0 < L ∧ ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b,
      |f r₁ - f r₂| ≤ L * |r₁ - r₂|)
    {u₀ : V → ℝ} (hu₀ : ∀ x : V, u₀ x ∈ Set.Icc a b) :
    ∃ u u' : V → ℝ → ℝ,
      IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u' ∧
      (∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc a b) ∧
      ∀ v v' : V → ℝ → ℝ, IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ v v' →
        (∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t ∈ Set.Icc a b) →
        ∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t = u x t := by
  have hf_cont : ContinuousOn f (Set.Icc a b) := continuousOn_of_lipschitzOn_Icc hf_lip
  obtain ⟨L, hL, hL_lip⟩ := hf_lip
  exact parabolic_cauchy_global_exists_unique_of_bounds hG
    ⟨isParabolicC1_const (fun _ ↦ b), fun _ _ _ ↦ by simpa using hfb, fun x ↦ (hu₀ x).2⟩
    ⟨isParabolicC1_const (fun _ ↦ a), fun _ _ _ ↦ by simpa using hfa, fun x ↦ (hu₀ x).1⟩
    (fun _ _ _ ↦ ⟨hab, le_rfl⟩) (fun _ _ _ ↦ ⟨le_rfl, hab⟩)
    (fun _ ↦ hf_cont.comp continuousOn_snd fun _ hp ↦ hp.2)
    (fun _ _ ↦ ⟨L, hL, fun _ _ _ r₁ hr₁ r₂ hr₂ ↦ hL_lip r₁ hr₁ r₂ hr₂⟩)

private lemma cauchy_global_le_of_bounds
    (hG : IsWeightedGraph G ω μ) {f : ℝ → ℝ} {u₀ : V → ℝ}
    {u_low u_low' u_up u_up' : V → ℝ → ℝ} {σ A : ℝ}
    (hup : IsGlobalParabolicCauchyUpperSol ω μ (fun _ _ r ↦ f r) u₀ u_up u_up')
    (hlow : IsGlobalParabolicCauchyLowerSol ω μ (fun _ _ r ↦ f r) u₀ u_low u_low')
    (hbnd_up : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u_up x t ∈ Set.Icc σ A)
    (hbnd_low : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u_low x t ∈ Set.Icc σ A)
    (hlip : ∃ L : ℝ, 0 < L ∧ ∀ r₁ ∈ Set.Icc σ A, ∀ r₂ ∈ Set.Icc σ A,
      |f r₁ - f r₂| ≤ L * |r₁ - r₂|) :
    ∀ x : V, ∀ t : ℝ, 0 ≤ t → u_low x t ≤ u_up x t := by
  intro x t ht
  let T : ℝ := max t 1
  obtain ⟨L, hL, hL_lip⟩ := hlip
  exact (parabolic_cauchy_ordering hG (lt_of_lt_of_le zero_lt_one (le_max_right t 1))
    (hup.toFinite T) (hlow.toFinite T) (fun y s hs ↦ hbnd_up y s hs.1)
    (fun y s hs ↦ hbnd_low y s hs.1)
    ⟨L, hL, fun _ _ _ r₁ hr₁ r₂ hr₂ ↦ hL_lip r₁ hr₁ r₂ hr₂⟩).1 x t ⟨ht, le_max_left t 1⟩

private lemma cauchy_global_le_of_nonneg
    (hG : IsWeightedGraph G ω μ) {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' r) (Set.Ici 0) r)
    (hf'_cont : ContinuousOn f' (Set.Ici 0))
    {u₀ : V → ℝ} {u_low u_low' u_up u_up' : V → ℝ → ℝ}
    (hup : IsGlobalParabolicCauchyUpperSol ω μ (fun _ _ r ↦ f r) u₀ u_up u_up')
    (hlow : IsGlobalParabolicCauchyLowerSol ω μ (fun _ _ r ↦ f r) u₀ u_low u_low')
    (hup_nn : ∀ x : V, ∀ t : ℝ, 0 ≤ t → 0 ≤ u_up x t)
    (hlow_nn : ∀ x : V, ∀ t : ℝ, 0 ≤ t → 0 ≤ u_low x t) :
    ∀ x : V, ∀ t : ℝ, 0 ≤ t → u_low x t ≤ u_up x t := by
  intro x t ht
  let T : ℝ := max t 1
  obtain ⟨_, A, hlow_bnd, hup_bnd⟩ := exists_parabolic_cauchy_bounds
    (hlow.toFinite T).1.isParabolicC0 (hup.toFinite T).1.isParabolicC0
  obtain ⟨L, hL, hL_lip⟩ := lipschitz_on_Icc_of_Ici_sub (b := max A 0) le_rfl hf_deriv hf'_cont
  exact (parabolic_cauchy_ordering hG (lt_of_lt_of_le zero_lt_one (le_max_right t 1))
    (hup.toFinite T) (hlow.toFinite T)
    (fun y s hs ↦ ⟨hup_nn y s hs.1, (hup_bnd y s hs).2.trans (le_max_left A 0)⟩)
    (fun y s hs ↦ ⟨hlow_nn y s hs.1, (hlow_bnd y s hs).2.trans (le_max_left A 0)⟩)
    ⟨L, hL, fun _ _ _ r₁ hr₁ r₂ hr₂ ↦ hL_lip r₁ hr₁ r₂ hr₂⟩).1 x t ⟨ht, le_max_left t 1⟩

private lemma cauchy_pos_at_one_of_zero_eq
    (hG : IsWeightedGraph G ω μ) {f : ℝ → ℝ} {u₀ : V → ℝ} {u u' : V → ℝ → ℝ} {M : ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u')
    (hu0_nn : ∀ x : V, 0 ≤ u₀ x) (hu0_pos : ∃ x : V, 0 < u₀ x)
    (hf0 : f 0 = 0) (hM : 0 ≤ M)
    (hbnd : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc 0 M)
    (hlip : ∃ L : ℝ, 0 < L ∧ ∀ r₁ ∈ Set.Icc 0 M, ∀ r₂ ∈ Set.Icc 0 M,
      |f r₁ - f r₂| ≤ L * |r₁ - r₂|) : ∀ x : V, 0 < u x 1 := by
  classical
  obtain ⟨L, hL, hL_lip⟩ := hlip
  let k : V → ℝ → ℝ := fun x t ↦ if u x t = 0 then 0 else -f (u x t) / u x t
  have hpos := parabolic_cauchy_strong_max_principle hG (T := 1) zero_lt_one (u := u) (u' := u')
    (k := k) (hsol.1.mono Finset.Subset.rfl fun _ ht ↦ ht.1.le)
    (hsol.1.isParabolicC0.mono Finset.Subset.rfl Set.Icc_subset_Ici_self)
    (fun x t ht ↦ by
      have hpde := hsol.2.1 x t ht.1; dsimp only at hpde; dsimp only [k]
      split_ifs with h0
      · rw [hpde, h0, hf0, mul_zero, add_zero]
      · rw [hpde, div_mul_cancel₀ _ h0, add_neg_cancel])
    (fun x ↦ by rw [hsol.2.2 x]; exact hu0_nn x)
    (by obtain ⟨x, hx⟩ := hu0_pos; exact ⟨x, by rw [hsol.2.2 x]; exact hx⟩)
    ⟨L, fun x t ht ↦ by
      dsimp only [k]
      split_ifs with h0
      · rw [abs_zero]; exact hL.le
      · have hle := hL_lip (u x t) (hbnd x t ht.1.le) 0 ⟨le_rfl, hM⟩
        rw [hf0, sub_zero, sub_zero] at hle
        rw [abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr h0)]; exact hle⟩
  exact fun x ↦ hpos x 1 ⟨zero_lt_one, le_rfl⟩

private lemma cauchy_elliptic_eq_right_of_pos
    (hG : IsWeightedGraph G ω μ) {α : ℝ} {f : ℝ → ℝ}
    (hf1 : f 1 = 0) (hf_pos : ∀ r ∈ Set.Ioo α 1, 0 < f r)
    {v : V → ℝ} (hv_sol : IsEllipticCauchySol ω μ 0 0 (fun _ r ↦ f r) v)
    (hv_mem : ∀ x : V, v x ∈ Set.Ioc α 1) : ∀ x : V, v x = 1 := by
  have hfv_nn : ∀ x : V, 0 ≤ f (v x) := fun x ↦
    (hv_mem x).2.eq_or_lt.elim (fun h ↦ by rw [h, hf1])
      fun h ↦ (hf_pos (v x) ⟨(hv_mem x).1, h⟩).le
  have hint : graphIntegral μ Finset.univ (fun x ↦ f (v x)) = 0 := by
    rw [graphIntegral_congr fun x _ ↦ by simpa [isEllipticCauchySol_iff] using (hv_sol x).symm]
    change graphIntegral μ Finset.univ (-laplacianV ω μ v) = 0
    rw [graphIntegral_neg, graphIntegral_laplacianV_eq_zero hG v, neg_zero]
  have h0 := (graphIntegral_eq_zero_iff (fun x _ ↦ hG.mu_pos x) (fun x _ ↦ hfv_nn x)).mp hint
  intro x
  exact (hv_mem x).2.eq_or_lt.elim id fun h ↦
    absurd (h0 x (Finset.mem_univ x)) (hf_pos (v x) ⟨(hv_mem x).1, h⟩).ne'

private lemma cauchy_elliptic_eq_left_of_neg
    (hG : IsWeightedGraph G ω μ) {a b : ℝ} {f : ℝ → ℝ}
    (hfa : f a = 0) (hf_neg : ∀ r ∈ Set.Ioc a b, f r < 0)
    {e : V → ℝ} (he_sol : IsEllipticCauchySol ω μ 0 0 (fun _ r ↦ f r) e)
    (he_mem : ∀ x : V, e x ∈ Set.Icc a b) : ∀ x : V, e x = a := by
  have he_eq : ∀ x : V, -f (e x) = laplacianV ω μ e x := fun x ↦ by
    have h := he_sol x
    simp only [gradDot_zero_left, sub_zero, Pi.zero_apply, zero_mul, add_zero] at h; linarith
  have hneg_nn : ∀ x : V, 0 ≤ -f (e x) := fun x ↦
    (he_mem x).1.eq_or_lt.elim (fun h ↦ by rw [← h, hfa, neg_zero]) fun h ↦
      by linarith [hf_neg (e x) ⟨h, (he_mem x).2⟩]
  have hint : graphIntegral μ Finset.univ (fun x ↦ -f (e x)) = 0 := by
    rw [graphIntegral_congr fun x _ ↦ he_eq x]
    exact graphIntegral_laplacianV_eq_zero hG e
  have h0 := (graphIntegral_eq_zero_iff (fun x _ ↦ hG.mu_pos x) (fun x _ ↦ hneg_nn x)).mp hint
  intro x
  exact (he_mem x).1.eq_or_lt.elim Eq.symm fun h ↦
    absurd (neg_eq_zero.mp (h0 x (Finset.mem_univ x))) (hf_neg (e x) ⟨h, (he_mem x).2⟩).ne

private lemma cauchy_monotone_to_one_of_const
    (hG : IsWeightedGraph G ω μ) {α m₀ : ℝ} (hαm : α < m₀) (hm1 : m₀ ≤ 1)
    {f : ℝ → ℝ} (hf1 : f 1 = 0) (hf_pos : ∀ r ∈ Set.Ioo α 1, 0 < f r)
    (hlip : ∃ L : ℝ, 0 < L ∧ ∀ r₁ ∈ Set.Icc m₀ 1, ∀ r₂ ∈ Set.Icc m₀ 1,
      |f r₁ - f r₂| ≤ L * |r₁ - r₂|) :
    ∃ v v' : V → ℝ → ℝ,
      IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) (fun _ ↦ m₀) v v' ∧
      (∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t ∈ Set.Icc m₀ 1) ∧
      Filter.Tendsto
        (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
          (fun x ↦ |v x t - 1|)) Filter.atTop (nhds 0) := by
  have hfm₀ : 0 ≤ f m₀ :=
    hm1.eq_or_lt.elim (fun h ↦ by rw [h, hf1]) fun h ↦ (hf_pos m₀ ⟨hαm, h⟩).le
  obtain ⟨v, v', hv_sol, hv_bnd, _⟩ := cauchy_exists_const_bounds hG hm1
    hfm₀ (by rw [hf1]) hlip fun _ ↦ ⟨le_rfl, hm1⟩
  have hv_mono := parabolic_cauchy_monotone_of_subsol hG hv_sol (fun _ ↦ by simp [hfm₀]) hv_bnd
    (by obtain ⟨L, hL, h⟩ := hlip; exact ⟨L, hL, fun _ ↦ h⟩)
  obtain ⟨e, he_sol, he_mem, _, hv_tend⟩ := parabolic_cauchy_tendsto_of_monotone hG hv_sol
    hv_mono hv_bnd fun _ ↦ continuousOn_of_lipschitzOn_Icc hlip
  have he_one := cauchy_elliptic_eq_right_of_pos hG hf1 hf_pos he_sol fun x ↦
    ⟨hαm.trans_le (he_mem x).1, (he_mem x).2⟩
  simp_rw [he_one] at hv_tend
  exact ⟨v, v', hv_sol, hv_bnd, hv_tend⟩

private lemma cauchy_antitone_to_left_of_const
    (hG : IsWeightedGraph G ω μ) {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hfa : f a = 0) (hf_neg : ∀ r ∈ Set.Ioc a b, f r < 0)
    (hlip : ∃ L : ℝ, 0 < L ∧ ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b,
      |f r₁ - f r₂| ≤ L * |r₁ - r₂|) :
    ∃ v v' : V → ℝ → ℝ,
      IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) (fun _ ↦ b) v v' ∧
      (∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t ∈ Set.Icc a b) ∧
      Filter.Tendsto
        (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
          (fun x ↦ |v x t - a|)) Filter.atTop (nhds 0) := by
  have hfb : f b ≤ 0 :=
    hab.eq_or_lt.elim (fun h ↦ by rw [← h, hfa]) fun h ↦ (hf_neg b ⟨h, le_rfl⟩).le
  obtain ⟨v, v', hv_sol, hv_bnd, _⟩ := cauchy_exists_const_bounds hG hab
    (by rw [hfa]) hfb hlip fun _ ↦ ⟨hab, le_rfl⟩
  have hv_anti := parabolic_cauchy_antitone_of_supersol hG hv_sol (fun _ ↦ by simp [hfb]) hv_bnd
    (by obtain ⟨L, hL, h⟩ := hlip; exact ⟨L, hL, fun _ ↦ h⟩)
  obtain ⟨e, he_sol, he_mem, _, hv_tend⟩ := parabolic_cauchy_tendsto_of_antitone hG hv_sol
    hv_anti hv_bnd fun _ ↦ continuousOn_of_lipschitzOn_Icc hlip
  have he_a := cauchy_elliptic_eq_left_of_neg hG hfa hf_neg he_sol he_mem
  simp_rw [he_a] at hv_tend
  exact ⟨v, v', hv_sol, hv_bnd, hv_tend⟩

private lemma cauchy_propagation_Icc_core
    (hG : IsWeightedGraph G ω μ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {f : ℝ → ℝ}
    (hf1 : f 1 = 0) (hf_pos : ∀ r ∈ Set.Ioo α 1, 0 < f r)
    (hlip_01 : ∃ L : ℝ, 0 < L ∧ ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
      |f r₁ - f r₂| ≤ L * |r₁ - r₂|)
    {u₀ : V → ℝ} (hu0_gt : ∀ x : V, α < u₀ x)
    {u u' : V → ℝ → ℝ} (hsol : IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u')
    (hu_bnd : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
      (fun x ↦ |u x t - 1|)) Filter.atTop (nhds 0) := by
  have hne := Finset.univ_nonempty_iff.mpr hG.connected.nonempty
  let m₀ : ℝ := min (Finset.univ.inf' hne u₀) 1
  have hm₀_gt : α < m₀ := lt_min ((Finset.lt_inf'_iff hne).mpr fun x _ ↦ hu0_gt x) hα1
  have hm₀_nn : 0 ≤ m₀ := hα0.trans hm₀_gt.le
  have hlip_m1 : ∃ L : ℝ, 0 < L ∧ ∀ r₁ ∈ Set.Icc m₀ 1, ∀ r₂ ∈ Set.Icc m₀ 1,
      |f r₁ - f r₂| ≤ L * |r₁ - r₂| := by
    obtain ⟨L, hL, h⟩ := hlip_01
    exact ⟨L, hL, fun r₁ hr₁ r₂ hr₂ ↦
      h r₁ ⟨hm₀_nn.trans hr₁.1, hr₁.2⟩ r₂ ⟨hm₀_nn.trans hr₂.1, hr₂.2⟩⟩
  obtain ⟨v₁, v₁', hv₁_sol, hv₁_bnd, hv₁_tend⟩ :=
    cauchy_monotone_to_one_of_const hG hm₀_gt (min_le_right _ _) hf1 hf_pos hlip_m1
  have hlow_cmp : ∀ x : V, ∀ t : ℝ, 0 ≤ t → v₁ x t ≤ u x t :=
    cauchy_global_le_of_bounds hG
      ⟨hsol.1, fun x t ht ↦ (hsol.2.1 x t ht).ge, fun x ↦ by
        rw [hsol.2.2 x]; exact (min_le_left _ _).trans (Finset.inf'_le u₀ (Finset.mem_univ x))⟩
      hv₁_sol.isLowerSol hu_bnd
      (fun x t ht ↦ ⟨hm₀_nn.trans (hv₁_bnd x t ht).1, (hv₁_bnd x t ht).2⟩) hlip_01
  have h1_tend : Filter.Tendsto (fun _ : ℝ ↦ Finset.univ.sup' hne (fun _ : V ↦ |(1 : ℝ) - 1|))
      Filter.atTop (nhds 0) := by
    simp only [sub_self, abs_zero, Finset.sup'_const]
    exact tendsto_const_nhds
  exact tendsto_sup_squeeze (fun x t ht ↦ ⟨hlow_cmp x t ht, (hu_bnd x t ht).2⟩) hv₁_tend h1_tend

end SharedHelpers

/-! ### 2. Extinction Lemma for Negative Reaction on $(0, \gamma]$ -/

section Extinction

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

private lemma cauchy_extinction_of_neg_on_Ioc_lipschitz
    (hG : IsWeightedGraph G ω μ) {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hlip : ∃ L : ℝ, 0 < L ∧ ∀ r₁ ∈ Set.Icc 0 γ, ∀ r₂ ∈ Set.Icc 0 γ,
      |f r₁ - f r₂| ≤ L * |r₁ - r₂|)
    (hf0 : f 0 = 0) (hf_neg : ∀ r ∈ Set.Ioc 0 γ, f r < 0)
    {u₀ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u')
    (hbnd : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc 0 γ) :
    Filter.Tendsto (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
      (fun x ↦ |u x t|)) Filter.atTop (nhds 0) := by
  have hne := Finset.univ_nonempty_iff.mpr hG.connected.nonempty
  obtain ⟨v, v', hv_sol, hv_bnd, hv_tend⟩ :=
    cauchy_antitone_to_left_of_const hG hγ.le hf0 hf_neg hlip
  have hle_v : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ≤ v x t :=
    cauchy_global_le_of_bounds hG
      ⟨hv_sol.1, fun x t ht ↦ (hv_sol.2.1 x t ht).ge,
        fun x ↦ by rw [hv_sol.2.2 x, ← hsol.2.2 x]; exact (hbnd x 0 le_rfl).2⟩
      hsol.isLowerSol hv_bnd hbnd hlip
  have h0_tend : Filter.Tendsto (fun _ : ℝ ↦ Finset.univ.sup' hne (fun _ : V ↦ |(0 : ℝ) - 0|))
      Filter.atTop (nhds 0) := by
    simp only [sub_self, abs_zero, Finset.sup'_const]
    exact tendsto_const_nhds
  simpa only [sub_zero] using
    tendsto_sup_squeeze (fun x t ht ↦ ⟨(hbnd x t ht).1, hle_v x t ht⟩) h0_tend hv_tend

/-- Extinction under strictly negative reaction: if $f \in C^1[0, \gamma]$ satisfies $f(0) = 0$
and $f < 0$ on $(0, \gamma]$, then every global solution of $u_t - \Delta_V u = f(u)$ taking
values in the domain $[0, \gamma]$ of $f$ converges uniformly to $0$ as $t \to +\infty$. -/
theorem cauchy_extinction_of_neg_on_Ioc
    (hG : IsWeightedGraph G ω μ) {γ : ℝ} (hγ : 0 < γ) {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Icc 0 γ, HasDerivWithinAt f (f' r) (Set.Icc 0 γ) r)
    (hf'_cont : ContinuousOn f' (Set.Icc 0 γ))
    (hf0 : f 0 = 0) (hf_neg : ∀ r ∈ Set.Ioc 0 γ, f r < 0)
    {u₀ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u')
    (hbnd : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc 0 γ) :
    Filter.Tendsto
      (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
        (fun x ↦ |u x t|))
      Filter.atTop (nhds 0) :=
  cauchy_extinction_of_neg_on_Ioc_lipschitz hG hγ
    (lipschitz_of_hasDerivWithinAt_Icc hf_deriv hf'_cont) hf0 hf_neg hsol hbnd

/-- Locally Lipschitz version of the extinction lemma: if $f$ is Lipschitz on every compact
interval, $f(0) = 0$, $f < 0$ on $(0, \gamma]$, and $u_0(x) \in [0, \gamma]$ for all $x \in V$,
then any global solution of $u_t - \Delta_V u = f(u)$ automatically remains in $[0, \gamma]$ and
converges uniformly to $0$ as $t \to +\infty$. -/
theorem cauchy_extinction_of_neg_on_Ioc_locallyLipschitz
    (hG : IsWeightedGraph G ω μ) {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hlip : ∀ σ A : ℝ, ∃ L : ℝ, 0 < L ∧ ∀ r₁ ∈ Set.Icc σ A, ∀ r₂ ∈ Set.Icc σ A,
      |f r₁ - f r₂| ≤ L * |r₁ - r₂|)
    (hf0 : f 0 = 0) (hf_neg : ∀ r ∈ Set.Ioc 0 γ, f r < 0)
    {u₀ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u')
    (hu0 : ∀ x : V, u₀ x ∈ Set.Icc 0 γ) :
    Filter.Tendsto
      (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
        (fun x ↦ |u x t|))
      Filter.atTop (nhds 0) := by
  have hbnd : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc 0 γ := by
    intro x t ht
    let T : ℝ := max t 1
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
    obtain ⟨σ, A, hu_fin, _⟩ := exists_parabolic_cauchy_bounds (hsol.toFinite T).1.isParabolicC0
      (isParabolicC0_const (fun _ ↦ (0 : ℝ)))
    let σ' : ℝ := min σ 0; let A' : ℝ := max A γ
    obtain ⟨L, hL, hL_lip⟩ := hlip σ' A'
    have hlip_T : ∃ M : ℝ, 0 < M ∧ ∀ _ : V, ∀ _ ∈ Set.Ioc 0 T,
        ∀ r₁ ∈ Set.Icc σ' A', ∀ r₂ ∈ Set.Icc σ' A', |f r₁ - f r₂| ≤ M * |r₁ - r₂| :=
      ⟨L, hL, fun _ _ _ r₁ hr₁ r₂ hr₂ ↦ hL_lip r₁ hr₁ r₂ hr₂⟩
    have hu_in : ∀ y : V, ∀ s ∈ Set.Icc 0 T, u y s ∈ Set.Icc σ' A' := fun y s hs ↦
      ⟨(min_le_left σ 0).trans (hu_fin y s hs).1, (hu_fin y s hs).2.trans (le_max_left A γ)⟩
    exact ⟨(parabolic_cauchy_ordering hG hT (hsol.toFinite T).isUpperSol
        ⟨isParabolicC1_const (fun _ ↦ 0), fun _ _ _ ↦ by simp [hf0], fun y ↦ (hu0 y).1⟩
        hu_in (fun _ _ _ ↦ ⟨min_le_right σ 0, hγ.le.trans (le_max_right A γ)⟩) hlip_T).1
        x t ⟨ht, le_max_left t 1⟩,
      (parabolic_cauchy_ordering hG hT
        ⟨isParabolicC1_const (fun _ ↦ γ), fun _ _ _ ↦ by simp [(hf_neg γ ⟨hγ, le_rfl⟩).le],
          fun y ↦ (hu0 y).2⟩ (hsol.toFinite T).isLowerSol
        (fun _ _ _ ↦ ⟨(min_le_right σ 0).trans hγ.le, le_max_right A γ⟩) hu_in hlip_T).1
        x t ⟨ht, le_max_left t 1⟩⟩
  exact cauchy_extinction_of_neg_on_Ioc_lipschitz hG hγ (hlip 0 γ) hf0 hf_neg hsol hbnd

end Extinction

/-! ### 3. Allen–Cahn Comparison Slope and Parabolic Cauchy Dichotomy -/

section AllenCahn

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- The Allen–Cahn comparison slope
$s(\rho) = \sup \{ f(u) / (u - \rho) : u \in (\alpha, 1) \}$. -/
noncomputable def allenCahnSlope (f : ℝ → ℝ) (α ρ : ℝ) : ℝ :=
  sSup ((fun u ↦ f u / (u - ρ)) '' Set.Ioo α 1)

/-- Definitional unfolding of `allenCahnSlope`. -/
lemma allenCahnSlope_def (f : ℝ → ℝ) (α ρ : ℝ) :
    allenCahnSlope f α ρ = sSup ((fun u ↦ f u / (u - ρ)) '' Set.Ioo α 1) := by
  rfl

private lemma allenCahnSlope_bddAbove {f : ℝ → ℝ} {α ρ : ℝ}
    (hρα : ρ < α) (hf_cont : ContinuousOn f (Set.Icc α 1)) :
    BddAbove ((fun u ↦ f u / (u - ρ)) '' Set.Ioo α 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  refine ⟨max C 0 / (α - ρ), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hfu : f u ≤ max C 0 :=
    (le_abs_self (f u)).trans ((by simpa [Real.norm_eq_abs] using hC u ⟨hu.1.le, hu.2.le⟩ :
      |f u| ≤ C).trans (le_max_left C 0))
  exact (div_le_div_of_nonneg_right hfu (by linarith [hu.1])).trans
    (div_le_div_of_nonneg_left (le_max_right C 0) (sub_pos.mpr hρα) (by linarith [hu.1]))

/-- Positivity of the Allen–Cahn comparison slope $s(\rho) > 0$ when $\rho < \alpha < 1$, $f$ is
continuous on $[\alpha, 1]$, and $f > 0$ on $(\alpha, 1)$. -/
theorem allenCahnSlope_pos {f : ℝ → ℝ} {α ρ : ℝ}
    (hα1 : α < 1) (hρα : ρ < α) (hf_cont : ContinuousOn f (Set.Icc α 1))
    (hf_pos : ∀ r ∈ Set.Ioo α 1, 0 < f r) :
    0 < allenCahnSlope f α ρ := by
  rw [allenCahnSlope_def]
  let u₀ : ℝ := (α + 1) / 2
  have hu₀ : u₀ ∈ Set.Ioo α 1 := ⟨by dsimp only [u₀]; linarith, by dsimp only [u₀]; linarith⟩
  exact (div_pos (hf_pos u₀ hu₀) (by linarith [hu₀.1])).trans_le
    (le_csSup (allenCahnSlope_bddAbove hρα hf_cont) ⟨u₀, hu₀, rfl⟩)

/-- Upper linear bound $f(r) \le s(\rho) \max(r - \rho, 0)$ for $r \in [0, 1]$ under bistable
sign assumptions on $(0, \alpha)$ and $(\alpha, 1)$. -/
theorem le_allenCahnSlope_mul_max {f : ℝ → ℝ} {α ρ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρα : ρ < α)
    (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hf_neg : ∀ r ∈ Set.Ioo (0 : ℝ) α, f r < 0)
    (hf_pos : ∀ r ∈ Set.Ioo α 1, 0 < f r) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, f r ≤ allenCahnSlope f α ρ * max (r - ρ) 0 := by
  have hf_cont_α1 : ContinuousOn f (Set.Icc α 1) := hf_cont.mono (Set.Icc_subset_Icc_left hα0.le)
  have hs_pos : 0 < allenCahnSlope f α ρ := allenCahnSlope_pos hα1 hρα hf_cont_α1 hf_pos
  have hbdd := allenCahnSlope_bddAbove hρα hf_cont_α1
  intro r hr
  rcases le_or_gt r α with hrα | hrα
  · have hfr_nonpos : f r ≤ 0 := by
      have : (𝓝[Set.Ioo (0 : ℝ) α] r).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hα0.ne]; exact ⟨hr.1, hrα⟩)
      have htend : Filter.Tendsto f (𝓝[Set.Ioo (0 : ℝ) α] r) (nhds (f r)) :=
        (hf_cont r hr).mono_left
          (nhdsWithin_mono r fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans hα1.le⟩)
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun x hx ↦ (hf_neg x hx).le)
    exact hfr_nonpos.trans (mul_nonneg hs_pos.le (le_max_right _ _))
  · have : (𝓝[Set.Ioo α 1] r).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hα1.ne]; exact ⟨hrα.le, hr.2⟩)
    have htend_f : Filter.Tendsto f (𝓝[Set.Ioo α 1] r) (nhds (f r)) :=
      (hf_cont r hr).mono_left (nhdsWithin_mono r fun _ hx ↦ ⟨hα0.le.trans hx.1.le, hx.2.le⟩)
    have htend_rhs : Filter.Tendsto (fun x ↦ allenCahnSlope f α ρ * (x - ρ))
        (𝓝[Set.Ioo α 1] r) (nhds (allenCahnSlope f α ρ * (r - ρ))) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hle_lin : f r ≤ allenCahnSlope f α ρ * (r - ρ) :=
      le_of_tendsto_of_tendsto htend_f htend_rhs (eventually_nhdsWithin_of_forall fun x hx ↦
        (div_le_iff₀ (by linarith [hx.1])).mp
          (by rw [allenCahnSlope_def]; exact le_csSup hbdd ⟨x, hx, rfl⟩))
    rwa [max_eq_left (by linarith : (0 : ℝ) ≤ r - ρ)]

/-- Extension of `le_allenCahnSlope_mul_max` to all $r \ge 0$ when $f \le 0$ on $(1, \infty)$. -/
theorem le_allenCahnSlope_mul_max_of_nonneg {f : ℝ → ℝ} {α ρ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρα : ρ < α)
    (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hf_neg : ∀ r ∈ Set.Ioo (0 : ℝ) α, f r < 0)
    (hf_pos : ∀ r ∈ Set.Ioo α 1, 0 < f r)
    (hf_gt1 : ∀ r : ℝ, 1 < r → f r ≤ 0) :
    ∀ r : ℝ, 0 ≤ r → f r ≤ allenCahnSlope f α ρ * max (r - ρ) 0 := by
  have hs_pos : 0 < allenCahnSlope f α ρ :=
    allenCahnSlope_pos hα1 hρα (hf_cont.mono (Set.Icc_subset_Icc_left hα0.le)) hf_pos
  intro r hr
  rcases le_or_gt r 1 with hr1 | hr1
  · exact le_allenCahnSlope_mul_max hα0 hα1 hρα hf_cont hf_neg hf_pos r ⟨hr, hr1⟩
  · exact (hf_gt1 r hr1).trans (mul_nonneg hs_pos.le (le_max_right _ _))

/-- Global existence and uniqueness of a nonnegative solution of $u_t - \Delta_V u = f(u)$ when
$u_0 \ge 0$, $f \in C^1[0, \infty)$, $f(0) = f(1) = 0$, and $f \le 0$ on $(1, \infty)$. -/
theorem cauchy_allenCahn_global_exists_unique
    (hG : IsWeightedGraph G ω μ)
    {u₀ : V → ℝ} (hu0_nn : ∀ x : V, 0 ≤ u₀ x)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' r) (Set.Ici 0) r)
    (hf'_cont : ContinuousOn f' (Set.Ici 0))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf_gt1 : ∀ r : ℝ, 1 < r → f r ≤ 0) :
    ∃ u u' : V → ℝ → ℝ,
      IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u' ∧
      (∀ x : V, ∀ t : ℝ, 0 ≤ t →
        0 ≤ u x t ∧
          u x t ≤ max 1 (Finset.univ.sup'
            (Finset.univ_nonempty_iff.mpr hG.connected.nonempty) u₀)) ∧
      ∀ v v' : V → ℝ → ℝ, IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ v v' →
        (∀ x : V, ∀ t : ℝ, 0 ≤ t → 0 ≤ v x t) → ∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t = u x t := by
  have hne := Finset.univ_nonempty_iff.mpr hG.connected.nonempty
  let M : ℝ := max 1 (Finset.univ.sup' hne u₀)
  have h1M : 1 ≤ M := le_max_left _ _
  have hfM : f M ≤ 0 := h1M.eq_or_lt.elim (fun h ↦ by rw [← h, hf1]) (hf_gt1 M)
  obtain ⟨u, u', hu_sol, hu_bnd, _⟩ := cauchy_exists_const_bounds hG (by positivity)
    (by rw [hf0]) hfM (lipschitz_on_Icc_of_Ici_sub (b := M) le_rfl hf_deriv hf'_cont) fun x ↦
      ⟨hu0_nn x, (Finset.le_sup' u₀ (Finset.mem_univ x)).trans (le_max_right 1 _)⟩
  refine ⟨u, u', hu_sol, hu_bnd, fun v v' hv_sol hv_nn x t ht ↦ le_antisymm ?_ ?_⟩
  · exact cauchy_global_le_of_nonneg hG hf_deriv hf'_cont hu_sol.isUpperSol hv_sol.isLowerSol
      (fun y s hs ↦ (hu_bnd y s hs).1) hv_nn x t ht
  · exact cauchy_global_le_of_nonneg hG hf_deriv hf'_cont hv_sol.isUpperSol hu_sol.isLowerSol
      hv_nn (fun y s hs ↦ (hu_bnd y s hs).1) x t ht

/-- Global existence and uniqueness of a $[0, 1]$-valued solution of $u_t - \Delta_V u = f(u)$
when $u_0(x) \in [0, 1]$, $f \in C^1[0, 1]$, and $f(0) = f(1) = 0$. -/
theorem cauchy_allenCahn_global_exists_unique_Icc
    (hG : IsWeightedGraph G ω μ)
    {u₀ : V → ℝ} (hu0_mem : ∀ x : V, u₀ x ∈ Set.Icc (0 : ℝ) 1)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' r) (Set.Icc 0 1) r)
    (hf'_cont : ContinuousOn f' (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    ∃ u u' : V → ℝ → ℝ,
      IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u' ∧
      (∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ v v' : V → ℝ → ℝ, IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ v v' →
        (∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t ∈ Set.Icc (0 : ℝ) 1) →
        ∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t = u x t :=
  cauchy_exists_const_bounds hG zero_le_one (by rw [hf0]) (by rw [hf1])
    (lipschitz_of_hasDerivWithinAt_Icc hf_deriv hf'_cont) hu0_mem

private lemma cauchy_allenCahn_lt_alpha_at_t0
    (hG : IsWeightedGraph G ω μ) {α ρ s : ℝ} (hs : 0 < s)
    {f : ℝ → ℝ} {u₀ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u')
    (hf_le : ∀ x : V, ∀ t ∈ Set.Ioc (0 : ℝ) (1 / (2 * s)), f (u x t) ≤ s * max (u x t - ρ) 0)
    (hheat : ∀ x : V, Real.exp (1 / 2) *
      ∑ y : V, wholeHeatKernel ω μ x y (1 / (2 * s)) * max (u₀ y - ρ) 0 < α - ρ) :
    ∀ x : V, u x (1 / (2 * s)) < α := by
  let t₀ : ℝ := 1 / (2 * s)
  have ht₀ : 0 < t₀ := by positivity
  let w₀ : V → ℝ := fun y ↦ max (u₀ y - ρ) 0
  let w : V → ℝ → ℝ := fun x t ↦ Real.exp (s * t) * ∑ y : V, wholeHeatKernel ω μ x y t * w₀ y
  let w' : V → ℝ → ℝ := fun x t ↦ laplacianV ω μ (fun z ↦ w z t) x + s * w x t
  obtain ⟨hw_deriv, _, hw'_cont, hw_zero, hw_nn⟩ := wholeHeatKernel_linear_exp_sol hG s w₀
  have hw_up : IsParabolicCauchyUpperSol ω μ t₀ (fun _ _ r ↦ s * max r 0) w₀ w w' := by
    refine ⟨⟨fun x _ t _ ↦ (hw_deriv x t).hasDerivWithinAt,
      fun x _ ↦ (hw'_cont x).continuousOn⟩, fun x t ht ↦ ?_, fun x ↦ (hw_zero x).ge⟩
    dsimp only; rw [max_eq_left (hw_nn (fun _ ↦ le_max_right _ _) x t ht.1.le)]
    dsimp only [w']; linarith
  let v : V → ℝ → ℝ := fun x t ↦ u x t - ρ
  have hv_low : IsParabolicCauchyLowerSol ω μ t₀ (fun _ _ r ↦ s * max r 0) w₀ v u' := by
    refine ⟨⟨fun x _ t ht ↦ ((hsol.toFinite t₀).1.hasDerivWithinAt
          (Finset.mem_univ x) ht).sub_const ρ,
        fun x hx ↦ (hsol.toFinite t₀).1.continuousOn_deriv hx⟩, fun x t ht ↦ ?_,
      fun x ↦ by dsimp only [v, w₀]; rw [hsol.2.2 x]; exact le_max_left _ _⟩
    have hlap : laplacianV ω μ (fun y ↦ v y t) x = laplacianV ω μ (fun y ↦ u y t) x := by
      have : (fun y ↦ v y t) = (fun y ↦ u y t) - (fun _ ↦ ρ) := rfl
      rw [this, laplacianV_sub, laplacianV_const, sub_zero]
    rw [hlap, hsol.2.1 x t ht.1]; exact hf_le x t ht
  obtain ⟨σ, A, hv_bnd, hw_bnd⟩ := exists_parabolic_cauchy_bounds
    hv_low.1.isParabolicC0 hw_up.1.isParabolicC0
  have hlip : ∃ M : ℝ, 0 < M ∧ ∀ _ : V, ∀ _ ∈ Set.Ioc 0 t₀,
      ∀ r₁ ∈ Set.Icc σ A, ∀ r₂ ∈ Set.Icc σ A, |s * max r₁ 0 - s * max r₂ 0| ≤ M * |r₁ - r₂| := by
    refine ⟨s, hs, fun _ _ _ r₁ _ r₂ _ ↦ ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos hs]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    rcases le_total r₁ 0 with h1 | h1 <;> rcases le_total r₂ 0 with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
    · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2]
      exact (le_abs_self (r₂ - r₁)).trans_eq (abs_sub_comm r₂ r₁) |>.trans' (by linarith)
    · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1]
      exact (by linarith : r₁ ≤ r₁ - r₂).trans (le_abs_self _)
    · rw [max_eq_left h1, max_eq_left h2]
  have hle := (parabolic_cauchy_ordering hG ht₀ hw_up hv_low hw_bnd hv_bnd hlip).1
  intro x
  have hcmp := hle x t₀ ⟨ht₀.le, le_rfl⟩
  have hst₀ : s * t₀ = 1 / 2 := by dsimp only [t₀]; field_simp [hs.ne']
  have hwx : w x t₀ < α - ρ := by simpa only [w, hst₀, t₀, w₀] using hheat x
  dsimp only [v] at hcmp; linarith

private lemma cauchy_allenCahn_extinction_of_lt_alpha
    (hG : IsWeightedGraph G ω μ) {α t₀ : ℝ} (ht₀ : 0 ≤ t₀) {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Icc 0 α, HasDerivWithinAt f (f' r) (Set.Icc 0 α) r)
    (hf'_cont : ContinuousOn f' (Set.Icc 0 α))
    (hf0 : f 0 = 0) (hf_neg : ∀ r ∈ Set.Ioo (0 : ℝ) α, f r < 0)
    {u₀ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u')
    (hu_nn : ∀ x : V, ∀ t : ℝ, 0 ≤ t → 0 ≤ u x t)
    (hu_lt_α : ∀ x : V, u x t₀ < α)
    (hconst_up : ∀ c : ℝ, 0 ≤ c → c < α → f c ≤ 0 → (∀ x : V, u x t₀ ≤ c) →
      ∀ x : V, ∀ t : ℝ, 0 ≤ t → u x (t + t₀) ≤ c) :
    Filter.Tendsto (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
      (fun x ↦ |u x t|)) Filter.atTop (nhds 0) := by
  have hne := Finset.univ_nonempty_iff.mpr hG.connected.nonempty
  let γ : ℝ := Finset.univ.sup' hne (fun x ↦ u x t₀)
  have hγ_nn : 0 ≤ γ := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact (hu_nn x₀ t₀ ht₀).trans (Finset.le_sup' (fun x ↦ u x t₀) hx₀)
  have hγ_lt : γ < α := (Finset.sup'_lt_iff hne).mpr fun x _ ↦ hu_lt_α x
  have hshift := isGlobalParabolicCauchySol_shift ht₀ hsol
  have hshift_nn : ∀ x : V, ∀ t : ℝ, 0 ≤ t → 0 ≤ u x (t + t₀) :=
    fun x t ht ↦ hu_nn x (t + t₀) (by linarith)
  refine tendsto_of_tendsto_shift (t₀ := t₀) ?_
  rcases hγ_nn.eq_or_lt with hγ0 | hγ_pos
  · have hle0 := hconst_up 0 le_rfl (hγ0.symm ▸ hγ_lt) (by rw [hf0])
      (fun x ↦ by rw [hγ0]; exact Finset.le_sup' (fun y ↦ u y t₀) (Finset.mem_univ x))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
    have h0 : ∀ x : V, |u x (t + t₀)| = 0 := fun x ↦
      abs_eq_zero.mpr (le_antisymm (hle0 x t ht) (hshift_nn x t ht))
    simp [h0]
  · have hleγ := hconst_up γ hγ_pos.le hγ_lt (hf_neg γ ⟨hγ_pos, hγ_lt⟩).le
      (fun x ↦ Finset.le_sup' (fun y ↦ u y t₀) (Finset.mem_univ x))
    have hsub : Set.Icc 0 γ ⊆ Set.Icc 0 α := Set.Icc_subset_Icc_right hγ_lt.le
    exact cauchy_extinction_of_neg_on_Ioc hG hγ_pos
      (fun r hr ↦ (hf_deriv r (hsub hr)).mono hsub) (hf'_cont.mono hsub) hf0
      (fun r hr ↦ hf_neg r ⟨hr.1, hr.2.trans_lt hγ_lt⟩)
      hshift fun x t ht ↦ ⟨hshift_nn x t ht, hleγ x t ht⟩

/-- Sharp heat-kernel extinction criterion for the Allen–Cahn parabolic Cauchy problem: if
$\rho < \alpha < 1$, $0 < \alpha$, $f \in C^1[0, \infty)$ satisfies $f(0) = 0$, $f < 0$ on
$(0, \alpha)$, $f > 0$ on $(\alpha, 1)$, and $f \le 0$ on $(1, \infty)$, and a nonnegative global
solution $u$ satisfies the heat-kernel threshold at $t_0 = 1 / (2 s(\rho))$, then $u(\cdot, t) \to
0$ uniformly on $V$ as $t \to +\infty$. -/
theorem cauchy_allenCahn_extinction_heatKernel
    (hG : IsWeightedGraph G ω μ)
    {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρα : ρ < α)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' r) (Set.Ici 0) r)
    (hf'_cont : ContinuousOn f' (Set.Ici 0))
    (hf0 : f 0 = 0)
    (hf_neg : ∀ r ∈ Set.Ioo (0 : ℝ) α, f r < 0)
    (hf_pos : ∀ r ∈ Set.Ioo α 1, 0 < f r)
    (hf_gt1 : ∀ r : ℝ, 1 < r → f r ≤ 0)
    {u₀ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u')
    (hu_nn : ∀ x : V, ∀ t : ℝ, 0 ≤ t → 0 ≤ u x t)
    (hheat : ∀ x : V, Real.exp (1 / 2) *
      ∑ y : V, wholeHeatKernel ω μ x y (1 / (2 * allenCahnSlope f α ρ)) * max (u₀ y - ρ) 0 <
        α - ρ) :
    Filter.Tendsto
      (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
        (fun x ↦ |u x t|))
      Filter.atTop (nhds 0) := by
  have hf_cont01 : ContinuousOn f (Set.Icc 0 1) := fun r hr ↦
    ((hf_deriv r hr.1).mono Set.Icc_subset_Ici_self).continuousWithinAt
  have hs_pos :=
    allenCahnSlope_pos hα1 hρα (hf_cont01.mono (Set.Icc_subset_Icc_left hα0.le)) hf_pos
  have ht₀ : 0 ≤ 1 / (2 * allenCahnSlope f α ρ) := by positivity
  refine cauchy_allenCahn_extinction_of_lt_alpha hG ht₀
    (fun r hr ↦ (hf_deriv r hr.1).mono Set.Icc_subset_Ici_self)
    (hf'_cont.mono Set.Icc_subset_Ici_self) hf0 hf_neg hsol hu_nn
    (cauchy_allenCahn_lt_alpha_at_t0 hG hs_pos hsol
      (fun x t ht ↦ le_allenCahnSlope_mul_max_of_nonneg hα0 hα1 hρα hf_cont01 hf_neg hf_pos hf_gt1
        (u x t) (hu_nn x t ht.1.le)) hheat)
    fun c hc _ hfc hle ↦ cauchy_global_le_of_nonneg hG hf_deriv hf'_cont
      ⟨isParabolicC1_const (fun _ ↦ c), fun _ _ _ ↦ by simpa using hfc, hle⟩
      (isGlobalParabolicCauchySol_shift ht₀ hsol).isLowerSol (fun _ _ _ ↦ hc)
      fun x t ht ↦ hu_nn x (t + _) (by linarith)

/-- Pointwise sufficient condition for Allen–Cahn extinction: if
$e^{1/2} \max(u_0(y) - \rho, 0) < \alpha - \rho$ for every vertex $y \in V$, then the heat-kernel
threshold holds and $u(\cdot, t) \to 0$ uniformly on $V$ as $t \to +\infty$. -/
theorem cauchy_allenCahn_extinction_pointwise
    (hG : IsWeightedGraph G ω μ)
    {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρα : ρ < α)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' r) (Set.Ici 0) r)
    (hf'_cont : ContinuousOn f' (Set.Ici 0))
    (hf0 : f 0 = 0)
    (hf_neg : ∀ r ∈ Set.Ioo (0 : ℝ) α, f r < 0)
    (hf_pos : ∀ r ∈ Set.Ioo α 1, 0 < f r)
    (hf_gt1 : ∀ r : ℝ, 1 < r → f r ≤ 0)
    {u₀ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u')
    (hu_nn : ∀ x : V, ∀ t : ℝ, 0 ≤ t → 0 ≤ u x t)
    (hpt : ∀ y : V, Real.exp (1 / 2) * max (u₀ y - ρ) 0 < α - ρ) :
    Filter.Tendsto
      (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
        (fun x ↦ |u x t|))
      Filter.atTop (nhds 0) := by
  have hne := Finset.univ_nonempty_iff.mpr hG.connected.nonempty
  have hf_cont01 : ContinuousOn f (Set.Icc 0 1) := fun r hr ↦
    ((hf_deriv r hr.1).mono Set.Icc_subset_Ici_self).continuousWithinAt
  have hs_pos :=
    allenCahnSlope_pos hα1 hρα (hf_cont01.mono (Set.Icc_subset_Icc_left hα0.le)) hf_pos
  have ht₀ : 0 ≤ 1 / (2 * allenCahnSlope f α ρ) := by positivity
  refine cauchy_allenCahn_extinction_heatKernel hG hα0 hα1 hρα hf_deriv hf'_cont hf0 hf_neg
    hf_pos hf_gt1 hsol hu_nn fun x ↦ ?_
  let M₀ : ℝ := Finset.univ.sup' hne (fun y ↦ Real.exp (1 / 2) * max (u₀ y - ρ) 0)
  calc Real.exp (1 / 2) *
        ∑ y : V, wholeHeatKernel ω μ x y (1 / (2 * allenCahnSlope f α ρ)) * max (u₀ y - ρ) 0
      = ∑ y : V, wholeHeatKernel ω μ x y (1 / (2 * allenCahnSlope f α ρ)) *
          (Real.exp (1 / 2) * max (u₀ y - ρ) 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ y : V, wholeHeatKernel ω μ x y (1 / (2 * allenCahnSlope f α ρ)) * M₀ :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun z ↦ Real.exp (1 / 2) * max (u₀ z - ρ) 0) (Finset.mem_univ y))
          (wholeHeatKernel_nonneg hG x y ht₀)
    _ = M₀ := by rw [← Finset.sum_mul, wholeHeatKernel_sum_eq_one hG x _, one_mul]
    _ < α - ρ := (Finset.sup'_lt_iff hne).mpr fun y _ ↦ hpt y

/-- Propagation for the Allen–Cahn parabolic Cauchy problem: if $0 \le \alpha < 1$, $f \in
C^1[0, \infty)$ satisfies $f(1) = 0$, $f > 0$ on $(\alpha, 1)$, and $f < 0$ on $(1, \infty)$, and
$u_0(x) > \alpha$ on $V$, then every nonnegative global solution converges uniformly to $1$ as
$t \to +\infty$. -/
theorem cauchy_allenCahn_propagation
    (hG : IsWeightedGraph G ω μ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' r) (Set.Ici 0) r)
    (hf'_cont : ContinuousOn f' (Set.Ici 0))
    (hf1 : f 1 = 0)
    (hf_pos : ∀ r ∈ Set.Ioo α 1, 0 < f r)
    (hf_neg : ∀ r : ℝ, 1 < r → f r < 0)
    {u₀ : V → ℝ} (hu0_gt : ∀ x : V, α < u₀ x)
    {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u')
    (hu_nn : ∀ x : V, ∀ t : ℝ, 0 ≤ t → 0 ≤ u x t) :
    Filter.Tendsto
      (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
        (fun x ↦ |u x t - 1|))
      Filter.atTop (nhds 0) := by
  have hne := Finset.univ_nonempty_iff.mpr hG.connected.nonempty
  let m₀ : ℝ := min (Finset.univ.inf' hne u₀) 1
  have hm₀_gt : α < m₀ := lt_min ((Finset.lt_inf'_iff hne).mpr fun x _ ↦ hu0_gt x) hα1
  have hm₀_nn : 0 ≤ m₀ := hα0.trans hm₀_gt.le
  let M : ℝ := max 1 (Finset.univ.sup' hne u₀)
  obtain ⟨v₁, v₁', hv₁_sol, hv₁_bnd, hv₁_tend⟩ := cauchy_monotone_to_one_of_const hG hm₀_gt
    (min_le_right _ _) hf1 hf_pos (lipschitz_on_Icc_of_Ici_sub (b := 1) hm₀_nn hf_deriv hf'_cont)
  obtain ⟨v₂, v₂', hv₂_sol, hv₂_bnd, hv₂_tend⟩ := cauchy_antitone_to_left_of_const hG
    (le_max_left 1 _) hf1 (fun r hr ↦ hf_neg r hr.1)
    (lipschitz_on_Icc_of_Ici_sub (b := M) zero_le_one hf_deriv hf'_cont)
  have hlow_cmp : ∀ x : V, ∀ t : ℝ, 0 ≤ t → v₁ x t ≤ u x t :=
    cauchy_global_le_of_nonneg hG hf_deriv hf'_cont
      ⟨hsol.1, fun x t ht ↦ (hsol.2.1 x t ht).ge, fun x ↦ by
        rw [hsol.2.2 x]; exact (min_le_left _ _).trans (Finset.inf'_le u₀ (Finset.mem_univ x))⟩
      hv₁_sol.isLowerSol hu_nn fun x t ht ↦ hm₀_nn.trans (hv₁_bnd x t ht).1
  have hup_cmp : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ≤ v₂ x t :=
    cauchy_global_le_of_nonneg hG hf_deriv hf'_cont
      ⟨hv₂_sol.1, fun x t ht ↦ (hv₂_sol.2.1 x t ht).ge, fun x ↦ by
        rw [hv₂_sol.2.2 x]
        exact (Finset.le_sup' u₀ (Finset.mem_univ x)).trans (le_max_right 1 _)⟩
      hsol.isLowerSol (fun x t ht ↦ zero_le_one.trans (hv₂_bnd x t ht).1) hu_nn
  exact tendsto_sup_squeeze (fun x t ht ↦ ⟨hlow_cmp x t ht, hup_cmp x t ht⟩) hv₁_tend hv₂_tend

/-- Unified Allen–Cahn Cauchy theorem combining global existence and uniqueness, sharp heat-kernel
extinction, and propagation for nonnegative initial data $u_0 \ge 0$ when $f \in C^1[0, \infty)$
is bistable on $(0, 1)$ with $f(0) = f(1) = 0$ and $f < 0$ on $(1, \infty)$. -/
theorem cauchy_allenCahn_global_dichotomy
    (hG : IsWeightedGraph G ω μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' r) (Set.Ici 0) r)
    (hf'_cont : ContinuousOn f' (Set.Ici 0))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf_neg_low : ∀ r ∈ Set.Ioo (0 : ℝ) α, f r < 0)
    (hf_pos : ∀ r ∈ Set.Ioo α 1, 0 < f r)
    (hf_neg_high : ∀ r : ℝ, 1 < r → f r < 0)
    {u₀ : V → ℝ} (hu0_nn : ∀ x : V, 0 ≤ u₀ x) :
    ∃ u u' : V → ℝ → ℝ,
      IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u' ∧
      (∀ x : V, ∀ t : ℝ, 0 ≤ t →
        0 ≤ u x t ∧
          u x t ≤ max 1 (Finset.univ.sup'
            (Finset.univ_nonempty_iff.mpr hG.connected.nonempty) u₀)) ∧
      (∀ v v' : V → ℝ → ℝ, IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ v v' →
        (∀ x : V, ∀ t : ℝ, 0 ≤ t → 0 ≤ v x t) → ∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t = u x t) ∧
      ((∃ ρ : ℝ, ρ < α ∧
          ∀ x : V, Real.exp (1 / 2) *
            ∑ y : V, wholeHeatKernel ω μ x y (1 / (2 * allenCahnSlope f α ρ)) *
              max (u₀ y - ρ) 0 < α - ρ) →
        Filter.Tendsto
          (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
            (fun x ↦ |u x t|))
          Filter.atTop (nhds 0)) ∧
      ((∀ x : V, α < u₀ x) →
        Filter.Tendsto
          (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
            (fun x ↦ |u x t - 1|))
          Filter.atTop (nhds 0)) := by
  have hf_gt1 : ∀ r : ℝ, 1 < r → f r ≤ 0 := fun r hr ↦ (hf_neg_high r hr).le
  obtain ⟨u, u', hu_sol, hu_bnd, hu_uniq⟩ :=
    cauchy_allenCahn_global_exists_unique hG hu0_nn hf_deriv hf'_cont hf0 hf1 hf_gt1
  refine ⟨u, u', hu_sol, hu_bnd, hu_uniq, ?_, ?_⟩
  · rintro ⟨ρ, hρα, hheat⟩
    exact cauchy_allenCahn_extinction_heatKernel hG hα0 hα1 hρα hf_deriv hf'_cont hf0
      hf_neg_low hf_pos hf_gt1 hu_sol (fun x t ht ↦ (hu_bnd x t ht).1) hheat
  · intro hu0_gt
    exact cauchy_allenCahn_propagation hG hα0.le hα1 hf_deriv hf'_cont hf1 hf_pos
      hf_neg_high hu0_gt hu_sol fun x t ht ↦ (hu_bnd x t ht).1

/-- Exact $[0, 1]$-range Allen–Cahn Cauchy dichotomy requiring no assumptions on $f$ outside
$[0, 1]$: for $u_0(x) \in [0, 1]$ and bistable $f \in C^1[0, 1]$ with $f(0) = f(1) = 0$, the
unique $[0, 1]$-valued global solution goes extinct under the sharp heat-kernel threshold and
propagates to $1$ whenever $u_0 > \alpha$. -/
theorem cauchy_allenCahn_global_dichotomy_Icc
    (hG : IsWeightedGraph G ω μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' r) (Set.Icc 0 1) r)
    (hf'_cont : ContinuousOn f' (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf_neg : ∀ r ∈ Set.Ioo (0 : ℝ) α, f r < 0)
    (hf_pos : ∀ r ∈ Set.Ioo α 1, 0 < f r)
    {u₀ : V → ℝ} (hu0_mem : ∀ x : V, u₀ x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ u u' : V → ℝ → ℝ,
      IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u' ∧
      (∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v v' : V → ℝ → ℝ, IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ v v' →
        (∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t ∈ Set.Icc (0 : ℝ) 1) →
        ∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t = u x t) ∧
      ((∃ ρ : ℝ, ρ < α ∧
          ∀ x : V, Real.exp (1 / 2) *
            ∑ y : V, wholeHeatKernel ω μ x y (1 / (2 * allenCahnSlope f α ρ)) *
              max (u₀ y - ρ) 0 < α - ρ) →
        Filter.Tendsto
          (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
            (fun x ↦ |u x t|))
          Filter.atTop (nhds 0)) ∧
      ((∀ x : V, α < u₀ x) →
        Filter.Tendsto
          (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
            (fun x ↦ |u x t - 1|))
          Filter.atTop (nhds 0)) := by
  have hlip_01 := lipschitz_of_hasDerivWithinAt_Icc hf_deriv hf'_cont
  have hf_cont01 : ContinuousOn f (Set.Icc 0 1) := continuousOn_of_lipschitzOn_Icc hlip_01
  obtain ⟨u, u', hu_sol, hu_bnd, hu_uniq⟩ :=
    cauchy_allenCahn_global_exists_unique_Icc hG hu0_mem hf_deriv hf'_cont hf0 hf1
  refine ⟨u, u', hu_sol, hu_bnd, hu_uniq, ?_, ?_⟩
  · rintro ⟨ρ, hρα, hheat⟩
    have hs_pos :=
      allenCahnSlope_pos hα1 hρα (hf_cont01.mono (Set.Icc_subset_Icc_left hα0.le)) hf_pos
    have ht₀ : 0 ≤ 1 / (2 * allenCahnSlope f α ρ) := by positivity
    have hsub : Set.Icc 0 α ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right hα1.le
    refine cauchy_allenCahn_extinction_of_lt_alpha hG ht₀
      (fun r hr ↦ (hf_deriv r (hsub hr)).mono hsub) (hf'_cont.mono hsub) hf0 hf_neg hu_sol
      (fun x t ht ↦ (hu_bnd x t ht).1)
      (cauchy_allenCahn_lt_alpha_at_t0 hG hs_pos hu_sol
        (fun x t ht ↦ le_allenCahnSlope_mul_max hα0 hα1 hρα hf_cont01 hf_neg hf_pos
          (u x t) (hu_bnd x t ht.1.le)) hheat)
      fun c hc hcα hfc hle ↦ cauchy_global_le_of_bounds hG
        ⟨isParabolicC1_const (fun _ ↦ c), fun _ _ _ ↦ by simpa using hfc, hle⟩
        (isGlobalParabolicCauchySol_shift ht₀ hu_sol).isLowerSol
        (fun _ _ _ ↦ ⟨hc, hcα.le.trans hα1.le⟩)
        (fun x t ht ↦ hu_bnd x (t + _) (by linarith)) hlip_01
  · intro hu0_gt
    exact cauchy_propagation_Icc_core hG hα0.le hα1 hf1 hf_pos hlip_01 hu0_gt hu_sol hu_bnd

end AllenCahn

/-! ### 4. KPP Cauchy Problem and Positive Equilibrium Uniqueness -/

section KPP

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- Uniqueness of the positive steady state $u_s \equiv 1$ for the KPP elliptic problem
$-\Delta_V v = f(v)$ on $V$ when $f(1) = 0$, $f > 0$ on $(0, 1)$, and $f < 0$ on $(1, \infty)$. -/
theorem cauchy_kpp_elliptic_unique_pos
    (hG : IsWeightedGraph G ω μ) {f : ℝ → ℝ}
    (hf1 : f 1 = 0) (hf_pos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < f r)
    (hf_neg : ∀ r : ℝ, 1 < r → f r < 0) :
    IsEllipticCauchySol ω μ 0 0 (fun _ r ↦ f r) (fun _ ↦ 1) ∧
      ∀ v : V → ℝ, IsEllipticCauchySol ω μ 0 0 (fun _ r ↦ f r) v →
        (∀ x : V, 0 < v x) → ∀ x : V, v x = 1 := by
  refine ⟨fun x ↦ by simp [hf1], fun v hv_sol hv_pos ↦ ?_⟩
  obtain ⟨x_max, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ v (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
  have hlap := laplacianV_nonpos_of_isMax hG fun y ↦ hmax y (Finset.mem_univ y)
  have hfmax : 0 ≤ f (v x_max) := by
    have heq := hv_sol x_max
    simp only [gradDot_zero_left, sub_zero, Pi.zero_apply, zero_mul, add_zero] at heq; linarith
  have hx_le : v x_max ≤ 1 := by
    by_contra hgt; exact not_lt.mpr hfmax (hf_neg (v x_max) (not_le.mp hgt))
  exact cauchy_elliptic_eq_right_of_pos hG hf1 hf_pos hv_sol fun x ↦
    ⟨hv_pos x, (hmax x (Finset.mem_univ x)).trans hx_le⟩

/-- Global existence, uniqueness, positive steady-state uniqueness, and uniform convergence to $1$
for the KPP parabolic Cauchy problem $u_t - \Delta_V u = f(u)$ with arbitrary nonnegative,
non-identically-zero initial data $u_0 \ge 0$, assuming $f \in C^1[0, \infty)$, $f(0) = f(1) = 0$,
$f > 0$ on $(0, 1)$, and $f < 0$ on $(1, \infty)$. -/
theorem cauchy_kpp_global_convergence
    (hG : IsWeightedGraph G ω μ)
    {u₀ : V → ℝ} (hu0_nn : ∀ x : V, 0 ≤ u₀ x) (hu0_pos : ∃ x : V, 0 < u₀ x)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' r) (Set.Ici 0) r)
    (hf'_cont : ContinuousOn f' (Set.Ici 0))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf_pos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < f r)
    (hf_neg : ∀ r : ℝ, 1 < r → f r < 0) :
    IsEllipticCauchySol ω μ 0 0 (fun _ r ↦ f r) (fun _ ↦ 1) ∧
    (∀ v : V → ℝ, IsEllipticCauchySol ω μ 0 0 (fun _ r ↦ f r) v →
      (∀ x : V, 0 < v x) → ∀ x : V, v x = 1) ∧
    ∃ u u' : V → ℝ → ℝ,
      IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u' ∧
      (∀ x : V, ∀ t : ℝ, 0 ≤ t →
        0 ≤ u x t ∧
          u x t ≤ max 1 (Finset.univ.sup'
            (Finset.univ_nonempty_iff.mpr hG.connected.nonempty) u₀)) ∧
      (∀ v v' : V → ℝ → ℝ, IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ v v' →
        (∀ x : V, ∀ t : ℝ, 0 ≤ t → 0 ≤ v x t) → ∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t = u x t) ∧
      Filter.Tendsto
        (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
          (fun x ↦ |u x t - 1|))
        Filter.atTop (nhds 0) := by
  have hne := Finset.univ_nonempty_iff.mpr hG.connected.nonempty
  obtain ⟨h1_sol, huniq_pos⟩ := cauchy_kpp_elliptic_unique_pos hG hf1 hf_pos hf_neg
  obtain ⟨u, u', hu_sol, hu_bnd, hu_uniq⟩ := cauchy_allenCahn_global_exists_unique hG hu0_nn
    hf_deriv hf'_cont hf0 hf1 fun r hr ↦ (hf_neg r hr).le
  let M : ℝ := max 1 (Finset.univ.sup' hne u₀)
  have hu1_pos : ∀ x : V, 0 < u x 1 :=
    cauchy_pos_at_one_of_zero_eq hG hu_sol hu0_nn hu0_pos hf0 (by positivity) hu_bnd
      (lipschitz_on_Icc_of_Ici_sub (b := M) le_rfl hf_deriv hf'_cont)
  have htend_shift := cauchy_allenCahn_propagation hG le_rfl zero_lt_one hf_deriv hf'_cont hf1
    hf_pos hf_neg hu1_pos (isGlobalParabolicCauchySol_shift zero_le_one hu_sol)
    fun x t ht ↦ (hu_bnd x (t + 1) (by linarith)).1
  exact ⟨h1_sol, huniq_pos, u, u', hu_sol, hu_bnd, hu_uniq, tendsto_of_tendsto_shift htend_shift⟩

/-- Exact $[0, 1]$-range KPP global convergence requiring no assumptions on $f$ outside $[0, 1]$:
if $u_0(x) \in [0, 1]$ with $u_0 \not\equiv 0$, $f \in C^1[0, 1]$, $f(0) = f(1) = 0$, and
$f > 0$ on $(0, 1)$, then the unique $[0, 1]$-valued global solution converges uniformly to $1$
and $u_s \equiv 1$ is the unique $(0, 1]$-valued steady state. -/
theorem cauchy_kpp_global_convergence_Icc
    (hG : IsWeightedGraph G ω μ)
    {u₀ : V → ℝ} (hu0_mem : ∀ x : V, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu0_pos : ∃ x : V, 0 < u₀ x)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' r) (Set.Icc 0 1) r)
    (hf'_cont : ContinuousOn f' (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf_pos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < f r) :
    IsEllipticCauchySol ω μ 0 0 (fun _ r ↦ f r) (fun _ ↦ 1) ∧
    (∀ v : V → ℝ, IsEllipticCauchySol ω μ 0 0 (fun _ r ↦ f r) v →
      (∀ x : V, v x ∈ Set.Ioc (0 : ℝ) 1) → ∀ x : V, v x = 1) ∧
    ∃ u u' : V → ℝ → ℝ,
      IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ u u' ∧
      (∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v v' : V → ℝ → ℝ, IsGlobalParabolicCauchySol ω μ (fun _ _ r ↦ f r) u₀ v v' →
        (∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t ∈ Set.Icc (0 : ℝ) 1) →
        ∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t = u x t) ∧
      Filter.Tendsto
        (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
          (fun x ↦ |u x t - 1|))
        Filter.atTop (nhds 0) := by
  have hlip_01 := lipschitz_of_hasDerivWithinAt_Icc hf_deriv hf'_cont
  obtain ⟨u, u', hu_sol, hu_bnd, hu_uniq⟩ := cauchy_allenCahn_global_exists_unique_Icc hG hu0_mem
    hf_deriv hf'_cont hf0 hf1
  have hu1_pos : ∀ x : V, 0 < u x 1 :=
    cauchy_pos_at_one_of_zero_eq hG hu_sol (fun x ↦ (hu0_mem x).1) hu0_pos hf0 zero_le_one
      hu_bnd hlip_01
  have htend_shift := cauchy_propagation_Icc_core hG le_rfl zero_lt_one hf1 hf_pos hlip_01 hu1_pos
    (isGlobalParabolicCauchySol_shift zero_le_one hu_sol)
    fun x t ht ↦ hu_bnd x (t + 1) (by linarith)
  exact ⟨fun x ↦ by simp [hf1], fun v hv_sol hv_mem ↦
      cauchy_elliptic_eq_right_of_pos hG hf1 hf_pos hv_sol hv_mem,
    u, u', hu_sol, hu_bnd, hu_uniq, tendsto_of_tendsto_shift htend_shift⟩

end KPP

end Papers.arxiv_2208_06637

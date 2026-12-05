module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06637.ParabolicMonotoneIBV
public import Papers.arxiv_2208_06637.EllipticMonotone

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monotonicity and Long-Time Convergence for Parabolic IBV Problems (`arxiv-2208.06637`)

Monotonicity and antitonicity in time for autonomous semilinear parabolic initial-boundary value
problems $u_t - \Delta_\Omega u = f(x, u)$ on finite connected weighted graphs $G = (V, E)$ and
induced subgraph domains $\Omega \subseteq V$ under Dirichlet or Neumann boundary conditions,
together with uniform convergence of bounded monotone global solutions to steady-state solutions
of $-\Delta_\Omega S = f(x, S)$ with $\mathcal{B}[S] = g$, formalized under standard Lean axioms.

## Main declarations

- **Finite-horizon monotonicity and antitonicity**:
  `parabolic_ibv_monotone_of_subsol_finite`,
  `parabolic_ibv_antitone_of_supersol_finite`.
- **Global monotonicity and antitonicity**:
  `parabolic_ibv_monotone_of_subsol`,
  `parabolic_ibv_antitone_of_supersol`,
  `parabolic_ibv_monotone_of_subsol_locallyLipschitz`,
  `parabolic_ibv_antitone_of_supersol_locallyLipschitz`.
- **Convergence to equilibrium**:
  `parabolic_ibv_tendsto_of_tendsto`,
  `parabolic_ibv_tendsto_of_monotone`,
  `parabolic_ibv_tendsto_of_antitone`.

## Source correspondence

Section 5.1.1 (unlabelled monotonicity theorem at L1509–1522 and Theorem `\label{45}` at
L1526–1573) of `sx1f.tex`.

## Formalization Notes

In Theorem `\label{45}` (`sx1f.tex`, L1526–1531), the hypotheses omit boundedness of the monotone
solution $u(x, t)$ on $\bar{\Omega} \times [0, \infty)$ and continuity of $f(x, \cdot)$, both of
which are needed to guarantee a finite limit $S(x) = \lim_{t \to +\infty} u(x, t)$ and to pass to
the limit in $f(x, u(x, t))$; these hypotheses are included explicitly below.
-/

@[expose] public section

namespace Papers.arxiv_2208_06637

open SimpleGraph MeasureTheory
open scoped Topology

/-! ### Helper Lemmas -/

section Helpers

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

private lemma tendsto_boundaryOp {α : Type*} {l : Filter α} {bc : BoundaryCondition}
    {v : V → α → ℝ} {v₀ : V → ℝ} {z : V} (hz : z ∈ vertexBoundary G Ω)
    (htend : ∀ y ∈ subgraphClosure G Ω, Filter.Tendsto (v y) l (𝓝 (v₀ y))) :
    Filter.Tendsto (fun a ↦ boundaryOp bc Ω ω μ (fun y ↦ v y a) z) l
      (𝓝 (boundaryOp bc Ω ω μ v₀ z)) := by
  cases bc
  · exact htend z (vertexBoundary_subset_subgraphClosure G Ω hz)
  · simp only [boundaryOp_neumann, normalDeriv_def]
    exact tendsto_finsetSum Ω fun y hy ↦
      ((htend z (vertexBoundary_subset_subgraphClosure G Ω hz)).sub
        (htend y (subset_subgraphClosure G Ω hy))).mul_const (ω z y / μ z)

private lemma continuousOn_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) I) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) I := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t from
      funext fun t ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_cesaro_intervalIntegral {h : ℝ → ℝ} {L : ℝ}
    (hh_cont : ContinuousOn h (Set.Ici 0))
    (hh_tend : Filter.Tendsto h Filter.atTop (nhds L)) :
    Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, h t) Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hh_tend (ε / 2) (half_pos hε)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM_tail : ∀ t : ℝ, M ≤ t → |h t - L| ≤ ε / 2 := fun t ht ↦ by
    have hlt := hM₀ t ((le_max_left M₀ 0).trans ht)
    rw [Real.dist_eq] at hlt
    exact hlt.le
  let I₀ : ℝ := |∫ t in (0 : ℝ)..M, (h t - L)|
  refine ⟨max (M + 1) (2 * I₀ / ε + 1), fun T hT ↦ ?_⟩
  have hM1T : M + 1 ≤ T := (le_max_left (M + 1) (2 * I₀ / ε + 1)).trans hT
  have hMT : M ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hI₀_div : I₀ / T < ε / 2 := by
    have hgt : 2 * I₀ / ε < T := by linarith [le_max_right (M + 1) (2 * I₀ / ε + 1)]
    have hmul : 2 * I₀ < ε * T := by linarith [(div_lt_iff₀ hε).mp hgt]
    rw [div_lt_div_iff₀ hT_pos two_pos]
    linarith
  have hint_h : IntervalIntegrable h volume 0 T :=
    (Set.uIcc_of_le hT_pos.le ▸ hh_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable
  have hint_0M : IntervalIntegrable (fun t ↦ h t - L) volume 0 M :=
    (Set.uIcc_of_le hM_nn ▸
      (hh_cont.sub continuousOn_const).mono Set.Icc_subset_Ici_self).intervalIntegrable
  have hsub_MT : Set.Icc M T ⊆ Set.Ici 0 := fun t ht ↦ hM_nn.trans ht.1
  have hint_MT : IntervalIntegrable (fun t ↦ h t - L) volume M T :=
    (Set.uIcc_of_le hMT ▸ (hh_cont.sub continuousOn_const).mono hsub_MT).intervalIntegrable
  have hsub_eq : (1 / T) * (∫ t in (0 : ℝ)..T, h t) - L =
      (1 / T) * ∫ t in (0 : ℝ)..T, (h t - L) := by
    rw [intervalIntegral.integral_sub hint_h intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have hTne : T ≠ 0 := hT_pos.ne'
    field_simp
    ring
  have hsplit : ∫ t in (0 : ℝ)..T, (h t - L) =
      (∫ t in (0 : ℝ)..M, (h t - L)) + ∫ t in M..T, (h t - L) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0M hint_MT).symm
  have htail : |∫ t in M..T, (h t - L)| ≤ (ε / 2) * T := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := M) (b := T)
      (f := fun t ↦ h t - L) (C := ε / 2) fun t ht ↦ by
        rw [Set.uIoc_of_le hMT] at ht
        rw [Real.norm_eq_abs]
        exact hM_tail t ht.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hMT)] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left (by linarith) (half_pos hε).le)
  rw [Real.dist_eq, hsub_eq, abs_mul, abs_of_pos (one_div_pos.mpr hT_pos), hsplit]
  have habs : |(∫ t in (0 : ℝ)..M, (h t - L)) + ∫ t in M..T, (h t - L)| ≤ I₀ + (ε / 2) * T :=
    (abs_add_le _ _).trans (add_le_add le_rfl htail)
  have hmul_le := mul_le_mul_of_nonneg_left habs (one_div_pos.mpr hT_pos).le
  have hsimp : (1 / T) * (I₀ + (ε / 2) * T) = I₀ / T + ε / 2 := by
    have hTne : T ≠ 0 := hT_pos.ne'
    field_simp
  linarith

end Helpers

/-! ### Monotonicity and Antitonicity in Time -/

section Monotonicity

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

/-- If $\varphi$ is an elliptic lower solution ($-\Delta_\Omega \varphi \le f(x, \varphi)$ on
$\Omega$ and $\mathcal{B}[\varphi] \le g$ on $\partial\Omega$) and $u$ solves the autonomous
parabolic initial-boundary value problem on $\bar{\Omega} \times [0, T]$ with interior values in a
compact interval $[\sigma, \omega_{\mathrm{hi}}]$ on which $f(x, \cdot)$ is Lipschitz, then
$t \mapsto u(x, t)$ is monotone nondecreasing on $[0, T]$ for every $x \in \bar{\Omega}$. -/
theorem parabolic_ibv_monotone_of_subsol_finite
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {bc : BoundaryCondition}
    {f : V → ℝ → ℝ} {g φ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsParabolicIBVSol G Ω ω μ bc T (fun x _ r ↦ f x r) (fun z _ ↦ g z) φ u u')
    (hsub : IsEllipticBVPLowerSol G Ω ω μ bc f g φ)
    {σ ω_hi : ℝ}
    (hbnd : ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T, u x t ∈ Set.Icc σ ω_hi)
    (hlip : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ω, ∀ r₁ ∈ Set.Icc σ ω_hi, ∀ r₂ ∈ Set.Icc σ ω_hi,
      |f x r₁ - f x r₂| ≤ M * |r₁ - r₂|) :
    ∀ x ∈ subgraphClosure G Ω, MonotoneOn (u x) (Set.Icc 0 T) := by
  obtain ⟨M, hM, hM_lip⟩ := hlip
  have hphi_bnd : ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T, φ x ∈ Set.Icc σ ω_hi := fun x hx _ _ ↦ by
    rw [← hsol.2.2.2.2 x hx]
    exact hbnd x hx 0 ⟨le_rfl, hT.le⟩
  have hphi_low :
      IsParabolicIBVLowerSol G Ω ω μ bc T (fun x _ r ↦ f x r) (fun z _ ↦ g z) φ
        (fun x _ ↦ φ x) 0 := by
    refine ⟨isParabolicC1_const φ, isParabolicC0_const φ, fun x hx _ _ ↦ ?_,
      fun z hz _ _ ↦ hsub.2 z hz, fun _ _ ↦ le_rfl⟩
    simpa [Pi.zero_apply] using hsub.1 x hx
  have hge_phi : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, φ x ≤ u x t :=
    (parabolic_ibv_ordering hG hΩ hT hsol.isUpperSol hphi_low hbnd hphi_bnd
      ⟨M, hM, fun x hx _ _ r₁ hr₁ r₂ hr₂ ↦ hM_lip x hx r₁ hr₁ r₂ hr₂⟩).1
  have hbdry0 : ∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ (fun y ↦ u y 0) z = g z := by
    let τ : ℕ → ℝ := fun n ↦ T / (n + 1 : ℝ)
    have hτ_Ioc : ∀ n : ℕ, τ n ∈ Set.Ioc 0 T := fun n ↦
      ⟨div_pos hT (Nat.cast_add_one_pos n),
        div_le_self hT.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hτ_tend : Filter.Tendsto τ Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_tend : ∀ y ∈ subgraphClosure G Ω,
        Filter.Tendsto (fun n ↦ u y (τ n)) Filter.atTop (𝓝 (u y 0)) := fun y hy ↦
      ((hsol.2.1 y hy) 0 ⟨le_rfl, hT.le⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_tend
          (Filter.Eventually.of_forall fun n ↦ Set.Ioc_subset_Icc_self (hτ_Ioc n)))
    intro z hz
    have hconst : Filter.Tendsto (fun n ↦ boundaryOp bc Ω ω μ (fun y ↦ u y (τ n)) z)
        Filter.atTop (𝓝 (g z)) :=
      tendsto_const_nhds.congr fun n ↦ (hsol.2.2.2.1 z hz (τ n) (hτ_Ioc n)).symm
    exact tendsto_nhds_unique (tendsto_boundaryOp hz hu_tend) hconst
  intro x hx s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hz
      · rw [hsol.2.2.2.2 x hxΩ]
        exact hge_phi x hx t ht
      · cases bc
        · have h0 : u x 0 = g x := hbdry0 x hz
          have ht_eq : u x t = g x := hsol.2.2.2.1 x hz t ⟨hlt, ht.2⟩
          rw [h0, ht_eq]
        · have h0 := eq_neumannLift_of_normalDeriv_eq hG hbdry0 hx
          have htg := eq_neumannLift_of_normalDeriv_eq hG
            (fun z' hz' ↦ hsol.2.2.2.1 z' hz' t ⟨hlt, ht.2⟩) hx
          rw [h0, htg, neumannLift_of_mem_boundary _ g hz, neumannLift_of_mem_boundary _ g hz]
          refine div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) (boundaryDeg_pos hG hz).le
          refine Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_ (hG.nonneg x y)
          rw [hsol.2.2.2.2 y hy]
          exact hge_phi y (subset_subgraphClosure G Ω hy) t ht
    · let ε : ℝ := t - s
      have hε_pos : 0 < ε := sub_pos.mpr hlt
      let v : V → ℝ → ℝ := fun y τ ↦ u y (τ + ε)
      let v' : V → ℝ → ℝ := fun y τ ↦ u' y (τ + ε)
      have hmaps : Set.MapsTo (fun τ : ℝ ↦ τ + ε) (Set.Icc 0 s) (Set.Icc 0 T) := fun τ hτ ↦
        ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
      have hv_C1 : IsParabolicC1 Ω (Set.Icc 0 s) v v' := by
        refine ⟨fun y hy τ hτ ↦ ?_, fun y hy ↦ ?_⟩
        · have hadd : HasDerivWithinAt (fun r : ℝ ↦ r + ε) 1 (Set.Icc 0 s) τ :=
            (hasDerivWithinAt_id τ (Set.Icc 0 s)).add_const ε
          have hd : HasDerivWithinAt (fun r : ℝ ↦ u y (r + ε)) (u' y (τ + ε) * 1)
              (Set.Icc 0 s) τ :=
            (hsol.1.hasDerivWithinAt hy (hmaps hτ)).comp τ hadd hmaps
          rw [mul_one] at hd
          exact hd
        · exact (hsol.1.continuousOn_deriv hy).comp
            (continuousOn_id.add continuousOn_const) hmaps
      have hv_C0 : IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 s) v := fun y hy ↦
        (hsol.2.1 y hy).comp (continuousOn_id.add continuousOn_const) hmaps
      have hv_up :
          IsParabolicIBVUpperSol G Ω ω μ bc s (fun y _ r ↦ f y r) (fun z _ ↦ g z) φ v v' := by
        refine ⟨hv_C1, hv_C0, fun y hy τ hτ ↦ ?_, fun z hz τ hτ ↦ ?_, fun y hy ↦ ?_⟩
        · exact (hsol.2.2.1 y hy (τ + ε) ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩).ge
        · exact (hsol.2.2.2.1 z hz (τ + ε) ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩).ge
        · have hε_Icc : ε ∈ Set.Icc 0 T := ⟨hε_pos.le, by linarith [hs.1, ht.2]⟩
          simpa [v] using hge_phi y (subset_subgraphClosure G Ω hy) ε hε_Icc
      have hord := (parabolic_ibv_ordering hG hΩ hs_pos hv_up (hsol.mono_T hs.2).isLowerSol
        (fun y hy τ hτ ↦ hbnd y hy (τ + ε) (hmaps hτ))
        (fun y hy τ hτ ↦ hbnd y hy τ (Set.Icc_subset_Icc_right hs.2 hτ))
        ⟨M, hM, fun y hy _ _ r₁ hr₁ r₂ hr₂ ↦ hM_lip y hy r₁ hr₁ r₂ hr₂⟩).1
        x hx s ⟨hs_pos.le, le_rfl⟩
      have hse : s + ε = t := by dsimp only [ε]; ring
      simpa [v, hse] using hord

/-- If $\varphi$ is an elliptic upper solution ($-\Delta_\Omega \varphi \ge f(x, \varphi)$ on
$\Omega$ and $\mathcal{B}[\varphi] \ge g$ on $\partial\Omega$) and $u$ solves the autonomous
parabolic initial-boundary value problem on $\bar{\Omega} \times [0, T]$ with interior values in a
compact interval $[\sigma, \omega_{\mathrm{hi}}]$ on which $f(x, \cdot)$ is Lipschitz, then
$t \mapsto u(x, t)$ is antitone (monotone nonincreasing) on $[0, T]$ for every
$x \in \bar{\Omega}$. -/
theorem parabolic_ibv_antitone_of_supersol_finite
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {bc : BoundaryCondition}
    {f : V → ℝ → ℝ} {g φ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsParabolicIBVSol G Ω ω μ bc T (fun x _ r ↦ f x r) (fun z _ ↦ g z) φ u u')
    (hsup : IsEllipticBVPUpperSol G Ω ω μ bc f g φ)
    {σ ω_hi : ℝ}
    (hbnd : ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T, u x t ∈ Set.Icc σ ω_hi)
    (hlip : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ω, ∀ r₁ ∈ Set.Icc σ ω_hi, ∀ r₂ ∈ Set.Icc σ ω_hi,
      |f x r₁ - f x r₂| ≤ M * |r₁ - r₂|) :
    ∀ x ∈ subgraphClosure G Ω, AntitoneOn (u x) (Set.Icc 0 T) := by
  obtain ⟨M, hM, hM_lip⟩ := hlip
  let f_neg : V → ℝ → ℝ := fun x r ↦ -f x (-r)
  have hsol_neg :
      IsParabolicIBVSol G Ω ω μ bc T (fun x _ r ↦ f_neg x r) (fun z _ ↦ (-g) z) (-φ) (-u) (-u') :=
    ⟨hsol.1.neg, hsol.2.1.neg,
      fun x hx t ht ↦ by
        have hlap := laplacianOmega_neg (G := G) (Ω := Ω) (ω := ω) (μ := μ) (fun y ↦ u y t) x
        have hpde := hsol.2.2.1 x hx t ht
        change (-u' x t) - laplacianOmega G Ω ω μ (fun y ↦ (-u) y t) x = -f x (-(-u x t))
        rw [show (fun y ↦ (-u) y t) = -(fun y ↦ u y t) from rfl, hlap, neg_neg]
        linarith,
      fun z hz t ht ↦ by
        have hbn := boundaryOp_neg (Ω := Ω) (ω := ω) (μ := μ) bc (fun y ↦ u y t) z
        change boundaryOp bc Ω ω μ (fun y ↦ (-u) y t) z = -g z
        rw [show (fun y ↦ (-u) y t) = -(fun y ↦ u y t) from rfl, hbn, hsol.2.2.2.1 z hz t ht],
      fun x hx ↦ by simp [Pi.neg_apply, hsol.2.2.2.2 x hx]⟩
  have hsub_neg : IsEllipticBVPLowerSol G Ω ω μ bc f_neg (-g) (-φ) :=
    ⟨fun x hx ↦ by
        rw [laplacianOmega_neg]
        simpa [f_neg, Pi.neg_apply] using neg_le_neg (hsup.1 x hx),
      fun z hz ↦ by
        rw [boundaryOp_neg]
        exact neg_le_neg (hsup.2 z hz)⟩
  have hbnd_neg : ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T, (-u) x t ∈ Set.Icc (-ω_hi) (-σ) := fun x hx t ht ↦
    ⟨neg_le_neg (hbnd x hx t ht).2, neg_le_neg (hbnd x hx t ht).1⟩
  have hlip_neg : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ω,
      ∀ r₁ ∈ Set.Icc (-ω_hi) (-σ), ∀ r₂ ∈ Set.Icc (-ω_hi) (-σ),
        |f_neg x r₁ - f_neg x r₂| ≤ M * |r₁ - r₂| := by
    refine ⟨M, hM, fun x hx r₁ hr₁ r₂ hr₂ ↦ ?_⟩
    have hr₁' : -r₁ ∈ Set.Icc σ ω_hi := ⟨by linarith [hr₁.2], by linarith [hr₁.1]⟩
    have hr₂' : -r₂ ∈ Set.Icc σ ω_hi := ⟨by linarith [hr₂.2], by linarith [hr₂.1]⟩
    have h1 : f_neg x r₁ - f_neg x r₂ = f x (-r₂) - f x (-r₁) := by dsimp only [f_neg]; ring
    have h2 : (-r₂) - (-r₁) = r₁ - r₂ := by ring
    rw [h1, ← h2]
    exact hM_lip x hx (-r₂) hr₂' (-r₁) hr₁'
  have hmono_neg :=
    parabolic_ibv_monotone_of_subsol_finite hG hΩ hT hsol_neg hsub_neg hbnd_neg hlip_neg
  intro x hx s hs t ht hst
  exact neg_le_neg_iff.mp (hmono_neg x hx hs ht hst)

/-- Global $[0, \infty)$ monotonicity in time: if $\varphi$ is an elliptic lower solution and $u$
is a global solution of the autonomous parabolic initial-boundary value problem with interior
values in a compact interval $[\sigma, \omega_{\mathrm{hi}}]$ on which $f(x, \cdot)$ is Lipschitz,
then $t \mapsto u(x, t)$ is monotone nondecreasing on $[0, \infty)$ for every
$x \in \bar{\Omega}$. -/
theorem parabolic_ibv_monotone_of_subsol
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {bc : BoundaryCondition} {f : V → ℝ → ℝ} {g φ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicIBVSol G Ω ω μ bc (fun x _ r ↦ f x r) (fun z _ ↦ g z) φ u u')
    (hsub : IsEllipticBVPLowerSol G Ω ω μ bc f g φ)
    {σ ω_hi : ℝ}
    (hbnd : ∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc σ ω_hi)
    (hlip : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ω, ∀ r₁ ∈ Set.Icc σ ω_hi, ∀ r₂ ∈ Set.Icc σ ω_hi,
      |f x r₁ - f x r₂| ≤ M * |r₁ - r₂|) :
    ∀ x ∈ subgraphClosure G Ω, MonotoneOn (u x) (Set.Ici 0) := by
  intro x hx s hs t ht hst
  let T : ℝ := max t 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have hmonoT := parabolic_ibv_monotone_of_subsol_finite hG hΩ hT (hsol.toFinite T) hsub
    (fun y hy τ hτ ↦ hbnd y hy τ hτ.1) hlip
  exact hmonoT x hx ⟨hs, hst.trans (le_max_left t 1)⟩ ⟨ht, le_max_left t 1⟩ hst

/-- Global $[0, \infty)$ antitonicity in time: if $\varphi$ is an elliptic upper solution and $u$
is a global solution of the autonomous parabolic initial-boundary value problem with interior
values in a compact interval $[\sigma, \omega_{\mathrm{hi}}]$ on which $f(x, \cdot)$ is Lipschitz,
then $t \mapsto u(x, t)$ is antitone (monotone nonincreasing) on $[0, \infty)$ for every
$x \in \bar{\Omega}$. -/
theorem parabolic_ibv_antitone_of_supersol
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {bc : BoundaryCondition} {f : V → ℝ → ℝ} {g φ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicIBVSol G Ω ω μ bc (fun x _ r ↦ f x r) (fun z _ ↦ g z) φ u u')
    (hsup : IsEllipticBVPUpperSol G Ω ω μ bc f g φ)
    {σ ω_hi : ℝ}
    (hbnd : ∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc σ ω_hi)
    (hlip : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ω, ∀ r₁ ∈ Set.Icc σ ω_hi, ∀ r₂ ∈ Set.Icc σ ω_hi,
      |f x r₁ - f x r₂| ≤ M * |r₁ - r₂|) :
    ∀ x ∈ subgraphClosure G Ω, AntitoneOn (u x) (Set.Ici 0) := by
  intro x hx s hs t ht hst
  let T : ℝ := max t 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have hantiT := parabolic_ibv_antitone_of_supersol_finite hG hΩ hT (hsol.toFinite T) hsup
    (fun y hy τ hτ ↦ hbnd y hy τ hτ.1) hlip
  exact hantiT x hx ⟨hs, hst.trans (le_max_left t 1)⟩ ⟨ht, le_max_left t 1⟩ hst

/-- Global $[0, \infty)$ monotonicity in time without a global range bound, assuming $f(x, \cdot)$
is Lipschitz on every compact interval $[\sigma, \omega_{\mathrm{hi}}]$. -/
theorem parabolic_ibv_monotone_of_subsol_locallyLipschitz
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {bc : BoundaryCondition} {f : V → ℝ → ℝ} {g φ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicIBVSol G Ω ω μ bc (fun x _ r ↦ f x r) (fun z _ ↦ g z) φ u u')
    (hsub : IsEllipticBVPLowerSol G Ω ω μ bc f g φ)
    (hlip : ∀ σ ω_hi : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ω,
      ∀ r₁ ∈ Set.Icc σ ω_hi, ∀ r₂ ∈ Set.Icc σ ω_hi, |f x r₁ - f x r₂| ≤ M * |r₁ - r₂|) :
    ∀ x ∈ subgraphClosure G Ω, MonotoneOn (u x) (Set.Ici 0) := by
  intro x hx s hs t ht hst
  let T : ℝ := max t 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have hfin := hsol.toFinite T
  obtain ⟨σ, ω_hi, hbnd, _⟩ :=
    exists_parabolic_bounds hfin.1.isParabolicC0 hfin.1.isParabolicC0
  have hmonoT := parabolic_ibv_monotone_of_subsol_finite hG hΩ hT hfin hsub hbnd (hlip σ ω_hi)
  exact hmonoT x hx ⟨hs, hst.trans (le_max_left t 1)⟩ ⟨ht, le_max_left t 1⟩ hst

/-- Global $[0, \infty)$ antitonicity in time without a global range bound, assuming $f(x, \cdot)$
is Lipschitz on every compact interval $[\sigma, \omega_{\mathrm{hi}}]$. -/
theorem parabolic_ibv_antitone_of_supersol_locallyLipschitz
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {bc : BoundaryCondition} {f : V → ℝ → ℝ} {g φ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicIBVSol G Ω ω μ bc (fun x _ r ↦ f x r) (fun z _ ↦ g z) φ u u')
    (hsup : IsEllipticBVPUpperSol G Ω ω μ bc f g φ)
    (hlip : ∀ σ ω_hi : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ω,
      ∀ r₁ ∈ Set.Icc σ ω_hi, ∀ r₂ ∈ Set.Icc σ ω_hi, |f x r₁ - f x r₂| ≤ M * |r₁ - r₂|) :
    ∀ x ∈ subgraphClosure G Ω, AntitoneOn (u x) (Set.Ici 0) := by
  intro x hx s hs t ht hst
  let T : ℝ := max t 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have hfin := hsol.toFinite T
  obtain ⟨σ, ω_hi, hbnd, _⟩ :=
    exists_parabolic_bounds hfin.1.isParabolicC0 hfin.1.isParabolicC0
  have hantiT := parabolic_ibv_antitone_of_supersol_finite hG hΩ hT hfin hsup hbnd (hlip σ ω_hi)
  exact hantiT x hx ⟨hs, hst.trans (le_max_left t 1)⟩ ⟨ht, le_max_left t 1⟩ hst

end Monotonicity

/-! ### Convergence to Equilibrium -/

section Convergence

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

/-- If a bounded global solution $u$ of the autonomous parabolic initial-boundary value problem
converges pointwise on $\bar{\Omega}$ as $t \to +\infty$ to $S$, and $f(x, \cdot)$ is continuous
on a compact interval $[a, b]$ containing the values of $u$, then $S$ solves the elliptic boundary
value problem $-\Delta_\Omega S = f(x, S)$ on $\Omega$ with $\mathcal{B}[S] = g$ on
$\partial\Omega$, takes values in $[a, b]$ on $\bar{\Omega}$, and $u(\cdot, t) \to S$ uniformly on
$\bar{\Omega}$ as $t \to +\infty$. -/
theorem parabolic_ibv_tendsto_of_tendsto
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {bc : BoundaryCondition} {f : V → ℝ → ℝ} {g φ : V → ℝ}
    {u u' : V → ℝ → ℝ} {S : V → ℝ} {a b : ℝ}
    (hsol : IsGlobalParabolicIBVSol G Ω ω μ bc (fun x _ r ↦ f x r) (fun z _ ↦ g z) φ u u')
    (hbnd : ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc a b)
    (hf : ∀ x ∈ Ω, ContinuousOn (f x) (Set.Icc a b))
    (htend : ∀ x ∈ subgraphClosure G Ω, Filter.Tendsto (u x) Filter.atTop (nhds (S x))) :
    IsEllipticBVPSol G Ω ω μ bc f g S ∧
    (∀ x ∈ subgraphClosure G Ω, S x ∈ Set.Icc a b) ∧
    Filter.Tendsto
      (fun t ↦ (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t - S x|))
      Filter.atTop (nhds 0) := by
  classical
  have hS_mem : ∀ x ∈ subgraphClosure G Ω, S x ∈ Set.Icc a b := fun x hx ↦
    ⟨ge_of_tendsto (htend x hx) (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hbnd x hx t ht).1⟩),
      le_of_tendsto (htend x hx) (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hbnd x hx t ht).2⟩)⟩
  have hweak : ∀ ψ : V → ℝ,
      -graphIntegral μ Ω (fun x ↦ ψ x * laplacianOmega G Ω ω μ S x) =
        graphIntegral μ Ω (fun x ↦ ψ x * f x (S x)) := by
    intro ψ
    let g_lap : ℝ → ℝ := fun t ↦
      graphIntegral μ Ω (fun x ↦ ψ x * laplacianOmega G Ω ω μ (fun y ↦ u y t) x)
    let g_f : ℝ → ℝ := fun t ↦ graphIntegral μ Ω (fun x ↦ ψ x * f x (u x t))
    have hg_lap_cont : ContinuousOn g_lap (Set.Ici 0) := by
      simp only [g_lap, graphIntegral_def, laplacianOmega_def]
      refine continuousOn_sum_real Ω fun x hx ↦
        continuousOn_const.mul (continuousOn_const.mul (continuousOn_sum_real _ fun y hy ↦ ?_))
      exact ((hsol.2.1 y hy).sub (hsol.2.1 x (subset_subgraphClosure G Ω hx))).mul
        continuousOn_const
    have hg_f_cont : ContinuousOn g_f (Set.Ici 0) := by
      simp only [g_f, graphIntegral_def]
      refine continuousOn_sum_real Ω fun x hx ↦ continuousOn_const.mul (continuousOn_const.mul ?_)
      have hxcl := subset_subgraphClosure G Ω hx
      exact (hf x hx).comp (hsol.2.1 x hxcl) (fun t ht ↦ hbnd x hxcl t ht)
    have hg_lap_tend : Filter.Tendsto g_lap Filter.atTop
        (nhds (graphIntegral μ Ω (fun x ↦ ψ x * laplacianOmega G Ω ω μ S x))) := by
      simp only [g_lap, graphIntegral_def, laplacianOmega_def]
      refine tendsto_finsetSum Ω fun x hx ↦
        ((tendsto_finsetSum _ fun y hy ↦
          ((htend y hy).sub (htend x (subset_subgraphClosure G Ω hx))).mul_const _).const_mul
          (ψ x)).const_mul (μ x)
    have hg_f_tend : Filter.Tendsto g_f Filter.atTop
        (nhds (graphIntegral μ Ω (fun x ↦ ψ x * f x (S x)))) := by
      simp only [g_f, graphIntegral_def]
      refine tendsto_finsetSum Ω fun x hx ↦ ?_
      have hxcl := subset_subgraphClosure G Ω hx
      have hfx : Filter.Tendsto (fun t ↦ f x (u x t)) Filter.atTop (nhds (f x (S x))) :=
        ((hf x hx) (S x) (hS_mem x hxcl)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htend x hxcl)
            (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hbnd x hxcl t ht⟩))
      exact (hfx.const_mul (ψ x)).const_mul (μ x)
    let F : ℝ → ℝ := fun t ↦ graphIntegral μ Ω (fun x ↦ ψ x * u x t)
    let F' : ℝ → ℝ := fun t ↦ graphIntegral μ Ω (fun x ↦ ψ x * u' x t)
    have hF_cont : ContinuousOn F (Set.Ici 0) := by
      simp only [F, graphIntegral_def]
      exact continuousOn_sum_real Ω fun x hx ↦
        continuousOn_const.mul (continuousOn_const.mul
          (hsol.2.1 x (subset_subgraphClosure G Ω hx)))
    have hF'_cont : ContinuousOn F' (Set.Ici 0) := by
      simp only [F', graphIntegral_def]
      exact continuousOn_sum_real Ω fun x hx ↦
        continuousOn_const.mul (continuousOn_const.mul (hsol.1.continuousOn_deriv hx))
    have hces_deriv : Filter.Tendsto (fun T : ℝ ↦ (1 / T) * (F T - F 0))
        Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun T : ℝ ↦ 1 / T) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have hF_tend : Filter.Tendsto F Filter.atTop
          (nhds (graphIntegral μ Ω (fun x ↦ ψ x * S x))) := by
        simp only [F, graphIntegral_def]
        exact tendsto_finsetSum Ω fun x hx ↦
          ((htend x (subset_subgraphClosure G Ω hx)).const_mul (ψ x)).const_mul (μ x)
      simpa using hinv.mul (hF_tend.sub tendsto_const_nhds)
    have hev_eq : (fun T : ℝ ↦
          (1 / T) * (F T - F 0) - (1 / T) * ∫ t in (0 : ℝ)..T, g_lap t) =ᶠ[Filter.atTop]
        fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, g_f t := by
      filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with T hT
      have hderiv_F : ∀ t ∈ Set.Ioo 0 T, HasDerivAt F (F' t) t := fun t ht ↦ by
        simpa only [F, F', graphIntegral_def] using
          HasDerivAt.fun_sum fun x hx ↦
            (((hsol.1.hasDerivWithinAt hx ht.1.le).hasDerivAt
              (Ici_mem_nhds ht.1)).const_mul (ψ x)).const_mul (μ x)
      have hint_F' : IntervalIntegrable F' volume 0 T :=
        (Set.uIcc_of_le hT.le ▸ hF'_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable
      have hint_lap : IntervalIntegrable g_lap volume 0 T :=
        (Set.uIcc_of_le hT.le ▸ hg_lap_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable
      have hftc : ∫ t in (0 : ℝ)..T, F' t = F T - F 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
          (hF_cont.mono Set.Icc_subset_Ici_self) hderiv_F hint_F'
      have hcongr : ∫ t in (0 : ℝ)..T, (F' t - g_lap t) = ∫ t in (0 : ℝ)..T, g_f t :=
        intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall fun t ht ↦ by
          rw [Set.uIoc_of_le hT.le] at ht
          simp only [F', g_lap, g_f, graphIntegral_def, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [← mul_sub, ← mul_sub, hsol.2.2.1 x hx t ht.1]
      rw [← hftc, ← mul_sub, ← intervalIntegral.integral_sub hint_F' hint_lap, hcongr]
    have hlhs : Filter.Tendsto
        (fun T : ℝ ↦ (1 / T) * (F T - F 0) - (1 / T) * ∫ t in (0 : ℝ)..T, g_lap t)
        Filter.atTop (nhds (-graphIntegral μ Ω (fun x ↦ ψ x * laplacianOmega G Ω ω μ S x))) := by
      simpa using hces_deriv.sub (tendsto_cesaro_intervalIntegral hg_lap_cont hg_lap_tend)
    exact tendsto_nhds_unique hlhs
      ((tendsto_cesaro_intervalIntegral hg_f_cont hg_f_tend).congr' hev_eq.symm)
  have hS_sol : IsEllipticBVPSol G Ω ω μ bc f g S := by
    refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · have hpt := hweak (fun y ↦ if y = x then (1 : ℝ) else 0)
      have hsum_ind : ∀ h : V → ℝ,
          graphIntegral μ Ω (fun y ↦ (if y = x then (1 : ℝ) else 0) * h y) = μ x * h x := by
        intro h
        rw [graphIntegral_def, Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [hy]
        · intro hnx; exact absurd hx hnx
      rw [hsum_ind, hsum_ind, ← mul_neg] at hpt
      exact mul_left_cancel₀ (hG.mu_pos x).ne' hpt
    · have hconst : Filter.Tendsto (fun t ↦ boundaryOp bc Ω ω μ (fun y ↦ u y t) z)
          Filter.atTop (𝓝 (g z)) :=
        tendsto_const_nhds.congr' <| by
          filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with t ht
          exact (hsol.2.2.2.1 z hz t ht).symm
      exact tendsto_nhds_unique (tendsto_boundaryOp hz htend) hconst
  have hunif : Filter.Tendsto
      (fun t ↦ (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t - S x|))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpt : ∀ x : V, x ∈ subgraphClosure G Ω →
        ∃ Tx : ℝ, ∀ t : ℝ, Tx ≤ t → |u x t - S x| < ε := fun x hx ↦ by
      obtain ⟨Tx, hTx⟩ := Metric.tendsto_atTop.mp (htend x hx) ε hε
      exact ⟨Tx, fun t ht ↦ by simpa [Real.dist_eq] using hTx t ht⟩
    let T_of : V → ℝ := fun x ↦ if hx : x ∈ subgraphClosure G Ω then (hpt x hx).choose else 0
    refine ⟨(subgraphClosure G Ω).sup' hΩ.closure_nonempty T_of, fun t ht ↦ ?_⟩
    have hnn : 0 ≤ (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t - S x|) := by
      obtain ⟨x₀, hx₀⟩ := hΩ.closure_nonempty
      exact (abs_nonneg _).trans (Finset.le_sup' (fun x ↦ |u x t - S x|) hx₀)
    have hlt : (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t - S x|) < ε :=
      (Finset.sup'_lt_iff hΩ.closure_nonempty).mpr fun x hx ↦ by
        have hTx : (hpt x hx).choose ≤ t := by
          have hle := (Finset.le_sup' T_of hx).trans ht
          simpa only [T_of, hx, ↓reduceDIte] using hle
        exact (hpt x hx).choose_spec t hTx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hlt
  exact ⟨hS_sol, hS_mem, hunif⟩

/-- Convergence of bounded monotone nondecreasing global solutions of the autonomous parabolic
initial-boundary value problem to an elliptic equilibrium $S$ solving $-\Delta_\Omega S = f(x, S)$
on $\Omega$ and $\mathcal{B}[S] = g$ on $\partial\Omega$, with uniform convergence
$\max_{x \in \bar{\Omega}} |u(x, t) - S(x)| \to 0$ as $t \to +\infty$. -/
theorem parabolic_ibv_tendsto_of_monotone
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {bc : BoundaryCondition} {f : V → ℝ → ℝ} {g φ : V → ℝ}
    {u u' : V → ℝ → ℝ} {a b : ℝ}
    (hsol : IsGlobalParabolicIBVSol G Ω ω μ bc (fun x _ r ↦ f x r) (fun z _ ↦ g z) φ u u')
    (hbnd : ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc a b)
    (hf : ∀ x ∈ Ω, ContinuousOn (f x) (Set.Icc a b))
    (hmono : ∀ x ∈ subgraphClosure G Ω, MonotoneOn (u x) (Set.Ici 0)) :
    ∃ S : V → ℝ,
      IsEllipticBVPSol G Ω ω μ bc f g S ∧
      (∀ x ∈ subgraphClosure G Ω, S x ∈ Set.Icc a b) ∧
      (∀ x ∈ subgraphClosure G Ω, Filter.Tendsto (u x) Filter.atTop (nhds (S x))) ∧
      Filter.Tendsto
        (fun t ↦ (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t - S x|))
        Filter.atTop (nhds 0) := by
  let S : V → ℝ := fun x ↦ ⨆ t : ℝ, u x (max t 0)
  have htend : ∀ x ∈ subgraphClosure G Ω, Filter.Tendsto (u x) Filter.atTop (nhds (S x)) :=
    fun x hx ↦ by
      have hv_mono : Monotone (fun t : ℝ ↦ u x (max t 0)) := fun s t hst ↦
        hmono x hx (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
      have hv_bdd : BddAbove (Set.range fun t : ℝ ↦ u x (max t 0)) :=
        ⟨b, by rintro _ ⟨t, rfl⟩; exact (hbnd x hx (max t 0) (le_max_right t 0)).2⟩
      refine (tendsto_atTop_ciSup hv_mono hv_bdd).congr' ?_
      filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
      rw [max_eq_left ht]
  obtain ⟨hS_sol, hS_mem, hunif⟩ := parabolic_ibv_tendsto_of_tendsto hG hΩ hsol hbnd hf htend
  exact ⟨S, hS_sol, hS_mem, htend, hunif⟩

/-- Convergence of bounded antitone (monotone nonincreasing) global solutions of the autonomous
parabolic initial-boundary value problem to an elliptic equilibrium $S$ solving
$-\Delta_\Omega S = f(x, S)$ on $\Omega$ and $\mathcal{B}[S] = g$ on $\partial\Omega$, with
uniform convergence $\max_{x \in \bar{\Omega}} |u(x, t) - S(x)| \to 0$ as $t \to +\infty$. -/
theorem parabolic_ibv_tendsto_of_antitone
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {bc : BoundaryCondition} {f : V → ℝ → ℝ} {g φ : V → ℝ}
    {u u' : V → ℝ → ℝ} {a b : ℝ}
    (hsol : IsGlobalParabolicIBVSol G Ω ω μ bc (fun x _ r ↦ f x r) (fun z _ ↦ g z) φ u u')
    (hbnd : ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc a b)
    (hf : ∀ x ∈ Ω, ContinuousOn (f x) (Set.Icc a b))
    (hanti : ∀ x ∈ subgraphClosure G Ω, AntitoneOn (u x) (Set.Ici 0)) :
    ∃ S : V → ℝ,
      IsEllipticBVPSol G Ω ω μ bc f g S ∧
      (∀ x ∈ subgraphClosure G Ω, S x ∈ Set.Icc a b) ∧
      (∀ x ∈ subgraphClosure G Ω, Filter.Tendsto (u x) Filter.atTop (nhds (S x))) ∧
      Filter.Tendsto
        (fun t ↦ (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t - S x|))
        Filter.atTop (nhds 0) := by
  let S : V → ℝ := fun x ↦ ⨅ t : ℝ, u x (max t 0)
  have htend : ∀ x ∈ subgraphClosure G Ω, Filter.Tendsto (u x) Filter.atTop (nhds (S x)) :=
    fun x hx ↦ by
      have hv_anti : Antitone (fun t : ℝ ↦ u x (max t 0)) := fun s t hst ↦
        hanti x hx (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
      have hv_bdd : BddBelow (Set.range fun t : ℝ ↦ u x (max t 0)) :=
        ⟨a, by rintro _ ⟨t, rfl⟩; exact (hbnd x hx (max t 0) (le_max_right t 0)).1⟩
      refine (tendsto_atTop_ciInf hv_anti hv_bdd).congr' ?_
      filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
      rw [max_eq_left ht]
  obtain ⟨hS_sol, hS_mem, hunif⟩ := parabolic_ibv_tendsto_of_tendsto hG hΩ hsol hbnd hf htend
  exact ⟨S, hS_sol, hS_mem, htend, hunif⟩

end Convergence

end Papers.arxiv_2208_06637

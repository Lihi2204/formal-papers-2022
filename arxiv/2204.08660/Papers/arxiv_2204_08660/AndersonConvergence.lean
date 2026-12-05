module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhriti Ranjan Dolai, M. krishna,
   "Smoothness of integrated density of states of the Anderson model on Bethe lattice in high
   disorder", arXiv:2204.08660, https://arxiv.org/abs/2204.08660. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2204_08660.AndersonOperators
public import Papers.arxiv_2204_08660.RankOneFractionalBound

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Localization Hypothesis, Resolvent Difference Bound, and Volume Convergence

Formalization of Hypothesis 1.1, the fractional-moment resolvent difference
estimate (Lemma 2.1, ), and finite-to-infinite volume convergence of the
expected Green's function and its complex derivatives
for `arXiv:2204.08660` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_08660.densityMeasure`, `Papers.arxiv_2204_08660.normalizedDensity`,
  `Papers.arxiv_2204_08660.IsAdmissibleReplacementMeasure`,
  `Papers.arxiv_2204_08660.AndersonLocalizationHypothesis`: absolutely continuous single-site
  measures and Hypothesis 1.1.
* `Papers.arxiv_2204_08660.finiteGreen_succ_sub_finiteGreen`,
  `Papers.arxiv_2204_08660.integral_norm_finiteGreen_succ_sub_rpow_le`,
  `Papers.arxiv_2204_08660.expected_finiteGreen_diff_rpow_le_of_interval`: boundary expansion of
  $G^\omega_{L+1}(z; 0, 0) - G^\omega_L(z; 0, 0)$ and Lemma 2.1.
* `Papers.arxiv_2204_08660.expectedFiniteGreen`, `Papers.arxiv_2204_08660.expectedGreens`,
  `Papers.arxiv_2204_08660.tendsto_expectedFiniteGreen`,
  `Papers.arxiv_2204_08660.tendsto_iteratedDeriv_expectedFiniteGreen`: expected finite- and
  infinite-volume Green's functions and convergence of all complex derivatives on `{Im z > 0}`.

## Source correspondence

* Section 1 of `main.tex`, Hypothesis 1.1.
* Section 2 of `main.tex`, Lemma 2.1 and
  the finite-to-infinite volume convergence proposition.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08660

open MeasureTheory Complex Filter Set Topology
open scoped ENNReal InnerProductSpace Real

/-! ### Density Measures and Hypothesis 1.1 -/

section DensityMeasureAndHypothesis

/-- Real-line measure $f(x)\,dx$ with Lebesgue density `f`. -/
noncomputable def densityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (f x)

/-- Definitional unfolding for `densityMeasure`. -/
theorem densityMeasure_def (f : ℝ → ℝ) :
    densityMeasure f = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by
  rfl

/-- Normalized probability density $f(x) / \int_{\mathbb{R}} f(t)\,dt$. -/
noncomputable def normalizedDensity (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x / ∫ t : ℝ, f t

/-- Definitional unfolding for `normalizedDensity`. -/
theorem normalizedDensity_def (f : ℝ → ℝ) (x : ℝ) :
    normalizedDensity f x = f x / ∫ t : ℝ, f t := by
  rfl

/-- Integral against `densityMeasure f` reduces to Lebesgue integration weighted by `f` whenever
`f ≥ 0` is measurable. -/
theorem integral_densityMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (h : ℝ → E) :
    ∫ x, h x ∂(densityMeasure f) = ∫ x, f x • h x := by
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (hf_meas.ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf_nonneg x)]

/-- If `f ≥ 0` is integrable with `∫ x, f x = 1`, then `densityMeasure f` is a probability
measure. -/
theorem isProbabilityMeasure_densityMeasure {f : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hf_one : ∫ x : ℝ, f x = 1) :
    IsProbabilityMeasure (densityMeasure f) := by
  refine ⟨?_⟩
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg), hf_one,
    ENNReal.ofReal_one]

/-- If `f ≥ 0` is integrable with `0 < ∫ t, f t`, then `densityMeasure (normalizedDensity f)` is a
probability measure. -/
theorem isProbabilityMeasure_densityMeasure_normalizedDensity {f : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hf_pos : 0 < ∫ t : ℝ, f t) :
    IsProbabilityMeasure (densityMeasure (normalizedDensity f)) := by
  refine isProbabilityMeasure_densityMeasure ?_ ?_ ?_
  · have hfn : normalizedDensity f = fun x ↦ f x * (∫ t : ℝ, f t)⁻¹ :=
      funext fun x ↦ by rw [normalizedDensity_def, div_eq_mul_inv]
    rw [hfn]
    exact hf_int.mul_const (∫ t : ℝ, f t)⁻¹
  · intro x
    exact div_nonneg (hf_nonneg x) hf_pos.le
  · simp_rw [normalizedDensity_def, div_eq_mul_inv]
    rw [integral_mul_const, mul_inv_cancel₀ hf_pos.ne']

/-- Admissible single-site factor measures in Hypothesis 1.1(b): at most finitely many vertices
differ from `μ`, with `origin` optionally replaced by the normalized smooth bump `smoothBump R₀`
and finitely many sites replaced by normalized $|g^{(k)}|$ ($1 \le k \le m$). -/
def IsAdmissibleReplacementMeasure {B : Type*} (μ : Measure ℝ) (g : ℝ → ℝ) (m : ℕ)
    (origin : B) (R₀ : ℝ) (μs : B → Measure ℝ) : Prop :=
  {v : B | μs v ≠ μ}.Finite ∧
    ∀ v : B, μs v = μ ∨
      (v = origin ∧ μs v = densityMeasure (normalizedDensity (smoothBump R₀))) ∨
      ∃ k ∈ Finset.Icc 1 m,
        μs v = densityMeasure (normalizedDensity fun x ↦ |iteratedDeriv k g x|)

/-- Definitional unfolding for `IsAdmissibleReplacementMeasure`. -/
theorem isAdmissibleReplacementMeasure_def {B : Type*} (μ : Measure ℝ) (g : ℝ → ℝ) (m : ℕ)
    (origin : B) (R₀ : ℝ) (μs : B → Measure ℝ) :
    IsAdmissibleReplacementMeasure μ g m origin R₀ μs =
      ({v : B | μs v ≠ μ}.Finite ∧
        ∀ v : B, μs v = μ ∨
          (v = origin ∧ μs v = densityMeasure (normalizedDensity (smoothBump R₀))) ∨
          ∃ k ∈ Finset.Icc 1 m,
            μs v = densityMeasure (normalizedDensity fun x ↦ |iteratedDeriv k g x|)) := by
  rfl

/-- The unmodified constant family `fun _ ↦ μ` is always an admissible replacement family. -/
theorem isAdmissibleReplacementMeasure_const {B : Type*} (μ : Measure ℝ) (g : ℝ → ℝ) (m : ℕ)
    (origin : B) (R₀ : ℝ) :
    IsAdmissibleReplacementMeasure μ g m origin R₀ (fun _ : B ↦ μ) := by
  exact ⟨by simp, fun _ ↦ Or.inl rfl⟩

/-- **Hypothesis 1.1.**
Standing regularity and fractional-moment exponential localization assumptions on the Anderson
Hamiltonian $H^\omega = \Delta + \lambda V^\omega$ on a $(K + 1)$-regular graph $G$:
1. **(a)** $d\mu(x) = g(x)\,dx$ where $g \in C^m_c(\mathbb{R})$ is a nonnegative compactly
   supported probability density;
2. **(b)** On the compact interval $J = [a, b]$ ($a < b$), there exist $0 < s < 1$, $C_s > 0$,
   $1 \le p \le m$, and $\xi_s > 2 \ln(K + 1)(3 + p)$ such that
   $\sup_{\Re z \in J, \Im z > 0} \tilde{\mathbb{E}}[|G^\omega_L(z; n_1, n_2)|^s]
   \le C_s e^{-\xi_s d(n_1, n_2)}$ for all $n_1, n_2 \in B$ and $L > 0$, uniformly across
   finite-site derivative/bump replacements of $g$. -/
@[mk_iff]
structure AndersonLocalizationHypothesis {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ) (m p : ℕ) (a b s C_s ξ_s : ℝ) : Prop where
  /-- Hypothesis 1.1(a): $g \in C^m(\mathbb{R})$. -/
  contDiff_density : ContDiff ℝ m g
  /-- Hypothesis 1.1(a): $g$ has compact support. -/
  compactSupport_density : HasCompactSupport g
  /-- Nonnegativity of the probability density $g$. -/
  nonneg_density : ∀ x : ℝ, 0 ≤ g x
  /-- Hypothesis 1.1(a): $d\mu(x) = g(x)\,dx$. -/
  mu_eq : μ = densityMeasure g
  /-- Non-degeneracy of the compact interval $J = [a, b]$. -/
  interval_lt : a < b
  /-- Fractional moment exponent positivity $0 < s$. -/
  s_pos : 0 < s
  /-- Fractional moment exponent upper bound $s < 1$. -/
  s_lt_one : s < 1
  /-- Localization prefactor positivity $C_s > 0$. -/
  Cs_pos : 0 < C_s
  /-- Target smoothness order lower bound $1 \le p$. -/
  one_le_p : 1 ≤ p
  /-- Target smoothness order upper bound $p \le m$. -/
  p_le_m : p ≤ m
  /-- High-disorder decay rate condition $\xi_s > 2 \ln(K + 1)(3 + p)$. -/
  xi_gt : 2 * Real.log ((K : ℝ) + 1) * (3 + (p : ℝ)) < ξ_s
  /-- Hypothesis 1.1(b): fractional-moment exponential decay for $\mu$ and its
  finite-site derivative/bump replacements. -/
  localization_bound :
    ∀ R₀ : ℝ, 1 ≤ R₀ → tsupport g ⊆ Set.Icc (-R₀) R₀ →
      ∀ (μs : B → Measure ℝ) [∀ v, IsProbabilityMeasure (μs v)],
        IsAdmissibleReplacementMeasure μ g m origin R₀ μs →
        ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
          ∀ n₁ n₂ : B, ∀ L : ℕ, 0 < L →
            ∫ ω, ‖finiteGreen G hd origin lam L ω z n₁ n₂‖ ^ s ∂(Measure.infinitePi μs) ≤
              C_s * Real.exp (-ξ_s * (G.dist n₁ n₂ : ℝ))

/-- Under `AndersonLocalizationHypothesis`, there exists `R₀ ≥ 1` with `tsupport g ⊆ [-R₀, R₀]`
and `|x| ≤ R₀` holding `μ`-almost everywhere. -/
theorem AndersonLocalizationHypothesis.exists_support_bound {B : Type*} {G : SimpleGraph B}
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} {hd : G.IsRegularOfDegree (K + 1)} {origin : B}
    {lam : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m p : ℕ}
    {a b s C_s ξ_s : ℝ}
    (hHyp : AndersonLocalizationHypothesis G hd origin lam μ g m p a b s C_s ξ_s) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ tsupport g ⊆ Set.Icc (-R₀) R₀ ∧ ∀ᵐ x ∂μ, |x| ≤ R₀ := by
  obtain ⟨r, hr⟩ := hHyp.compactSupport_density.isCompact.isBounded.subset_closedBall 0
  let R₀ : ℝ := max r 1
  have hR1 : 1 ≤ R₀ := le_max_right r 1
  have hsub : tsupport g ⊆ Set.Icc (-R₀) R₀ := fun x hx ↦ by
    have hle : |x| ≤ r := by simpa [Real.closedBall_eq_Icc, abs_le] using hr hx
    exact abs_le.mp (hle.trans (le_max_left r 1))
  refine ⟨R₀, hR1, hsub, ae_abs_le_of_compl_Icc_eq_zero ?_⟩
  rw [hHyp.mu_eq, densityMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
  have hzero : EqOn (fun x ↦ ENNReal.ofReal (g x)) 0 (Set.Icc (-R₀) R₀)ᶜ := fun x hx ↦ by
    have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsub h)
    simp [hgx]
  rw [setLIntegral_congr_fun measurableSet_Icc.compl hzero]
  simp

end DensityMeasureAndHypothesis

/-! ### Resolvent Difference Identity and Fractional Moment Estimate (Lemma 2.1) -/

section ResolventDifference

private lemma rpow_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow hp0.ne']
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow hfa hfs hp0.le hp1).trans
      (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)

/-- Algebraic resolvent-difference expansion across the boundary $\partial \Lambda_L$:
$G^\omega_{L+1}(z; 0, 0) - G^\omega_L(z; 0, 0) = -\sum_{(m, k) \in \partial \Lambda_L}
G^\omega_L(z; m, 0) G^\omega_{L+1}(z; 0, k)$. -/
theorem finiteGreen_succ_sub_finiteGreen {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    finiteGreen G hd origin lam (L + 1) ω z origin origin -
        finiteGreen G hd origin lam L ω z origin origin =
      -∑ p ∈ ballBoundary G origin L,
        finiteGreen G hd origin lam L ω z p.1 origin *
          finiteGreen G hd origin lam (L + 1) ω z origin p.2 := by
  let R_L := finiteResolventExt G hd origin lam L ω z
  let R_L1 := finiteResolventExt G hd origin lam (L + 1) ω z
  let uL := greenOp (finiteAndersonOp G hd origin lam L ω) z
    (ballRestriction G origin L (delta B origin))
  let w : L2 B := (ballInclusion G origin L) uL
  have hw_eq : R_L (delta B origin) = w := by
    simp [R_L, w, uL, finiteResolventExt_def]
  let v := ballRestriction G origin (L + 1) w
  have hv_incl : (ballInclusion G origin (L + 1)) v = w := by
    ext n
    simp only [v, ballInclusion_apply, ballRestriction_apply]
    split_ifs with hn1
    · rfl
    · have hn : n ∉ ballVertices G origin L := fun h ↦
        hn1 (ballVertices_mono G origin (Nat.le_succ L) h)
      simp [w, ballInclusion_apply, hn]
  have hresL := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
    (isSelfAdjoint_finiteAndersonOp G hd origin lam L ω) hz
  have hresL1 := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
    (isSelfAdjoint_finiteAndersonOp G hd origin lam (L + 1) ω) hz
  have huL_eq : (finiteAndersonOp G hd origin lam L ω - z • 1) uL =
      ballRestriction G origin L (delta B origin) := sub_smul_apply_greenOp hresL _
  have hdecomp : (finiteAndersonOp G hd origin lam (L + 1) ω - z • 1) v =
      ballRestriction G origin (L + 1)
        (delta B origin + ∑ k ∈ ballShell G origin L, siteProj k (graphLaplacian G hd w)) := by
    ext m
    have hm_lhs : (finiteAndersonOp G hd origin lam (L + 1) ω - z • 1) v m =
        (∑ k ∈ G.neighborFinset m.1, if k ∈ ballVertices G origin (L + 1) then w k else 0) +
          (lam : ℂ) * (ω m.1 : ℂ) * w m.1 - z * w m.1 := by
      simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, finiteAndersonOp_apply, v, ballRestriction_apply]
      have hsum_congr : (∑ k ∈ G.neighborFinset m.1,
          if h : k ∈ ballVertices G origin (L + 1) then w k else 0) =
          ∑ k ∈ G.neighborFinset m.1,
            if k ∈ ballVertices G origin (L + 1) then w k else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> rfl
      rw [hsum_congr]
    have hm_rhs : ballRestriction G origin (L + 1)
        (delta B origin + ∑ k ∈ ballShell G origin L, siteProj k (graphLaplacian G hd w)) m =
        delta B origin m.1 + ∑ k ∈ ballShell G origin L,
          if m.1 = k then ∑ j ∈ G.neighborFinset k, w j else 0 := by
      simp only [ballRestriction_apply, lp.coeFn_add, lp.coeFn_sum, Pi.add_apply,
        Finset.sum_apply, siteProj_apply, graphLaplacian_apply]
    rw [hm_lhs, hm_rhs]
    by_cases hmL : m.1 ∈ ballVertices G origin L
    · have hm_not : m.1 ∉ ballShell G origin L := fun h ↦ (Finset.mem_sdiff.mp h).2 hmL
      have hshell0 : ∑ k ∈ ballShell G origin L,
          (if m.1 = k then ∑ j ∈ G.neighborFinset k, w j else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        split_ifs with heq
        · exact absurd (heq ▸ hk) hm_not
        · rfl
      have hnb_sub : ∀ k ∈ G.neighborFinset m.1, k ∈ ballVertices G origin (L + 1) := fun k hk ↦
        adj_mem_ballVertices_succ G origin hmL ((G.mem_neighborFinset m.1 k).mp hk)
      have hm_eq := congrArg (fun f : L2Ball G origin L ↦ f ⟨m.1, hmL⟩) huL_eq
      simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, finiteAndersonOp_apply,
        ballRestriction_apply] at hm_eq
      have hwm : w m.1 = uL ⟨m.1, hmL⟩ := by simp [w, ballInclusion_apply, hmL]
      have hsum_L1 : (∑ k ∈ G.neighborFinset m.1,
          if k ∈ ballVertices G origin (L + 1) then w k else 0) =
          ∑ k ∈ G.neighborFinset m.1,
            if hk : k ∈ ballVertices G origin L then uL ⟨k, hk⟩ else 0 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [hnb_sub k hk, ↓reduceIte, w, ballInclusion_apply]
      rw [hshell0, add_zero, hsum_L1, hwm, hm_eq]
    · have hm_sh : m.1 ∈ ballShell G origin L := Finset.mem_sdiff.mpr ⟨m.2, hmL⟩
      have hwm0 : w m.1 = 0 := by simp [w, ballInclusion_apply, hmL]
      have h0_mem : origin ∈ ballVertices G origin L := self_mem_ballVertices G origin L
      have hm_ne0 : m.1 ≠ origin := fun h ↦ hmL (by rw [h]; exact h0_mem)
      have hdelta0 : delta B origin m.1 = 0 := by simp [delta_apply, hm_ne0]
      have hshell_eq : (∑ k ∈ ballShell G origin L,
          if m.1 = k then ∑ j ∈ G.neighborFinset k, w j else 0) =
          ∑ j ∈ G.neighborFinset m.1, w j := by
        simp only [Finset.sum_ite_eq, hm_sh, ↓reduceIte]
      have hsum_eq : (∑ k ∈ G.neighborFinset m.1,
          if k ∈ ballVertices G origin (L + 1) then w k else 0) =
          ∑ j ∈ G.neighborFinset m.1, w j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · rfl
        · have hkL : k ∉ ballVertices G origin L := fun h ↦
            hk (ballVertices_mono G origin (Nat.le_succ L) h)
          simp [w, ballInclusion_apply, hkL]
      rw [hwm0, mul_zero, mul_zero, add_zero, sub_zero, hdelta0, zero_add, hshell_eq, hsum_eq]
  have hv_eq : v = greenOp (finiteAndersonOp G hd origin lam (L + 1) ω) z
      (ballRestriction G origin (L + 1)
        (delta B origin + ∑ k ∈ ballShell G origin L, siteProj k (graphLaplacian G hd w))) := by
    rw [← hdecomp, greenOp_apply_sub_smul hresL1]
  have hw_rel : w = R_L1 (delta B origin) +
      R_L1 (∑ k ∈ ballShell G origin L, siteProj k (graphLaplacian G hd w)) := by
    calc w = (ballInclusion G origin (L + 1)) v := hv_incl.symm
      _ = R_L1 (delta B origin + ∑ k ∈ ballShell G origin L, siteProj k (graphLaplacian G hd w)) :=
          by rw [hv_eq]; simp [R_L1, finiteResolventExt_def]
      _ = R_L1 (delta B origin) +
          R_L1 (∑ k ∈ ballShell G origin L, siteProj k (graphLaplacian G hd w)) := map_add _ _ _
  have hdiff_op : R_L1 (delta B origin) - R_L (delta B origin) =
      -R_L1 (∑ k ∈ ballShell G origin L, siteProj k (graphLaplacian G hd w)) := by
    calc R_L1 (delta B origin) - R_L (delta B origin)
        = R_L1 (delta B origin) - w := by rw [hw_eq]
      _ = -R_L1 (∑ k ∈ ballShell G origin L, siteProj k (graphLaplacian G hd w)) := by
          nth_rw 1 [hw_rel]; abel
  have hgreen_diff : finiteGreen G hd origin lam (L + 1) ω z origin origin -
      finiteGreen G hd origin lam L ω z origin origin =
      -∑ k ∈ ballShell G origin L,
        (∑ m ∈ G.neighborFinset k ∩ ballVertices G origin L,
          finiteGreen G hd origin lam L ω z m origin) *
        finiteGreen G hd origin lam (L + 1) ω z origin k := by
    rw [finiteGreen_def, finiteGreen_def, ← inner_sub_right]
    change ⟪delta B origin, R_L1 (delta B origin) - R_L (delta B origin)⟫_ℂ = _
    rw [hdiff_op, inner_neg_right, map_sum (R_L1 : L2 B →L[ℂ] L2 B), inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_eq : ⟪delta B origin, R_L1 (delta B k)⟫_ℂ =
        finiteGreen G hd origin lam (L + 1) ω z origin k :=
      (finiteGreen_def G hd origin lam (L + 1) ω z origin k).symm
    rw [siteProj_eq_smul_delta, map_smul, inner_smul_right, hk_eq, graphLaplacian_apply]
    congr 1
    have hw_inter : ∑ m ∈ G.neighborFinset k, (w : B → ℂ) m =
        ∑ m ∈ G.neighborFinset k ∩ ballVertices G origin L, (w : B → ℂ) m := by
      rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hm
      · rfl
      · simp [w, ballInclusion_apply, hm]
    rw [hw_inter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← inner_delta_left B m w, ← hw_eq, finiteGreen_def]
  rw [hgreen_diff]
  congr 1
  have hbi : ballBoundary G origin L =
      (ballShell G origin L).biUnion fun k ↦
        (G.neighborFinset k ∩ ballVertices G origin L).image fun m ↦ (m, k) := by
    ext ⟨m, k⟩
    simp only [mem_ballBoundary_iff, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨hm, hk, hadj⟩
      exact ⟨k, hk, m, ⟨hadj.symm, hm⟩, rfl, rfl⟩
    · rintro ⟨k', hk', m', ⟨hadj', hm'⟩, rfl, rfl⟩
      exact ⟨hm', hk', hadj'.symm⟩
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_image, Finset.sum_mul]
    intro m₁ _ m₂ _ h
    exact (Prod.ext_iff.mp h).1
  · intro k₁ _ k₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    rintro ⟨m, k⟩ h1 h2
    simp only [Finset.mem_image, Finset.mem_inter, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, _, _, rfl⟩
    rcases h2 with ⟨_, _, _, hk2⟩
    exact hne hk2.symm

/-- Pointwise fractional-moment inequality for `G^\omega_{L+1}(z; 0, 0) - G^\omega_L(z; 0, 0)`. -/
theorem norm_finiteGreen_succ_sub_rpow_le {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) {z : ℂ} (hz : z.im ≠ 0) {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) :
    ‖finiteGreen G hd origin lam (L + 1) ω z origin origin -
        finiteGreen G hd origin lam L ω z origin origin‖ ^ (s / 2) ≤
      ∑ p ∈ ballBoundary G origin L,
        ‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ (s / 2) *
          ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ (s / 2) := by
  rw [finiteGreen_succ_sub_finiteGreen G hd origin lam L ω hz, norm_neg]
  have htri : ‖∑ p ∈ ballBoundary G origin L,
      finiteGreen G hd origin lam L ω z p.1 origin *
        finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ≤
      ∑ p ∈ ballBoundary G origin L,
        ‖finiteGreen G hd origin lam L ω z p.1 origin‖ *
          ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun p _ ↦ norm_mul _ _
  have hrpow := Real.rpow_le_rpow (norm_nonneg _) htri (by linarith : 0 ≤ s / 2)
  refine hrpow.trans ?_
  refine (rpow_finset_sum_le (ballBoundary G origin L) _
    (fun p _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by linarith : 0 < s / 2) (by linarith : s / 2 ≤ 1)).trans_eq ?_
  exact Finset.sum_congr rfl fun p _ ↦ Real.mul_rpow (norm_nonneg _) (norm_nonneg _)

/-- **Fractional-moment resolvent difference estimate (Lemma 2.1, explicit constant form).**
For any probability measure `P` on `andersonSpace B` satisfying the fractional-moment bound
at `(z, L, L + 1)`, the `(s / 2)`-th moment of the resolvent difference decays exponentially when
$\xi_s$ dominates $4 \ln(K + 1)$. -/
theorem integral_norm_finiteGreen_succ_sub_rpow_le {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) (lam : ℝ) (P : Measure (andersonSpace B)) [IsProbabilityMeasure P]
    {z : ℂ} (hz : z.im ≠ 0) {s C_s ξ_s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) (hCs : 0 ≤ C_s)
    (hξ : 0 ≤ ξ_s) {L : ℕ} (hL : 0 < L)
    (hexp : ∀ n₁ n₂ : B, ∀ L' : ℕ, 0 < L' →
      ∫ ω, ‖finiteGreen G hd origin lam L' ω z n₁ n₂‖ ^ s ∂P ≤
        C_s * Real.exp (-ξ_s * (G.dist n₁ n₂ : ℝ))) :
    ∫ ω, ‖finiteGreen G hd origin lam (L + 1) ω z origin origin -
        finiteGreen G hd origin lam L ω z origin origin‖ ^ (s / 2) ∂P ≤
      C_s * Real.exp (-((L + 1 : ℝ) *
        (ξ_s / 2 - ((2 * L + 3 : ℝ) / (L + 1 : ℝ)) * Real.log ((K : ℝ) + 1)))) := by
  have hint_term : ∀ L' : ℕ, ∀ n₁ n₂ : B,
      MemLp (fun ω ↦ ‖finiteGreen G hd origin lam L' ω z n₁ n₂‖ ^ (s / 2)) 2 P :=
    fun L' n₁ n₂ ↦ by
      refine MemLp.of_bound
        (((measurable_finiteGreen G hd origin lam L' hz n₁ n₂).norm.pow_const
          (s / 2)).aestronglyMeasurable)
        (|z.im|⁻¹ ^ (s / 2)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_finiteGreen_le G hd origin lam L' ω hz n₁ n₂)
        (by linarith)
  have hint_prod : ∀ p ∈ ballBoundary G origin L,
      Integrable (fun ω ↦ ‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ (s / 2) *
        ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ (s / 2)) P := fun p _ ↦
    (hint_term L p.1 origin).integrable_mul (hint_term (L + 1) origin p.2)
  have hint_lhs : Integrable (fun ω ↦
      ‖finiteGreen G hd origin lam (L + 1) ω z origin origin -
        finiteGreen G hd origin lam L ω z origin origin‖ ^ (s / 2)) P := by
    refine Integrable.of_bound
      ((((measurable_finiteGreen G hd origin lam (L + 1) hz origin origin).sub
        (measurable_finiteGreen G hd origin lam L hz origin origin)).norm.pow_const
          (s / 2)).aestronglyMeasurable)
      ((2 * |z.im|⁻¹) ^ (s / 2)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
    calc ‖finiteGreen G hd origin lam (L + 1) ω z origin origin -
          finiteGreen G hd origin lam L ω z origin origin‖
        ≤ ‖finiteGreen G hd origin lam (L + 1) ω z origin origin‖ +
            ‖finiteGreen G hd origin lam L ω z origin origin‖ := norm_sub_le _ _
      _ ≤ |z.im|⁻¹ + |z.im|⁻¹ :=
          add_le_add (norm_finiteGreen_le G hd origin lam (L + 1) ω hz origin origin)
            (norm_finiteGreen_le G hd origin lam L ω hz origin origin)
      _ = 2 * |z.im|⁻¹ := by ring
  have hint_mono :
      ∫ ω, ‖finiteGreen G hd origin lam (L + 1) ω z origin origin -
          finiteGreen G hd origin lam L ω z origin origin‖ ^ (s / 2) ∂P ≤
        ∑ p ∈ ballBoundary G origin L,
          ∫ ω, ‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ (s / 2) *
            ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ (s / 2) ∂P := by
    have hsum_int : ∀ S : Finset (B × B), S ⊆ ballBoundary G origin L →
        Integrable (fun ω ↦ ∑ p ∈ S,
          ‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ (s / 2) *
            ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ (s / 2)) P ∧
        ∫ ω, (∑ p ∈ S,
          ‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ (s / 2) *
            ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ (s / 2)) ∂P =
          ∑ p ∈ S, ∫ ω, ‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ (s / 2) *
            ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ (s / 2) ∂P := by
      intro S
      induction S using Finset.induction with
      | empty => intro _; simp
      | @insert a S ha ih =>
        intro hsub
        have ha_mem : a ∈ ballBoundary G origin L := hsub (Finset.mem_insert_self a S)
        obtain ⟨hS_int, hS_eq⟩ := ih (fun x hx ↦ hsub (Finset.mem_insert_of_mem hx))
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hint_prod a ha_mem).add hS_int,
          (integral_add (hint_prod a ha_mem) hS_int).trans (congrArg _ hS_eq)⟩
    obtain ⟨hB_int, hB_eq⟩ := hsum_int (ballBoundary G origin L) Subset.rfl
    rw [← hB_eq]
    exact integral_mono hint_lhs hB_int fun ω ↦
      norm_finiteGreen_succ_sub_rpow_le G hd origin lam L ω hz hs0 hs2
  have hterm_le : ∀ p ∈ ballBoundary G origin L,
      ∫ ω, ‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ (s / 2) *
        ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ (s / 2) ∂P ≤
      C_s * Real.exp (-(ξ_s / 2) * (L + 1 : ℝ)) := by
    intro p hp
    have hm1 : MemLp (fun ω ↦ ‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ (s / 2))
        (ENNReal.ofReal 2) P := by simpa using hint_term L p.1 origin
    have hm2 : MemLp (fun ω ↦ ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ (s / 2))
        (ENNReal.ofReal 2) P := by simpa using hint_term (L + 1) origin p.2
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all P fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (ae_of_all P fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _) hm1 hm2
    have hsq1 : (fun ω ↦ (‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ (s / 2)) ^ (2 : ℝ)) =
        fun ω ↦ ‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ s := by
      ext ω
      rw [← Real.rpow_mul (norm_nonneg _), show (s / 2) * (2 : ℝ) = s by ring]
    have hsq2 : (fun ω ↦ (‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ (s / 2)) ^
          (2 : ℝ)) =
        fun ω ↦ ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ s := by
      ext ω
      rw [← Real.rpow_mul (norm_nonneg _), show (s / 2) * (2 : ℝ) = s by ring]
    rw [hsq1, hsq2] at hcs
    obtain ⟨hd1, hd2⟩ := dist_eq_of_mem_ballBoundary hconn hp
    have hdist1 : G.dist p.1 origin = L := by rw [G.dist_comm, hd1]
    have hE1 : ∫ ω, ‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ s ∂P ≤
        C_s * Real.exp (-ξ_s * (L : ℝ)) := by
      simpa [hdist1] using hexp p.1 origin L hL
    have hE2 : ∫ ω, ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ s ∂P ≤
        C_s * Real.exp (-ξ_s * (L + 1 : ℝ)) := by
      simpa [hd2] using hexp origin p.2 (L + 1) (Nat.succ_pos L)
    have hprod_le :
        (∫ ω, ‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ s ∂P) ^ (1 / 2 : ℝ) *
          (∫ ω, ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ s ∂P) ^ (1 / 2 : ℝ) ≤
          (C_s * Real.exp (-ξ_s * (L : ℝ))) ^ (1 / 2 : ℝ) *
            (C_s * Real.exp (-ξ_s * (L + 1 : ℝ))) ^ (1 / 2 : ℝ) :=
      mul_le_mul
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hE1
          (by norm_num))
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hE2
          (by norm_num))
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
        (Real.rpow_nonneg (mul_nonneg hCs (Real.exp_pos _).le) _)
    refine hcs.trans (hprod_le.trans ?_)
    rw [Real.mul_rpow hCs (Real.exp_pos _).le, Real.mul_rpow hCs (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul]
    calc (C_s ^ (1 / 2 : ℝ) * Real.exp (-ξ_s * (L : ℝ) * (1 / 2))) *
          (C_s ^ (1 / 2 : ℝ) * Real.exp (-ξ_s * (L + 1 : ℝ) * (1 / 2)))
        = (C_s ^ (1 / 2 : ℝ) * C_s ^ (1 / 2 : ℝ)) *
            (Real.exp (-ξ_s * (L : ℝ) * (1 / 2)) *
              Real.exp (-ξ_s * (L + 1 : ℝ) * (1 / 2))) := by ring
      _ = C_s * Real.exp (-(ξ_s / 2) * (2 * (L : ℝ) + 1)) := by
          rw [← Real.rpow_add' hCs (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, ← Real.exp_add]
          congr 2; ring
      _ ≤ C_s * Real.exp (-(ξ_s / 2) * ((L : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCs
          nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hsum_le :
      (∑ p ∈ ballBoundary G origin L,
        ∫ ω, ‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ (s / 2) *
          ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ (s / 2) ∂P) ≤
        ((K : ℝ) + 1) ^ (2 * L + 3) * (C_s * Real.exp (-(ξ_s / 2) * (L + 1 : ℝ))) := by
    calc (∑ p ∈ ballBoundary G origin L,
          ∫ ω, ‖finiteGreen G hd origin lam L ω z p.1 origin‖ ^ (s / 2) *
            ‖finiteGreen G hd origin lam (L + 1) ω z origin p.2‖ ^ (s / 2) ∂P)
        ≤ ∑ _p ∈ ballBoundary G origin L, C_s * Real.exp (-(ξ_s / 2) * (L + 1 : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = ((ballBoundary G origin L).card : ℝ) *
            (C_s * Real.exp (-(ξ_s / 2) * (L + 1 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K : ℝ) + 1) ^ (2 * L + 3) * (C_s * Real.exp (-(ξ_s / 2) * (L + 1 : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hCs (Real.exp_pos _).le)
          exact_mod_cast card_ballBoundary_le hd origin L
  refine hint_mono.trans (hsum_le.trans_eq ?_)
  have hKpos : 0 < (K : ℝ) + 1 := by positivity
  have hLpos : (L : ℝ) + 1 ≠ 0 := by positivity
  have hpow : ((K : ℝ) + 1) ^ (2 * L + 3) =
      Real.exp ((2 * (L : ℝ) + 3) * Real.log ((K : ℝ) + 1)) := by
    rw [← Real.rpow_natCast ((K : ℝ) + 1) (2 * L + 3), Real.rpow_def_of_pos hKpos, mul_comm]
    push_cast; rfl
  rw [hpow, mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp [hLpos]
  ring

/-- **Resolvent difference fractional moment bound (Lemma 2.1, ).**
Uniform bound over `{z : ℂ | z.re ∈ J ∧ 0 < z.im}` for any probability measure `P` satisfying the
fractional-moment localization bound. -/
theorem expected_finiteGreen_diff_rpow_le_of_interval {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1))
    (hconn : G.Connected) (origin : B) (lam : ℝ) (P : Measure (andersonSpace B))
    [IsProbabilityMeasure P] (J : Set ℝ) {s C_s ξ_s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2)
    (hCs : 0 < C_s) (hξ : 0 ≤ ξ_s)
    (hexp : ∀ z : ℂ, z.re ∈ J → 0 < z.im → ∀ n₁ n₂ : B, ∀ L' : ℕ, 0 < L' →
      ∫ ω, ‖finiteGreen G hd origin lam L' ω z n₁ n₂‖ ^ s ∂P ≤
        C_s * Real.exp (-ξ_s * (G.dist n₁ n₂ : ℝ))) :
    ∃ B_s > 0, ∀ L : ℕ, 0 < L → ∀ z : ℂ, z.re ∈ J → 0 < z.im →
      ∫ ω, ‖finiteGreen G hd origin lam (L + 1) ω z origin origin -
          finiteGreen G hd origin lam L ω z origin origin‖ ^ (s / 2) ∂P ≤
        B_s * Real.exp (-((L + 1 : ℝ) *
          (ξ_s / 2 - ((2 * L + 3 : ℝ) / (L + 1 : ℝ)) * Real.log ((K : ℝ) + 1)))) := by
  exact ⟨C_s, hCs, fun _ hL z hzJ hzim ↦
    integral_norm_finiteGreen_succ_sub_rpow_le G hd hconn origin lam P hzim.ne' hs0 hs2 hCs.le hξ
      hL (hexp z hzJ hzim)⟩

end ResolventDifference

/-! ### Finite-to-Infinite Volume Convergence ( and ) -/

section VolumeConvergence

/-- Expected finite-volume Green's function $\mathbb{E}[G^\omega_L(z; 0, 0)]$. -/
noncomputable def expectedFiniteGreen {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (μ : Measure ℝ) (L : ℕ) (z : ℂ) : ℂ :=
  ∫ ω, finiteGreen G hd origin lam L ω z origin origin ∂(andersonMeasure B μ)

/-- Definitional unfolding for `expectedFiniteGreen`. -/
theorem expectedFiniteGreen_def {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (μ : Measure ℝ) (L : ℕ) (z : ℂ) :
    expectedFiniteGreen G hd origin lam μ L z =
      ∫ ω, finiteGreen G hd origin lam L ω z origin origin ∂(andersonMeasure B μ) := by
  rfl

/-- Expected infinite-volume Green's function $\mathbb{E}[G^\omega(z; 0, 0)]$. -/
noncomputable def expectedGreens {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ ω, greensFull G hd lam ω z origin origin ∂(andersonMeasure B μ)

/-- Definitional unfolding for `expectedGreens`. -/
theorem expectedGreens_def {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ) (μ : Measure ℝ)
    (z : ℂ) :
    expectedGreens G hd origin lam μ z =
      ∫ ω, greensFull G hd lam ω z origin origin ∂(andersonMeasure B μ) := by
  rfl

/-- `expectedGreens` coincides with the resolvent transform of `dosMeasure`. -/
theorem expectedGreens_eq_resolventTransform_dosMeasure {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1))
    (hconn : G.Connected) (origin : B) (lam : ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) {z : ℂ} (hz : z.im ≠ 0) :
    expectedGreens G hd origin lam μ z =
      resolventTransform (dosMeasure G hd origin lam μ) z := by
  rw [expectedGreens_def]
  exact (resolventTransform_dosMeasure_eq G hd hconn origin lam hsupp hz).symm

/-- Integrability of `ω ↦ finiteGreen G hd origin lam L ω z n₁ n₂` under any probability measure. -/
theorem integrable_finiteGreen {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ) (L : ℕ)
    (P : Measure (andersonSpace B)) [IsProbabilityMeasure P] {z : ℂ} (hz : z.im ≠ 0)
    (n₁ n₂ : B) :
    Integrable (fun ω ↦ finiteGreen G hd origin lam L ω z n₁ n₂) P := by
  exact Integrable.of_bound
    (measurable_finiteGreen G hd origin lam L hz n₁ n₂).aestronglyMeasurable |z.im|⁻¹
    (ae_of_all _ fun ω ↦ norm_finiteGreen_le G hd origin lam L ω hz n₁ n₂)

/-- Integrability of `ω ↦ greensFull G hd lam ω z n₁ n₂` under `andersonMeasure B μ`. -/
theorem integrable_greensFull {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected) (origin : B) (lam : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {z : ℂ} (hz : z.im ≠ 0) (n₁ n₂ : B) :
    Integrable (fun ω ↦ greensFull G hd lam ω z n₁ n₂) (andersonMeasure B μ) := by
  have := countable_of_connected_locallyFinite G hconn
  exact Integrable.of_bound
    (measurable_greensFull G hd hconn origin lam hz n₁ n₂).aestronglyMeasurable |z.im|⁻¹
    (ae_of_all _ fun ω ↦ norm_greensFull_le G hd lam ω hz n₁ n₂)

/-- Uniform bound `‖expectedFiniteGreen ... L z‖ ≤ |Im z|⁻¹`. -/
theorem norm_expectedFiniteGreen_le {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (L : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖expectedFiniteGreen G hd origin lam μ L z‖ ≤ |z.im|⁻¹ := by
  rw [expectedFiniteGreen_def]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦
    norm_finiteGreen_le G hd origin lam L ω hz origin origin)).trans ?_
  simp

/-- Holomorphicity of `z ↦ ∫ ω, finiteGreen G hd origin lam L ω z n₁ n₂ ∂P` on the upper
half-plane, for any probability measure `P` on `andersonSpace B`. -/
theorem differentiableOn_integral_finiteGreen {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (P : Measure (andersonSpace B)) [IsProbabilityMeasure P] (n₁ n₂ : B) :
    DifferentiableOn ℂ (fun z ↦ ∫ ω, finiteGreen G hd origin lam L ω z n₁ n₂ ∂P)
      {z : ℂ | 0 < z.im} := by
  intro z hz
  have hz_mem : 0 < z.im := hz
  let r : ℝ := z.im / 2
  have hr_eq : r = z.im / 2 := rfl
  have hr : 0 < r := half_pos hz_mem
  let s : Set ℂ := Metric.ball z r
  have hs_nhds : s ∈ 𝓝 z := Metric.ball_mem_nhds z hr
  have hs_im : ∀ w ∈ s, r ≤ w.im := fun w hw ↦ by
    have hlt : |w.im - z.im| ≤ ‖w - z‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
    have hball : ‖w - z‖ < r := by simpa [s, Metric.mem_ball, dist_eq_norm] using hw
    linarith [(abs_le.mp (hlt.trans hball.le)).1, hr_eq]
  let F' : andersonSpace B → ℂ → ℂ := fun ω w ↦
    ⟪delta B n₁, (ballInclusion G origin L).toContinuousLinearMap
      ((greenOp (finiteAndersonOp G hd origin lam L ω) w ^ 2)
        (ballRestriction G origin L (delta B n₂)))⟫_ℂ
  have hF_meas : ∀ᶠ w in 𝓝 z,
      AEStronglyMeasurable (fun ω ↦ finiteGreen G hd origin lam L ω w n₁ n₂) P := by
    filter_upwards [hs_nhds] with w hw
    exact (measurable_finiteGreen G hd origin lam L
      (hr.trans_le (hs_im w hw)).ne' n₁ n₂).aestronglyMeasurable
  have hF_int : Integrable (fun ω ↦ finiteGreen G hd origin lam L ω z n₁ n₂) P :=
    integrable_finiteGreen G hd origin lam L P hz_mem.ne' n₁ n₂
  have hF'_meas : AEStronglyMeasurable (fun ω ↦ F' ω z) P := by
    let φ : (L2Ball G origin L →L[ℂ] L2Ball G origin L) →L[ℂ] ℂ :=
      (innerSL ℂ (delta B n₁)).comp ((ballInclusion G origin L).toContinuousLinearMap.comp
        (ContinuousLinearMap.apply ℂ (L2Ball G origin L)
          (ballRestriction G origin L (delta B n₂))))
    have hcont : Continuous fun x : ↥(ballVertices G origin L) → ℝ ↦
        φ (greenOp (finiteAndersonOpOfTuple G hd origin lam L x) z ^ 2) := by
      simpa only [Function.comp_def, Pi.pow_apply] using
        φ.continuous.comp
          ((continuous_greenOp_finiteAndersonOpOfTuple G hd origin lam L hz_mem.ne').pow 2)
    have hmeas : Measurable (fun ω ↦ F' ω z) := by
      simpa only [F', φ, finiteAndersonOp_eq_ofTuple, Function.comp_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply] using
        hcont.measurable.comp (Finset.measurable_restrict (ballVertices G origin L))
    exact hmeas.aestronglyMeasurable
  have hF'_bound : ∀ᵐ ω ∂P, ∀ w ∈ s, ‖F' ω w‖ ≤ (r⁻¹) ^ 2 :=
    ae_of_all P fun ω w hw ↦ by
      have hw_im : r ≤ w.im := hs_im w hw
      dsimp only [F']
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_delta, one_mul, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometry.norm_map]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have hbr : ‖ballRestriction G origin L (delta B n₂)‖ ≤ 1 := by
        simpa [norm_delta] using norm_ballRestriction_apply_le G origin L (delta B n₂)
      have hsq : ‖greenOp (finiteAndersonOp G hd origin lam L ω) w ^ 2‖ ≤
          ‖greenOp (finiteAndersonOp G hd origin lam L ω) w‖ ^ 2 := by
        rw [pow_two, pow_two]
        exact norm_mul_le _ _
      have hop : ‖greenOp (finiteAndersonOp G hd origin lam L ω) w‖ ≤ r⁻¹ := by
        refine (norm_greenOp_le (isSelfAdjoint_finiteAndersonOp G hd origin lam L ω)
          (hr.trans_le hw_im).ne').trans ?_
        rw [abs_of_pos (hr.trans_le hw_im)]
        exact inv_anti₀ hr hw_im
      calc ‖greenOp (finiteAndersonOp G hd origin lam L ω) w ^ 2‖ *
            ‖ballRestriction G origin L (delta B n₂)‖
          ≤ (r⁻¹) ^ 2 * 1 := mul_le_mul (hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hop 2)) hbr
              (norm_nonneg _) (by positivity)
        _ = (r⁻¹) ^ 2 := mul_one _
  have hderiv : ∀ᵐ ω ∂P, ∀ w ∈ s,
      HasDerivAt (fun w' ↦ finiteGreen G hd origin lam L ω w' n₁ n₂) (F' ω w) w :=
    ae_of_all P fun ω w hw ↦
      hasDerivAt_finiteGreen G hd origin lam L ω (hr.trans_le (hs_im w hw)).ne' n₁ n₂
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    hF'_bound (integrable_const _) hderiv).2.differentiableAt.differentiableWithinAt

/-- Holomorphicity of `expectedFiniteGreen` on `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_expectedFiniteGreen {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (L : ℕ) :
    DifferentiableOn ℂ (expectedFiniteGreen G hd origin lam μ L) {z : ℂ | 0 < z.im} := by
  exact differentiableOn_integral_finiteGreen G hd origin lam L (andersonMeasure B μ) origin origin

/-- Holomorphicity of `expectedGreens` on `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_expectedGreens {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) (lam : ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ}
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) :
    DifferentiableOn ℂ (expectedGreens G hd origin lam μ) {z : ℂ | 0 < z.im} := by
  have := isProbabilityMeasure_dosMeasure G hd hconn origin lam μ
  intro z hz
  have hz_mem : 0 < z.im := hz
  have hnot : z ∉ algebraMap ℝ ℂ '' (dosMeasure G hd origin lam μ).support := by
    rintro ⟨x, _, hxz⟩
    have him : (0 : ℝ) = z.im := by
      simpa only [Complex.coe_algebraMap, Complex.ofReal_im] using congrArg Complex.im hxz
    linarith
  have hd_rt : HasDerivAt (resolventTransform (dosMeasure G hd origin lam μ))
      (∫ x, _root_.resolvent z x ^ 2 ∂(dosMeasure G hd origin lam μ)) z :=
    hasDerivAt_resolventTransform z hnot
  have hev : expectedGreens G hd origin lam μ =ᶠ[𝓝 z]
      resolventTransform (dosMeasure G hd origin lam μ) := by
    have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopen.mem_nhds hz_mem] with w hw
    exact expectedGreens_eq_resolventTransform_dosMeasure G hd hconn origin lam hsupp
      (ne_of_gt hw)
  exact (hd_rt.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

/-- **Convergence of expected finite-volume Green's functions.**
For any `z` in the open upper half-plane, `expectedFiniteGreen ... L z → expectedGreens ... z`
as `L → ∞`. -/
theorem tendsto_expectedFiniteGreen {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) (lam : ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ}
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun L ↦ expectedFiniteGreen G hd origin lam μ L z) atTop
      (𝓝 (expectedGreens G hd origin lam μ z)) := by
  have := countable_of_connected_locallyFinite G hconn
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ |z.im|⁻¹)
    (fun L ↦ (measurable_finiteGreen G hd origin lam L hz.ne' origin origin).aestronglyMeasurable)
    (integrable_const _)
    (fun L ↦ ae_of_all _ fun ω ↦ norm_finiteGreen_le G hd origin lam L ω hz.ne' origin origin)
    ?_
  filter_upwards [ae_exists_bound_andersonMeasure (B := B) hsupp] with ω hω
  exact tendsto_finiteGreen_of_bounded G hd hconn origin lam ω hω hz.ne' origin origin

/-- **Convergence of all derivatives of expected finite-volume Green's functions.** Proved via
Cauchy's integral formula and dominated convergence on a
circle inside the open upper half-plane. -/
theorem tendsto_iteratedDeriv_expectedFiniteGreen {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) (lam : ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ}
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) (ℓ : ℕ) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun L ↦ iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ L) z) atTop
      (𝓝 (iteratedDeriv ℓ (expectedGreens G hd origin lam μ) z)) := by
  let r : ℝ := z.im / 2
  have hr_eq : r = z.im / 2 := rfl
  have hr : 0 < r := half_pos hz
  have hsub : Metric.closedBall z r ⊆ {w : ℂ | 0 < w.im} := fun w hw ↦ by
    change 0 < w.im
    have hle : |w.im - z.im| ≤ ‖w - z‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
    have hcb : ‖w - z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    linarith [(abs_le.mp (hle.trans hcb)).1, hr_eq]
  have hcircle_sub : ∀ θ : ℝ, ‖circleMap z r θ - z‖ = r := fun θ ↦ by
    rw [circleMap_sub_center, circleMap_zero, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hr.le]
  have hcircle_im : ∀ θ : ℝ, r ≤ (circleMap z r θ).im := fun θ ↦ by
    have hle : |(circleMap z r θ).im - z.im| ≤ ‖circleMap z r θ - z‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (circleMap z r θ - z)
    rw [hcircle_sub θ] at hle
    linarith [(abs_le.mp hle).1, hr_eq]
  have hdiff_L : ∀ L : ℕ, DifferentiableOn ℂ (expectedFiniteGreen G hd origin lam μ L)
      (Metric.closedBall z r) := fun L ↦
    (differentiableOn_expectedFiniteGreen G hd origin lam μ L).mono hsub
  have hdiff_full : DifferentiableOn ℂ (expectedGreens G hd origin lam μ)
      (Metric.closedBall z r) :=
    (differentiableOn_expectedGreens G hd hconn origin lam hsupp).mono hsub
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I / (ℓ.factorial : ℂ)
  have hc0 : c ≠ 0 := by
    refine div_ne_zero ?_ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ))
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hform_L : ∀ L : ℕ, iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ L) z =
      c⁻¹ * ∮ w in C(z, r), (1 / (w - z) ^ (ℓ + 1)) •
        expectedFiniteGreen G hd origin lam μ L w := fun L ↦ by
    rw [(hdiff_L L).circleIntegral_one_div_sub_center_pow_smul hr ℓ, smul_eq_mul,
      inv_mul_cancel_left₀ hc0]
  have hform_full : iteratedDeriv ℓ (expectedGreens G hd origin lam μ) z =
      c⁻¹ * ∮ w in C(z, r), (1 / (w - z) ^ (ℓ + 1)) •
        expectedGreens G hd origin lam μ w := by
    rw [hdiff_full.circleIntegral_one_div_sub_center_pow_smul hr ℓ, smul_eq_mul,
      inv_mul_cancel_left₀ hc0]
  simp_rw [hform_L, hform_full]
  refine tendsto_const_nhds.mul ?_
  simp only [circleIntegral, smul_eq_mul]
  let F : ℕ → ℝ → ℂ := fun L θ ↦
    deriv (circleMap z r) θ * ((1 / (circleMap z r θ - z) ^ (ℓ + 1)) *
      expectedFiniteGreen G hd origin lam μ L (circleMap z r θ))
  have hcont_L : ∀ L : ℕ, Continuous (F L) := fun L ↦ by
    have hderiv_cont : Continuous (deriv (circleMap z r)) :=
      (contDiff_circleMap z r (n := 1)).continuous_deriv le_rfl
    have hcont_g : Continuous fun θ ↦
        expectedFiniteGreen G hd origin lam μ L (circleMap z r θ) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hmem : circleMap z r θ ∈ {w : ℂ | 0 < w.im} := lt_of_lt_of_le hr (hcircle_im θ)
      have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      exact ((differentiableOn_expectedFiniteGreen G hd origin lam μ L).continuousOn.continuousAt
        (hopen.mem_nhds hmem)).comp (continuous_circleMap z r).continuousAt
    have hne : ∀ θ : ℝ, (circleMap z r θ - z) ^ (ℓ + 1) ≠ 0 := fun θ ↦ by
      refine pow_ne_zero _ ?_
      rw [sub_ne_zero]
      intro h
      have hn := hcircle_sub θ
      rw [h, sub_self, norm_zero] at hn
      linarith
    exact hderiv_cont.mul
      ((continuous_const.div ((continuous_circleMap z r |>.sub continuous_const).pow _) hne).mul
        hcont_g)
  have hbound : ∀ L : ℕ, ∀ θ : ℝ, ‖F L θ‖ ≤ r * (r⁻¹ ^ (ℓ + 1) * r⁻¹) := fun L θ ↦ by
    have hderiv_norm : ‖deriv (circleMap z r) θ‖ = r := by
      rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, circleMap_zero, norm_mul,
        Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hr.le]
    have hinv_norm : ‖1 / (circleMap z r θ - z) ^ (ℓ + 1)‖ = r⁻¹ ^ (ℓ + 1) := by
      rw [one_div, norm_inv, norm_pow, hcircle_sub θ, inv_pow]
    have hg_norm : ‖expectedFiniteGreen G hd origin lam μ L (circleMap z r θ)‖ ≤ r⁻¹ := by
      have him_pos : 0 < (circleMap z r θ).im := lt_of_lt_of_le hr (hcircle_im θ)
      refine (norm_expectedFiniteGreen_le G hd origin lam μ L him_pos.ne').trans ?_
      rw [abs_of_pos him_pos]
      exact inv_anti₀ hr (hcircle_im θ)
    dsimp only [F]
    rw [norm_mul, norm_mul, hderiv_norm, hinv_norm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_norm (by positivity)) hr.le
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ r * (r⁻¹ ^ (ℓ + 1) * r⁻¹))
    (Eventually.of_forall fun L ↦ (hcont_L L).aestronglyMeasurable)
    (Eventually.of_forall fun L ↦ ae_of_all _ fun θ _ ↦ hbound L θ)
    intervalIntegrable_const ?_
  refine ae_of_all _ fun θ _ ↦ ?_
  exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
    (tendsto_expectedFiniteGreen G hd hconn origin lam hsupp (lt_of_lt_of_le hr (hcircle_im θ))))

end VolumeConvergence

end Papers.arxiv_2204_08660

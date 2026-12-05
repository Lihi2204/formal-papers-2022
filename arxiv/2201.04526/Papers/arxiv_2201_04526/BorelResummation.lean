module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2201_04526.FormalPerturbation
public import Papers.arxiv_2201_04526.GevreyResummation
import PaperLib.Analysis.Asymptotics.GevreyBorel.AnalyticBorelTransform
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Uniform Borel Summability and the Nevanlinna--Sokal Resummation Bridge

Formalizes Section 1.2 (Definition 5, , `project.tex:315-347`) and the
Nevanlinna--Sokal Borel resummation bridge (Step 3, `project.tex:715-738`) of
`arXiv:2201.04526v4`:

- `IsUniformlyBorelSummableDir`, `IsUniformlyBorelSummable`,
  `IsLocallyUniformlyBorelSummableDir`, `IsLocallyUniformlyBorelSummable`: parametric uniform
  and locally uniform Borel summability along direction `θ`, with monotonicity and coordinatewise
  characterizations.
- Uniqueness of the analytic continuation of the formal Borel transform on ray tubes,
  `borelResummationDir` / `borelResummation`, Laplace representation (`borelResummationDir_eq`),
  holomorphy (`borelResummationDir_differentiableOn`), and uniform Gevrey-1 expansion
  (`borelResummationDir_hasUniformGevrey1Param`).
- The Step 3 Nevanlinna--Sokal bridge (`isUniformlyBorelSummableDir_of_hasUniformGevrey1Param`,
  `eq_borelResummationDir_of_hasUniformGevrey1Param`, and
  `isLocallyUniformlyBorelSummableDir_of_hasUniformGevrey1Param`).
- Non-vacuity witness `eulerModel_isUniformlyBorelSummable` for `eulerModelSol`.
-/

public section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

open Finset (range sum_congr sum_range_succ)
open Real (exp)

section UniformBorelSummable

/-- Definition 5 (, `project.tex:328-344`): a formal series
`∑ k, ℏ ^ k • c k x` is uniformly Borel summable in direction `θ` on `U` if its formal Borel
transform `∑ n, (t ^ n / n!) • c (n + 1) x` converges uniformly on `U ×ˢ ball 0 r` for some
`r > 0`, admits a holomorphic continuation `φ` to `U ×ˢ rayTube θ ε` (`ε ≥ r`), and satisfies a
uniform exponential estimate `‖φ (x, t)‖ ≤ D * exp (K * ‖t‖)` with `D, K > 0`. -/
def IsUniformlyBorelSummableDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (θ : ℝ) (U : Set ℂ) (c : ℕ → ℂ → E) : Prop :=
  ∃ ε > (0 : ℝ), ∃ D > (0 : ℝ), ∃ K > (0 : ℝ), ∃ φ : ℂ × ℂ → E,
    DifferentiableOn ℂ φ (U ×ˢ rayTube θ ε) ∧
    (∀ x ∈ U, ∀ t ∈ rayTube θ ε, ‖φ (x, t)‖ ≤ D * exp (K * ‖t‖)) ∧
    ∃ r > (0 : ℝ), r ≤ ε ∧
      TendstoUniformlyOn
        (fun N (p : ℂ × ℂ) ↦ ∑ n ∈ range N, (p.2 ^ n / (n.factorial : ℂ)) • c (n + 1) p.1)
        φ atTop (U ×ˢ ball 0 r)

theorem isUniformlyBorelSummableDir_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {θ : ℝ} {U : Set ℂ} {c : ℕ → ℂ → E} :
    IsUniformlyBorelSummableDir θ U c ↔
      ∃ ε > (0 : ℝ), ∃ D > (0 : ℝ), ∃ K > (0 : ℝ), ∃ φ : ℂ × ℂ → E,
        DifferentiableOn ℂ φ (U ×ˢ rayTube θ ε) ∧
        (∀ x ∈ U, ∀ t ∈ rayTube θ ε, ‖φ (x, t)‖ ≤ D * exp (K * ‖t‖)) ∧
        ∃ r > (0 : ℝ), r ≤ ε ∧
          TendstoUniformlyOn
            (fun N (p : ℂ × ℂ) ↦
              ∑ n ∈ range N, (p.2 ^ n / (n.factorial : ℂ)) • c (n + 1) p.1)
            φ atTop (U ×ˢ ball 0 r) :=
  Iff.rfl

theorem IsUniformlyBorelSummableDir.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {θ : ℝ} {U U' : Set ℂ} {c : ℕ → ℂ → E}
    (hc : IsUniformlyBorelSummableDir θ U c) (hU : U' ⊆ U) :
    IsUniformlyBorelSummableDir θ U' c := by
  obtain ⟨ε, hε, D, hD, K, hK, φ, hφ_diff, hφ_exp, r, hr, hrε, hφ_lim⟩ := hc
  exact ⟨ε, hε, D, hD, K, hK, φ, hφ_diff.mono (prod_mono hU Subset.rfl),
    fun x hx t ht ↦ hφ_exp x (hU hx) t ht, r, hr, hrε, hφ_lim.mono (prod_mono hU Subset.rfl)⟩

theorem IsUniformlyBorelSummableDir.pi_coord {N : ℕ} {θ : ℝ} {U : Set ℂ}
    {c : ℕ → ℂ → Fin N → ℂ} (hc : IsUniformlyBorelSummableDir θ U c) (i : Fin N) :
    IsUniformlyBorelSummableDir θ U (fun n x ↦ c n x i) := by
  obtain ⟨ε, hε, D, hD, K, hK, φ, hφ_diff, hφ_exp, r, hr, hrε, hφ_lim⟩ := hc
  refine ⟨ε, hε, D, hD, K, hK, fun p ↦ φ p i, (differentiableOn_pi.mp hφ_diff) i,
    fun x hx t ht ↦ (norm_le_pi_norm (φ (x, t)) i).trans (hφ_exp x hx t ht), r, hr, hrε, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hφ_lim ⊢
  intro δ hδ
  filter_upwards [hφ_lim δ hδ] with M hM p hp
  have hcoord : φ p i - (∑ n ∈ range M, (p.2 ^ n / (n.factorial : ℂ)) • c (n + 1) p.1 i) =
      (φ p - ∑ n ∈ range M, (p.2 ^ n / (n.factorial : ℂ)) • c (n + 1) p.1) i := by
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  rw [dist_eq_norm, hcoord]
  exact (norm_le_pi_norm _ i).trans_lt ((dist_eq_norm (φ p) _) ▸ hM p hp)

theorem isUniformlyBorelSummableDir_pi {N : ℕ} {θ : ℝ} {U : Set ℂ}
    {c : ℕ → ℂ → Fin N → ℂ} :
    IsUniformlyBorelSummableDir θ U c ↔
      ∀ i : Fin N, IsUniformlyBorelSummableDir θ U (fun n x ↦ c n x i) := by
  refine ⟨fun h i ↦ h.pi_coord i, fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, one_pos, 1, one_pos, 1, one_pos, 0, differentiableOn_const 0,
      fun _ _ _ _ ↦ by positivity, 1, one_pos, le_rfl, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    exact Eventually.of_forall fun M p _ ↦ by
      have hz : (∑ n ∈ range M, (p.2 ^ n / (n.factorial : ℂ)) • c (n + 1) p.1) = 0 := by
        ext i; exact Fin.elim0 i
      simpa [hz] using hδ
  · have : NeZero N := ⟨hN.ne'⟩
    choose ε_i hε_i D_i hD_i K_i hK_i φ_i hφ_diff hφ_exp r_i hr_i hrε_i hφ_lim using h
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty ε_i
    let D : ℝ := Finset.univ.sup' Finset.univ_nonempty D_i
    let K : ℝ := Finset.univ.sup' Finset.univ_nonempty K_i
    let r : ℝ := Finset.univ.inf' Finset.univ_nonempty r_i
    have hε : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hε_i i
    have hD : 0 < D := (hD_i 0).trans_le (Finset.le_sup' D_i (Finset.mem_univ 0))
    have hK : 0 < K := (hK_i 0).trans_le (Finset.le_sup' K_i (Finset.mem_univ 0))
    have hr : 0 < r := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr_i i
    have hrε : r ≤ ε := Finset.le_inf' Finset.univ_nonempty ε_i fun i _ ↦
      (Finset.inf'_le r_i (Finset.mem_univ i)).trans (hrε_i i)
    refine ⟨ε, hε, D, hD, K, hK, fun p i ↦ φ_i i p, ?_, ?_, r, hr, hrε, ?_⟩
    · refine differentiableOn_pi.mpr fun i ↦ (hφ_diff i).mono
        (prod_mono Subset.rfl (rayTube_mono (Finset.inf'_le ε_i (Finset.mem_univ i))))
    · intro x hx t ht
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have ht_i : t ∈ rayTube θ (ε_i i) :=
        rayTube_mono (Finset.inf'_le ε_i (Finset.mem_univ i)) ht
      have hDi : D_i i ≤ D := Finset.le_sup' D_i (Finset.mem_univ i)
      have hKi : K_i i ≤ K := Finset.le_sup' K_i (Finset.mem_univ i)
      exact (hφ_exp i x hx t ht_i).trans
        (mul_le_mul hDi (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKi (norm_nonneg t)))
          (Real.exp_pos _).le hD.le)
    · rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      have hM_i : ∀ i : Fin N, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ p ∈ U ×ˢ ball (0 : ℂ) r,
          ‖φ_i i p - ∑ n ∈ range M, (p.2 ^ n / (n.factorial : ℂ)) • c (n + 1) p.1 i‖ < δ := by
        intro i
        obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp (hφ_lim i)) δ hδ)
        refine ⟨M₀, fun M hM p hp ↦ ?_⟩
        have hsub := ball_subset_ball (Finset.inf'_le r_i (Finset.mem_univ i)) hp.2
        exact (dist_eq_norm (φ_i i p) _) ▸ hM₀ M hM p ⟨hp.1, hsub⟩
      choose M_i hM_i using hM_i
      refine eventually_atTop.mpr ⟨Finset.univ.sup' Finset.univ_nonempty M_i, fun M hM p hp ↦ ?_⟩
      rw [dist_eq_norm, pi_norm_lt_iff hδ]
      intro i
      simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply] using
        hM_i i M ((Finset.le_sup' M_i (Finset.mem_univ i)).trans hM) p hp

/-- Definition 5: uniform Borel summability in direction `θ = 0`. -/
def IsUniformlyBorelSummable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set ℂ) (c : ℕ → ℂ → E) : Prop :=
  IsUniformlyBorelSummableDir 0 U c

theorem isUniformlyBorelSummable_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set ℂ} {c : ℕ → ℂ → E} :
    IsUniformlyBorelSummable U c ↔ IsUniformlyBorelSummableDir 0 U c :=
  Iff.rfl

theorem IsUniformlyBorelSummable.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U U' : Set ℂ} {c : ℕ → ℂ → E} (hc : IsUniformlyBorelSummable U c) (hU : U' ⊆ U) :
    IsUniformlyBorelSummable U' c :=
  IsUniformlyBorelSummableDir.mono hc hU

theorem IsUniformlyBorelSummable.pi_coord {N : ℕ} {U : Set ℂ} {c : ℕ → ℂ → Fin N → ℂ}
    (hc : IsUniformlyBorelSummable U c) (i : Fin N) :
    IsUniformlyBorelSummable U (fun n x ↦ c n x i) :=
  IsUniformlyBorelSummableDir.pi_coord hc i

theorem isUniformlyBorelSummable_pi {N : ℕ} {U : Set ℂ} {c : ℕ → ℂ → Fin N → ℂ} :
    IsUniformlyBorelSummable U c ↔
      ∀ i : Fin N, IsUniformlyBorelSummable U (fun n x ↦ c n x i) :=
  isUniformlyBorelSummableDir_pi

/-- Definition 5 (, `project.tex:346-347`): a formal series is locally
uniformly Borel summable in direction `θ` on `U` if it is uniformly Borel summable on every
relatively compact open subset `U₀ ⋐ U`. -/
def IsLocallyUniformlyBorelSummableDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (θ : ℝ) (U : Set ℂ) (c : ℕ → ℂ → E) : Prop :=
  ∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U →
    IsUniformlyBorelSummableDir θ U₀ c

theorem isLocallyUniformlyBorelSummableDir_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {θ : ℝ} {U : Set ℂ} {c : ℕ → ℂ → E} :
    IsLocallyUniformlyBorelSummableDir θ U c ↔
      ∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U →
        IsUniformlyBorelSummableDir θ U₀ c :=
  Iff.rfl

theorem IsUniformlyBorelSummableDir.isLocallyUniformlyBorelSummableDir {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {θ : ℝ} {U : Set ℂ} {c : ℕ → ℂ → E}
    (hc : IsUniformlyBorelSummableDir θ U c) :
    IsLocallyUniformlyBorelSummableDir θ U c :=
  fun _ _ _ hU₀ ↦ hc.mono (subset_closure.trans hU₀)

theorem IsLocallyUniformlyBorelSummableDir.mono {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {θ : ℝ} {U U' : Set ℂ} {c : ℕ → ℂ → E}
    (hc : IsLocallyUniformlyBorelSummableDir θ U c) (hU : U' ⊆ U) :
    IsLocallyUniformlyBorelSummableDir θ U' c :=
  fun U₀ hU₀_open hU₀_cpt hU₀_sub ↦ hc U₀ hU₀_open hU₀_cpt (hU₀_sub.trans hU)

theorem IsLocallyUniformlyBorelSummableDir.pi_coord {N : ℕ} {θ : ℝ} {U : Set ℂ}
    {c : ℕ → ℂ → Fin N → ℂ} (hc : IsLocallyUniformlyBorelSummableDir θ U c) (i : Fin N) :
    IsLocallyUniformlyBorelSummableDir θ U (fun n x ↦ c n x i) :=
  fun U₀ hU₀_open hU₀_cpt hU₀_sub ↦ (hc U₀ hU₀_open hU₀_cpt hU₀_sub).pi_coord i

theorem isLocallyUniformlyBorelSummableDir_pi {N : ℕ} {θ : ℝ} {U : Set ℂ}
    {c : ℕ → ℂ → Fin N → ℂ} :
    IsLocallyUniformlyBorelSummableDir θ U c ↔
      ∀ i : Fin N, IsLocallyUniformlyBorelSummableDir θ U (fun n x ↦ c n x i) :=
  ⟨fun h i ↦ h.pi_coord i, fun h U₀ hU₀_open hU₀_cpt hU₀_sub ↦
    isUniformlyBorelSummableDir_pi.mpr fun i ↦ h i U₀ hU₀_open hU₀_cpt hU₀_sub⟩

/-- Definition 5: local uniform Borel summability in direction `0`. -/
def IsLocallyUniformlyBorelSummable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set ℂ) (c : ℕ → ℂ → E) : Prop :=
  IsLocallyUniformlyBorelSummableDir 0 U c

theorem isLocallyUniformlyBorelSummable_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set ℂ} {c : ℕ → ℂ → E} :
    IsLocallyUniformlyBorelSummable U c ↔ IsLocallyUniformlyBorelSummableDir 0 U c :=
  Iff.rfl

theorem IsUniformlyBorelSummable.isLocallyUniformlyBorelSummable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set ℂ} {c : ℕ → ℂ → E}
    (hc : IsUniformlyBorelSummable U c) : IsLocallyUniformlyBorelSummable U c :=
  IsUniformlyBorelSummableDir.isLocallyUniformlyBorelSummableDir hc

theorem IsLocallyUniformlyBorelSummable.mono {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U U' : Set ℂ} {c : ℕ → ℂ → E}
    (hc : IsLocallyUniformlyBorelSummable U c) (hU : U' ⊆ U) :
    IsLocallyUniformlyBorelSummable U' c :=
  IsLocallyUniformlyBorelSummableDir.mono hc hU

theorem IsLocallyUniformlyBorelSummable.pi_coord {N : ℕ} {U : Set ℂ}
    {c : ℕ → ℂ → Fin N → ℂ} (hc : IsLocallyUniformlyBorelSummable U c) (i : Fin N) :
    IsLocallyUniformlyBorelSummable U (fun n x ↦ c n x i) :=
  IsLocallyUniformlyBorelSummableDir.pi_coord hc i

theorem isLocallyUniformlyBorelSummable_pi {N : ℕ} {U : Set ℂ} {c : ℕ → ℂ → Fin N → ℂ} :
    IsLocallyUniformlyBorelSummable U c ↔
      ∀ i : Fin N, IsLocallyUniformlyBorelSummable U (fun n x ↦ c n x i) :=
  isLocallyUniformlyBorelSummableDir_pi

end UniformBorelSummable

section BorelContinuationAndResummation

private lemma hasSum_of_tendsto_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {r : ℝ} (hr : 0 < r) {d : ℕ → E} {g : ℂ → E}
    (hlim : ∀ t ∈ ball (0 : ℂ) r,
      Tendsto (fun N ↦ ∑ n ∈ range N, (t ^ n / (n.factorial : ℂ)) • d n) atTop (𝓝 (g t))) :
    ∀ t ∈ ball (0 : ℂ) (r / 2),
      HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) • d n) (g t) := by
  let w : ℂ := ((3 * r / 4 : ℝ) : ℂ)
  have hw_pos : 0 < 3 * r / 4 := by positivity
  have hw0 : w ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have hw_norm : ‖w‖ = 3 * r / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
  have hw_mem : w ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right, hw_norm]; linarith
  let a : ℕ → E := fun n ↦ (w ^ n / (n.factorial : ℂ)) • d n
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have h1 := (hlim w hw_mem).comp (tendsto_add_atTop_nat 1)
    have h2 := hlim w hw_mem
    have hdiff := h1.sub h2
    simp only [sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_
    simp [a, sum_range_succ]
  obtain ⟨B, _, ha_bd⟩ := (isBounded_range_of_tendsto _ ha_lim).subset_closedBall_lt 0 0
  have ha_le : ∀ n : ℕ, ‖a n‖ ≤ B := fun n ↦ by
    simpa [mem_closedBall, dist_zero_right] using ha_bd ⟨n, rfl⟩
  intro t ht
  have ht_norm : ‖t‖ < r / 2 := by simpa [mem_ball, dist_zero_right] using ht
  have hq : ‖t / w‖ ≤ 2 / 3 := by
    rw [norm_div, hw_norm, div_le_iff₀ hw_pos]; linarith
  have hsumm_maj : Summable (fun n : ℕ ↦ B * (2 / 3 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left B
  have hsumm : Summable (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) • d n) := by
    refine .of_norm_bounded hsumm_maj fun n ↦ ?_
    have hrew : (t ^ n / (n.factorial : ℂ)) • d n = (t / w) ^ n • a n := by
      dsimp [a]; rw [smul_smul, div_pow, div_mul_div_cancel₀ (pow_ne_zero n hw0)]
    rw [hrew, norm_smul, norm_pow, mul_comm]
    exact mul_le_mul (ha_le n) (pow_le_pow_left₀ (norm_nonneg _) hq n) (by positivity)
      (by linarith [norm_nonneg (a 0), ha_le 0])
  have hlim_t := hlim t (ball_subset_ball (by linarith) ht)
  rw [← tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hlim_t]
  exact hsumm.hasSum

private lemma norm_iteratedDeriv_le_of_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {φ : ℂ → E} {w₀ : ℂ} {r K : ℝ} (hr : 0 < r)
    (hφ : DifferentiableOn ℂ φ (closedBall w₀ r))
    (hb : ∀ w ∈ sphere w₀ r, ‖φ w‖ ≤ K) (n : ℕ) :
    ‖iteratedDeriv n φ w₀‖ ≤ (n.factorial : ℝ) * K / r ^ n := by
  have hcauchy := hφ.circleIntegral_one_div_sub_center_pow_smul hr n
  have hnorm_circ : ‖∮ w in C(w₀, r), (1 / (w - w₀) ^ (n + 1)) • φ w‖ ≤
      2 * Real.pi * r * (K / r ^ (n + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun w hw ↦ ?_
    have hw_norm : ‖w - w₀‖ = r := by simpa [dist_eq_norm] using hw
    rw [norm_smul, one_div, norm_inv, norm_pow, hw_norm, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hb w hw) (by positivity)
  have hnorm_lhs :
      ‖(2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) • iteratedDeriv n φ w₀‖ =
        (2 * Real.pi / (n.factorial : ℝ)) * ‖iteratedDeriv n φ w₀‖ := by
    rw [norm_smul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
  rw [hcauchy, hnorm_lhs] at hnorm_circ
  have hrhs_eq : 2 * Real.pi * r * (K / r ^ (n + 1)) =
      (2 * Real.pi / (n.factorial : ℝ)) * ((n.factorial : ℝ) * K / r ^ n) := by
    rw [pow_succ']
    field_simp [hr.ne', (Nat.cast_pos.mpr n.factorial_pos).ne', Real.two_pi_pos.ne']
  rw [hrhs_eq] at hnorm_circ
  exact le_of_mul_le_mul_left hnorm_circ (by positivity)

private lemma hasSum_deriv_borelSeries_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {d : ℕ → E} {φ : ℂ → E} {ε : ℝ} (hε : 0 < ε)
    (hsum : ∀ ξ ∈ ball (0 : ℂ) ε,
      HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℂ)) • d k) (φ ξ)) :
    ∀ ξ ∈ ball (0 : ℂ) ε,
      HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℂ)) • d (k + 1)) (deriv φ ξ) := by
  intro u hu
  rw [mem_ball, dist_zero_right] at hu
  set r : ℝ := (‖u‖ + ε) / 2
  set r₀ : ℝ := (‖u‖ + r) / 2
  have hur : ‖u‖ < r := by dsimp [r]; linarith
  have hur₀ : ‖u‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀r : r₀ < r := by dsimp [r₀]; linarith
  have hr0 : 0 < r := (norm_nonneg u).trans_lt hur
  have hr₀0 : 0 < r₀ := (norm_nonneg u).trans_lt hur₀
  have hrε : r < ε := by dsimp [r]; linarith
  have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) ε := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hrε
  obtain ⟨C, _, hd_ball⟩ := (isBounded_range_of_tendsto _
    (hsum (r : ℂ) hr_ball).summable.tendsto_atTop_zero).subset_closedBall_lt 0 0
  have hdC : ∀ k : ℕ, ‖((r : ℂ) ^ k / (k.factorial : ℂ)) • d k‖ ≤ C := fun k ↦ by
    simpa [mem_closedBall, dist_zero_right] using hd_ball ⟨k, rfl⟩
  let g : ℕ → ℂ → E := fun n z ↦ (z ^ n / (n.factorial : ℂ)) • d n
  let g' : ℕ → ℂ → E := fun n z ↦
    if n = 0 then 0 else (z ^ (n - 1) / ((n - 1).factorial : ℂ)) • d n
  let bound : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (C / r) * ((n : ℝ) * (r₀ / r) ^ (n - 1))
  have hqr : r₀ / r < 1 := (div_lt_one hr0).mpr hr₀r
  have hnorm_q : ‖r₀ / r‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
  have hbound_sum : Summable bound := by
    rw [← summable_nat_add_iff 1]
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_q
    have h2 := summable_geometric_of_lt_one (by positivity) hqr
    simpa [bound, pow_one, add_mul] using ((h1.add h2).mul_left (C / r))
  have hg : ∀ n y, y ∈ ball (0 : ℂ) r₀ → HasDerivAt (g n) (g' n y) y := by
    intro n y _; cases n with
    | zero => simpa [g, g'] using hasDerivAt_const y (d 0)
    | succ m =>
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      convert (((hasDerivAt_pow (m + 1) y).div_const ((m + 1).factorial : ℂ)).smul_const
        (d (m + 1))) using 1
      simp only [g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
      congr 1; field_simp [hm1, hmfac]
  have hg' : ∀ n y, y ∈ ball (0 : ℂ) r₀ → ‖g' n y‖ ≤ bound n := by
    intro n y hy; rw [mem_ball, dist_zero_right] at hy; cases n with
    | zero => simp [g', bound]
    | succ m =>
      simp only [g', bound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, norm_smul, norm_div, norm_pow, Complex.norm_natCast]
      have hterm := hdC (m + 1)
      rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hr0.le] at hterm
      have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      calc (‖y‖ ^ m / (m.factorial : ℝ)) * ‖d (m + 1)‖
          = (((m + 1 : ℕ) : ℝ) / r) * (‖y‖ / r) ^ m *
              ((r ^ (m + 1) / ((m + 1).factorial : ℝ)) * ‖d (m + 1)‖) := by
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, div_pow]; field_simp [hr0.ne', hmfac]
        _ ≤ (((m + 1 : ℕ) : ℝ) / r) * (r₀ / r) ^ m * C := by gcongr
        _ = (C / r) * (((m + 1 : ℕ) : ℝ) * (r₀ / r) ^ m) := by ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hbound_sum isOpen_ball
    (convex_ball (0 : ℂ) r₀).isPreconnected hg hg' (mem_ball_self hr₀0)
    (hsum 0 (mem_ball_self hε)).summable (by simpa [dist_zero_right] using hur₀)
  have hev : (fun z ↦ ∑' n : ℕ, g n z) =ᶠ[𝓝 u] φ :=
    Eventually.mono (isOpen_ball.mem_nhds (by simpa [dist_zero_right] using hur.trans hrε))
      fun z hz ↦ (hsum z hz).tsum_eq
  have hderiv : deriv φ u = ∑' n : ℕ, g' n u := (hev.hasDerivAt_iff.mp htsum).deriv
  have hs_g' : Summable (fun n : ℕ ↦ g' n u) :=
    .of_norm_bounded hbound_sum fun n ↦ hg' n u (by simpa [dist_zero_right] using hur₀)
  rw [hderiv, hs_g'.tsum_eq_zero_add]
  simp only [g', ↓reduceIte, zero_add, Nat.add_sub_cancel]
  exact ((summable_nat_add_iff 1).mpr hs_g').hasSum

private lemma iteratedDeriv_eq_of_hasSum_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {φ : ℂ → E} {d : ℕ → E} {ε : ℝ} (hε : 0 < ε)
    (hsum : ∀ ξ ∈ ball (0 : ℂ) ε,
      HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℂ)) • d k) (φ ξ)) (k : ℕ) :
    iteratedDeriv k φ 0 = d k := by
  have hall : ∀ m : ℕ, ∀ ξ ∈ ball (0 : ℂ) ε,
      HasSum (fun j : ℕ ↦ (ξ ^ j / (j.factorial : ℂ)) • d (j + m)) (iteratedDeriv m φ ξ) := by
    intro m; induction m with
    | zero => simpa using hsum
    | succ m ih =>
      intro ξ hξ; rw [iteratedDeriv_succ]
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using hasSum_deriv_borelSeries_ball hε ih ξ hξ
  have h0 := (hall k 0 (mem_ball_self hε)).tsum_eq.symm
  rw [h0, tsum_eq_single 0 (fun j hj ↦ by simp [zero_pow hj])]
  simp

/-- Uniqueness of the analytic continuation of the formal Borel transform from sequential
partial-sum limits on a disc around `0`. -/
theorem borelAnalyticContinuation_eqOn_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {θ ε₁ ε₂ r₁ r₂ : ℝ} {U : Set ℂ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {φ₁ φ₂ : ℂ × ℂ → E} {c : ℕ → ℂ → E}
    (hφ₁_diff : DifferentiableOn ℂ φ₁ (U ×ˢ rayTube θ ε₁))
    (hφ₂_diff : DifferentiableOn ℂ φ₂ (U ×ˢ rayTube θ ε₂))
    (hφ₁_lim : ∀ x ∈ U, ∀ t ∈ ball (0 : ℂ) r₁,
      Tendsto (fun N ↦ ∑ n ∈ range N, (t ^ n / (n.factorial : ℂ)) • c (n + 1) x)
        atTop (𝓝 (φ₁ (x, t))))
    (hφ₂_lim : ∀ x ∈ U, ∀ t ∈ ball (0 : ℂ) r₂,
      Tendsto (fun N ↦ ∑ n ∈ range N, (t ^ n / (n.factorial : ℂ)) • c (n + 1) x)
        atTop (𝓝 (φ₂ (x, t)))) :
    ∀ x ∈ U, ∀ t ∈ rayTube θ (min ε₁ ε₂), φ₁ (x, t) = φ₂ (x, t) := by
  intro x hx t ht
  let ε : ℝ := min ε₁ ε₂
  let ρ : ℝ := min ε (min r₁ r₂)
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hρ : 0 < ρ := lt_min hε (lt_min hr₁ hr₂)
  have h1_an : AnalyticOnNhd ℂ (fun z ↦ φ₁ (x, z)) (rayTube θ ε) :=
    (hφ₁_diff.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
      fun _ hz ↦ ⟨hx, rayTube_mono (min_le_left _ _) hz⟩).analyticOnNhd (isOpen_rayTube θ ε)
  have h2_an : AnalyticOnNhd ℂ (fun z ↦ φ₂ (x, z)) (rayTube θ ε) :=
    (hφ₂_diff.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
      fun _ hz ↦ ⟨hx, rayTube_mono (min_le_right _ _) hz⟩).analyticOnNhd (isOpen_rayTube θ ε)
  have hev : (fun z ↦ φ₁ (x, z)) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ φ₂ (x, z)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with z hz
    have hz1 : z ∈ ball (0 : ℂ) r₁ := ball_subset_ball (by grind) hz
    have hz2 : z ∈ ball (0 : ℂ) r₂ := ball_subset_ball (by grind) hz
    exact tendsto_nhds_unique (hφ₁_lim x hx z hz1) (hφ₂_lim x hx z hz2)
  exact h1_an.eqOn_of_preconnected_of_eventuallyEq h2_an
    (isPreconnected_rayTube θ ε) (zero_mem_rayTube hε) hev ht

/-- Uniqueness of the analytic continuation of the formal Borel transform from `HasSum` on
discs around `0`. -/
theorem borelAnalyticContinuation_eqOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {θ ε₁ ε₂ r₁ r₂ : ℝ} {U : Set ℂ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {φ₁ φ₂ : ℂ × ℂ → E} {c : ℕ → ℂ → E}
    (hφ₁_diff : DifferentiableOn ℂ φ₁ (U ×ˢ rayTube θ ε₁))
    (hφ₂_diff : DifferentiableOn ℂ φ₂ (U ×ˢ rayTube θ ε₂))
    (hφ₁_sum : ∀ x ∈ U, ∀ t ∈ ball (0 : ℂ) r₁,
      HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) • c (n + 1) x) (φ₁ (x, t)))
    (hφ₂_sum : ∀ x ∈ U, ∀ t ∈ ball (0 : ℂ) r₂,
      HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) • c (n + 1) x) (φ₂ (x, t))) :
    ∀ x ∈ U, ∀ t ∈ rayTube θ (min ε₁ ε₂), φ₁ (x, t) = φ₂ (x, t) :=
  borelAnalyticContinuation_eqOn_of_tendsto hε₁ hε₂ hr₁ hr₂ hφ₁_diff hφ₂_diff
    (fun x hx t ht ↦ (hφ₁_sum x hx t ht).tendsto_sum_nat)
    (fun x hx t ht ↦ (hφ₂_sum x hx t ht).tendsto_sum_nat)

/-- Any holomorphic continuation on `U ×ˢ rayTube θ ε` satisfying a uniform exponential bound and
representing the formal Borel transform pointwise via `HasSum` on `U ×ˢ ball 0 r` yields uniform
Borel summability (`IsUniformlyBorelSummableDir θ U c`). -/
theorem isUniformlyBorelSummableDir_of_hasSum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {θ ε D K r : ℝ} {U : Set ℂ}
    (hε : 0 < ε) (hr : 0 < r) {φ : ℂ × ℂ → E} {c : ℕ → ℂ → E}
    (hφ_diff : DifferentiableOn ℂ φ (U ×ˢ rayTube θ ε))
    (hφ_exp : ∀ x ∈ U, ∀ t ∈ rayTube θ ε, ‖φ (x, t)‖ ≤ D * exp (K * ‖t‖))
    (hφ_sum : ∀ x ∈ U, ∀ t ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) • c (n + 1) x) (φ (x, t))) :
    IsUniformlyBorelSummableDir θ U c := by
  let D' : ℝ := max D 1
  let K' : ℝ := max K 1
  let r₀ : ℝ := min (ε / 2) (r / 2)
  let r' : ℝ := r₀ / 2
  have hD' : 0 < D' := lt_of_lt_of_le zero_lt_one (le_max_right D 1)
  have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hr₀ : 0 < r₀ := lt_min (half_pos hε) (half_pos hr)
  have hr₀_lt_ε : r₀ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hr₀_lt_r : r₀ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hr' : 0 < r' := half_pos hr₀
  have hr'_le_ε : r' ≤ ε := (half_lt_self hr₀).le.trans hr₀_lt_ε.le
  have hr'_lt_r : r' < r := (half_lt_self hr₀).trans hr₀_lt_r
  have hφ_exp' : ∀ x ∈ U, ∀ t ∈ rayTube θ ε, ‖φ (x, t)‖ ≤ D' * exp (K' * ‖t‖) :=
    fun x hx t ht ↦ (hφ_exp x hx t ht).trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg t)))
      (Real.exp_pos _).le hD'.le)
  have hcoeff_bd : ∀ x ∈ U, ∀ n : ℕ,
      ‖c (n + 1) x‖ ≤ (n.factorial : ℝ) * (D' * exp (K' * r₀)) / r₀ ^ n := by
    intro x hx n
    let g : ℂ → E := fun t ↦ φ (x, t)
    have hg_diff : DifferentiableOn ℂ g (closedBall 0 r₀) :=
      hφ_diff.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
        fun t ht ↦ ⟨hx, ball_subset_rayTube θ ε (closedBall_subset_ball hr₀_lt_ε ht)⟩
    have hg_sp : ∀ t ∈ sphere (0 : ℂ) r₀, ‖g t‖ ≤ D' * exp (K' * r₀) := by
      intro t ht
      have ht_norm : ‖t‖ = r₀ := by simpa [mem_sphere, dist_zero_right] using ht
      have ht_mem : t ∈ rayTube θ ε :=
        ball_subset_rayTube θ ε (closedBall_subset_ball hr₀_lt_ε (sphere_subset_closedBall ht))
      simpa [g, ht_norm] using hφ_exp' x hx t ht_mem
    have hderiv := norm_iteratedDeriv_le_of_closedBall hr₀ hg_diff hg_sp n
    rwa [iteratedDeriv_eq_of_hasSum_ball hr (hφ_sum x hx) n] at hderiv
  refine ⟨ε, hε, D', hD', K', hK', φ, hφ_diff, hφ_exp', r', hr', hr'_le_ε, ?_⟩
  let u : ℕ → ℝ := fun n ↦ (D' * exp (K' * r₀)) * (1 / 2 : ℝ) ^ n
  have hu : Summable u := (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hlim : TendstoUniformlyOn
      (fun N (p : ℂ × ℂ) ↦ ∑ n ∈ range N, (p.2 ^ n / (n.factorial : ℂ)) • c (n + 1) p.1)
      (fun p : ℂ × ℂ ↦ ∑' n : ℕ, (p.2 ^ n / (n.factorial : ℂ)) • c (n + 1) p.1)
      atTop (U ×ˢ ball 0 r') := by
    refine tendstoUniformlyOn_tsum_nat hu fun n ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_
    have ht_lt : ‖t‖ ≤ r₀ / 2 := (mem_ball_zero_iff.mp ht).le
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
    rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
    calc ‖t‖ ^ n / (n.factorial : ℝ) * ‖c (n + 1) x‖
        ≤ ((r₀ / 2) ^ n / (n.factorial : ℝ)) *
            ((n.factorial : ℝ) * (D' * exp (K' * r₀)) / r₀ ^ n) :=
          mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht_lt n)
            hfac.le) (hcoeff_bd x hx n) (norm_nonneg _) (by positivity)
      _ = u n := by
          dsimp [u]; rw [div_pow, one_div, inv_pow]; field_simp [hfac.ne', hr₀.ne']
  exact hlim.congr_right fun p hp ↦
    (hφ_sum p.1 hp.1 p.2 (ball_subset_ball hr'_lt_r.le hp.2)).tsum_eq

private lemma IsUniformlyBorelSummableDir.exists_phi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {θ : ℝ} {U : Set ℂ} {c : ℕ → ℂ → E}
    (h : IsUniformlyBorelSummableDir θ U c) :
    ∃ φ : ℂ × ℂ → E, ∃ ε > (0 : ℝ), ∃ D > (0 : ℝ), ∃ K > (0 : ℝ),
      DifferentiableOn ℂ φ (U ×ˢ rayTube θ ε) ∧
      (∀ x ∈ U, ∀ t ∈ rayTube θ ε, ‖φ (x, t)‖ ≤ D * exp (K * ‖t‖)) ∧
      ∃ r > (0 : ℝ), r ≤ ε ∧
        TendstoUniformlyOn
          (fun N (p : ℂ × ℂ) ↦ ∑ n ∈ range N, (p.2 ^ n / (n.factorial : ℂ)) • c (n + 1) p.1)
          φ atTop (U ×ˢ ball 0 r) :=
  let ⟨ε, hε, D, hD, K, hK, φ, hφ⟩ := h
  ⟨φ, ε, hε, D, hD, K, hK, hφ⟩

/-- Definition 5 (, `project.tex:339-344`): directional Borel resummation
`s_θ[ĉ](x, ℏ) = c_0(x) + ℒ_θ[φ(x, ·)](ℏ)` when `c` is uniformly Borel summable in direction `θ`
on `U`, and `0` otherwise. -/
noncomputable def borelResummationDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (θ : ℝ) (U : Set ℂ) (c : ℕ → ℂ → E) (x ℏ : ℂ) : E := by
  classical
  exact if h : IsUniformlyBorelSummableDir θ U c then
    c 0 x + laplaceTransformDir θ (fun t ↦ Classical.choose h.exists_phi (x, t)) ℏ
  else 0

/-- Borel resummation in direction `θ = 0`. -/
noncomputable def borelResummation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set ℂ) (c : ℕ → ℂ → E) (x ℏ : ℂ) : E :=
  borelResummationDir 0 U c x ℏ

theorem borelResummation_eq_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set ℂ) (c : ℕ → ℂ → E) (x ℏ : ℂ) :
    borelResummation U c x ℏ = borelResummationDir 0 U c x ℏ := by
  rfl

/-- Evaluation of `borelResummationDir` from any holomorphic witness `φ` satisfying an exponential
bound on `U ×ˢ rayTube θ ε` and representing the formal Borel transform on `U ×ˢ ball 0 r`: the
Laplace integral agrees pointwise for every `x ∈ U` and every `ℏ : ℂ`. -/
theorem borelResummationDir_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {θ ε D K r : ℝ} {U : Set ℂ} (hε : 0 < ε) (hr : 0 < r)
    {φ : ℂ × ℂ → E} {c : ℕ → ℂ → E}
    (hφ_diff : DifferentiableOn ℂ φ (U ×ˢ rayTube θ ε))
    (hφ_exp : ∀ x ∈ U, ∀ t ∈ rayTube θ ε, ‖φ (x, t)‖ ≤ D * exp (K * ‖t‖))
    (hφ_sum : ∀ x ∈ U, ∀ t ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) • c (n + 1) x) (φ (x, t))) :
    ∀ x ∈ U, ∀ ℏ : ℂ,
      borelResummationDir θ U c x ℏ = c 0 x + laplaceTransformDir θ (fun t ↦ φ (x, t)) ℏ := by
  have hsum : IsUniformlyBorelSummableDir θ U c :=
    isUniformlyBorelSummableDir_of_hasSum hε hr hφ_diff hφ_exp hφ_sum
  obtain ⟨ε₀, hε₀, _, _, _, _, hφ₀_diff, _, r₀, hr₀, _, hφ₀_lim⟩ :=
    Classical.choose_spec hsum.exists_phi
  let φ₀ := Classical.choose hsum.exists_phi
  have hφ_eq : ∀ x ∈ U, ∀ t ∈ rayTube θ (min ε₀ ε), φ₀ (x, t) = φ (x, t) :=
    borelAnalyticContinuation_eqOn_of_tendsto hε₀ hε hr₀ hr hφ₀_diff hφ_diff
      (fun x hx t ht ↦ hφ₀_lim.tendsto_at ⟨hx, ht⟩)
      (fun x hx t ht ↦ (hφ_sum x hx t ht).tendsto_sum_nat)
  intro x hx ℏ
  have hdef : borelResummationDir θ U c x ℏ =
      c 0 x + laplaceTransformDir θ (fun t ↦ φ₀ (x, t)) ℏ := by
    classical
    unfold borelResummationDir
    exact dite_eq_left hsum
  rw [hdef]
  congr 1
  simp only [laplaceTransformDir_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_mem : (u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ rayTube θ (min ε₀ ε) :=
    ray_mem_rayTube (lt_min hε₀ hε) hu.le
  rw [hφ_eq x hx _ hu_mem]

theorem borelResummation_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {ε D K r : ℝ} {U : Set ℂ} (hε : 0 < ε) (hr : 0 < r)
    {φ : ℂ × ℂ → E} {c : ℕ → ℂ → E}
    (hφ_diff : DifferentiableOn ℂ φ (U ×ˢ rayTube 0 ε))
    (hφ_exp : ∀ x ∈ U, ∀ t ∈ rayTube 0 ε, ‖φ (x, t)‖ ≤ D * exp (K * ‖t‖))
    (hφ_sum : ∀ x ∈ U, ∀ t ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) • c (n + 1) x) (φ (x, t))) :
    ∀ x ∈ U, ∀ ℏ : ℂ,
      borelResummation U c x ℏ = c 0 x + laplaceTransformDir 0 (fun t ↦ φ (x, t)) ℏ :=
  borelResummationDir_eq hε hr hφ_diff hφ_exp hφ_sum

/-- Holomorphy of `borelResummationDir θ U c` on `U ×ˢ borelDisc θ R` when `K ≤ 1 / R` and
`c 0` is holomorphic on `U`. -/
theorem borelResummationDir_differentiableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {θ R ε D K r : ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hε : 0 < ε) (hr : 0 < r) (hKR : K ≤ 1 / R)
    {φ : ℂ × ℂ → E} {c : ℕ → ℂ → E}
    (hc0_diff : DifferentiableOn ℂ (c 0) U)
    (hφ_diff : DifferentiableOn ℂ φ (U ×ˢ rayTube θ ε))
    (hφ_exp : ∀ x ∈ U, ∀ t ∈ rayTube θ ε, ‖φ (x, t)‖ ≤ D * exp (K * ‖t‖))
    (hφ_sum : ∀ x ∈ U, ∀ t ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) • c (n + 1) x) (φ (x, t))) :
    DifferentiableOn ℂ (Function.uncurry (borelResummationDir θ U c)) (U ×ˢ borelDisc θ R) := by
  have hlap_diff : DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ c 0 p.1 + laplaceTransformDir θ (fun t ↦ φ (p.1, t)) p.2)
      (U ×ˢ borelDisc θ R) := by
    refine (hc0_diff.comp differentiableOn_fst fun _ hp ↦ (mem_prod.mp hp).1).add
      (differentiableOn_laplaceTransformDir_prod (M := D) hU hε hKR hφ_diff fun x hx t ht ↦ ?_)
    have ht_mem : (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ rayTube θ ε :=
      ray_mem_rayTube hε ht
    have ht_norm : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp_ofReal_mul_I,
        mul_one]
    have hbd := hφ_exp x hx _ ht_mem
    rwa [ht_norm] at hbd
  refine hlap_diff.congr fun p hp ↦ ?_
  exact borelResummationDir_eq hε hr hφ_diff hφ_exp hφ_sum p.1 hp.1 p.2

/-- Uniform Gevrey-$1$ asymptotic expansion of `borelResummationDir θ U c` on `U ×ˢ borelDisc θ R`
whenever `0 < R`, `K < 1 / R`, and `c 0` is bounded on `U`. -/
theorem borelResummationDir_hasUniformGevrey1Param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {θ R ε D K r B₀ : ℝ} {U : Set ℂ}
    (hR : 0 < R) (hε : 0 < ε) (hr : 0 < r) (hKR : K < 1 / R)
    {φ : ℂ × ℂ → E} {c : ℕ → ℂ → E}
    (hc0_bd : ∀ x ∈ U, ‖c 0 x‖ ≤ B₀)
    (hφ_diff : DifferentiableOn ℂ φ (U ×ˢ rayTube θ ε))
    (hφ_exp : ∀ x ∈ U, ∀ t ∈ rayTube θ ε, ‖φ (x, t)‖ ≤ D * exp (K * ‖t‖))
    (hφ_sum : ∀ x ∈ U, ∀ t ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) • c (n + 1) x) (φ (x, t))) :
    HasUniformGevrey1Param U (borelDisc θ R) (borelResummationDir θ U c) c := by
  let ε' : ℝ := min ε r
  have hε' : 0 < ε' := lt_min hε hr
  have hgev := hasUniformGevrey1Param_laplaceTransformDir (θ := θ) (ε := ε') (M₀ := D) (L := K)
    (R := R) (B₀ := B₀) hε' hR hKR (φ := fun x t ↦ φ (x, t)) (c := c)
    (fun x hx ↦ hφ_diff.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
      fun _ ht ↦ ⟨hx, rayTube_mono (min_le_left _ _) ht⟩)
    (fun x hx ξ hξ ↦ hφ_exp x hx ξ (rayTube_mono (min_le_left _ _) hξ))
    (fun x hx ξ hξ ↦ hφ_sum x hx ξ (ball_subset_ball (min_le_right _ _) hξ))
    hc0_bd
  obtain ⟨C_g, hC_g, M_g, hM_g, hb_g⟩ := hasUniformGevrey1Param_iff.mp hgev
  refine hasUniformGevrey1Param_iff.mpr ⟨C_g, hC_g, M_g, hM_g, fun n x hx ℏ hℏ ↦ ?_⟩
  rw [borelResummationDir_eq hε hr hφ_diff hφ_exp hφ_sum x hx ℏ]
  exact hb_g n x hx ℏ hℏ

end BorelContinuationAndResummation

section NevanlinnaSokalBridge

private lemma analyticBorelTransform_witness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {θ d C M : ℝ} {U : Set ℂ} (hU : IsOpen U) (hd : 0 < d) (hC : 0 < C)
    (hM : 0 < M) {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf_diff : DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ borelDisc θ d))
    (hf_gev : ∀ n : ℕ, ∀ x ∈ U, ∀ z ∈ borelDisc θ d,
      ‖f x z - ∑ k ∈ range n, z ^ k • c k x‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n) :
    let φ : ℂ × ℂ → E := fun p ↦ analyticBorelTransform θ d (f p.1) (fun k ↦ c k p.1) p.2
    DifferentiableOn ℂ φ (U ×ˢ rayTube θ (1 / (2 * M))) ∧
    (∃ D > (0 : ℝ), ∀ x ∈ U, ∀ ξ ∈ rayTube θ (1 / (2 * M)),
      ‖φ (x, ξ)‖ ≤ D * exp ((2 / d) * ‖ξ‖)) ∧
    (∀ x ∈ U, ∀ ξ ∈ ball (0 : ℂ) (1 / (2 * M)),
      HasSum (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℂ)) • c (n + 1) x) (φ (x, ξ))) ∧
    TendstoUniformlyOn
      (fun N (p : ℂ × ℂ) ↦ ∑ n ∈ range N, (p.2 ^ n / (n.factorial : ℂ)) • c (n + 1) p.1)
      φ atTop (U ×ˢ ball (0 : ℂ) (1 / (4 * M))) := by
  intro φ
  have hφ_diff : DifferentiableOn ℂ φ (U ×ˢ rayTube θ (1 / (2 * M))) :=
    differentiableOn_analyticBorelTransform_param hU hd hC hM hf_diff
      (c := fun x k ↦ c k x) (fun x hx n z hz ↦ hf_gev n x hx z hz)
  have hfx_diff : ∀ x ∈ U, DifferentiableOn ℂ (f x) (borelDisc θ d) := fun x hx ↦
    hf_diff.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
      fun _ hz ↦ ⟨hx, hz⟩
  let a : ℕ → ℝ := fun n ↦
    (2 + M * ((n + 2 : ℕ) : ℝ) * d / 4) * C * M * ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n
  have ha_summ : Summable a := by
    have hpow := fun k : ℕ ↦ summable_pow_mul_geometric_of_norm_lt_one k
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have ha_eq : a = fun n : ℕ ↦
        (2 * C * M + C * M ^ 2 * d / 2) * ((n : ℝ) ^ 0 * (1 / 2 : ℝ) ^ n) +
        (2 * C * M + 3 * C * M ^ 2 * d / 4) * ((n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n) +
        (C * M ^ 2 * d / 4) * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) := by
      ext n; dsimp [a]; push_cast; ring
    rw [ha_eq]
    exact (((hpow 0).mul_left _).add ((hpow 1).mul_left _)).add ((hpow 2).mul_left _)
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by dsimp [a]; positivity
  have hD_pos : 0 < ∑' n : ℕ, a n :=
    ha_summ.tsum_pos ha_nonneg 0 (by dsimp [a]; positivity)
  have hφ_exp : ∀ x ∈ U, ∀ ξ ∈ rayTube θ (1 / (2 * M)),
      ‖φ (x, ξ)‖ ≤ (∑' n : ℕ, a n) * exp ((2 / d) * ‖ξ‖) := by
    intro x hx ξ hξ
    let uθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let uθ_inv : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
    let t₀ : ℝ := max (uθ_inv * ξ).re 0
    have hη : uθ_inv * ξ ∈ rayTube 0 (1 / (2 * M)) := mem_rayTube_rotate_iff.mp hξ
    have hdist : ‖ξ - (t₀ : ℂ) * uθ‖ < 1 / (2 * M) := by
      have h1 : ξ - (t₀ : ℂ) * uθ = uθ * (uθ_inv * ξ - (t₀ : ℂ)) := by
        rw [mul_sub, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul,
          mul_comm (t₀ : ℂ) uθ]
      rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_sub_proj_lt_of_mem_rayTube_zero hη
    have ht₀_le : t₀ ≤ ‖ξ‖ := by
      have hu_norm : ‖uθ_inv‖ = 1 := by
        simpa using Complex.norm_exp_ofReal_mul_I (-θ)
      exact max_le ((Complex.re_le_norm _).trans (by rw [norm_mul, hu_norm, one_mul]))
        (norm_nonneg ξ)
    have hσ : 1 / d < 2 / d := div_lt_div_of_pos_right one_lt_two hd
    have hterm : ∀ n : ℕ,
        ‖((ξ - (t₀ : ℂ) * uθ) ^ n / (n.factorial : ℂ)) •
            borelVerticalDeriv θ (2 / d) (f x) (fun k ↦ c k x) n t₀‖ ≤
          a n * exp ((2 / d) * ‖ξ‖) := by
      intro n
      have hvd := norm_borelVerticalDeriv_le hd hC hM hσ (hfx_diff x hx)
        (fun m z hz ↦ hf_gev m x hx z hz) n t₀
      have hexp_le : exp (t₀ * (2 / d)) ≤ exp ((2 / d) * ‖ξ‖) :=
        Real.exp_le_exp.mpr (by rw [mul_comm t₀]; gcongr)
      have hone_exp : 1 ≤ exp ((2 / d) * ‖ξ‖) := Real.one_le_exp (by positivity)
      have hfac_bound : 2 + M * exp (t₀ * (2 / d)) * ((n + 2 : ℕ) : ℝ) / (2 * (2 / d)) ≤
          (2 + M * ((n + 2 : ℕ) : ℝ) * d / 4) * exp ((2 / d) * ‖ξ‖) := by
        have hdiv : M * exp (t₀ * (2 / d)) * ((n + 2 : ℕ) : ℝ) / (2 * (2 / d)) =
            (M * ((n + 2 : ℕ) : ℝ) * d / 4) * exp (t₀ * (2 / d)) := by
          field_simp [hd.ne']; ring
        rw [hdiv]
        nlinarith [show 0 ≤ M * ((n + 2 : ℕ) : ℝ) * d / 4 by positivity]
      have hpow_le : ‖ξ - (t₀ : ℂ) * uθ‖ ^ n ≤ (1 / (2 * M)) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) hdist.le n
      have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
      rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
      calc ‖ξ - (t₀ : ℂ) * uθ‖ ^ n / (n.factorial : ℝ) *
              ‖borelVerticalDeriv θ (2 / d) (f x) (fun k ↦ c k x) n t₀‖
          ≤ ((1 / (2 * M)) ^ n / (n.factorial : ℝ)) *
              (((2 + M * ((n + 2 : ℕ) : ℝ) * d / 4) * exp ((2 / d) * ‖ξ‖)) *
                C * M ^ (n + 1) * ((n + 1).factorial : ℝ)) := by
            gcongr
            exact hvd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hfac_bound hC.le) (by positivity)) (by positivity))
        _ = a n * exp ((2 / d) * ‖ξ‖) := by
            dsimp [a]
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ M]
            simp only [one_div, inv_pow, mul_pow]
            field_simp [hfac_pos.ne', hM.ne']
    have hsum_rhs : Summable (fun n : ℕ ↦ a n * exp ((2 / d) * ‖ξ‖)) :=
      ha_summ.mul_right _
    have hsum_norm : Summable (fun n : ℕ ↦
        ‖((ξ - (t₀ : ℂ) * uθ) ^ n / (n.factorial : ℂ)) •
          borelVerticalDeriv θ (2 / d) (f x) (fun k ↦ c k x) n t₀‖) :=
      hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    rw [show φ (x, ξ) = analyticBorelTransform θ d (f x) (fun k ↦ c k x) ξ from rfl,
      analyticBorelTransform_apply]
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      ((hsum_norm.tsum_le_tsum hterm hsum_rhs).trans_eq tsum_mul_right)
  have hφ_sum : ∀ x ∈ U, ∀ ξ ∈ ball (0 : ℂ) (1 / (2 * M)),
      HasSum (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℂ)) • c (n + 1) x) (φ (x, ξ)) :=
    fun x hx ξ hξ ↦ hasSum_analyticBorelTransform hd hC hM (hfx_diff x hx)
      (fun m z hz ↦ hf_gev m x hx z hz) hξ
  let u : ℕ → ℝ := fun n ↦ 2 * C * M * ((n + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n
  have hu : Summable u := by
    have hpow := fun k : ℕ ↦ summable_pow_mul_geometric_of_norm_lt_one k
      (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)
    have hu_eq : u = fun n : ℕ ↦
        (2 * C * M) * ((n : ℝ) ^ 1 * (1 / 4 : ℝ) ^ n) +
        (2 * C * M) * ((n : ℝ) ^ 0 * (1 / 4 : ℝ) ^ n) := by
      ext n; dsimp [u]; push_cast; ring
    rw [hu_eq]; exact ((hpow 1).mul_left _).add ((hpow 0).mul_left _)
  have hφ_lim : TendstoUniformlyOn
      (fun N (p : ℂ × ℂ) ↦ ∑ n ∈ range N, (p.2 ^ n / (n.factorial : ℂ)) • c (n + 1) p.1)
      φ atTop (U ×ˢ ball (0 : ℂ) (1 / (4 * M))) := by
    refine (tendstoUniformlyOn_tsum_nat hu fun n ⟨x, ξ⟩ ⟨hx, hξ⟩ ↦ ?_).congr_right fun p hp ↦
      (hφ_sum p.1 hp.1 p.2 (ball_subset_ball (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith) hp.2)).tsum_eq
    have hξ_lt : ‖ξ‖ ≤ 1 / (4 * M) := (mem_ball_zero_iff.mp hξ).le
    have hcn := norm_coeff_le_of_hasUniformGevrey1On_borelDisc hd hC hM
      (fun m z hz ↦ hf_gev m x hx z hz) (n + 1)
    have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
    rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
    calc ‖ξ‖ ^ n / (n.factorial : ℝ) * ‖c (n + 1) x‖
        ≤ ((1 / (4 * M)) ^ n / (n.factorial : ℝ)) *
            (2 * C * M ^ (n + 1) * ((n + 1).factorial : ℝ)) := by gcongr
      _ = u n := by
          dsimp [u]
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ M]
          simp only [one_div, inv_pow, mul_pow]
          field_simp [hfac_pos.ne', hM.ne']
  exact ⟨hφ_diff, ⟨∑' n : ℕ, a n, hD_pos, hφ_exp⟩, hφ_sum, hφ_lim⟩

/-- **Step 3 Nevanlinna--Sokal Bridge** (`project.tex:715-738`): a parametric holomorphic family
on `U ×ˢ borelDisc θ d` (`U` open, `d > 0`) admitting a uniform Gevrey-$1$ asymptotic expansion `c`
on `U ×ˢ borelDisc θ d` is uniformly Borel summable in direction `θ` on `U`. -/
theorem isUniformlyBorelSummableDir_of_hasUniformGevrey1Param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {θ d : ℝ} {U : Set ℂ} (hU : IsOpen U) (hd : 0 < d)
    {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf_diff : DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ borelDisc θ d))
    (hf_gev : HasUniformGevrey1Param U (borelDisc θ d) f c) :
    IsUniformlyBorelSummableDir θ U c := by
  obtain ⟨C, hC, M, hM, hb⟩ := hasUniformGevrey1Param_iff.mp hf_gev
  obtain ⟨hφ_diff, ⟨D, hD, hφ_exp⟩, _, hφ_lim⟩ :=
    analyticBorelTransform_witness hU hd hC hM hf_diff hb
  exact ⟨1 / (2 * M), by positivity, D, hD, max (2 / d) 1, by positivity,
    fun p ↦ analyticBorelTransform θ d (f p.1) (fun k ↦ c k p.1) p.2, hφ_diff,
    fun x hx ξ hξ ↦ (hφ_exp x hx ξ hξ).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) hD.le),
    1 / (4 * M), by positivity,
    by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith, hφ_lim⟩

/-- Equality between a uniformly Gevrey-$1$ family on `U ×ˢ borelDisc θ d` and its directional
Borel resummation on `U ×ˢ borelDisc θ (d / 2)` (`project.tex:729-736`). -/
theorem eq_borelResummationDir_of_hasUniformGevrey1Param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {θ d : ℝ} {U : Set ℂ} (hU : IsOpen U) (hd : 0 < d)
    {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf_diff : DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ borelDisc θ d))
    (hf_gev : HasUniformGevrey1Param U (borelDisc θ d) f c) :
    ∀ x ∈ U, ∀ ℏ ∈ borelDisc θ (d / 2), f x ℏ = borelResummationDir θ U c x ℏ := by
  obtain ⟨C, hC, M, hM, hb⟩ := hasUniformGevrey1Param_iff.mp hf_gev
  obtain ⟨hφ_diff, ⟨D, _, hφ_exp⟩, hφ_sum, _⟩ :=
    analyticBorelTransform_witness hU hd hC hM hf_diff hb
  intro x hx ℏ hℏ
  have hfx_diff : DifferentiableOn ℂ (f x) (borelDisc θ d) :=
    hf_diff.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
      fun _ hz ↦ ⟨hx, hz⟩
  rw [borelResummationDir_eq (by positivity : (0 : ℝ) < 1 / (2 * M))
    (by positivity : (0 : ℝ) < 1 / (2 * M)) hφ_diff hφ_exp hφ_sum x hx ℏ]
  exact eq_add_laplaceTransformDir_analyticBorelTransform hd hC hM hfx_diff
    (fun n z hz ↦ hb n x hx z hz) hℏ

/-- Locally uniform version of the Step 3 Nevanlinna--Sokal bridge (`project.tex:346-347, 715`):
if on every relatively compact open `U₀ ⋐ U`, `f` is holomorphic on `U₀ ×ˢ borelDisc θ d₀` for
some `d₀ > 0` with a uniform Gevrey-$1$ asymptotic expansion `c`, then `c` is locally uniformly
Borel summable in direction `θ` on `U`. -/
theorem isLocallyUniformlyBorelSummableDir_of_hasUniformGevrey1Param {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {θ : ℝ} {U : Set ℂ}
    {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hloc : ∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U →
      ∃ d₀ > (0 : ℝ),
        DifferentiableOn ℂ (Function.uncurry f) (U₀ ×ˢ borelDisc θ d₀) ∧
        HasUniformGevrey1Param U₀ (borelDisc θ d₀) f c) :
    IsLocallyUniformlyBorelSummableDir θ U c := by
  intro U₀ hU₀_open hU₀_cpt hU₀_sub
  obtain ⟨d₀, hd₀, hf_diff, hf_gev⟩ := hloc U₀ hU₀_open hU₀_cpt hU₀_sub
  exact isUniformlyBorelSummableDir_of_hasUniformGevrey1Param hU₀_open hd₀ hf_diff hf_gev

end NevanlinnaSokalBridge

section NonVacuityWitness

/-- Non-vacuity witness for Definition 5: on `U = rayTube 0 (1 / 4)`, the formal Euler model
solution `eulerModelSol` is uniformly Borel summable with Borel continuation
`φ(x, ξ) = -(1 + x + ξ)⁻¹` and resummation `ℒ_0[ξ ↦ -(1 + x + ξ)⁻¹](ℏ)`. -/
theorem eulerModel_isUniformlyBorelSummable :
    IsUniformlyBorelSummable (rayTube 0 (1 / 4)) eulerModelSol ∧
      ∀ x ∈ rayTube 0 (1 / 4), ∀ ℏ : ℂ,
        borelResummation (rayTube 0 (1 / 4)) eulerModelSol x ℏ =
          laplaceTransformDir 0 (fun ξ _ ↦ -(1 + x + ξ)⁻¹) ℏ := by
  let U : Set ℂ := rayTube 0 (1 / 4)
  let φ : ℂ × ℂ → Fin 1 → ℂ := fun p _ ↦ -(1 + p.1 + p.2)⁻¹
  have hre_of_mem : ∀ z ∈ U, -(1 / 4 : ℝ) < z.re := by
    intro z hz
    obtain ⟨t, ht, hlt⟩ := mem_rayTube_iff.mp hz
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hlt
    have habs : |z.re - t| < 1 / 4 := by
      simpa using (Complex.abs_re_le_norm (z - (t : ℂ))).trans_lt hlt
    linarith [(abs_lt.mp habs).1]
  have hsum_re : ∀ x ∈ U, ∀ ξ ∈ U, (1 / 2 : ℝ) < (1 + x + ξ).re := by
    intro x hx ξ hξ
    have hxre := hre_of_mem x hx
    have hξre := hre_of_mem ξ hξ
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hφ_diff : DifferentiableOn ℂ φ (U ×ˢ U) := by
    refine differentiableOn_pi.mpr fun _ ↦ DifferentiableOn.neg ?_
    refine (((differentiableOn_const (1 : ℂ)).add differentiableOn_fst).add
      differentiableOn_snd).inv fun p hp h0 ↦ ?_
    have hgt := hsum_re p.1 hp.1 p.2 hp.2
    change 1 + p.1 + p.2 = 0 at h0
    rw [h0, Complex.zero_re] at hgt
    linarith
  have hφ_exp : ∀ x ∈ U, ∀ ξ ∈ U, ‖φ (x, ξ)‖ ≤ 2 * exp (1 * ‖ξ‖) := by
    intro x hx ξ hξ
    have hnorm : (1 / 2 : ℝ) ≤ ‖1 + x + ξ‖ := (hsum_re x hx ξ hξ).le.trans (Complex.re_le_norm _)
    have hinv : ‖-(1 + x + ξ)⁻¹‖ ≤ 2 := by
      rw [norm_neg, norm_inv]
      exact (inv_anti₀ (by norm_num) hnorm).trans_eq (by norm_num)
    rw [pi_norm_const]
    exact hinv.trans (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by positivity)))
  have hx_norm : ∀ x ∈ U, (3 / 4 : ℝ) ≤ ‖1 + x‖ := by
    intro x hx
    have hre : (3 / 4 : ℝ) < (1 + x).re := by
      simp only [Complex.add_re, Complex.one_re]; linarith [hre_of_mem x hx]
    exact hre.le.trans (Complex.re_le_norm _)
  have hφ_sum : ∀ x ∈ U, ∀ ξ ∈ ball (0 : ℂ) (1 / 4),
      HasSum (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℂ)) • eulerModelSol (n + 1) x) (φ (x, ξ)) := by
    intro x hx ξ hξ
    have hx_ne : 1 + x ≠ 0 :=
      norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (hx_norm x hx))
    have hξ_norm : ‖ξ‖ < 1 / 4 := by simpa [mem_ball, dist_zero_right] using hξ
    have hq_norm : ‖-ξ / (1 + x)‖ < 1 := by
      rw [norm_div, norm_neg, div_lt_one ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (hx_norm x hx))]
      exact hξ_norm.trans_le (by linarith [hx_norm x hx])
    have hgeom := (hasSum_geometric_of_norm_lt_one hq_norm).mul_left (-(1 + x)⁻¹)
    have hval : -(1 + x)⁻¹ * (1 - -ξ / (1 + x))⁻¹ = -(1 + x + ξ)⁻¹ := by
      rw [neg_mul, ← mul_inv, neg_inj, inv_inj]
      field_simp [hx_ne]; ring
    rw [hval] at hgeom
    refine Pi.hasSum.mpr fun _ ↦ hgeom.congr_fun fun n ↦ ?_
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [Pi.smul_apply, smul_eq_mul, eulerModelSol_succ]
    dsimp only
    rw [div_pow (-ξ), neg_pow, pow_succ (-1 : ℂ) n, pow_succ (1 + x) n]
    field_simp [hfac, hx_ne]
    ring
  have hsumm : IsUniformlyBorelSummable U eulerModelSol :=
    isUniformlyBorelSummableDir_of_hasSum (by norm_num) (by norm_num) hφ_diff hφ_exp hφ_sum
  refine ⟨hsumm, fun x hx ℏ ↦ ?_⟩
  rw [borelResummation_eq (by norm_num) (by norm_num) hφ_diff hφ_exp hφ_sum x hx ℏ,
    eulerModelSol_zero]
  rw [show (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 from rfl, zero_add]

end NonVacuityWitness

end Papers.arxiv_2201_04526

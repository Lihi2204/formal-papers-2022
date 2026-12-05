module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gulcin Dinc Yalcin and Refail Kasimbeyli,
   "On radially epidifferentiable functions and regularity conditions in nonconvex optimization",
   arXiv:2209.02118 (v1, 2022-09-05), https://arxiv.org/abs/2209.02118. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.RadialEpiderivative
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Properties of Radial Epiderivatives (`arXiv:2209.02118v1`, Section 3)

Formalization of the general theory in Section 3 of Gulcin Dinc Yalcin
and Refail Kasimbeyli, *On radially epidifferentiable functions and regularity conditions in
nonconvex optimization* (`arXiv:2209.02118v1`,
`gdy_rk_radial_epiderivatives_05_09_2022.tex`), covering lower
semicontinuity of radially epidifferentiable functions, lower Lipschitz characterizations in
general and finite-dimensional spaces, the limit-infimum representation in one dimension and for
Lipschitz functions, and the smooth two-dimensional ridge counterexample. All declarations are
proved under standard Lean axioms.

## Main declarations

- **Lower semicontinuity**:
  `lowerSemicontinuousWithinAt_of_radiallyEpidiff`,
  `lowerSemicontinuousAt_of_isRadiallyEpidifferentiableAt`,
  `lowerSemicontinuousAt_of_radiallyEpidiff`,
  `neg_sqrt_abs_continuousAt_not_radiallyEpidiff`.
- **Lower Lipschitz characterization**:
  `neg_mul_norm_le_radialEpideriv_of_isLowerLipschitzAt`,
  `isRadiallyEpidifferentiableAt_of_isLowerLipschitzAt_ereal`,
  `isLowerLipschitzAt_of_isRadiallyEpidifferentiableAt`,
  `isRadiallyEpidifferentiableAt_iff_isLowerLipschitzAt_ereal`,
  `isLowerLipschitzAt_coe_iff_sub`,
  `isRadiallyEpidifferentiableAt_of_isLowerLipschitzAt`,
  `isRadiallyEpidifferentiableAt_iff_isLowerLipschitzAt`,
  `isRadiallyEpidifferentiableAt_iff_isLowerLipschitzAt_euclidean`.
- **Limit-infimum representation and planar counterexample**:
  `radialEpideriv_le_iInf_liminf`, `radialEpideriv_coe_le_iInf_liminf`,
  `radialEpideriv_eq_iInf_liminf_of_real_ereal`, `radialEpideriv_eq_iInf_liminf_of_real`,
  `radialEpideriv_eq_iInf_liminf_of_lipschitz`, `smoothRidgeFun`, `smoothRidgeFun_def`,
  `smoothRidgeFun_apply`, `contDiff_smoothRidgeFun`, `smoothRidgeFun_ray_zero`,
  `isLowerLipschitzAt_smoothRidgeFun_zero`, `isRadiallyEpidifferentiableAt_smoothRidgeFun_zero`,
  `iInf_liminf_smoothRidgeFun_zero_e0`, `radialEpideriv_smoothRidgeFun_zero_e0`,
  `radialEpideriv_smoothRidgeFun_zero_e0_lt_zero`, `disproof_prop_rews_euclidean_two`.

## Source correspondence

Anchored to `gdy_rk_radial_epiderivatives_05_09_2022.tex`
(`arXiv:2209.02118v1`, Section 3, ):

- Theorem : `lowerSemicontinuousWithinAt_of_radiallyEpidiff`,
  `lowerSemicontinuousAt_of_isRadiallyEpidifferentiableAt`,
  `lowerSemicontinuousAt_of_radiallyEpidiff`.
- Remark following : `neg_sqrt_abs_continuousAt_not_radiallyEpidiff`.
- Proposition  and `\eqref{radepilimdef}`: `radialEpideriv_le_iInf_liminf`,
  `radialEpideriv_coe_le_iInf_liminf`, `radialEpideriv_eq_iInf_liminf_of_real_ereal`,
  `radialEpideriv_eq_iInf_liminf_of_real`, `radialEpideriv_eq_iInf_liminf_of_lipschitz`,
  `smoothRidgeFun`, `disproof_prop_rews_euclidean_two`.
- Theorem  and `\eqref{fislowerlip}`:
  `neg_mul_norm_le_radialEpideriv_of_isLowerLipschitzAt`,
  `isRadiallyEpidifferentiableAt_of_isLowerLipschitzAt_ereal`,
  `isLowerLipschitzAt_of_isRadiallyEpidifferentiableAt`,
  `isRadiallyEpidifferentiableAt_iff_isLowerLipschitzAt_ereal`,
  `isLowerLipschitzAt_coe_iff_sub`,
  `isRadiallyEpidifferentiableAt_of_isLowerLipschitzAt`,
  `isRadiallyEpidifferentiableAt_iff_isLowerLipschitzAt`,
  `isRadiallyEpidifferentiableAt_iff_isLowerLipschitzAt_euclidean`.

## Formalization Notes

Proposition  (`\eqref{radepilimdef}`): The general upper bound
`radialEpideriv f x₀ h ≤ ⨅ t > 0, liminf_{u → h} (f (x₀ + t • u) - f x₀) / t` holds in any real
seminormed space (`radialEpideriv_le_iInf_liminf`, `radialEpideriv_coe_le_iInf_liminf`), and
equality holds in dimension one (`radialEpideriv_eq_iInf_liminf_of_real`) and for globally
Lipschitz functions (`radialEpideriv_eq_iInf_liminf_of_lipschitz`). In dimension `≥ 2`, however,
equality can fail even for smooth functions: on `EuclideanSpace ℝ (Fin 2)`, `smoothRidgeFun` is
smooth and radially epidifferentiable at `0` with radial epiderivative `-1` in direction
`e₀ = (1, 0)`, whereas the right-hand side evaluates to `0` (`disproof_prop_rews_euclidean_two`).
Although the proof of Theorem  in the preprint cites
`\eqref{radepilimdef}`, Theorem  itself holds unconditionally via
direct epigraph and positive-homogeneity estimates.
-/

public section

open Filter Set
open scoped Topology NNReal
open VariationalAnalysis

namespace Papers.arxiv_2209_02118

/-! ### Private Helpers -/

private lemma exists_seq_of_mem_closedRadialCone_epigraph {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x₀ h : E} {y : ℝ}
    (hy : (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)) :
    ∃ (l : ℕ → ℝ) (p : ℕ → E × ℝ), (∀ n, 0 < l n) ∧
      (∀ n, f (p n).1 ≤ ((p n).2 : EReal)) ∧
      Tendsto (fun n ↦ l n • ((p n).1 - x₀)) atTop (𝓝 h) ∧
      Tendsto (fun n ↦ l n * ((p n).2 - (f x₀).toReal)) atTop (𝓝 y) := by
  rw [mem_closedRadialCone_iff_exists_seq] at hy
  rcases hy with ⟨l, p, hl, hp, hlim⟩
  exact ⟨l, p, hl, hp,
    ((continuous_fst.tendsto (h, y)).comp hlim).congr fun _ ↦ rfl,
    ((continuous_snd.tendsto (h, y)).comp hlim).congr fun _ ↦ rfl⟩

private lemma radialEpideriv_eq_bot_of_forall_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → EReal} {x₀ h : E} (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤)
    (hall : ∀ y : ℝ, (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)) :
    radialEpideriv f x₀ h = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  have hle : radialEpideriv f x₀ h ≤ ((y - 1 : ℝ) : EReal) := by
    rw [radialEpideriv_eq_sInf hbot htop]; exact sInf_le ⟨y - 1, rfl, hall (y - 1)⟩
  exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))

/-! ### Lower Semicontinuity -/

section LowerSemicontinuity

/-- If `x₀ ∈ S`, `f` avoids `⊥` on `S`, and the `⊤`-extension of `f` outside `S` is radially
epidifferentiable at `x₀`, then `f` is lower semicontinuous at `x₀` within `S`. -/
theorem lowerSemicontinuousWithinAt_of_radiallyEpidiff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} [DecidablePred (· ∈ S)] {f : E → EReal} {x₀ : E}
    (hx₀ : x₀ ∈ S) (hproper : ∀ x ∈ S, f x ≠ ⊥)
    (hf : IsRadiallyEpidifferentiableAt (fun x ↦ if x ∈ S then f x else ⊤) x₀) :
    LowerSemicontinuousWithinAt f S x₀ := by
  let g : E → EReal := fun x ↦ if x ∈ S then f x else ⊤
  have hg₀ : g x₀ = f x₀ := by simp [g, hx₀]
  have hbot : g x₀ ≠ ⊥ := hf.ne_bot
  have htop : g x₀ ≠ ⊤ := hf.ne_top
  rw [lowerSemicontinuousWithinAt_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨y₀, hy₀_lt, hfreq⟩
  rw [← hg₀] at hy₀_lt
  obtain ⟨α, hy₀α, hαg⟩ := EReal.exists_between_coe_real hy₀_lt
  have hα_lt_toReal : α < (g x₀).toReal := by
    rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hbot]
    exact hαg
  have hex : ∀ n : ℕ, ∃ x ∈ S, ‖x - x₀‖ < 1 / ((n : ℝ) + 1) ^ 2 ∧ f x ≤ (α : EReal) := fun n ↦ by
    have hmem : Metric.ball x₀ (1 / ((n : ℝ) + 1) ^ 2) ∈ 𝓝 x₀ :=
      Metric.ball_mem_nhds x₀ (by positivity)
    obtain ⟨x, hfx, hxS, hxB⟩ :=
      (hfreq.and_eventually
        (Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds hmem))).exists
    exact ⟨x, hxS, by simpa [Metric.mem_ball, dist_eq_norm] using hxB, hfx.trans hy₀α.le⟩
  choose x hxS hx_norm hfx_le using hex
  have hbot_0 : radialEpideriv g x₀ 0 = ⊥ := by
    refine radialEpideriv_eq_bot_of_forall_mem hbot htop fun y ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (-y / ((g x₀).toReal - α))
    rw [mem_closedRadialCone_iff_exists_seq]
    let l : ℕ → ℝ := fun n ↦ (n + N : ℝ) + 1
    let z : ℕ → ℝ := fun n ↦ (g x₀).toReal + y / l n
    refine ⟨l, fun n ↦ (x (n + N), z n), fun n ↦ by positivity, fun n ↦ ?_, ?_⟩
    · rw [mem_epigraph_iff]
      have hfx_ne_bot : f (x (n + N)) ≠ ⊥ := hproper (x (n + N)) (hxS (n + N))
      have hfx_ne_top : f (x (n + N)) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top α) (hfx_le (n + N))
      have hfx_real : (f (x (n + N))).toReal ≤ α := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hfx_ne_top hfx_ne_bot]
        exact hfx_le (n + N)
      have hge : α ≤ z n := by
        have hdiff_pos : 0 < (g x₀).toReal - α := sub_pos.mpr hα_lt_toReal
        have hl_ge : (N : ℝ) + 1 ≤ l n := by dsimp only [l]; linarith
        have hy_bound : -y ≤ l n * ((g x₀).toReal - α) := by
          have h1 : -y / ((g x₀).toReal - α) < l n := hN.trans_le (by linarith)
          exact (div_lt_iff₀ hdiff_pos).mp h1 |>.le
        have hpos_l : 0 < l n := by positivity
        have h2 : -y / l n ≤ (g x₀).toReal - α := by rw [div_le_iff₀ hpos_l]; linarith
        have hneg : -y / l n = -(y / l n) := neg_div _ _
        dsimp only [z]; linarith
      have hgx : g (x (n + N)) = f (x (n + N)) := by simp [g, hxS (n + N)]
      rw [hgx, ← EReal.coe_toReal hfx_ne_top hfx_ne_bot, EReal.coe_le_coe_iff]
      exact hfx_real.trans hge
    · have h1 : Tendsto (fun n : ℕ ↦ l n • (x (n + N) - x₀)) atTop (𝓝 (0 : E)) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat N))
        have hl_pos : 0 < l n := by positivity
        have hl_eq : l n = ((n + N : ℕ) : ℝ) + 1 := by simp [l]
        have hl_ne : l n ≠ 0 := hl_pos.ne'
        rw [norm_smul, Real.norm_of_nonneg hl_pos.le]
        calc l n * ‖x (n + N) - x₀‖ ≤ l n * (1 / ((↑(n + N) : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left (hx_norm (n + N)).le hl_pos.le
          _ = 1 / ((↑(n + N) : ℝ) + 1) := by rw [← hl_eq]; field_simp [hl_ne]
      have h2 : Tendsto (fun n : ℕ ↦ l n * (z n - (g x₀).toReal)) atTop (𝓝 y) := by
        refine tendsto_const_nhds.congr fun n ↦ ?_
        have hl_ne : l n ≠ 0 := by positivity
        dsimp only [z]; field_simp [hl_ne]; ring
      exact (h1.prodMk_nhds h2).congr fun n ↦ by ext <;> simp [smul_eq_mul]
  exact hf.radialEpideriv_ne_bot 0 hbot_0

/-- Every extended-real functional `f : E → EReal` on a real seminormed space that is radially
epidifferentiable at `x₀` is lower semicontinuous at `x₀`. -/
theorem lowerSemicontinuousAt_of_isRadiallyEpidifferentiableAt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x₀ : E}
    (hf : IsRadiallyEpidifferentiableAt f x₀) : LowerSemicontinuousAt f x₀ := by
  classical
  rw [← lowerSemicontinuousWithinAt_univ_iff]
  refine lowerSemicontinuousWithinAt_of_radiallyEpidiff (S := univ) (mem_univ x₀)
    (fun x _ ↦ apply_ne_bot_of_isRadiallyEpidifferentiableAt hf x) ?_
  simpa only [mem_univ, ↓reduceIte] using hf

/-- Every real-valued function `f : E → ℝ` on a real seminormed space whose `EReal` coercion is
radially epidifferentiable at `x₀` is lower semicontinuous at `x₀`. -/
theorem lowerSemicontinuousAt_of_radiallyEpidiff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E}
    (hf : IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀) :
    LowerSemicontinuousAt f x₀ := by
  have hlsc := lowerSemicontinuousAt_of_isRadiallyEpidifferentiableAt hf
  intro y hy
  simpa only [EReal.coe_lt_coe_iff] using hlsc (y : EReal) (EReal.coe_lt_coe_iff.mpr hy)

/-- The function `x ↦ -Real.sqrt |x|` on `ℝ` is continuous at `0` (hence lower semicontinuous at
`0`), whereas its `EReal` coercion is not radially epidifferentiable at `0`. -/
theorem neg_sqrt_abs_continuousAt_not_radiallyEpidiff :
    ContinuousAt (fun x : ℝ ↦ -Real.sqrt |x|) 0 ∧
      ¬ IsRadiallyEpidifferentiableAt (fun x : ℝ ↦ (-Real.sqrt |x| : EReal)) 0 :=
  ⟨(continuous_abs.sqrt.neg).continuousAt,
    not_isRadiallyEpidifferentiableAt_neg_sqrt_abs_zero⟩

end LowerSemicontinuity

/-! ### Lower Lipschitz Characterization -/

section LowerLipschitz

/-- Explicit lower-Lipschitz lower bound on `radialEpideriv`: if `f x₀` is finite and
`(f x₀).toReal - L * ‖x - x₀‖ ≤ f x` for all `x : E`, then
`((-L * ‖h‖ : ℝ) : EReal) ≤ radialEpideriv f x₀ h` for every direction `h : E`. -/
theorem neg_mul_norm_le_radialEpideriv_of_isLowerLipschitzAt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x₀ : E}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) {L : ℝ}
    (hL : ∀ x : E, (((f x₀).toReal - L * ‖x - x₀‖ : ℝ) : EReal) ≤ f x) (h : E) :
    ((-L * ‖h‖ : ℝ) : EReal) ≤ radialEpideriv f x₀ h := by
  rw [radialEpideriv_eq_sInf hbot htop]
  refine le_sInf ?_
  rintro z ⟨y, rfl, hy⟩
  rw [EReal.coe_le_coe_iff]
  obtain ⟨l, p, hl, hp, hp1, hp2⟩ := exists_seq_of_mem_closedRadialCone_epigraph hy
  have hlow : ∀ n : ℕ, -L * ‖l n • ((p n).1 - x₀)‖ ≤ l n * ((p n).2 - (f x₀).toReal) :=
    fun n ↦ by
      have hfn : ((f x₀).toReal - L * ‖(p n).1 - x₀‖ : ℝ) ≤ (p n).2 :=
        EReal.coe_le_coe_iff.mp ((hL (p n).1).trans (hp n))
      rw [norm_smul, Real.norm_of_nonneg (hl n).le]; nlinarith [hl n]
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := -L)).mul hp1.norm) hp2 hlow

/-- If `f : E → EReal` on a real seminormed space is lower Lipschitz at `x₀` and avoids `⊤` on a
neighborhood of `x₀`, then `f` is radially epidifferentiable at `x₀`. -/
theorem isRadiallyEpidifferentiableAt_of_isLowerLipschitzAt_ereal {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x₀ : E}
    (hf : IsLowerLipschitzAt f x₀) (htop : ∀ᶠ x in 𝓝 x₀, f x ≠ ⊤) :
    IsRadiallyEpidifferentiableAt f x₀ := by
  rcases hf with ⟨hbot, htop₀, L, _, hL⟩
  refine ⟨hbot, htop₀, fun h ↦ ⟨?_, ?_⟩⟩
  · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (neg_mul_norm_le_radialEpideriv_of_isLowerLipschitzAt hbot htop₀ hL h)
  · have hlim : Tendsto (fun t : ℝ ↦ x₀ + t • h) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
      have hcont : Continuous (fun t : ℝ ↦ x₀ + t • h) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using hcont.tendsto 0
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hlim.eventually htop)
    let t : ℝ := δ / 2
    have ht : 0 < t := half_pos hδ
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]
      exact half_lt_self hδ
    have ht_ne_top : f (x₀ + t • h) ≠ ⊤ := hball ht_ball
    have ht_ne_bot : f (x₀ + t • h) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hL (x₀ + t • h))
    have hsub := radialEpideriv_le_sub hbot htop₀ ht_ne_bot ht_ne_top
    rw [add_sub_cancel_left, radialEpideriv_smul_of_pos f x₀ h ht] at hsub
    intro htop'
    rw [htop', EReal.coe_mul_top_of_pos ht] at hsub
    exact EReal.coe_ne_top _ (top_le_iff.mp hsub)

/-- In any finite-dimensional real normed space, radial epidifferentiability of `f : E → EReal`
at `x₀` implies lower Lipschitz continuity at `x₀`. -/
theorem isLowerLipschitzAt_of_isRadiallyEpidifferentiableAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {x₀ : E} (hf : IsRadiallyEpidifferentiableAt f x₀) :
    IsLowerLipschitzAt f x₀ := by
  refine ⟨hf.ne_bot, hf.ne_top, ?_⟩
  by_contra hnot
  push Not at hnot
  have hex : ∀ k : ℕ, ∃ x : E,
      f x < (((f x₀).toReal - ((k : ℝ) + 1) * ‖x - x₀‖ : ℝ) : EReal) :=
    fun k ↦ hnot ((k : ℝ) + 1) (by positivity)
  choose x hx using hex
  have hx_ne : ∀ k : ℕ, x k ≠ x₀ := fun k hxk ↦ by
    have hlt := hx k
    rw [hxk, sub_self, norm_zero, mul_zero, sub_zero,
      EReal.coe_toReal hf.ne_top hf.ne_bot] at hlt
    exact lt_irrefl _ hlt
  have hx_norm_pos : ∀ k : ℕ, 0 < ‖x k - x₀‖ :=
    fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne k))
  let u : ℕ → E := fun k ↦ (‖x k - x₀‖)⁻¹ • (x k - x₀)
  have hu_sphere : ∀ k : ℕ, u k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hx_norm_pos k).ne']
  obtain ⟨h, _, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hu_sphere
  have hbot_h : radialEpideriv f x₀ h = ⊥ := by
    refine radialEpideriv_eq_bot_of_forall_mem hf.ne_bot hf.ne_top fun y ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (-y)
    rw [mem_closedRadialCone_iff_exists_seq]
    let l : ℕ → ℝ := fun n ↦ (‖x (φ (n + N)) - x₀‖)⁻¹
    let z : ℕ → ℝ := fun n ↦ (f x₀).toReal + y * ‖x (φ (n + N)) - x₀‖
    refine ⟨l, fun n ↦ (x (φ (n + N)), z n),
      fun n ↦ inv_pos.mpr (hx_norm_pos (φ (n + N))), fun n ↦ ?_, ?_⟩
    · rw [mem_epigraph_iff]
      have hk_le : (N : ℝ) ≤ (φ (n + N) : ℝ) := by
        exact_mod_cast (Nat.le_add_left N n).trans (hφ.id_le (n + N))
      have hmul : -((φ (n + N) : ℝ) + 1) * ‖x (φ (n + N)) - x₀‖ ≤
          y * ‖x (φ (n + N)) - x₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      refine (hx (φ (n + N))).le.trans (EReal.coe_le_coe_iff.mpr ?_)
      dsimp only [z]; linarith
    · have h1 : Tendsto (fun n ↦ l n • (x (φ (n + N)) - x₀)) atTop (𝓝 h) :=
        (hlim.comp (tendsto_add_atTop_nat N)).congr fun _ ↦ rfl
      have h2 : Tendsto (fun n ↦ l n * (z n - (f x₀).toReal)) atTop (𝓝 y) := by
        refine tendsto_const_nhds.congr fun n ↦ ?_
        have hne : ‖x (φ (n + N)) - x₀‖ ≠ 0 := (hx_norm_pos (φ (n + N))).ne'
        dsimp only [l, z]; field_simp [hne]; ring
      exact (h1.prodMk_nhds h2).congr fun _ ↦ by ext <;> rfl
  exact hf.radialEpideriv_ne_bot h hbot_h

/-- In any finite-dimensional real normed space, an extended-real functional `f : E → EReal`
avoiding `⊤` near `x₀` is radially epidifferentiable at `x₀` if and only if it is lower Lipschitz
at `x₀`. -/
theorem isRadiallyEpidifferentiableAt_iff_isLowerLipschitzAt_ereal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {x₀ : E} (htop : ∀ᶠ x in 𝓝 x₀, f x ≠ ⊤) :
    IsRadiallyEpidifferentiableAt f x₀ ↔ IsLowerLipschitzAt f x₀ :=
  ⟨isLowerLipschitzAt_of_isRadiallyEpidifferentiableAt,
    fun hf ↦ isRadiallyEpidifferentiableAt_of_isLowerLipschitzAt_ereal hf htop⟩

/-- Explicit difference characterization of lower Lipschitzness for `f : E → ℝ`: there exists
`L > 0` with `f x - f x₀ ≥ -L * ‖x - x₀‖` for all `x : E`. -/
theorem isLowerLipschitzAt_coe_iff_sub {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {x₀ : E} :
    IsLowerLipschitzAt (fun z ↦ (f z : EReal)) x₀ ↔
      ∃ L : ℝ, 0 < L ∧ ∀ x : E, f x - f x₀ ≥ -L * ‖x - x₀‖ := by
  rw [IsLowerLipschitzAt.coe_iff]
  exact ⟨fun ⟨L, hL, h⟩ ↦ ⟨L, hL, fun x ↦ by linarith [h x]⟩,
    fun ⟨L, hL, h⟩ ↦ ⟨L, hL, fun x ↦ by linarith [h x]⟩⟩

/-- In any real seminormed space, lower Lipschitzness of `f : E → ℝ` at `x₀` implies radial
epidifferentiability at `x₀`. -/
theorem isRadiallyEpidifferentiableAt_of_isLowerLipschitzAt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E}
    (hf : IsLowerLipschitzAt (fun z ↦ (f z : EReal)) x₀) :
    IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀ :=
  isRadiallyEpidifferentiableAt_of_isLowerLipschitzAt_ereal hf
    (Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)

/-- In any finite-dimensional real normed space, `f : E → ℝ` is radially epidifferentiable at
`x₀` if and only if it is lower Lipschitz at `x₀`. -/
theorem isRadiallyEpidifferentiableAt_iff_isLowerLipschitzAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} :
    IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀ ↔
      IsLowerLipschitzAt (fun z ↦ (f z : EReal)) x₀ :=
  isRadiallyEpidifferentiableAt_iff_isLowerLipschitzAt_ereal
    (Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)

/-- On `EuclideanSpace ℝ (Fin n)`, `f` is radially epidifferentiable at `x₀` if and only if `f`
is lower Lipschitz at `x₀`. -/
theorem isRadiallyEpidifferentiableAt_iff_isLowerLipschitzAt_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀ ↔
      IsLowerLipschitzAt (fun z ↦ (f z : EReal)) x₀ :=
  isRadiallyEpidifferentiableAt_iff_isLowerLipschitzAt

end LowerLipschitz

/-! ### Limit-Infimum Representation and Smooth Ridge Counterexample -/

section LimitInfimum

/-- In any real seminormed space, whenever `f x₀ ≠ ⊥` and `f x₀ ≠ ⊤`, `radialEpideriv f x₀ h` is
bounded above by `⨅ t > 0, Filter.liminf (fun u ↦ (f (x₀ + t • u) - f x₀) / t) (𝓝 h)`. -/
theorem radialEpideriv_le_iInf_liminf {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {x₀ : E} (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) (h : E) :
    radialEpideriv f x₀ h ≤
      ⨅ (t : {t : ℝ // 0 < t}),
        Filter.liminf (fun u ↦ (f (x₀ + t.1 • u) - f x₀) / (t.1 : EReal)) (𝓝 h) := by
  refine le_iInf fun ⟨t, ht⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hy_inf, hy_rad⟩ := EReal.exists_between_coe_real hlt
  have hfreq : ∃ᶠ u in 𝓝 h, (f (x₀ + t • u) - f x₀) / (t : EReal) < (y : EReal) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hy_inf
  have hex : ∀ n : ℕ, ∃ u ∈ Metric.ball h (1 / ((n : ℝ) + 1)),
      (f (x₀ + t • u) - f x₀) / (t : EReal) < (y : EReal) := fun n ↦ by
    have hmem : Metric.ball h (1 / ((n : ℝ) + 1)) ∈ 𝓝 h :=
      Metric.ball_mem_nhds h (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    obtain ⟨u, hu_lt, hu_ball⟩ := (hfreq.and_eventually hmem).exists
    exact ⟨u, hu_ball, hu_lt⟩
  choose u hu_ball hu_lt using hex
  have hu_lim : Tendsto u atTop (𝓝 h) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (Metric.mem_ball.mp (hu_ball n)).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem_cone : (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal) := by
    rw [mem_closedRadialCone_iff_exists_seq]
    refine ⟨fun _ ↦ t⁻¹, fun n ↦ (x₀ + t • u n, (f x₀).toReal + t * y),
      fun _ ↦ inv_pos.mpr ht, fun n ↦ ?_, ?_⟩
    · rw [mem_epigraph_iff]
      have hdiv := (EReal.div_lt_iff (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t)).mp (hu_lt n)
      have hsub := (EReal.sub_lt_iff (.inl hbot) (.inl htop)).mp hdiv
      rw [← EReal.coe_toReal htop hbot] at hsub
      have hbound : f (x₀ + t • u n) < (((f x₀).toReal + t * y : ℝ) : EReal) := by
        refine hsub.trans_eq ?_
        rw [← EReal.coe_mul, ← EReal.coe_add]
        congr 1; ring
      exact hbound.le
    · refine ((hu_lim.prodMk_nhds tendsto_const_nhds) :
          Tendsto (fun n ↦ (u n, y)) atTop (𝓝 (h, y))).congr fun n ↦ ?_
      ext
      · simp [smul_smul, inv_mul_cancel₀ ht.ne']
      · change y = t⁻¹ * ((f x₀).toReal + t * y - (f x₀).toReal)
        field_simp [ht.ne']; ring
  exact hy_rad.not_ge ((radialEpideriv_le_iff hbot htop).mpr hmem_cone)

/-- In any real seminormed space, the radial epiderivative of `f : E → ℝ` at `x₀` in direction
`h` is bounded above by the infimum over `t > 0` of
`Filter.liminf (fun u ↦ (((f (x₀ + t • u) - f x₀) / t : ℝ) : EReal)) (𝓝 h)`. -/
theorem radialEpideriv_coe_le_iInf_liminf {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x₀ h : E) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h ≤
      ⨅ (t : {t : ℝ // 0 < t}),
        Filter.liminf (fun u ↦ (((f (x₀ + t.1 • u) - f x₀) / t.1 : ℝ) : EReal)) (𝓝 h) := by
  simpa only [EReal.coe_div, EReal.coe_sub] using
    radialEpideriv_le_iInf_liminf (f := fun z ↦ (f z : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) h

/-- On `ℝ`, whenever `f : ℝ → EReal` is radially epidifferentiable at `x₀`, `radialEpideriv f x₀ h`
equals `⨅ t > 0, Filter.liminf (fun u ↦ (f (x₀ + t • u) - f x₀) / (t : EReal)) (𝓝 h)`. -/
theorem radialEpideriv_eq_iInf_liminf_of_real_ereal {f : ℝ → EReal} {x₀ : ℝ}
    (hf : IsRadiallyEpidifferentiableAt f x₀) (h : ℝ) :
    radialEpideriv f x₀ h =
      ⨅ (t : {t : ℝ // 0 < t}),
        Filter.liminf (fun u ↦ (f (x₀ + t.1 • u) - f x₀) / (t.1 : EReal)) (𝓝 h) := by
  refine le_antisymm (radialEpideriv_le_iInf_liminf hf.ne_bot hf.ne_top h) ?_
  by_cases hh : h = 0
  · subst hh
    rw [radialEpideriv_zero_right_eq_zero hf]
    have hit := iInf_le (fun t : {t : ℝ // 0 < t} ↦
      Filter.liminf (fun u ↦ (f (x₀ + t.1 • u) - f x₀) / (t.1 : EReal)) (𝓝 (0 : ℝ)))
      ⟨1, zero_lt_one⟩
    have hpt : Filter.liminf (fun u ↦ (f (x₀ + (1 : ℝ) • u) - f x₀) / ((1 : ℝ) : EReal))
        (𝓝 (0 : ℝ)) ≤ (f (x₀ + (1 : ℝ) • 0) - f x₀) / ((1 : ℝ) : EReal) :=
      (liminf_le_liminf_of_le (pure_le_nhds 0) (by isBoundedDefault)
        (by isBoundedDefault)).trans_eq (by rw [liminf_pure])
    have hzero : (f (x₀ + (1 : ℝ) • 0) - f x₀) / ((1 : ℝ) : EReal) = 0 := by
      simp [EReal.sub_self hf.ne_top hf.ne_bot]
    exact hit.trans (hpt.trans_eq hzero)
  · rw [radialEpideriv_eq_sInf hf.ne_bot hf.ne_top]
    refine le_sInf ?_
    rintro z ⟨y, rfl, hy⟩
    obtain ⟨l, p, hl, hp, hp1, hp2⟩ := exists_seq_of_mem_closedRadialCone_epigraph hy
    simp only [smul_eq_mul] at hp1
    let r : ℕ → ℝ := fun n ↦ (l n * ((p n).1 - x₀)) / h
    have hr_lim : Tendsto r atTop (𝓝 (1 : ℝ)) := by simpa [div_self hh] using hp1.div_const h
    let a : ℕ → ℝ := fun n ↦ (l n * ((p n).2 - (f x₀).toReal)) / r n
    have ha_lim : Tendsto a atTop (𝓝 y) := by
      have hdiv : Tendsto (fun n ↦ (l n * ((p n).2 - (f x₀).toReal)) / r n) atTop (𝓝 (y / 1)) :=
        hp2.div hr_lim one_ne_zero
      simpa only [div_one] using hdiv
    refine ge_of_tendsto (EReal.tendsto_coe.mpr ha_lim) ?_
    filter_upwards [hr_lim.eventually (Ioi_mem_nhds zero_lt_one)] with n hrn
    let t : ℝ := ((p n).1 - x₀) / h
    have ht_pos : 0 < t := by
      have ht_eq : t = r n / l n := by dsimp only [t, r]; field_simp [(hl n).ne']
      rw [ht_eq]; exact div_pos hrn (hl n)
    have hit := iInf_le (fun s : {s : ℝ // 0 < s} ↦
      Filter.liminf (fun u ↦ (f (x₀ + s.1 • u) - f x₀) / (s.1 : EReal)) (𝓝 h)) ⟨t, ht_pos⟩
    have hpt : Filter.liminf (fun u ↦ (f (x₀ + t • u) - f x₀) / (t : EReal)) (𝓝 h) ≤
        (f (x₀ + t • h) - f x₀) / (t : EReal) :=
      (liminf_le_liminf_of_le (pure_le_nhds h) (by isBoundedDefault)
        (by isBoundedDefault)).trans_eq (by rw [liminf_pure])
    have hx_eq : x₀ + t • h = (p n).1 := by
      dsimp only [t]; rw [smul_eq_mul, div_mul_cancel₀ _ hh]; ring
    have hdiv_le : (f (p n).1 - f x₀) / (t : EReal) ≤ (a n : EReal) := by
      have h1 : (f (p n).1 - f x₀) / (t : EReal) ≤ (((p n).2 : EReal) - f x₀) / (t : EReal) :=
        EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr ht_pos.le)
          (EReal.sub_le_sub (hp n) le_rfl)
      refine h1.trans_eq ?_
      rw [← EReal.coe_toReal hf.ne_top hf.ne_bot, ← EReal.coe_sub, ← EReal.coe_div]
      congr 1; dsimp only [a, t, r]; field_simp [hh, (hl n).ne', hrn.ne']
    exact hit.trans (hpt.trans (by rwa [hx_eq]))

/-- On `ℝ`, whenever `f : ℝ → ℝ` is radially epidifferentiable at `x₀`, `radialEpideriv` equals
`⨅ t > 0, Filter.liminf (fun u ↦ (((f (x₀ + t • u) - f x₀) / t : ℝ) : EReal)) (𝓝 h)`. -/
theorem radialEpideriv_eq_iInf_liminf_of_real {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀) (h : ℝ) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h =
      ⨅ (t : {t : ℝ // 0 < t}),
        Filter.liminf (fun u ↦ (((f (x₀ + t.1 • u) - f x₀) / t.1 : ℝ) : EReal)) (𝓝 h) := by
  simpa only [EReal.coe_div, EReal.coe_sub] using
    radialEpideriv_eq_iInf_liminf_of_real_ereal hf h

/-- For a globally `K`-Lipschitz function `f : E → ℝ` on a real seminormed space, `radialEpideriv`
equals `⨅ t > 0, Filter.liminf (fun u ↦ (((f (x₀ + t • u) - f x₀) / t : ℝ) : EReal)) (𝓝 h)`. -/
theorem radialEpideriv_eq_iInf_liminf_of_lipschitz {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) (x₀ h : E) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h =
      ⨅ (t : {t : ℝ // 0 < t}),
        Filter.liminf (fun u ↦ (((f (x₀ + t.1 • u) - f x₀) / t.1 : ℝ) : EReal)) (𝓝 h) := by
  rw [radialEpideriv_eq_iInf_of_lipschitz hf x₀ h]
  congr 1; ext ⟨t, ht⟩
  have hcont : Continuous fun u : E ↦ (((f (x₀ + t • u) - f x₀) / t : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp
      (((hf.continuous.comp (continuous_const.add (continuous_const.smul continuous_id))).sub
        continuous_const).div_const t)
  exact hcont.continuousAt.tendsto.liminf_eq.symm

/-- Smooth planar ridge function
`p ↦ -((Real.sqrt ((p 0) ^ 2 + 1) - 1) * ((p 1) ^ 2 / (1 + (p 1) ^ 2)))` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def smoothRidgeFun (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -((Real.sqrt ((p 0) ^ 2 + 1) - 1) * ((p 1) ^ 2 / (1 + (p 1) ^ 2)))

/-- Unapplied definitional equation for `smoothRidgeFun`. -/
theorem smoothRidgeFun_def :
    smoothRidgeFun = fun p : EuclideanSpace ℝ (Fin 2) ↦
      -((Real.sqrt ((p 0) ^ 2 + 1) - 1) * ((p 1) ^ 2 / (1 + (p 1) ^ 2))) := by rfl

/-- Pointwise evaluation formula for `smoothRidgeFun`. -/
@[simp, grind =]
theorem smoothRidgeFun_apply (p : EuclideanSpace ℝ (Fin 2)) :
    smoothRidgeFun p =
      -((Real.sqrt ((p 0) ^ 2 + 1) - 1) * ((p 1) ^ 2 / (1 + (p 1) ^ 2))) := by rfl

/-- `smoothRidgeFun` is infinitely differentiable (`ContDiff ℝ (⊤ : ℕ∞)`) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_smoothRidgeFun : ContDiff ℝ (⊤ : ℕ∞) smoothRidgeFun := by
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ((p 0) ^ 2 + 1)) :=
    ((hp0.pow 2).add contDiff_const).sqrt fun p ↦ (by positivity : 0 < (p 0) ^ 2 + 1).ne'
  have hrat : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 1) ^ 2 / (1 + (p 1) ^ 2)) :=
    (hp1.pow 2).div (contDiff_const.add (hp1.pow 2))
      fun p ↦ (by positivity : 0 < 1 + (p 1) ^ 2).ne'
  exact ((hsqrt.sub contDiff_const).mul hrat).neg

/-- `smoothRidgeFun` vanishes identically along the first coordinate axis
`t • EuclideanSpace.single 0 1`. -/
theorem smoothRidgeFun_ray_zero (t : ℝ) :
    smoothRidgeFun (t • EuclideanSpace.single 0 1) = 0 := by
  simp [smoothRidgeFun_apply]

private lemma neg_norm_le_smoothRidgeFun (p : EuclideanSpace ℝ (Fin 2)) :
    -‖p‖ ≤ smoothRidgeFun p := by
  have h2 : Real.sqrt ((p 0) ^ 2 + 1) - 1 ≤ |p 0| := by
    have hsq : (p 0) ^ 2 + 1 ≤ (1 + |p 0|) ^ 2 := by nlinarith [sq_abs (p 0), abs_nonneg (p 0)]
    linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩]
  have h3b : (p 1) ^ 2 / (1 + (p 1) ^ 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [sq_nonneg (p 1)])
  have h4 : (Real.sqrt ((p 0) ^ 2 + 1) - 1) * ((p 1) ^ 2 / (1 + (p 1) ^ 2)) ≤ |p 0| :=
    (mul_le_mul h2 h3b (by positivity) (abs_nonneg _)).trans_eq (mul_one _)
  have h5 : |p 0| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) p 0
  rw [smoothRidgeFun_apply]; linarith

/-- `smoothRidgeFun` is lower Lipschitz at `0` with constant `L = 1`. -/
theorem isLowerLipschitzAt_smoothRidgeFun_zero :
    IsLowerLipschitzAt (fun p ↦ (smoothRidgeFun p : EReal)) 0 := by
  rw [IsLowerLipschitzAt.coe_iff]
  refine ⟨1, zero_lt_one, fun p ↦ ?_⟩
  have h0 : smoothRidgeFun 0 = 0 := by simp [smoothRidgeFun_apply]
  simpa [h0, sub_zero, one_mul] using neg_norm_le_smoothRidgeFun p

/-- `smoothRidgeFun` is radially epidifferentiable at `0`. -/
theorem isRadiallyEpidifferentiableAt_smoothRidgeFun_zero :
    IsRadiallyEpidifferentiableAt (fun p ↦ (smoothRidgeFun p : EReal)) 0 :=
  isRadiallyEpidifferentiableAt_of_isLowerLipschitzAt isLowerLipschitzAt_smoothRidgeFun_zero

/-- The infimum over `t > 0` of the fixed-`t` directional limit-infima of `smoothRidgeFun` at `0`
in direction `EuclideanSpace.single 0 1` equals `0`. -/
theorem iInf_liminf_smoothRidgeFun_zero_e0 :
    (⨅ (t : {t : ℝ // 0 < t}),
      Filter.liminf
        (fun u ↦ (((smoothRidgeFun (0 + t.1 • u) - smoothRidgeFun 0) / t.1 : ℝ) : EReal))
        (𝓝 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))) = 0 := by
  have hterm (t : {t : ℝ // 0 < t}) :
      Filter.liminf
          (fun u ↦
            (((smoothRidgeFun (0 + t.1 • u) - smoothRidgeFun 0) / t.1 : ℝ) : EReal))
          (𝓝 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = 0 := by
    have hadd : Continuous
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)) + t.1 • u) :=
      continuous_const.add (continuous_id.const_smul t.1)
    have hcomp := contDiff_smoothRidgeFun.continuous.comp hadd
    have hcont : Continuous
        (fun u : EuclideanSpace ℝ (Fin 2) ↦
          (((smoothRidgeFun (0 + t.1 • u) - smoothRidgeFun 0) / t.1 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp ((hcomp.sub continuous_const).div_const t.1)
    have hval :
        (((smoothRidgeFun (0 + t.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) -
          smoothRidgeFun 0) / t.1 : ℝ) : EReal) = 0 := by
      simp [smoothRidgeFun_apply]
    have hlim :=
      (hcont.continuousAt (x := EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).tendsto.liminf_eq
    exact hlim.trans hval
  rw [iInf_congr hterm]
  exact iInf_const

/-- Although `smoothRidgeFun` vanishes along the first coordinate axis and has zero fixed-`t`
directional limit-infima there, its radial epiderivative at `0` in direction
`EuclideanSpace.single 0 1` equals `-1`. -/
theorem radialEpideriv_smoothRidgeFun_zero_e0 :
    radialEpideriv (fun p ↦ (smoothRidgeFun p : EReal)) 0
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = (-1 : EReal) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine le_antisymm ?_ ?_
  · rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) from rfl,
      radialEpideriv_le_iff (f := fun p ↦ (smoothRidgeFun p : EReal))
        (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
      EReal.toReal_coe, show smoothRidgeFun 0 = 0 by simp, mem_closedRadialCone_iff_exists_seq]
    let l : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ 2
    let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      (((n : ℝ) + 1) ^ 2) • e₀ + ((n : ℝ) + 1) • e₁
    refine ⟨l, fun n ↦ (p n, smoothRidgeFun (p n)), fun n ↦ by positivity,
      fun n ↦ by simp [mem_epigraph_iff], ?_⟩
    have h1 : Tendsto (fun n : ℕ ↦ l n • (p n - 0)) atTop (𝓝 e₀) := by
      have hstep : Tendsto (fun n : ℕ ↦ e₀ + (1 / ((n : ℝ) + 1)) • e₁) atTop (𝓝 e₀) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • e₁) atTop
            (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
          simpa only [zero_smul] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e₁
        simpa only [add_zero] using tendsto_const_nhds.add h0
      refine hstep.congr fun n ↦ ?_
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [sub_zero, smul_add, smul_smul, smul_smul]
      have ha : (1 / ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1) ^ 2 = 1 := by field_simp [hn]
      have hb : (1 / ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by field_simp [hn]
      rw [ha, hb, one_smul]
    have h2 : Tendsto (fun n : ℕ ↦ l n * (smoothRidgeFun (p n) - 0)) atTop (𝓝 (-1 : ℝ)) := by
      have hp0 : ∀ n : ℕ, (p n) 0 = ((n : ℝ) + 1) ^ 2 := fun n ↦ by
        simp [p, e₀, e₁, PiLp.add_apply, PiLp.smul_apply]
      have hp1 : ∀ n : ℕ, (p n) 1 = (n : ℝ) + 1 := fun n ↦ by
        simp [p, e₀, e₁, PiLp.add_apply, PiLp.smul_apply]
      have hsq_lim :
          Tendsto (fun n : ℕ ↦ l n * (Real.sqrt (((n : ℝ) + 1) ^ 4 + 1) - 1)) atTop (𝓝 1) := by
        have hlow_lim : Tendsto (fun n : ℕ ↦ 1 - (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
          simpa only [zero_pow two_ne_zero, sub_zero] using
            tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
          (fun n ↦ ?_) (fun n ↦ ?_)
        · have hn_sq : ((n : ℝ) + 1) ^ 2 ≤ Real.sqrt (((n : ℝ) + 1) ^ 4 + 1) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ ((n : ℝ) + 1) ^ 2)]
            exact Real.sqrt_le_sqrt (by ring_nf; linarith)
          have hsub : ((n : ℝ) + 1) ^ 2 - 1 ≤ Real.sqrt (((n : ℝ) + 1) ^ 4 + 1) - 1 := by linarith
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hsub (by positivity))
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          dsimp only [l]; field_simp [hne]; ring_nf; rfl
        · have hsqrt_le : Real.sqrt (((n : ℝ) + 1) ^ 4 + 1) ≤ ((n : ℝ) + 1) ^ 2 + 1 := by
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            have hpow : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
            nlinarith [show (((n : ℝ) + 1) ^ 2) ^ 2 = ((n : ℝ) + 1) ^ 4 by ring]
          have hsub : Real.sqrt (((n : ℝ) + 1) ^ 4 + 1) - 1 ≤ ((n : ℝ) + 1) ^ 2 := by linarith
          refine (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq ?_
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          dsimp only [l]; field_simp [hne]
      have hrat_lim :
          Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / (1 + ((n : ℝ) + 1) ^ 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ 1 / (1 + ((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
          have hpow : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
            simpa only [zero_pow two_ne_zero] using
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
          refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hpow
          rw [one_div_pow]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / (1 + ((n : ℝ) + 1) ^ 2)) atTop (𝓝 1) := by
          simpa only [sub_zero] using tendsto_const_nhds.sub h0
        refine hsub.congr fun n ↦ ?_
        have hpos : 1 + ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        field_simp [hpos]; ring
      have hprod := (hsq_lim.mul hrat_lim).neg
      rw [mul_one] at hprod
      refine hprod.congr fun n ↦ ?_
      rw [sub_zero, smoothRidgeFun_apply, hp0 n, hp1 n]; ring_nf
    exact (h1.prodMk_nhds h2).congr fun _ ↦ rfl
  · have hL1 : ∀ p : EuclideanSpace ℝ (Fin 2),
        (((((fun p ↦ (smoothRidgeFun p : EReal)) 0).toReal - 1 * ‖p - 0‖ : ℝ) : EReal)) ≤
          (smoothRidgeFun p : EReal) := fun p ↦ by
      have h0 : smoothRidgeFun 0 = 0 := by simp [smoothRidgeFun_apply]
      rw [EReal.toReal_coe, h0, zero_sub, one_mul, sub_zero, EReal.coe_le_coe_iff]
      exact neg_norm_le_smoothRidgeFun p
    have hbound := neg_mul_norm_le_radialEpideriv_of_isLowerLipschitzAt
      (f := fun p ↦ (smoothRidgeFun p : EReal)) (x₀ := 0)
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hL1 e₀
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    simpa [he₀_norm] using hbound

/-- The radial epiderivative of `smoothRidgeFun` at `0` in direction `EuclideanSpace.single 0 1`
is strictly negative (`-1 < 0`). -/
theorem radialEpideriv_smoothRidgeFun_zero_e0_lt_zero :
    radialEpideriv (fun p ↦ (smoothRidgeFun p : EReal)) 0
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) < 0 := by
  rw [radialEpideriv_smoothRidgeFun_zero_e0]
  exact EReal.coe_neg'.mpr (by norm_num)

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` separating `radialEpideriv` from the infimum of
fixed-`t` directional limit-infimum difference quotients: `smoothRidgeFun` is infinitely
differentiable (`ContDiff ℝ (⊤ : ℕ∞)`) and radially epidifferentiable at `0`, yet its radial
epiderivative at `0` along `EuclideanSpace.single 0 1` equals `-1` whereas the `⨅ t > 0, liminf`
expression equals `0`. -/
theorem disproof_prop_rews_euclidean_two :
    ContDiff ℝ (⊤ : ℕ∞) smoothRidgeFun ∧
      IsRadiallyEpidifferentiableAt (fun p ↦ (smoothRidgeFun p : EReal)) 0 ∧
      radialEpideriv (fun p ↦ (smoothRidgeFun p : EReal)) 0
        (EuclideanSpace.single 0 1) = (-1 : EReal) ∧
      (⨅ (t : {t : ℝ // 0 < t}),
        Filter.liminf
          (fun u ↦ (((smoothRidgeFun (0 + t.1 • u) - smoothRidgeFun 0) / t.1 : ℝ) : EReal))
          (𝓝 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))) = (0 : EReal) ∧
      radialEpideriv (fun p ↦ (smoothRidgeFun p : EReal)) 0
        (EuclideanSpace.single 0 1) ≠
        ⨅ (t : {t : ℝ // 0 < t}),
          Filter.liminf
            (fun u ↦ (((smoothRidgeFun (0 + t.1 • u) - smoothRidgeFun 0) / t.1 : ℝ) : EReal))
            (𝓝 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  refine ⟨contDiff_smoothRidgeFun, isRadiallyEpidifferentiableAt_smoothRidgeFun_zero,
    radialEpideriv_smoothRidgeFun_zero_e0, iInf_liminf_smoothRidgeFun_zero_e0, ?_⟩
  rw [radialEpideriv_smoothRidgeFun_zero_e0, iInf_liminf_smoothRidgeFun_zero_e0]
  exact (EReal.coe_lt_coe_iff.mpr (by norm_num)).ne

end LimitInfimum

end Papers.arxiv_2209_02118

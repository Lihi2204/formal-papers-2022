module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dina A. Grechko, Vladimir N. Belykh, Nikita
   V. Barabash, "Existence of an attractor and Horseshoe in multidimensional H\'{e}non map",
   arXiv:2212.06672, https://arxiv.org/abs/2212.06672. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06672.Attractors
public import Papers.arxiv_2212_06672.Horseshoe
public import Papers.arxiv_2212_06672.CharacteristicMultipliers

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Non-Vacuity Witnesses and Source Discrepancy Counterexamples (`arXiv:2212.06672`)

This module provides two complementary verification suites for the formalization of
Grechko–Belykh–Barabash (`arXiv:2212.06672`) under standard Lean axioms:

1. **Joint intended-domain non-vacuity witnesses** on concrete 3-D ($n = 2$) Hénon-like maps,
   verifying that all standing and local hypotheses of the trapping-box theorems, quadratic and
   cubic attractor theorems, Smale horseshoe theorem, and characteristic-polynomial / multiplier
   theorems are simultaneously inhabited by non-degenerate objects.
2. **Compiling counterexamples** for `README.md#formalization-notes` on genuine `henonMap` instances
   satisfying every
   standing and local hypothesis of the corresponding compiled statements in
   `ms.tex`:
   - Strict inequalities in Corollary 1 fail at $y = 0$.
   - The attractor in Theorem 1 under non-strict trapping
     inequalities need not lie in the open box $D_\alpha$: the boundary fixed point can belong to
     the closed-box attractor while $\bigcap_{k \ge 0} T^k(D_\alpha) = \emptyset$.
   - Theorem 2 omits $|b| < 1 - a$; without it,
     $0 < \mu < 2(1 - |b|/(1 - a))^2$ and $|b| < 1$ remain jointly satisfiable while giving
     $\alpha < 0$, $\gamma < 0$, and an empty domain.
   - Even with $|b| < 1 - a$, Theorem 2's open box $D$ can contain a boundary period-2 orbit on
     $\partial D$ belonging to the closed-box trapping attractor, so the attractor need not be a
     subset of the open box $D$.
   - At $b = 0$ and even $n$ (e.g. $n = 2$), $\Delta_{n+1}(s) = (-1)^{n+1} s^n (s - f'_x)$ differs
     by a factor of $(-1)^{n+1} = -1$ from $s^n(s - f'_x)$.

## Main declarations

- `Papers.arxiv_2212_06672.witness_lemma_1_and_lemma_2_3d`
- `Papers.arxiv_2212_06672.witness_theorem_2_quadratic_3d`
- `Papers.arxiv_2212_06672.witness_theorem_3_cubic_3d`
- `Papers.arxiv_2212_06672.witness_theorem_4_horseshoe_3d`
- `Papers.arxiv_2212_06672.witness_characteristic_multipliers_3d`
- `Papers.arxiv_2212_06672.erratum_corollary_1_counterexample`
- `Papers.arxiv_2212_06672.erratum_theorem_1_boundary_attractor_counterexample`
- `Papers.arxiv_2212_06672.erratum_theorem_2_missing_bound_counterexample`
- `Papers.arxiv_2212_06672.erratum_theorem_2_boundary_period2_counterexample`
- `Papers.arxiv_2212_06672.erratum_charpoly_b_zero_sign_counterexample`

## Source correspondence

Corresponds to `ms.tex` Sections 2–6:
`\label{lem:lemma_1}`, and `\label{theorem_b_small}`.

## Formalization Notes

Provides the compiling counterexamples backing `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2212_06672

open Filter Set TopologicalSpace
open scoped Topology

/-! ### Joint intended-domain non-vacuity witnesses (3-D Hénon maps, $n = 2$) -/

section NonVacuityWitnesses

/-- Non-degenerate 3-D ($n = 2$) joint witness for the strip-trapping, comparison-bound,
trapping-box attractor, and strict-clearance interval-lifting theorems at $f(x) = x / 4$,
$b = 1 / 4$, $a_0 = 1 / 4$, $a_{\mathrm{bd}} = 1 / 2$, and $(\alpha^-, \alpha^+) = (-1, 1)$. -/
theorem witness_lemma_1_and_lemma_2_3d :
    let f : ℝ → ℝ := fun x ↦ x / 4
    let b : ℝ := 1 / 4
    let a : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let aBound : ℝ := 1 / 2
    let αm : ℝ := -1
    let αp : ℝ := 1
    let γ := gammaVal (alphaMax αm αp) b aBound
    let T := henonMap 2 f b a
    let D := domainAlpha 2 αm αp γ
    let K := closedDomainAlpha 2 αm αp γ
    let A := trappingAttractor T K
    |b| < 1 ∧ (∀ i : Fin 1, |a i| < aBound) ∧ 0 ≤ aBound ∧ aBound < 1 ∧
      b ≠ 0 ∧ αm < αp ∧ Continuous f ∧
      γ = 1 / 2 ∧ D.Nonempty ∧
      sInf (f '' domainX αm αp) = -1 / 4 ∧ sSup (f '' domainX αm αp) = 1 / 4 ∧
      (∀ x ∈ domainX αm αp, αm + γ ≤ f x ∧ f x ≤ αp - γ) ∧
      αm + γ < sInf (f '' domainX αm αp) ∧
      sSup (f '' domainX αm αp) + γ < αp ∧
      MapsTo T D (domainStrip 2 γ) ∧
      (∀ p ∈ D, f p.1 - Dynamics.l1Norm p.2 ≤ (T p).1 ∧
        (T p).1 ≤ f p.1 + Dynamics.l1Norm p.2 ∧
        Dynamics.l1Norm p.2 < γ ∧ Dynamics.l1Norm (T p).2 < γ) ∧
      (∀ p ∈ D, auxMinus f γ p.1 < (T p).1 ∧ (T p).1 < auxPlus f γ p.1 ∧
        (T p).2 ∈ domainY 2 γ) ∧
      MapsTo T D D ∧ MapsTo T K K ∧ MapsTo (T^[2]) K D ∧
      IsCompact A ∧ A.Nonempty ∧ A ⊆ D ∧ T '' A = A ∧
      Tendsto (fun m ↦ Metric.hausdorffDist (T^[m] '' K) A) atTop (𝓝 0) ∧
      ∀ p ∈ K, Tendsto (fun m ↦ Metric.infDist (T^[m] p) A) atTop (𝓝 0) := by
  intro f b a aBound αm αp γ T D K A
  have ha : ∀ i : Fin 1, |a i| < aBound := fun _ ↦ by norm_num
  have ha_nn : 0 ≤ aBound := by norm_num
  have ha1 : aBound < 1 := by norm_num
  have hb : b ≠ 0 := by norm_num
  have hα : αm < αp := by norm_num
  have hf_cont : Continuous f := by fun_prop
  have hγ : γ = 1 / 2 := by
    rw [show γ = gammaVal (alphaMax αm αp) b aBound from rfl, gammaVal_def, alphaMax_def]
    dsimp only [αm, αp, b, aBound]
    norm_num
  have hD_ne : D.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    rw [mem_domainAlpha_iff, hγ]
    norm_num
  have himg : f '' domainX αm αp = Set.Ioo (-1 / 4 : ℝ) (1 / 4) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨by dsimp only [f]; linarith, by dsimp only [f]; linarith⟩
    · rintro ⟨hy1, hy2⟩
      exact ⟨4 * y, ⟨by linarith, by linarith⟩, by dsimp only [f]; ring⟩
  have hsInf : sInf (f '' domainX αm αp) = -1 / 4 := by
    rw [himg]
    have hne : (Set.Ioo (-1 / 4 : ℝ) (1 / 4)).Nonempty := ⟨0, by norm_num⟩
    have hbd : BddBelow (Set.Ioo (-1 / 4 : ℝ) (1 / 4)) := ⟨-1 / 4, fun _ hx ↦ hx.1.le⟩
    refine le_antisymm ?_ (le_csInf hne fun _ hx ↦ hx.1.le)
    by_contra hlt
    push Not at hlt
    let w : ℝ := (-1 / 4 + min (sInf (Set.Ioo (-1 / 4 : ℝ) (1 / 4))) (1 / 4)) / 2
    have hw_mem : w ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) := by
      have hmin_gt : -1 / 4 < min (sInf (Set.Ioo (-1 / 4 : ℝ) (1 / 4))) (1 / 4) :=
        lt_min hlt (by norm_num)
      have hmin_le : min (sInf (Set.Ioo (-1 / 4 : ℝ) (1 / 4))) (1 / 4) ≤ 1 / 4 := min_le_right _ _
      dsimp only [w]
      exact ⟨by linarith, by linarith⟩
    have hw_lt : w < sInf (Set.Ioo (-1 / 4 : ℝ) (1 / 4)) := by
      have hmin_le : min (sInf (Set.Ioo (-1 / 4 : ℝ) (1 / 4))) (1 / 4) ≤
          sInf (Set.Ioo (-1 / 4 : ℝ) (1 / 4)) := min_le_left _ _
      dsimp only [w]
      linarith
    exact hw_lt.not_ge (csInf_le hbd hw_mem)
  have hsSup : sSup (f '' domainX αm αp) = 1 / 4 := by
    rw [himg]
    have hne : (Set.Ioo (-1 / 4 : ℝ) (1 / 4)).Nonempty := ⟨0, by norm_num⟩
    have hba : BddAbove (Set.Ioo (-1 / 4 : ℝ) (1 / 4)) := ⟨1 / 4, fun _ hx ↦ hx.2.le⟩
    refine le_antisymm (csSup_le hne fun _ hx ↦ hx.2.le) ?_
    by_contra hlt
    push Not at hlt
    let w : ℝ := (max (sSup (Set.Ioo (-1 / 4 : ℝ) (1 / 4))) (-1 / 4) + 1 / 4) / 2
    have hw_mem : w ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) := by
      have hmax_lt : max (sSup (Set.Ioo (-1 / 4 : ℝ) (1 / 4))) (-1 / 4) < 1 / 4 :=
        max_lt hlt (by norm_num)
      have hmax_ge : -1 / 4 ≤ max (sSup (Set.Ioo (-1 / 4 : ℝ) (1 / 4))) (-1 / 4) :=
        le_max_right _ _
      dsimp only [w]
      exact ⟨by linarith, by linarith⟩
    have hw_gt : sSup (Set.Ioo (-1 / 4 : ℝ) (1 / 4)) < w := by
      have hmax_ge : sSup (Set.Ioo (-1 / 4 : ℝ) (1 / 4)) ≤
          max (sSup (Set.Ioo (-1 / 4 : ℝ) (1 / 4))) (-1 / 4) := le_max_left _ _
      dsimp only [w]
      linarith
    exact hw_gt.not_ge (le_csSup hba hw_mem)
  have htrap : ∀ x ∈ domainX αm αp, αm + γ ≤ f x ∧ f x ≤ αp - γ := by
    intro x hx
    rw [hγ]
    dsimp only [f, αm, αp]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlow : αm + γ < sInf (f '' domainX αm αp) := by rw [hγ, hsInf]; norm_num
  have hupp : sSup (f '' domainX αm αp) + γ < αp := by rw [hγ, hsSup]; norm_num
  have hL1 := lemma_1_mapsTo_domainStrip (n := 2) (b := b) (αm := αm) (αp := αp) f ha ha_nn ha1
  have hC1 : ∀ p ∈ D, f p.1 - Dynamics.l1Norm p.2 ≤ (T p).1 ∧
      (T p).1 ≤ f p.1 + Dynamics.l1Norm p.2 ∧
      Dynamics.l1Norm p.2 < γ ∧ Dynamics.l1Norm (T p).2 < γ :=
    fun p hp ↦ corollary_1_bounds f ha ha_nn ha1 hp
  have hC2 : ∀ p ∈ D, auxMinus f γ p.1 < (T p).1 ∧ (T p).1 < auxPlus f γ p.1 ∧
      (T p).2 ∈ domainY 2 γ :=
    fun p hp ↦ corollary_2_aux_bounds f ha ha_nn ha1 hp
  obtain ⟨hD_map, hK_map, hK2_map, hA_comp, hA_ne, hA_sub, hA_img, hhaus, hinf⟩ :=
    lemma_2_attractor_domainAlpha (n := 2) hf_cont ha ha_nn ha1 hb hα hlow hupp
  refine ⟨by norm_num, ha, ha_nn, ha1, hb, hα, hf_cont, hγ, hD_ne, hsInf, hsSup,
    htrap, hlow, hupp, hL1, hC1, hC2, hD_map, hK_map, hK2_map, hA_comp, hA_ne, hA_sub,
    hA_img, hhaus, hinf⟩

/-- Non-degenerate 3-D ($n = 2$) joint witness for `theorem_2_quadratic_attractor` at
$\mu = 1 / 2$, $b = 1 / 8$, $a_0 = 1 / 4$, and $a_{\mathrm{bd}} = 1 / 2$, yielding
$\alpha = 2 / 3$ and $\gamma = 1 / 6$. -/
theorem witness_theorem_2_quadratic_3d :
    let a : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let aBound : ℝ := 1 / 2
    let b : ℝ := 1 / 8
    let μ : ℝ := 1 / 2
    let f : ℝ → ℝ := fun x ↦ μ - x ^ 2
    let α := quadraticAlpha μ b aBound
    let γ := quadraticGamma μ b aBound
    let T := henonMap 2 f b a
    let D := domainAlpha 2 (-α) α γ
    let K := closedDomainAlpha 2 (-α) α γ
    let A := trappingAttractor T K
    |b| < 1 ∧ (∀ i : Fin 1, |a i| < aBound) ∧ 0 ≤ aBound ∧ aBound < 1 ∧
      |b| < 1 - aBound ∧ 0 < μ ∧ μ < 2 * (1 - |b| / (1 - aBound)) ^ 2 ∧
      α = 2 / 3 ∧ γ = 1 / 6 ∧ D.Nonempty ∧ K.Nonempty ∧
      MapsTo T D D ∧ MapsTo T K K ∧
      IsCompact A ∧ A.Nonempty ∧ A ⊆ K ∧ T '' A = A ∧
      Tendsto (fun m ↦ Metric.hausdorffDist (T^[m] '' K) A) atTop (𝓝 0) ∧
      ∀ p ∈ K, Tendsto (fun m ↦ Metric.infDist (T^[m] p) A) atTop (𝓝 0) := by
  intro a aBound b μ f α γ T D K A
  have ha : ∀ i : Fin 1, |a i| < aBound := fun _ ↦ by norm_num
  have ha_nn : 0 ≤ aBound := by norm_num
  have ha1 : aBound < 1 := by norm_num
  have hb_1ma : |b| < 1 - aBound := by dsimp only [b, aBound]; norm_num
  have hμ_pos : 0 < μ := by norm_num
  have hμ_lt : μ < 2 * (1 - |b| / (1 - aBound)) ^ 2 := by
    dsimp only [μ, b, aBound]
    norm_num
  have hα : α = 2 / 3 := by
    rw [show α = quadraticAlpha μ b aBound from rfl, quadraticAlpha_def]
    dsimp only [μ, b, aBound]
    norm_num
  have hγ : γ = 1 / 6 := by
    rw [show γ = quadraticGamma μ b aBound from rfl, quadraticGamma_def]
    dsimp only [μ, b, aBound]
    norm_num
  have hD_ne : D.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    rw [mem_domainAlpha_iff, hα, hγ]
    norm_num
  have hK_ne : K.Nonempty := nonempty_closedDomainAlpha (by linarith) (by rw [hγ]; norm_num)
  obtain ⟨hD_map, hK_map, hA_comp, hA_ne, hA_sub, hA_img, hhaus, hinf⟩ :=
    theorem_2_quadratic_attractor (n := 2) ha ha_nn ha1 hb_1ma hμ_pos hμ_lt
  exact ⟨by dsimp only [b]; norm_num, ha, ha_nn, ha1, hb_1ma, hμ_pos, hμ_lt,
    hα, hγ, hD_ne, hK_ne, hD_map, hK_map, hA_comp, hA_ne, hA_sub, hA_img, hhaus, hinf⟩

/-- Non-degenerate 3-D ($n = 2$) joint witness for `theorem_3_cubic_attractor` and
`theorem_3_cubic_outer_attractor` at $\mu = 1$, $b = 1 / 8$, $a_0 = 1 / 4$, and
$a_{\mathrm{bd}} = 1 / 2$. -/
theorem witness_theorem_3_cubic_3d :
    let a : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let aBound : ℝ := 1 / 2
    let b : ℝ := 1 / 8
    let μ : ℝ := 1
    let f : ℝ → ℝ := fun x ↦ x ^ 3 - μ * x
    let αb := cubicInnerAlpha μ b aBound
    let γb := cubicInnerGamma μ b aBound
    let αo := cubicOuterAlpha μ
    let γo := cubicOuterGamma μ
    let T := henonMap 2 f b a
    let Db := domainAlpha 2 (-αb) αb γb
    let Kb := closedDomainAlpha 2 (-αb) αb γb
    let Ab := trappingAttractor T Kb
    let Do := domainAlpha 2 (-αo) αo γo
    let Ko := closedDomainAlpha 2 (-αo) αo γo
    let Ao := trappingAttractor T Ko
    |b| < 1 ∧ (∀ i : Fin 1, |a i| < aBound) ∧ 0 ≤ aBound ∧ aBound < 1 ∧
      0 < μ ∧ μ < 3 ∧ |b| < (1 - aBound) * (3 - μ) / 3 ∧
      0 < αb ∧ 0 < γb ∧ 0 < αo ∧ 0 < γo ∧ Db.Nonempty ∧ Do.Nonempty ∧
      MapsTo T Db Db ∧ MapsTo T Kb Kb ∧ Kb ⊆ Do ∧ MapsTo T Do Do ∧ MapsTo (T^[2]) Ko Do ∧
      IsCompact Ab ∧ Ab.Nonempty ∧ Ab ⊆ Kb ∧ Ab ⊆ Do ∧ T '' Ab = Ab ∧
      Tendsto (fun m ↦ Metric.hausdorffDist (T^[m] '' Kb) Ab) atTop (𝓝 0) ∧
      (∀ p ∈ Kb, Tendsto (fun m ↦ Metric.infDist (T^[m] p) Ab) atTop (𝓝 0)) ∧
      MapsTo T Ko Ko ∧ IsCompact Ao ∧ Ao.Nonempty ∧ Ao ⊆ Do ∧ T '' Ao = Ao ∧
      Tendsto (fun m ↦ Metric.hausdorffDist (T^[m] '' Ko) Ao) atTop (𝓝 0) ∧
      ∀ p ∈ Ko, Tendsto (fun m ↦ Metric.infDist (T^[m] p) Ao) atTop (𝓝 0) := by
  intro a aBound b μ f αb γb αo γo T Db Kb Ab Do Ko Ao
  have ha : ∀ i : Fin 1, |a i| < aBound := fun _ ↦ by norm_num
  have ha_nn : 0 ≤ aBound := by norm_num
  have ha1 : aBound < 1 := by norm_num
  have hμ_pos : 0 < μ := by norm_num
  have hμ_lt : μ < 3 := by norm_num
  have hb : |b| < (1 - aBound) * (3 - μ) / 3 := by dsimp only [b, aBound, μ]; norm_num
  have hαb : 0 < αb := cubicInnerAlpha_pos hμ_pos ha1 hb
  have hγb : 0 < γb := by
    have hsqrt : 0 < Real.sqrt (μ / 3) := Real.sqrt_pos.mpr (by dsimp only [μ]; norm_num)
    have hb_pos : 0 < |b| := by dsimp only [b]; norm_num
    have hden : 0 < 1 - aBound - |b| := by dsimp only [aBound, b]; norm_num
    rw [show γb = cubicInnerGamma μ b aBound from rfl, cubicInnerGamma_def]
    positivity
  have hαo : 0 < αo := cubicOuterAlpha_pos hμ_pos
  have hγo : 0 < γo := cubicOuterGamma_pos hμ_pos hμ_lt
  have hDb_ne : Db.Nonempty := ⟨(0, 0), ⟨by linarith, hαb⟩, by simpa using hγb⟩
  have hDo_ne : Do.Nonempty := ⟨(0, 0), ⟨by linarith, hαo⟩, by simpa using hγo⟩
  obtain ⟨hDb_map, hKb_map, hKb_sub, hDo_map, hAb_comp, hAb_ne, hAb_subKb, hAb_subDo, hAb_img,
      hhaus_b, hinf_b, hKo_map, hAo_comp, hAo_ne, hAo_subDo, hAo_img⟩ :=
    theorem_3_cubic_attractor (n := 2) ha ha_nn ha1 hμ_pos hμ_lt hb
  obtain ⟨_, _, hKo2_map, _, _, _, _, hhaus_o, hinf_o⟩ :=
    theorem_3_cubic_outer_attractor (n := 2) ha ha_nn hμ_pos hμ_lt hb
  exact ⟨by dsimp only [b]; norm_num, ha, ha_nn, ha1, hμ_pos, hμ_lt, hb,
    hαb, hγb, hαo, hγo, hDb_ne, hDo_ne,
    hDb_map, hKb_map, hKb_sub, hDo_map, hKo2_map,
    hAb_comp, hAb_ne, hAb_subKb, hAb_subDo, hAb_img, hhaus_b, hinf_b,
    hKo_map, hAo_comp, hAo_ne, hAo_subDo, hAo_img, hhaus_o, hinf_o⟩

/-- Non-degenerate 3-D ($n = 2$) joint witness for `theorem_4_smale_horseshoe` at $\mu = 4$,
$b = 1 / 8$, $a_0 = 1 / 4$, and $a_{\mathrm{bd}} = 1 / 2$, wrapping `henon3d_horseshoe_witness`
together with $T$-invariance and periodic itinerary lifting. -/
theorem witness_theorem_4_horseshoe_3d :
    let μ : ℝ := 4
    let b : ℝ := 1 / 8
    let aBound : ℝ := 1 / 2
    let a : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let hb : b ≠ 0 := by norm_num
    let Λ := horseshoeInvariantSet 2 μ b a aBound
    let T_Λ := horseshoeRestrictHomeomorph 2 μ b a aBound hb
    let π : Λ → (ℤ → Fin 2) := fun p ↦ horseshoeCoding 2 μ b a aBound p.1
    |b| < 1 ∧ (∀ i : Fin 1, |a i| < aBound) ∧ 0 ≤ aBound ∧ aBound < 1 ∧
      horseshoeGamma μ b aBound = 4 / 5 ∧
      horseshoeAlpha μ b aBound = 16 / 5 ∧
      Λ ⊆ domainAlpha 2 (-(16 / 5)) (16 / 5) (4 / 5) ∧
      IsCompact Λ ∧ Λ.Nonempty ∧
      henonMap 2 (fun t ↦ μ - t ^ 2) b a '' Λ = Λ ∧
      Continuous π ∧ Function.Surjective π ∧
      Function.Semiconj π ⇑T_Λ ⇑(Dynamics.twoSidedShift (Fin 2)) ∧
      (∀ {p : ℕ} {σ : ℤ → Fin 2},
        Function.IsPeriodicPt (⇑(Dynamics.twoSidedShift (Fin 2))) p σ →
        ∃ q ∈ Λ, Function.IsPeriodicPt (henonMap 2 (fun t ↦ μ - t ^ 2) b a) p q ∧
          horseshoeCoding 2 μ b a aBound q = σ) ∧
      {q ∈ Λ | ∃ p : ℕ, 0 < p ∧
        Function.IsPeriodicPt (henonMap 2 (fun t ↦ μ - t ^ 2) b a) p q}.Infinite := by
  intro μ b aBound a hb Λ T_Λ π
  obtain ⟨hb1, ha_lt, hγ, hα, hsub, hcpt, hne, hcont, hsurj, hsemi, hinf⟩ :=
    henon3d_horseshoe_witness
  have ha_le : ∀ i : Fin 1, |a i| ≤ aBound := fun i ↦ (ha_lt i).le
  have h_cond : Real.sqrt (2 * (μ + horseshoeGamma μ b aBound)) < horseshoeAlpha μ b aBound := by
    rw [hγ, hα, Real.sqrt_lt' (by norm_num)]
    norm_num
  have h_img := image_henonMap_horseshoeInvariantSet 2 μ b a aBound
  exact ⟨hb1, ha_lt, by norm_num, by norm_num, hγ, hα, hsub, hcpt, hne, h_img, hcont, hsurj,
    hsemi, fun hσ ↦ exists_isPeriodicPt_horseshoeInvariantSet ha_le (by norm_num) (by norm_num)
      hb h_cond hσ, hinf⟩

/-- Non-degenerate 3-D ($n = 2$) witness for characteristic polynomials and multipliers at
$f(x) = 5 / 16 - x^2$, fixed point $x_0 = 1 / 4$, $f'(x_0) = -1 / 2$, $b = 1 / 8$, and
$a_0 = 1 / 4$, together with hyperbolicity ($m_x \neq 0$, $|m_x| \neq 1$) of the $b = 0$ fixed
point. -/
theorem witness_characteristic_multipliers_3d :
    let f : ℝ → ℝ := fun x ↦ 5 / 16 - x ^ 2
    let x0 : ℝ := 1 / 4
    let dfx : ℝ := -1 / 2
    let b : ℝ := 1 / 8
    let a : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let aBound : ℝ := 1 / 2
    let m_x : ℝ := dfx
    |b| < 1 ∧ (∀ i : Fin 1, |a i| < aBound) ∧ 0 ≤ aBound ∧ aBound < 1 ∧
      f x0 = x0 ∧ HasDerivAt f dfx x0 ∧ m_x ≠ 0 ∧ |m_x| ≠ 1 ∧ |m_x| < 1 ∧
      deltaPoly 2 dfx b a =
        -Polynomial.X ^ 3 + Polynomial.C dfx * Polynomial.X ^ 2 +
          Polynomial.C b * Polynomial.X + Polynomial.C (b * a 0) ∧
      (-1) ^ (2 + 1) * deltaPoly 2 dfx b a =
        Polynomial.X ^ (2 - 1) *
            (Polynomial.X ^ 2 - Polynomial.C dfx * Polynomial.X - Polynomial.C b) -
          Polynomial.C b * ∑ k : Fin (2 - 1),
            Polynomial.C (∏ l : Fin (k.val + 1), a ⟨l.val, by omega⟩) *
              Polynomial.X ^ (2 - 2 - k.val) ∧
      Dynamics.jacobianMatrix (henonMapFin 2 f b a) (stateEquiv 2 (x0, 0)) =
        henonJacobianMatrix 2 dfx b a ∧
      henonMap 2 f 0 a (x0, 0) = (x0, 0) ∧
      deltaPoly 2 dfx 0 a = (-1) ^ 3 * (Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C dfx)) ∧
      Dynamics.complexifiedSpectrum (fderiv ℝ (henonMap 2 f 0 a) (x0, 0)).toLinearMap =
        {(0 : ℂ), (dfx : ℂ)} ∧
      Dynamics.IsDiscreteHyperbolic (Matrix.toLin' (henonJacobianMatrix 2 dfx 0 a)) ∧
      Dynamics.IsDiscreteAttracting (Matrix.toLin' (henonJacobianMatrix 2 dfx 0 a)) := by
  intro f x0 dfx b a aBound m_x
  have hfx : f x0 = x0 := by dsimp only [f, x0]; norm_num
  have hderiv : HasDerivAt f dfx x0 := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * x0 ^ (2 - 1)) x0 :=
      hasDerivAt_pow 2 x0
    have hsub : HasDerivAt (fun x : ℝ ↦ 5 / 16 - x ^ 2) (0 - (2 : ℕ) * x0 ^ (2 - 1)) x0 :=
      (hasDerivAt_const x0 (5 / 16 : ℝ)).sub hpow
    convert hsub using 1
    dsimp only [dfx, x0]
    norm_num
  have hderiv_v : HasDerivAt f dfx (stateEquiv 2 (x0, 0) 0) := by
    simpa [stateEquiv_apply] using hderiv
  have hjac := jacobianMatrix_henonMapFin (b := b) (a := a) hderiv_v
  have hfp0 : henonMap 2 f 0 a (x0, 0) = (x0, 0) := by
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · simp only [henonMap_fst, Pi.zero_apply, Finset.sum_const_zero, add_zero]
      exact hfx
    · fin_cases i
      · change (henonMap 2 f 0 a (x0, 0)).2 0 = (0 : Fin 2 → ℝ) 0
        rw [henonMap_snd_zero, zero_mul]
        rfl
      · change (henonMap 2 f 0 a (x0, 0)).2 ⟨(0 : Fin 1).val + 1, by omega⟩ =
          (0 : Fin 2 → ℝ) ⟨(0 : Fin 1).val + 1, by omega⟩
        rw [henonMap_snd_succ]
        simp
  have hspec0 :=
    complexifiedSpectrum_fderiv_henonMap (n := 2) (b := 0) (a := a) (p := (x0, 0)) hderiv
  rw [complexifiedSpectrum_toLin'_henonJacobianMatrix_b_zero] at hspec0
  have hhyp : Dynamics.IsDiscreteHyperbolic (Matrix.toLin' (henonJacobianMatrix 2 dfx 0 a)) :=
    (isDiscreteHyperbolic_toLin'_henonJacobianMatrix_b_zero_iff 2 dfx a).mpr
      (by dsimp only [dfx]; norm_num)
  have hatt : Dynamics.IsDiscreteAttracting (Matrix.toLin' (henonJacobianMatrix 2 dfx 0 a)) :=
    (isDiscreteAttracting_toLin'_henonJacobianMatrix_b_zero_iff 2 dfx a).mpr
      (by dsimp only [dfx]; norm_num)
  refine ⟨by dsimp only [b]; norm_num, fun _ ↦ by dsimp only [a, aBound]; norm_num,
    by norm_num, by norm_num, hfx, hderiv, by dsimp only [m_x, dfx]; norm_num,
    by dsimp only [m_x, dfx]; norm_num, by dsimp only [m_x, dfx]; norm_num,
    deltaPoly_two dfx b a, deltaPoly_closed_form 2 dfx b a, hjac, hfp0,
    deltaPoly_b_zero 2 dfx a, hspec0, hhyp, hatt⟩

end NonVacuityWitnesses

/-! ### Compiling counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- Counterexample showing strict inequalities in the image-coordinate bounds
$f(x) - \|y\|_1 < \bar{x} < f(x) + \|y\|_1$ fail at $y = 0 \in D_y$ on the genuine 3-D Hénon map
with $f(x) = 0$, $b = 1 / 4$, $a_0 = 1 / 4$, $a_{\mathrm{bd}} = 1 / 2$, and
$(\alpha^-, \alpha^+) = (-1, 1)$. -/
theorem erratum_corollary_1_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 0
    let b : ℝ := 1 / 4
    let a : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let aBound : ℝ := 1 / 2
    let αm : ℝ := -1
    let αp : ℝ := 1
    let γ := gammaVal (alphaMax αm αp) b aBound
    let p : ℝ × (Fin 2 → ℝ) := (0, 0)
    |b| < 1 ∧ (∀ i : Fin 1, |a i| < aBound) ∧ 0 ≤ aBound ∧ aBound < 1 ∧
      0 < b ∧ αm < αp ∧ 0 < γ ∧ Continuous f ∧
      p ∈ domainAlpha 2 αm αp γ ∧
      ¬ (f p.1 - Dynamics.l1Norm p.2 < (henonMap 2 f b a p).1) ∧
      ¬ ((henonMap 2 f b a p).1 < f p.1 + Dynamics.l1Norm p.2) := by
  intro f b a aBound αm αp γ p
  have hγ : γ = 1 / 2 := by
    rw [show γ = gammaVal (alphaMax αm αp) b aBound from rfl, gammaVal_def, alphaMax_def]
    dsimp only [αm, αp, b, aBound]
    norm_num
  have hp : p ∈ domainAlpha 2 αm αp γ := by
    rw [mem_domainAlpha_iff, hγ]
    norm_num [p, αm, αp]
  have hfst : (henonMap 2 f b a p).1 = 0 := by
    simp [henonMap_fst, p, f]
  have hnorm : Dynamics.l1Norm p.2 = 0 := by simp [p]
  refine ⟨by dsimp only [b]; norm_num, fun _ ↦ by dsimp only [a, aBound]; norm_num,
    by norm_num, by norm_num, by dsimp only [b]; norm_num, by norm_num, by rw [hγ]; norm_num,
    continuous_const, hp, ?_, ?_⟩
  · rw [hfst, hnorm]
    dsimp only [f]
    norm_num
  · rw [hfst, hnorm]
    dsimp only [f]
    norm_num

private lemma erratum1_iterate_even (m : ℕ) (p : ℝ × (Fin 1 → ℝ)) :
    let T := henonMap 1 (fun _ ↦ (-1 / 2 : ℝ)) (1 / 2) Fin.elim0
    (T^[2 * m] p).1 = -1 + (p.1 + 1) / (2 : ℝ) ^ m ∧
      (T^[2 * m] p).2 0 = -1 / 2 + (p.2 0 + 1 / 2) / (2 : ℝ) ^ m := by
  intro T
  induction m with
  | zero =>
    simp only [mul_zero, Function.iterate_zero_apply, pow_zero, div_one]
    exact ⟨by ring, by ring⟩
  | succ m ih =>
    have hstep : T^[2 * (m + 1)] p = T (T (T^[2 * m] p)) := by
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, Function.iterate_add_apply,
        Function.iterate_succ_apply', Function.iterate_one]
    have hq1 := ih.1
    have hq2 := ih.2
    rw [hstep]
    constructor
    · rw [henonMap_fst, Fin.sum_univ_one, henonMap_snd_zero, hq1, pow_succ]
      ring
    · rw [henonMap_snd_zero, henonMap_fst, Fin.sum_univ_one, hq2, pow_succ]
      ring

/-- Counterexample showing that non-strict trapping inequalities
$\alpha^- + \gamma \le f(x) \le \alpha^+ - \gamma$ on $D_x$ do not force the attractor to lie in
the open box $D_\alpha$: for $n = 1$, $f(x) = -1 / 2$, $b = 1 / 2$, $a_{\mathrm{bd}} = 0$, and
$(\alpha^-, \alpha^+) = (-1, 1)$, all trapping hypotheses hold, yet $p^* = (-1, -1/2)$ is a fixed
point on $\partial D_\alpha$ inside the closed-box attractor while
$\bigcap_{k \ge 0} T^{[k]}(D_\alpha) = \emptyset$. -/
theorem erratum_theorem_1_boundary_attractor_counterexample :
    let f : ℝ → ℝ := fun _ ↦ -1 / 2
    let b : ℝ := 1 / 2
    let a : Fin 0 → ℝ := Fin.elim0
    let aBound : ℝ := 0
    let αm : ℝ := -1
    let αp : ℝ := 1
    let γ := gammaVal (alphaMax αm αp) b aBound
    let T := henonMap 1 f b a
    let D := domainAlpha 1 αm αp γ
    let K := closedDomainAlpha 1 αm αp γ
    let pStar : ℝ × (Fin 1 → ℝ) := (-1, fun _ ↦ -1 / 2)
    |b| < 1 ∧ (∀ i : Fin 0, |a i| < aBound) ∧ 0 ≤ aBound ∧ aBound < 1 ∧
      0 < b ∧ αm < αp ∧ Continuous f ∧ γ = 1 / 2 ∧
      (∀ x ∈ domainX αm αp, αm + γ ≤ f x ∧ f x ≤ αp - γ) ∧
      MapsTo T D D ∧
      T pStar = pStar ∧ pStar ∈ K ∧ pStar ∉ D ∧
      pStar ∈ trappingAttractor T K ∧
      ¬ (trappingAttractor T K ⊆ D) ∧
      (⋂ k : ℕ, T^[k] '' D) = ∅ := by
  intro f b a aBound αm αp γ T D K pStar
  have ha : ∀ i : Fin 0, |a i| < aBound := fun i ↦ i.elim0
  have hγ : γ = 1 / 2 := by
    rw [show γ = gammaVal (alphaMax αm αp) b aBound from rfl, gammaVal_def, alphaMax_def]
    dsimp only [αm, αp, b, aBound]
    norm_num
  have htrap : ∀ x ∈ domainX αm αp, αm + γ ≤ f x ∧ f x ≤ αp - γ := by
    intro _ _
    rw [hγ]
    dsimp only [f, αm, αp]
    norm_num
  have hD_map : MapsTo T D D :=
    theorem_1_mapsTo_domainAlpha f ha le_rfl (by norm_num) htrap
  have hfix : T pStar = pStar := by
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · simp only [T, henonMap_fst, Fin.sum_univ_one]
      dsimp only [f, pStar]
      norm_num
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      simp only [T, henonMap_snd_zero]
      dsimp only [b, pStar]
      norm_num
  have hpStar_K : pStar ∈ K := by
    rw [mem_closedDomainAlpha_iff, hγ]
    dsimp only [pStar, αm, αp]
    rw [Dynamics.l1Norm_def, Fin.sum_univ_one]
    norm_num
  have hpStar_not_D : pStar ∉ D := by
    intro hmem
    have hx := hmem.1.1
    dsimp only [pStar, αm] at hx
    linarith
  have hpStar_A : pStar ∈ trappingAttractor T K := by
    rw [mem_trappingAttractor_iff]
    intro k
    refine ⟨pStar, hpStar_K, ?_⟩
    exact Function.IsFixedPt.iterate hfix k
  have hnot_sub : ¬ (trappingAttractor T K ⊆ D) := fun hsub ↦ hpStar_not_D (hsub hpStar_A)
  have hinter_empty : (⋂ k : ℕ, T^[k] '' D) = ∅ := by
    ext q
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hq
    obtain ⟨p0, hp0, h0⟩ := hq 0
    have hq_pos : 0 < q.1 + 1 := by
      rw [← h0, Function.iterate_zero_apply]
      linarith [hp0.1.1]
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / (q.1 + 1))
    obtain ⟨pm, hpm, hpm_eq⟩ := hq (2 * m)
    have hit := (erratum1_iterate_even m pm).1
    have hpm1 : pm.1 + 1 < 2 := by linarith [hpm.1.2]
    have hpow_gt : 2 / (q.1 + 1) < (2 : ℝ) ^ m := by
      have hm2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
      exact lt_trans hm hm2
    have hq_lt : q.1 + 1 < 2 / (2 : ℝ) ^ m := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hq_eq : q.1 + 1 = (pm.1 + 1) / (2 : ℝ) ^ m := by
        have h1 : q.1 = (T^[2 * m] pm).1 := congrArg Prod.fst hpm_eq.symm
        change q.1 =
          ((henonMap 1 (fun _ ↦ (-1 / 2 : ℝ)) (1 / 2) Fin.elim0)^[2 * m] pm).1 at h1
        rw [hit] at h1
        linarith
      rw [hq_eq]
      exact div_lt_div_of_pos_right hpm1 hpow_pos
    have hq_gt : 2 / (2 : ℝ) ^ m < q.1 + 1 := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [div_lt_iff₀ hpow_pos]
      rw [div_lt_iff₀ hq_pos] at hpow_gt
      linarith
    linarith
  exact ⟨by dsimp only [b]; norm_num, ha, le_rfl, by norm_num, by dsimp only [b]; norm_num,
    by norm_num, continuous_const, hγ, htrap, hD_map, hfix, hpStar_K, hpStar_not_D,
    hpStar_A, hnot_sub, hinter_empty⟩

/-- Counterexample showing the necessity of $|b| < 1 - a_{\mathrm{bd}}$ in the quadratic attractor
theorem: at $n = 1$, $a_{\mathrm{bd}} = 1 / 2$, $b = 3 / 4$, and $\mu = 1 / 8$, the standing
conditions $|b| < 1$ and $0 \le a_{\mathrm{bd}} < 1$ together with
$0 < \mu < 2(1 - |b|/(1 - a_{\mathrm{bd}}))^2$ hold, yet $\alpha < 0$, $\gamma < 0$, and the
resulting domain is empty. -/
theorem erratum_theorem_2_missing_bound_counterexample :
    let aBound : ℝ := 1 / 2
    let a : Fin 0 → ℝ := Fin.elim0
    let b : ℝ := 3 / 4
    let μ : ℝ := 1 / 8
    let α := quadraticAlpha μ b aBound
    let γ := quadraticGamma μ b aBound
    |b| < 1 ∧ (∀ i : Fin 0, |a i| < aBound) ∧ 0 ≤ aBound ∧ aBound < 1 ∧ 0 < b ∧
      0 < μ ∧ μ < 2 * (1 - |b| / (1 - aBound)) ^ 2 ∧
      α < 0 ∧ γ < 0 ∧
      {p : ℝ × (Fin 1 → ℝ) | |p.1| < α ∧ Dynamics.l1Norm p.2 < γ} = ∅ ∧
      domainAlpha 1 (-α) α γ = ∅ ∧
      closedDomainAlpha 1 (-α) α γ = ∅ := by
  intro aBound a b μ α γ
  have hα : α < 0 := by
    rw [show α = quadraticAlpha μ b aBound from rfl, quadraticAlpha_def]
    dsimp only [μ, b, aBound]
    norm_num
  have hγ : γ < 0 := by
    rw [show γ = quadraticGamma μ b aBound from rfl, quadraticGamma_def]
    dsimp only [μ, b, aBound]
    norm_num
  have h_empty1 : {p : ℝ × (Fin 1 → ℝ) | |p.1| < α ∧ Dynamics.l1Norm p.2 < γ} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp1, _⟩
    linarith [abs_nonneg p.1]
  have h_empty2 : domainAlpha 1 (-α) α γ = ∅ := by
    ext p
    simp only [mem_domainAlpha_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, h2⟩, _⟩
    linarith
  have h_empty3 : closedDomainAlpha 1 (-α) α γ = ∅ := by
    ext p
    simp only [mem_closedDomainAlpha_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, h2⟩, _⟩
    linarith
  exact ⟨by dsimp only [b]; norm_num, fun i ↦ i.elim0, by norm_num, by norm_num,
    by dsimp only [b]; norm_num, by dsimp only [μ]; norm_num,
    by dsimp only [μ, b, aBound]; norm_num,
    hα, hγ, h_empty1, h_empty2, h_empty3⟩

private lemma erratum2_period2_iterate (k : ℕ) :
    let T := henonMap 1 (fun x : ℝ ↦ (4 / 9 : ℝ) - x ^ 2) (1 / 3) Fin.elim0
    let p₀ : ℝ × (Fin 1 → ℝ) := (0, fun _ ↦ 2 / 9)
    let p₁ : ℝ × (Fin 1 → ℝ) := (2 / 3, fun _ ↦ 0)
    T^[k] p₀ = (if Even k then p₀ else p₁) ∧
      T^[k] p₁ = (if Even k then p₁ else p₀) := by
  intro T p₀ p₁
  have hp01 : T p₀ = p₁ := by
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · simp [T, p₀, p₁, henonMap_fst]
      norm_num
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      simp [T, p₀, p₁, henonMap_snd_zero]
  have hp10 : T p₁ = p₀ := by
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · simp [T, p₀, p₁, henonMap_fst]
      norm_num
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      simp [T, p₀, p₁, henonMap_snd_zero]
      norm_num
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, ih.2]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
      simp [hk, hk1, hp01, hp10]
    · have hk1 : Even (k + 1) := by simp [Nat.even_add_one, hk]
      simp [hk, hk1, hp01, hp10]

/-- Counterexample showing that even when $|b| < 1 - a_{\mathrm{bd}}$ and
$0 < \mu < 2(1 - |b|/(1 - a_{\mathrm{bd}}))^2$ hold, the closed-box quadratic trapping attractor
need not lie in the open box $D_\alpha$: for $n = 1$, $a_{\mathrm{bd}} = 0$, $b = 1 / 3$, and
$\mu = 4 / 9$ ($\alpha = 2 / 3$, $\gamma = 2 / 9$), the points $(0, 2/9)$ and $(2/3, 0)$ form a
period-2 orbit on $\partial D_\alpha$ belonging to the closed-box trapping attractor. -/
theorem erratum_theorem_2_boundary_period2_counterexample :
    let aBound : ℝ := 0
    let a : Fin 0 → ℝ := Fin.elim0
    let b : ℝ := 1 / 3
    let μ : ℝ := 4 / 9
    let f : ℝ → ℝ := fun x ↦ μ - x ^ 2
    let α := quadraticAlpha μ b aBound
    let γ := quadraticGamma μ b aBound
    let T := henonMap 1 f b a
    let D := domainAlpha 1 (-α) α γ
    let K := closedDomainAlpha 1 (-α) α γ
    let p₀ : ℝ × (Fin 1 → ℝ) := (0, fun _ ↦ 2 / 9)
    let p₁ : ℝ × (Fin 1 → ℝ) := (2 / 3, fun _ ↦ 0)
    |b| < 1 ∧ (∀ i : Fin 0, |a i| < aBound) ∧ 0 ≤ aBound ∧ aBound < 1 ∧
      0 < b ∧ |b| < 1 - aBound ∧
      0 < μ ∧ μ < 2 * (1 - |b| / (1 - aBound)) ^ 2 ∧
      α = 2 / 3 ∧ γ = 2 / 9 ∧
      T p₀ = p₁ ∧ T p₁ = p₀ ∧ p₀ ≠ p₁ ∧
      p₀ ∈ K ∧ p₁ ∈ K ∧
      p₀ ∈ trappingAttractor T K ∧ p₁ ∈ trappingAttractor T K ∧
      p₀ ∉ D ∧ p₁ ∉ D ∧
      ¬ (trappingAttractor T K ⊆ D) := by
  intro aBound a b μ f α γ T D K p₀ p₁
  have hα : α = 2 / 3 := by
    rw [show α = quadraticAlpha μ b aBound from rfl, quadraticAlpha_def]
    dsimp only [μ, b, aBound]
    norm_num
  have hγ : γ = 2 / 9 := by
    rw [show γ = quadraticGamma μ b aBound from rfl, quadraticGamma_def]
    dsimp only [μ, b, aBound]
    norm_num
  have hit : ∀ k : ℕ, T^[k] p₀ = (if Even k then p₀ else p₁) ∧
      T^[k] p₁ = (if Even k then p₁ else p₀) :=
    erratum2_period2_iterate
  have hp01 : T p₀ = p₁ := by
    have h := (hit 1).1
    simp only [Function.iterate_one, Nat.not_even_one, ↓reduceIte] at h
    exact h
  have hp10 : T p₁ = p₀ := by
    have h := (hit 1).2
    simp only [Function.iterate_one, Nat.not_even_one, ↓reduceIte] at h
    exact h
  have hne : p₀ ≠ p₁ := by
    intro h
    have h1 := congrArg Prod.fst h
    dsimp only [p₀, p₁] at h1
    norm_num at h1
  have hp0_K : p₀ ∈ K := by
    rw [mem_closedDomainAlpha_iff, hα, hγ, Dynamics.l1Norm_def, Fin.sum_univ_one]
    dsimp only [p₀]
    norm_num
  have hp1_K : p₁ ∈ K := by
    rw [mem_closedDomainAlpha_iff, hα, hγ, Dynamics.l1Norm_def, Fin.sum_univ_one]
    dsimp only [p₁]
    norm_num
  have hp0_A : p₀ ∈ trappingAttractor T K := by
    rw [mem_trappingAttractor_iff]
    intro k
    by_cases hk : Even k
    · refine ⟨p₀, hp0_K, ?_⟩
      have h := (hit k).1
      simp only [hk, ↓reduceIte] at h
      exact h
    · refine ⟨p₁, hp1_K, ?_⟩
      have h := (hit k).2
      simp only [hk, ↓reduceIte] at h
      exact h
  have hp1_A : p₁ ∈ trappingAttractor T K := by
    rw [mem_trappingAttractor_iff]
    intro k
    by_cases hk : Even k
    · refine ⟨p₁, hp1_K, ?_⟩
      have h := (hit k).2
      simp only [hk, ↓reduceIte] at h
      exact h
    · refine ⟨p₀, hp0_K, ?_⟩
      have h := (hit k).1
      simp only [hk, ↓reduceIte] at h
      exact h
  have hp0_not_D : p₀ ∉ D := by
    intro hmem
    have hy := mem_domainY_iff.mp hmem.2
    rw [hγ, Dynamics.l1Norm_def, Fin.sum_univ_one] at hy
    dsimp only [p₀] at hy
    norm_num at hy
  have hp1_not_D : p₁ ∉ D := by
    intro hmem
    have hx := hmem.1.2
    rw [hα] at hx
    dsimp only [p₁] at hx
    norm_num at hx
  have hnot_sub : ¬ (trappingAttractor T K ⊆ D) := fun hsub ↦ hp0_not_D (hsub hp0_A)
  exact ⟨by dsimp only [b]; norm_num, fun i ↦ i.elim0, le_rfl, by norm_num,
    by dsimp only [b]; norm_num, by dsimp only [b, aBound]; norm_num,
    by dsimp only [μ]; norm_num, by dsimp only [μ, b, aBound]; norm_num,
    hα, hγ, hp01, hp10, hne, hp0_K, hp1_K, hp0_A, hp1_A, hp0_not_D, hp1_not_D, hnot_sub⟩

/-- Counterexample showing that at $b = 0$ and $n = 2$, the characteristic determinant
$\Delta_{n+1}(s) = \det(J - sE)$ equals $(-1)^{n+1} s^n (s - f'_x) = -s^2 (s - f'_x)$ rather than
$s^n (s - f'_x)$: at $f'_x = 0$, $s = 1$, and $a_0 = 1 / 4$, one has
$\Delta_3(1) = -1 \neq 1$. -/
theorem erratum_charpoly_b_zero_sign_counterexample :
    let aBound : ℝ := 1 / 2
    let a : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let dfx : ℝ := 0
    (∀ i : Fin 1, |a i| < aBound) ∧ 0 ≤ aBound ∧ aBound < 1 ∧
      (deltaPoly 2 dfx 0 a).eval 1 = -1 ∧
      (Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C dfx)).eval 1 = 1 ∧
      deltaPoly 2 dfx 0 a ≠ Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C dfx) := by
  intro aBound a dfx
  have hΔ : deltaPoly 2 dfx 0 a = -(Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C dfx)) := by
    rw [deltaPoly_b_zero]
    norm_num
  have hev : (deltaPoly 2 dfx 0 a).eval 1 = -1 := by
    rw [hΔ]
    simp [dfx]
  have hrhs : (Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C dfx)).eval 1 = 1 := by
    simp [dfx]
  have hne : deltaPoly 2 dfx 0 a ≠ Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C dfx) := by
    intro h
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval 1) h
    rw [hev, hrhs] at he
    norm_num at he
  exact ⟨fun _ ↦ by dsimp only [a, aBound]; norm_num, by norm_num, by norm_num, hev, hrhs, hne⟩

end ErrataCounterexamples

end Papers.arxiv_2212_06672

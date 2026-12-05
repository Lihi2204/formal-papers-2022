module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Singularities
   of Fitzpatrick and convex functions", arXiv:2212.09954, https://arxiv.org/abs/2212.09954.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_09954.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.Analysis.Convex.Topology
import Papers.arxiv_2212_09954.SaddleAndEnvelope
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Parametrization of Singularities (`lem:1`, `lem:2`, `th:1`)

Main parametrization results of Section 2 of Kramkov and Sîrbu, *Singularities of Fitzpatrick and
convex functions* (`arXiv:2212.09954`):

1. Geometric characterization of `c-c` surface families `ℋ^j_C` via limiting normals (`lem:1`).
2. Full duality and differentiability characterization of the compact envelope `f_C` (`lem:2`).
3. Existence of a `c-c` surface in `ℋ^j_{θ^j(C₂ - C₁)}` covering `Σ_{C₁, C₂}(∂f)` (`th:1`).

## Main declarations

* `hasCCDecompWith_iff_forall_isNormal`: equivalence between `HasCCDecompWith j C h g₁ g₂` and
  existence of limiting normal vectors in `C` at every point of `{x | h x = 0}` (`lem:1`).
* `ccSurfaceFamily_iff_forall_isNormal`: equivalence for `h ∈ ccSurfaceFamily j C` (`lem:1`).
* `envelopeFun_char_of_isCompact`: growth, `Arg_C`, convex-hull subdifferential, contact, and
  differentiability characterization of `envelopeFun f C` (`lem:2`).
* `exists_ccSurfaceFamily_pairSingSet`: existence of
  `h ∈ ccSurfaceFamily j (rescaleSet j (C₂ - C₁))` whose zero set contains
  `pairSingSet (subdifferential (innerₗ _) f) C₁ C₂` (`th:1`).

## Source correspondence

Corresponds to Lemma 2.1 (`lem:1`), Lemma 2.2 (`lem:2`), and Theorem 2.3 (`th:1`) in
`main.tex` lines 290–638.

## Formalization Notes

None (the tacit nonemptiness of `C₁, C₂` in `th:1` is made explicit via `C₁.Nonempty`,
`C₂.Nonempty`, and properness of `f` in `lem:2` via `∀ x, f x ≠ ⊥` and `∃ x, f x ≠ ⊤`).
-/

namespace Papers.arxiv_2212_09954

open Filter Metric Set TauCeti Topology
open scoped InnerProductSpace Pointwise

public section

/-! ### Lemma 2.1 (`lem:1`): Normal-cone characterization of `ℋ^j_C` -/

private lemma ereal_le_limsup_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma limsup_slice_le_clarkeDirDeriv {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (x v : E) :
    Filter.limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      VariationalAnalysis.clarkeDirDeriv f x v := by
  rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ x) (𝓝[>] 0) (𝓝 x)).prodMk
      tendsto_id).eventually ha

private lemma mem_clarkeGradSubdiff_of_isRegularNormal_graph {n : ℕ} (j : Fin (n + 1))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f)
    {u v : EuclideanSpace ℝ (Fin n)} (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f u)
    (hreg : IsRegularNormal {z | z j + f (dropCoord j z) = 0}
      (insertCoord j (-f u) u) (insertCoord j 1 v)) :
    v ∈ VariationalAnalysis.clarkeGradSubdiff f u := by
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
  intro s
  obtain ⟨L, hL⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp hf_lip
  obtain ⟨hL0, U, hU, hlip⟩ := VariationalAnalysis.isLocallyLipschitzWithAt_iff.mp hL
  rw [← hL.coe_toReal_clarkeDirDeriv s, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set ε : ℝ := η / ((L + 1) * (‖s‖ + 1))
  have hε : 0 < ε := div_pos hη (by positivity)
  have h_ev := (isRegularNormal_iff.mp hreg).2 ε hε
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun δ ↦ insertCoord j (-f (u + δ • s)) (u + δ • s)
  have hline : Tendsto (fun δ : ℝ ↦ u + δ • s) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    have hcont : Continuous (fun δ : ℝ ↦ u + δ • s) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : Tendsto (fun δ : ℝ ↦ u + δ • s) (𝓝 (0 : ℝ)) (𝓝 u) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ))
      (𝓝[{z | z j + f (dropCoord j z) = 0}] (insertCoord j (-f u) u)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun δ ↦ by simp [γ]⟩
    exact (continuous_insertCoord j).continuousAt.tendsto.comp
      ((hf_cont.neg.continuousAt.tendsto.comp hline).prodMk_nhds hline)
  have hle_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ((⟪v, s⟫_ℝ - η : ℝ) : EReal) ≤ (((f (u + δ • s) - f u) / δ : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      hγ_tend.eventually h_ev, hline.eventually hU] with δ hδ_pos hδ_reg hδ_U
    have hδ0 : (0 : ℝ) < δ := hδ_pos
    have hdiff_sub : γ δ - insertCoord j (-f u) u =
        insertCoord j (-(f (u + δ • s) - f u)) (δ • s) := by
      dsimp only [γ]; rw [← insertCoord_sub]; congr 1 <;> abel
    have hnorm_s : ‖δ • s‖ = δ * ‖s‖ := by rw [norm_smul, Real.norm_of_nonneg hδ0.le]
    have hlip_δ : |f (u + δ • s) - f u| ≤ L * (δ * ‖s‖) := by
      have h := hlip _ hδ_U _ (mem_of_mem_nhds hU)
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le] at h
    have hnorm_γ : ‖γ δ - insertCoord j (-f u) u‖ ≤ (L + 1) * (‖s‖ + 1) * δ := by
      have hsq : ‖γ δ - insertCoord j (-f u) u‖ ^ 2 ≤ ((L + 1) * (‖s‖ + 1) * δ) ^ 2 := by
        rw [hdiff_sub, norm_sq_insertCoord, hnorm_s, neg_sq, ← sq_abs (f (u + δ • s) - f u)]
        calc |f (u + δ • s) - f u| ^ 2 + (δ * ‖s‖) ^ 2
            ≤ (L * (δ * ‖s‖)) ^ 2 + (δ * ‖s‖) ^ 2 := by gcongr
          _ ≤ ((L + 1) * δ * ‖s‖) ^ 2 := by
              have hnn : 0 ≤ 2 * L * (δ * ‖s‖) ^ 2 := by positivity
              linarith [show ((L + 1) * δ * ‖s‖) ^ 2 =
                (L * (δ * ‖s‖)) ^ 2 + (δ * ‖s‖) ^ 2 + 2 * L * (δ * ‖s‖) ^ 2 by ring]
          _ ≤ ((L + 1) * (‖s‖ + 1) * δ) ^ 2 := by
              have hnn : 0 ≤ (L + 1) * δ := by positivity
              exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
                (by nlinarith [norm_nonneg s])
      exact le_of_sq_le_sq hsq (by positivity)
    have hinner_γ : ⟪insertCoord j 1 v, γ δ - insertCoord j (-f u) u⟫_ℝ =
        -(f (u + δ • s) - f u) + δ * ⟪v, s⟫_ℝ := by
      rw [hdiff_sub, inner_insertCoord, inner_smul_right]; ring
    rw [hinner_γ] at hδ_reg
    have hε_bd : ε * ‖γ δ - insertCoord j (-f u) u‖ ≤ η * δ :=
      (mul_le_mul_of_nonneg_left hnorm_γ hε.le).trans_eq (by dsimp only [ε]; field_simp)
    rw [EReal.coe_le_coe_iff, le_div_iff₀ hδ0]
    linarith
  have hlim_le := (ereal_le_limsup_of_eventually_le hle_ev).trans
    (limsup_slice_le_clarkeDirDeriv f u s)
  rw [← hL.coe_toReal_clarkeDirDeriv s, EReal.coe_le_coe_iff] at hlim_le
  linarith

private lemma ccSurfaceFamily_imp_forall_isNormal {n : ℕ} (j : Fin (n + 1))
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hC : C ∈ normalizedCompactClass j)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hh : h ∈ ccSurfaceFamily j C) :
    ∀ x ∈ {z | h z = 0}, ∃ w ∈ C, IsNormal {z | h z = 0} x w := by
  obtain ⟨g₁, g₂, hdecomp⟩ := mem_ccSurfaceFamily_iff.mp hh
  rw [hasCCDecompWith_def] at hdecomp
  rcases hdecomp with ⟨hg₁, hlin₁, hg₂, hlin₂, hh_eq, hgrad_mem⟩
  have hc₁ : Continuous g₁ := convexOn_continuous_of_hasLinearGrowth hg₁ hlin₁
  have hc₂ : Continuous g₂ := convexOn_continuous_of_hasLinearGrowth hg₂ hlin₂
  have hdense := dense_domGradReal_inter hg₁ hlin₁ hg₂ hlin₂
  have hC_comp : IsCompact C := (mem_normalizedCompactClass_iff.mp hC).1
  have hfun : h = fun z ↦ z j + g₁ (dropCoord j z) - g₂ (dropCoord j z) := funext hh_eq
  intro x hx
  have hex : ∀ k : ℕ, ∃ u ∈ domGradReal g₁ ∩ domGradReal g₂,
      dist u (dropCoord j x) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨u, hu_b, hu_m⟩ := Metric.dense_iff.mp hdense (dropCoord j x) (1 / ((k : ℝ) + 1))
      (by positivity)
    exact ⟨u, hu_m, Metric.mem_ball.mp hu_b⟩
  choose uSeq hu_mem hu_dist using hex
  have hu_lim : Tendsto uSeq atTop (𝓝 (dropCoord j x)) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun k hk ↦ (hu_dist k).trans_le
      ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hN.le)⟩
  let xSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun k ↦ insertCoord j (-(g₁ (uSeq k) - g₂ (uSeq k))) (uSeq k)
  have hxSeq_mem : ∀ k, xSeq k ∈ {z | h z = 0} := fun k ↦ by
    change h (xSeq k) = 0
    rw [hh_eq]; simp only [xSeq, insertCoord_apply_self, dropCoord_insertCoord]; ring
  have hxSeq_lim : Tendsto xSeq atTop (𝓝 x) := by
    have hxj : x j = -(g₁ (dropCoord j x) - g₂ (dropCoord j x)) := by
      have := hh_eq x; have hx0 : h x = 0 := hx; linarith
    have hx_repr : insertCoord j (-(g₁ (dropCoord j x) - g₂ (dropCoord j x)))
        (dropCoord j x) = x := by rw [← hxj, insertCoord_dropCoord]
    rw [← hx_repr]
    have hpair : Tendsto (fun k ↦ (-(g₁ (uSeq k) - g₂ (uSeq k)), uSeq k)) atTop
        (𝓝 (-(g₁ (dropCoord j x) - g₂ (dropCoord j x)), dropCoord j x)) :=
      (((hc₁.tendsto (dropCoord j x)).comp hu_lim).sub
        ((hc₂.tendsto (dropCoord j x)).comp hu_lim)).neg.prodMk_nhds hu_lim
    exact ((continuous_insertCoord j).tendsto
      (-(g₁ (dropCoord j x) - g₂ (dropCoord j x)), dropCoord j x)).comp hpair
  let wSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ gradient h (xSeq k)
  have hwSeq_C : ∀ k, wSeq k ∈ C := fun k ↦ hgrad_mem _ (by simpa [xSeq] using hu_mem k)
  have hwSeq_reg : ∀ k, IsRegularNormal {z | h z = 0} (xSeq k) (wSeq k) := fun k ↦ by
    have hdiff : DifferentiableAt ℝ h (xSeq k) := by
      rw [hfun]
      exact (gradient_add_comp_dropCoord j g₁ g₂ (xSeq k)
        (by simpa [xSeq] using (hu_mem k).1) (by simpa [xSeq] using (hu_mem k).2)).1
    have hfderiv : HasFDerivAt h (InnerProductSpace.toDual ℝ _ (wSeq k)) (xSeq k) :=
      hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
    rw [isRegularNormal_iff]
    refine ⟨hxSeq_mem k, fun ε hε ↦ ?_⟩
    filter_upwards [(hfderiv.isLittleO.bound hε).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := {z | h z = 0})] with y hy_o hy_H
    have hy0 : h y = 0 := hy_H
    have hk0 : h (xSeq k) = 0 := hxSeq_mem k
    rw [hy0, hk0, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs,
      InnerProductSpace.toDual_apply_apply] at hy_o
    exact (le_abs_self _).trans hy_o
  obtain ⟨w, hwC, φ, hφ_mono, hφ_lim⟩ := hC_comp.tendsto_subseq hwSeq_C
  exact ⟨w, hwC, isNormal_iff.mpr ⟨xSeq ∘ φ, wSeq ∘ φ, fun k ↦ hwSeq_reg (φ k),
    hxSeq_lim.comp hφ_mono.tendsto_atTop, hφ_lim⟩⟩

private lemma hasCCDecompWith_of_forall_isNormal {n : ℕ} (j : Fin (n + 1))
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hC : C ∈ normalizedCompactClass j)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : ConvexOn ℝ Set.univ g₁) (hlin₁ : HasLinearGrowth g₁)
    (hg₂ : ConvexOn ℝ Set.univ g₂) (hlin₂ : HasLinearGrowth g₂)
    (hh : ∀ x, h x = x j + g₁ (dropCoord j x) - g₂ (dropCoord j x))
    (hnorm : ∀ x ∈ {z | h z = 0}, ∃ w ∈ C, IsNormal {z | h z = 0} x w) :
    HasCCDecompWith j C h g₁ g₂ := by
  rw [hasCCDecompWith_def]
  refine ⟨hg₁, hlin₁, hg₂, hlin₂, hh, fun x hx_dom ↦ ?_⟩
  have hc₁ : Continuous g₁ := convexOn_continuous_of_hasLinearGrowth hg₁ hlin₁
  have hc₂ : Continuous g₂ := convexOn_continuous_of_hasLinearGrowth hg₂ hlin₂
  have hC_j : ∀ y ∈ C, y j = 1 := (mem_normalizedCompactClass_iff.mp hC).2
  set u : EuclideanSpace ℝ (Fin n) := dropCoord j x
  set x₀ : EuclideanSpace ℝ (Fin (n + 1)) := insertCoord j (-(g₁ u - g₂ u)) u
  have hx₀_H : x₀ ∈ {z | h z = 0} := by
    change h x₀ = 0; rw [hh]; simp only [x₀, insertCoord_apply_self, dropCoord_insertCoord]; ring
  obtain ⟨w, hwC, hw_norm⟩ := hnorm x₀ hx₀_H
  have hw_j : w j = 1 := hC_j w hwC
  obtain ⟨xSeq, wSeq, hreg, hx_lim, hw_lim⟩ := isNormal_iff.mp hw_norm
  have hfun : h = fun z ↦ z j + g₁ (dropCoord j z) - g₂ (dropCoord j z) := funext hh
  have hu₁ : DifferentiableAt ℝ g₁ u := mem_domGradReal_iff.mp hx_dom.1
  have hu₂ : DifferentiableAt ℝ g₂ u := mem_domGradReal_iff.mp hx_dom.2
  have hgrad_h : gradient h x = insertCoord j 1 (gradient g₁ u - gradient g₂ u) := by
    rw [hfun]; exact (gradient_add_comp_dropCoord j g₁ g₂ x hu₁ hu₂).2
  have hw_j_lim : Tendsto (fun k ↦ wSeq k j) atTop (𝓝 1) := by
    rw [← hw_j]
    exact (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j).continuousAt.tendsto.comp hw_lim
  have hev_pos : ∀ᶠ k in atTop, 0 < wSeq k j := hw_j_lim (Ioi_mem_nhds zero_lt_one)
  let w'Seq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ (wSeq k j)⁻¹ • wSeq k
  have hw'_lim : Tendsto w'Seq atTop (𝓝 w) := by
    have hinv : Tendsto (fun k ↦ (wSeq k j)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.comp hw_j_lim
    simpa [w'Seq] using hinv.smul hw_lim
  let uSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ dropCoord j (xSeq k)
  let vSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ dropCoord j (w'Seq k)
  have huSeq_lim : Tendsto uSeq atTop (𝓝 u) := by
    have hu_eq : u = dropCoord j x₀ := by simp [x₀]
    rw [hu_eq]; exact (continuous_dropCoord j).continuousAt.tendsto.comp hx_lim
  have hvSeq_lim_w : Tendsto vSeq atTop (𝓝 (dropCoord j w)) :=
    (continuous_dropCoord j).continuousAt.tendsto.comp hw'_lim
  have hlip₁ : ∀ k, VariationalAnalysis.IsLocallyLipschitzAt g₁ (uSeq k) := fun k ↦
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hg₁ hc₁.continuousAt
  have hlip₂ : ∀ k, VariationalAnalysis.IsLocallyLipschitzAt g₂ (uSeq k) := fun k ↦
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hg₂ hc₂.continuousAt
  have hev_clarke : ∀ᶠ k in atTop,
      vSeq k ∈ VariationalAnalysis.clarkeGradSubdiff (g₁ - g₂) (uSeq k) := by
    filter_upwards [hev_pos] with k hk_pos
    have hreg_k : IsRegularNormal {z | z j + (g₁ - g₂) (dropCoord j z) = 0}
        (xSeq k) (w'Seq k) := by
      have heq_set : {z | z j + (g₁ - g₂) (dropCoord j z) = 0} = {z | h z = 0} := by
        ext z; simp [hh z, sub_eq_add_neg, add_assoc]
      rw [heq_set, isRegularNormal_def]
      change InnerProductSpace.toDual ℝ _ ((wSeq k j)⁻¹ • wSeq k) ∈ _
      rw [map_smul]
      exact VariationalAnalysis.smul_mem_frechetNormalCone (inv_pos.mpr hk_pos).le
        ((isRegularNormal_def _ _ _).mp (hreg k))
    have hx_repr : xSeq k = insertCoord j (-(g₁ - g₂) (uSeq k)) (uSeq k) := by
      have hk_H : h (xSeq k) = 0 := (isRegularNormal_iff.mp (hreg k)).1
      have hsub_u : (g₁ - g₂) (uSeq k) = g₁ (uSeq k) - g₂ (uSeq k) := rfl
      have hkj : xSeq k j = -(g₁ - g₂) (uSeq k) := by linarith [hh (xSeq k), hsub_u]
      nth_rw 1 [← insertCoord_dropCoord j (xSeq k), hkj]
    have hw_repr : w'Seq k = insertCoord j 1 (vSeq k) := by
      have hne : wSeq k j ≠ 0 := hk_pos.ne'
      have hwj : w'Seq k j = 1 := by
        dsimp only [w'Seq]; rw [PiLp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne]
      nth_rw 1 [← insertCoord_dropCoord j (w'Seq k), hwj]
    rw [hx_repr, hw_repr] at hreg_k
    exact mem_clarkeGradSubdiff_of_isRegularNormal_graph j (hc₁.sub hc₂)
      ((hlip₁ k).add (hlip₂ k).neg) hreg_k
  have hev_pq : ∀ᶠ k in atTop,
      ∃ p q : EuclideanSpace ℝ (Fin n),
        p ∈ subdifferential (innerₗ _) (fun z ↦ (g₁ z : EReal)) (uSeq k) ∧
        q ∈ subdifferential (innerₗ _) (fun z ↦ (g₂ z : EReal)) (uSeq k) ∧
        vSeq k = p - q := by
    filter_upwards [hev_clarke] with k hk
    have hsub := VariationalAnalysis.clarkeGradSubdiff_add_subset (hlip₁ k) (hlip₂ k).neg hk
    rw [VariationalAnalysis.clarkeGradSubdiff_neg] at hsub
    obtain ⟨p, hp, y, hy, hpq⟩ := Set.mem_add.mp hsub
    rw [Set.mem_neg] at hy
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hg₁
      hc₁.continuousAt] at hp
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hg₂
      hc₂.continuousAt] at hy
    refine ⟨p, -y, ?_, ?_, by rw [← hpq, sub_neg_eq_add]⟩
    · rw [mem_subdifferential_coe_iff]
      intro z; rw [innerₗ_apply_apply, real_inner_comm]; exact hp z
    · rw [mem_subdifferential_coe_iff]
      intro z; rw [innerₗ_apply_apply, real_inner_comm]; exact hy z
  have hvSeq_lim_grad : Tendsto vSeq atTop (𝓝 (gradient g₁ u - gradient g₂ u)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hev₁ := TauCeti.eventually_forall_mem_subdifferential_norm_sub_le
      (f := fun z ↦ (g₁ z : EReal)) (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
      (by simpa [EReal.toReal_coe] using hu₁.hasGradientAt) (by positivity : 0 < ε / 4)
    have hev₂ := TauCeti.eventually_forall_mem_subdifferential_norm_sub_le
      (f := fun z ↦ (g₂ z : EReal)) (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
      (by simpa [EReal.toReal_coe] using hu₂.hasGradientAt) (by positivity : 0 < ε / 4)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((huSeq_lim.eventually (hev₁.and hev₂)).and hev_pq)
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨⟨hbd₁, hbd₂⟩, p, q, hp, hq, hpq⟩ := hN k hk
    rw [dist_eq_norm, hpq, show p - q - (gradient g₁ u - gradient g₂ u) =
      (p - gradient g₁ u) - (q - gradient g₂ u) by abel]
    calc ‖(p - gradient g₁ u) - (q - gradient g₂ u)‖
        ≤ ‖p - gradient g₁ u‖ + ‖q - gradient g₂ u‖ := norm_sub_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add (hbd₁ p hp) (hbd₂ q hq)
      _ < ε := by linarith
  have hv_eq := tendsto_nhds_unique hvSeq_lim_w hvSeq_lim_grad
  rw [hgrad_h, ← hv_eq, ← hw_j, insertCoord_dropCoord]
  exact hwC

/-- Explicit decomposition characterization of `c-c` surfaces: a function
`h(x) = x^j + g₁(x^{-j}) - g₂(x^{-j})` with convex linear-growth `g₁, g₂` belongs to `ℋ^j_C`
(`C ∈ 𝒞^j`) if and only if every point `x` of `{z | h z = 0}` admits a limiting normal vector
`w ∈ C` to `{z | h z = 0}` at `x`. -/
theorem hasCCDecompWith_iff_forall_isNormal {n : ℕ} (j : Fin (n + 1))
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hC : C ∈ normalizedCompactClass j)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : ConvexOn ℝ Set.univ g₁) (hlin₁ : HasLinearGrowth g₁)
    (hg₂ : ConvexOn ℝ Set.univ g₂) (hlin₂ : HasLinearGrowth g₂)
    (hh : ∀ x, h x = x j + g₁ (dropCoord j x) - g₂ (dropCoord j x)) :
    HasCCDecompWith j C h g₁ g₂ ↔
      ∀ x ∈ {z | h z = 0}, ∃ w ∈ C, IsNormal {z | h z = 0} x w :=
  ⟨fun hd ↦ ccSurfaceFamily_imp_forall_isNormal j hC (mem_ccSurfaceFamily_iff.mpr ⟨g₁, g₂, hd⟩),
   hasCCDecompWith_of_forall_isNormal j hC hg₁ hlin₁ hg₂ hlin₂ hh⟩

/-- Surface-family characterization of `c-c` surfaces: for `C ∈ 𝒞^j` and
`h(x) = x^j + g₁(x^{-j}) - g₂(x^{-j})` with convex linear-growth `g₁, g₂`, `h ∈ ℋ^j_C` if and
only if every `x ∈ {z | h z = 0}` admits a limiting normal vector `w ∈ C` to `{z | h z = 0}` at
`x`. -/
theorem ccSurfaceFamily_iff_forall_isNormal {n : ℕ} (j : Fin (n + 1))
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hC : C ∈ normalizedCompactClass j)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : ConvexOn ℝ Set.univ g₁) (hlin₁ : HasLinearGrowth g₁)
    (hg₂ : ConvexOn ℝ Set.univ g₂) (hlin₂ : HasLinearGrowth g₂)
    (hh : ∀ x, h x = x j + g₁ (dropCoord j x) - g₂ (dropCoord j x)) :
    h ∈ ccSurfaceFamily j C ↔
      ∀ x ∈ {z | h z = 0}, ∃ w ∈ C, IsNormal {z | h z = 0} x w :=
  ⟨ccSurfaceFamily_imp_forall_isNormal j hC,
   fun hnorm ↦ mem_ccSurfaceFamily_iff.mpr
     ⟨g₁, g₂, hasCCDecompWith_of_forall_isNormal j hC hg₁ hlin₁ hg₂ hlin₂ hh hnorm⟩⟩

/-! ### Lemma 2.2 (`lem:2`): Compact envelope duality and differentiability -/

/-- Compact envelope duality and differentiability: if `f : E → EReal` is proper, lower
semicontinuous, and convex on a finite-dimensional Euclidean space `E`, and `C` is a compact set
meeting `dom f^*`, then `envelopeFun f C` is finite with linear growth, satisfies
`∂f_C(x) ∩ C = Arg_C(x) ≠ ∅` and `∂f_C(x) = conv(∂f_C(x) ∩ C)`, coincides with `f` precisely
where `∂f(x) ∩ C ≠ ∅`, and is differentiable at `x` iff `∂f_C(x) ∩ C` is a singleton, in which
case `∂f_C(x) = {∇f_C(x)}` and `∇f_C(x) ∈ C`. -/
theorem envelopeFun_char_of_isCompact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) (hproper : ∃ x, f x ≠ ⊤)
    {C : Set E} (hC_comp : IsCompact C)
    (hC_ne : (C ∩ {y | fenchelConjugate (innerₗ E) f y ≠ ⊤}).Nonempty) :
    HasLinearGrowth (fun x ↦ (envelopeFun f C x).toReal) ∧
      (∀ x, envelopeFun f C x ≠ ⊥ ∧ envelopeFun f C x ≠ ⊤) ∧
      (∀ x, subdifferential (innerₗ E) (envelopeFun f C) x ∩ C = argMaxEnvelope f C x ∧
        (argMaxEnvelope f C x).Nonempty) ∧
      (∀ x, subdifferential (innerₗ E) (envelopeFun f C) x =
        convexHull ℝ (subdifferential (innerₗ E) (envelopeFun f C) x ∩ C)) ∧
      (∀ x, ((subdifferential (innerₗ E) f x ∩ C).Nonempty ↔ f x = envelopeFun f C x) ∧
        (f x = envelopeFun f C x ↔
          subdifferential (innerₗ E) f x ∩ C =
            subdifferential (innerₗ E) (envelopeFun f C) x ∩ C)) ∧
      (∀ x, DifferentiableAt ℝ (fun z ↦ (envelopeFun f C z).toReal) x ↔
        ∃ y, subdifferential (innerₗ E) (envelopeFun f C) x ∩ C = {y}) ∧
      (∀ x, DifferentiableAt ℝ (fun z ↦ (envelopeFun f C z).toReal) x →
        subdifferential (innerₗ E) (envelopeFun f C) x =
          {gradient (fun z ↦ (envelopeFun f C z).toReal) x} ∧
          gradient (fun z ↦ (envelopeFun f C z).toReal) x ∈ C) := by
  have hbounds := envelopeFun_compact_bounds hproper hC_comp hC_ne
  have hinter := subdifferential_envelopeFun_inter hproper hC_comp hC_ne
  have harg : ∀ x, (argMaxEnvelope f C x).Nonempty := fun x ↦
    (argMaxEnvelope_nonempty_and_isCompact hproper hC_comp hC_ne x).1
  have hhull : ∀ x, subdifferential (innerₗ E) (envelopeFun f C) x =
      convexHull ℝ (subdifferential (innerₗ E) (envelopeFun f C) x ∩ C) := fun x ↦ by
    rw [hinter x]; exact subdifferential_envelopeFun_eq_convexHull hproper hC_comp hC_ne x
  have hcontact : ∀ x, ((subdifferential (innerₗ E) f x ∩ C).Nonempty ↔ f x = envelopeFun f C x) ∧
      (f x = envelopeFun f C x ↔
        subdifferential (innerₗ E) f x ∩ C =
          subdifferential (innerₗ E) (envelopeFun f C) x ∩ C) := fun x ↦ by
    have hm := mem_subdifferential_inter_iff_envelopeFun_eq hconv hlsc hbot hproper
      hC_comp hC_ne x
    refine ⟨hm.1, hm.2, fun heq ↦ hm.1.mp ?_⟩
    rw [heq, hinter x]; exact harg x
  have heff_univ : {z : E | envelopeFun f C z ≠ ⊤} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun z ↦ (hbounds.1 z).2
  have hdiff_iff : ∀ x, DifferentiableAt ℝ (fun z ↦ (envelopeFun f C z).toReal) x ↔
      ∃ y, subdifferential (innerₗ E) (envelopeFun f C) x ∩ C = {y} := fun x ↦ by
    have hx_int : x ∈ interior {z : E | envelopeFun f C z ≠ ⊤} := by
      rw [heff_univ, interior_univ]; trivial
    rw [subdifferential_eq_singleton_iff_differentiableAt (envelopeFun_convex_epigraph f C)
      (fun z ↦ (hbounds.1 z).1) hx_int]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨y', hy'⟩ := harg x
      rw [← hinter x, hy, mem_inter_iff, mem_singleton_iff] at hy'
      have hyC : y ∈ C := hy'.1 ▸ hy'.2
      exact ⟨y, by ext z; simp [hy, hyC]⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [hhull x, hy, convexHull_singleton]⟩
  have hdiff_grad : ∀ x, DifferentiableAt ℝ (fun z ↦ (envelopeFun f C z).toReal) x →
      subdifferential (innerₗ E) (envelopeFun f C) x =
        {gradient (fun z ↦ (envelopeFun f C z).toReal) x} ∧
        gradient (fun z ↦ (envelopeFun f C z).toReal) x ∈ C := fun x hd ↦ by
    have hgrad_mem := gradient_toReal_mem_subdifferential (envelopeFun_convex_epigraph f C)
      (fun z ↦ (hbounds.1 z).1) (hbounds.1 x).2 hd
    obtain ⟨y, hy⟩ := (hdiff_iff x).mp hd
    have hsub_sing : subdifferential (innerₗ E) (envelopeFun f C) x = {y} := by
      rw [hhull x, hy, convexHull_singleton]
    have hy_eq : gradient (fun z ↦ (envelopeFun f C z).toReal) x = y := by
      rw [hsub_sing, mem_singleton_iff] at hgrad_mem; exact hgrad_mem
    have hyC : y ∈ C := (show y ∈ subdifferential (innerₗ E) (envelopeFun f C) x ∩ C by
      rw [hy]; rfl).2
    exact ⟨by rw [hy_eq, hsub_sing], hy_eq ▸ hyC⟩
  exact ⟨hbounds.2, hbounds.1, fun x ↦ ⟨hinter x, harg x⟩, hhull, hcontact, hdiff_iff, hdiff_grad⟩

/-! ### Theorem 2.3 (`th:1`): Covering `Σ_{C₁, C₂}(∂f)` by a `c-c` surface -/

private lemma hasLinearGrowth_smul_of_pos {E : Type*} [NormedAddCommGroup E]
    {g : E → ℝ} (hg : HasLinearGrowth g) {c : ℝ} (hc : 0 < c) :
    HasLinearGrowth (fun u ↦ c * g u) := by
  obtain ⟨K, hK, hbd⟩ := hasLinearGrowth_iff.mp hg
  rw [hasLinearGrowth_iff]
  refine ⟨c * K, mul_pos hc hK, fun u ↦ ?_⟩
  rw [abs_mul, abs_of_pos hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd u) hc.le

private lemma mem_subdifferential_smul_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ψ : E → ℝ} {c : ℝ} (hc : 0 < c) {u w : E}
    (hw : ∀ u', ψ u + ⟪u' - u, w⟫_ℝ ≤ ψ u') :
    c • w ∈ subdifferential (innerₗ E) (fun z ↦ ((c * ψ z : ℝ) : EReal)) u := by
  rw [mem_subdifferential_coe_iff]
  intro u'
  rw [innerₗ_apply_apply, real_inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left (hw u') hc.le]

private lemma exists_ccSurfaceFamily_pairSingSet_empty {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EReal} (j : Fin (n + 1))
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hC₁_ne : C₁.Nonempty) (hC₂_ne : C₂.Nonempty)
    (hpos : ∀ y ∈ C₂ - C₁, 0 < y j)
    (hempty : ¬ (pairSingSet (subdifferential (innerₗ _) f) C₁ C₂).Nonempty) :
    ∃ h ∈ ccSurfaceFamily j (rescaleSet j (C₂ - C₁)),
      pairSingSet (subdifferential (innerₗ _) f) C₁ C₂ ⊆ {x | h x = 0} := by
  obtain ⟨y₁, hy₁⟩ := hC₁_ne
  obtain ⟨y₂, hy₂⟩ := hC₂_ne
  have hy_sub : y₂ - y₁ ∈ C₂ - C₁ := Set.sub_mem_sub hy₂ hy₁
  have hy_pos : 0 < (y₂ - y₁) j := hpos _ hy_sub
  set w : EuclideanSpace ℝ (Fin (n + 1)) := ((y₂ - y₁) j)⁻¹ • (y₂ - y₁)
  have hw_j : w j = 1 := by
    dsimp only [w]; rw [PiLp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy_pos.ne']
  let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ ⟪u, dropCoord j w⟫_ℝ
  let g₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 0
  let h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x ↦ x j + g₁ (dropCoord j x) - g₂ (dropCoord j x)
  have hg₁_conv : ConvexOn ℝ Set.univ g₁ := ⟨convex_univ, fun u _ v _ α β _ _ _ ↦ by
    dsimp only [g₁, smul_eq_mul]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]⟩
  have hg₁_lin : HasLinearGrowth g₁ := by
    rw [hasLinearGrowth_iff]
    refine ⟨‖dropCoord j w‖ + 1, by positivity, fun u ↦ ?_⟩
    calc |⟪u, dropCoord j w⟫_ℝ|
        ≤ ‖u‖ * ‖dropCoord j w‖ := abs_real_inner_le_norm u (dropCoord j w)
      _ ≤ (‖dropCoord j w‖ + 1) * (1 + ‖u‖) := by
          nlinarith [norm_nonneg u, norm_nonneg (dropCoord j w)]
  have hg₂_lin : HasLinearGrowth g₂ :=
    hasLinearGrowth_iff.mpr ⟨1, zero_lt_one, fun u ↦ by simp only [g₂, abs_zero]; positivity⟩
  have hdecomp : HasCCDecompWith j (rescaleSet j (C₂ - C₁)) h g₁ g₂ := by
    rw [hasCCDecompWith_def]
    refine ⟨hg₁_conv, hg₁_lin, convexOn_const 0 convex_univ, hg₂_lin, fun _ ↦ rfl,
      fun x _ ↦ ?_⟩
    have hg₁_has : ∀ u, HasGradientAt g₁ (dropCoord j w) u := fun u ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hL : g₁ = InnerProductSpace.toDual ℝ _ (dropCoord j w) := by
        ext z; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      rw [hL]; exact (InnerProductSpace.toDual ℝ _ (dropCoord j w)).hasFDerivAt
    have hg₂_has : ∀ u, HasGradientAt g₂ 0 u := fun u ↦ by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const 0 u
    have hgrad := (gradient_add_comp_dropCoord j g₁ g₂ x
      (hg₁_has (dropCoord j x)).differentiableAt
      (hg₂_has (dropCoord j x)).differentiableAt).2
    rw [(hg₁_has (dropCoord j x)).gradient, (hg₂_has (dropCoord j x)).gradient, sub_zero,
      ← hw_j, insertCoord_dropCoord] at hgrad
    change gradient h x ∈ rescaleSet j (C₂ - C₁)
    rw [hgrad]
    exact mem_rescaleSet_iff.mpr ⟨y₂ - y₁, hy_sub, rfl⟩
  exact ⟨h, mem_ccSurfaceFamily_iff.mpr ⟨g₁, g₂, hdecomp⟩,
    fun x hx ↦ False.elim (hempty ⟨x, hx⟩)⟩

private lemma exists_ccSurfaceFamily_pairSingSet_nonempty {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) (j : Fin (n + 1))
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hC₁_comp : IsCompact C₁) (hC₁_ne : C₁.Nonempty)
    (hC₂_comp : IsCompact C₂) (hC₂_ne : C₂.Nonempty)
    (hpos : ∀ y ∈ C₂ - C₁, 0 < y j)
    (hne : (pairSingSet (subdifferential (innerₗ _) f) C₁ C₂).Nonempty) :
    ∃ h ∈ ccSurfaceFamily j (rescaleSet j (C₂ - C₁)),
      pairSingSet (subdifferential (innerₗ _) f) C₁ C₂ ⊆ {x | h x = 0} := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [mem_pairSingSet_iff] at hx₀
  obtain ⟨y₁, hy₁_sub, hy₁_C₁⟩ := hx₀.1
  obtain ⟨y₂, hy₂_sub, hy₂_C₂⟩ := hx₀.2
  have hproper : ∃ x, f x ≠ ⊤ := ⟨x₀, ne_top_of_mem_subdifferential (innerₗ _) hy₁_sub⟩
  have hy₁_top := fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ _) hy₁_sub
  have hy₂_top := fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ _) hy₂_sub
  have hy₁_bot := fenchelConjugate_ne_bot (innerₗ _) hproper.choose_spec y₁
  have hy₂_bot := fenchelConjugate_ne_bot (innerₗ _) hproper.choose_spec y₂
  set C : Set (EuclideanSpace ℝ (Fin (n + 1))) := C₁ ∪ C₂
  have hC_comp : IsCompact C := hC₁_comp.union hC₂_comp
  have hC_ne : (C ∩ {y | fenchelConjugate (innerₗ _) f y ≠ ⊤}).Nonempty :=
    ⟨y₁, Set.mem_union_left C₂ hy₁_C₁, hy₁_top⟩
  have hchar := envelopeFun_char_of_isCompact hconv hlsc hbot hproper hC_comp hC_ne
  let φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ (envelopeFun f C x).toReal
  have hfin := hchar.2.1
  have hlin_φ := hchar.1
  have hφ_coe : ∀ x, (φ x : EReal) = envelopeFun f C x := fun x ↦
    EReal.coe_toReal (hfin x).2 (hfin x).1
  have hconv_φ : ConvexOn ℝ Set.univ φ := by
    have hc := convexOn_toReal (envelopeFun_convex_epigraph f C) (fun x ↦ (hfin x).1)
    have hu : {x | envelopeFun f C x ≠ ⊤} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ (hfin x).2
    rwa [hu] at hc
  obtain ⟨a_att, ha_att, ha_max⟩ := hC₁_comp.exists_isMaxOn hC₁_ne
    (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j).continuousOn
  obtain ⟨b_att, hb_att, hb_min⟩ := hC₂_comp.exists_isMinOn hC₂_ne
    (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j).continuousOn
  set a : ℝ := a_att j
  set b : ℝ := b_att j
  have hC₁_le : ∀ y ∈ C₁, y j ≤ a := fun y hy ↦ ha_max hy
  have hC₂_ge : ∀ y ∈ C₂, b ≤ y j := fun y hy ↦ hb_min hy
  have hab : a < b := by
    have hp := hpos _ (Set.sub_mem_sub hb_att ha_att)
    change b_att j - a_att j > 0 at hp
    linarith
  have hy₁_a : y₁ j ≤ a := hC₁_le y₁ hy₁_C₁
  have hy₂_b : b ≤ y₂ j := hC₂_ge y₂ hy₂_C₂
  set c₁ : ℝ := (fenchelConjugate (innerₗ _) f y₁).toReal
  set c₂ : ℝ := (fenchelConjugate (innerₗ _) f y₂).toReal
  have hc₁_φ : ∀ x, ⟪x, y₁⟫_ℝ - c₁ ≤ φ x := fun x ↦ by
    rw [← EReal.coe_le_coe_iff, hφ_coe x, EReal.coe_sub, EReal.coe_toReal hy₁_top hy₁_bot,
      envelopeFun_apply]
    exact le_iSup₂ (f := fun z _ ↦ ((⟪x, z⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ _) f z)
      y₁ (Set.mem_union_left C₂ hy₁_C₁)
  have hc₂_φ : ∀ x, ⟪x, y₂⟫_ℝ - c₂ ≤ φ x := fun x ↦ by
    rw [← EReal.coe_le_coe_iff, hφ_coe x, EReal.coe_sub, EReal.coe_toReal hy₂_top hy₂_bot,
      envelopeFun_apply]
    exact le_iSup₂ (f := fun z _ ↦ ((⟪x, z⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ _) f z)
      y₂ (Set.mem_union_right C₁ hy₂_C₂)
  let r₁ : ℝ := (2 * a + b) / 3
  let r₂ : ℝ := (a + 2 * b) / 3
  have hr₁_Ioo : r₁ ∈ Set.Ioo a b := ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩
  have hr₂_Ioo : r₂ ∈ Set.Ioo a b := ⟨by dsimp [r₂]; linarith, by dsimp [r₂]; linarith⟩
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr_sub_pos : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ (r₂ - r₁)⁻¹ * saddleFun j φ r₂ u
  let g₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ (r₂ - r₁)⁻¹ * saddleFun j φ r₁ u
  let h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x ↦ x j + g₁ (dropCoord j x) - g₂ (dropCoord j x)
  have hsad₁ := saddleFun_convex_linearGrowth j hconv_φ hlin_φ hr₁_Ioo hy₁_a hy₂_b hc₁_φ hc₂_φ
  have hsad₂ := saddleFun_convex_linearGrowth j hconv_φ hlin_φ hr₂_Ioo hy₁_a hy₂_b hc₁_φ hc₂_φ
  have hg₁_conv : ConvexOn ℝ Set.univ g₁ := hsad₂.1.smul (inv_pos.mpr hr_sub_pos).le
  have hg₁_lin : HasLinearGrowth g₁ :=
    hasLinearGrowth_smul_of_pos hsad₂.2 (inv_pos.mpr hr_sub_pos)
  have hg₂_conv : ConvexOn ℝ Set.univ g₂ := hsad₁.1.smul (inv_pos.mpr hr_sub_pos).le
  have hg₂_lin : HasLinearGrowth g₂ :=
    hasLinearGrowth_smul_of_pos hsad₁.2 (inv_pos.mpr hr_sub_pos)
  have hfun_env : (fun z ↦ (φ z : EReal)) = envelopeFun f C := funext hφ_coe
  have hinterp : ∀ (x z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ),
      z₁ ∈ subdifferential (innerₗ _) (envelopeFun f C) x ∩ C₁ →
      z₂ ∈ subdifferential (innerₗ _) (envelopeFun f C) x ∩ C₂ →
      r ∈ Set.Ioo a b →
      insertCoord j r
        (((z₂ j - r) / (z₂ j - z₁ j)) • dropCoord j z₁ +
          ((r - z₁ j) / (z₂ j - z₁ j)) • dropCoord j z₂) ∈
        subdifferential (innerₗ _) (fun z ↦ (φ z : EReal))
          (insertCoord j (x j) (dropCoord j x)) := by
    intro x z₁ z₂ r ⟨hz₁_sub, hz₁_C₁⟩ ⟨hz₂_sub, hz₂_C₂⟩ hr_Ioo
    have hz₁_a : z₁ j ≤ a := hC₁_le z₁ hz₁_C₁
    have hz₂_b : b ≤ z₂ j := hC₂_ge z₂ hz₂_C₂
    have hdz_pos : 0 < z₂ j - z₁ j := by linarith [hr_Ioo.1, hr_Ioo.2]
    set α : ℝ := (z₂ j - r) / (z₂ j - z₁ j)
    set β : ℝ := (r - z₁ j) / (z₂ j - z₁ j)
    have hα : 0 ≤ α := div_nonneg (by linarith [hr_Ioo.2]) hdz_pos.le
    have hβ : 0 ≤ β := div_nonneg (by linarith [hr_Ioo.1]) hdz_pos.le
    have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [hdz_pos.ne']; ring
    have hcomb_j : α * z₁ j + β * z₂ j = r := by
      dsimp only [α, β]; field_simp [hdz_pos.ne']; ring
    have hcomb_vec : insertCoord j r (α • dropCoord j z₁ + β • dropCoord j z₂) =
        α • z₁ + β • z₂ := by
      rw [← hcomb_j, insertCoord_add, insertCoord_smul, insertCoord_smul,
        insertCoord_dropCoord, insertCoord_dropCoord]
    rw [insertCoord_dropCoord, hfun_env, hcomb_vec]
    exact convex_subdifferential (innerₗ _) (envelopeFun f C) x hz₁_sub hz₂_sub hα hβ hαβ
  have hpair_eq_zero : ∀ x,
      x ∈ pairSingSet (subdifferential (innerₗ _) (envelopeFun f C)) C₁ C₂ ↔ h x = 0 := by
    intro x
    constructor
    · intro hx
      rw [mem_pairSingSet_iff] at hx
      obtain ⟨z₁, hz₁⟩ := hx.1
      obtain ⟨z₂, hz₂⟩ := hx.2
      have h1 := (saddleFun_subdiff_iff j hconv_φ hlin_φ hr₁_Ioo hy₁_a hy₂_b hc₁_φ hc₂_φ
        (x j) (dropCoord j x) _).2 (hinterp x z₁ z₂ r₁ hz₁ hz₂ hr₁_Ioo)
      have h2 := (saddleFun_subdiff_iff j hconv_φ hlin_φ hr₂_Ioo hy₁_a hy₂_b hc₁_φ hc₂_φ
        (x j) (dropCoord j x) _).2 (hinterp x z₁ z₂ r₂ hz₁ hz₂ hr₂_Ioo)
      rw [insertCoord_dropCoord] at h1 h2
      dsimp only [h, g₁, g₂]
      rw [h1, h2]
      field_simp [hr_sub_pos.ne']; ring
    · intro hx0
      set s : ℝ := x j
      set u : EuclideanSpace ℝ (Fin n) := dropCoord j x
      have hs_eq : -(saddleFun j φ r₂ u - saddleFun j φ r₁ u) / (r₂ - r₁) = s := by
        have hx0' : s + (r₂ - r₁)⁻¹ * saddleFun j φ r₂ u -
            (r₂ - r₁)⁻¹ * saddleFun j φ r₁ u = 0 := hx0
        field_simp [hr_sub_pos.ne'] at hx0' ⊢; linarith
      obtain ⟨r, hr_Icc, hr_t⟩ := exists_mem_Icc_concave_mvt hr₁_Ioo.1 hr₁₂ hr₂_Ioo.2
        (saddleFun_concave j hconv_φ hlin_φ hy₁_a hy₂_b hc₁_φ hc₂_φ u)
      have ht_sub : ∀ t' ∈ Set.Ioo a b,
          -saddleFun j φ r u + s * (t' - r) ≤ -saddleFun j φ t' u := fun t' ht' ↦ by
        have hmt := hr_t t' ht'; rwa [hs_eq] at hmt
      have hr_Ioo : r ∈ Set.Ioo a b :=
        ⟨lt_of_lt_of_le hr₁_Ioo.1 hr_Icc.1, lt_of_le_of_lt hr_Icc.2 hr₂_Ioo.2⟩
      obtain ⟨w, hw⟩ := ConvexOn.exists_forall_add_inner_le isOpen_univ
        (saddleFun_convex_linearGrowth j hconv_φ hlin_φ hr_Ioo hy₁_a hy₂_b hc₁_φ hc₂_φ).1
        (Set.mem_univ u)
      have hy_sub : insertCoord j r w ∈
          subdifferential (innerₗ _) (fun z ↦ (φ z : EReal)) (insertCoord j s u) :=
        ((saddleFun_subdiff_iff j hconv_φ hlin_φ hr_Ioo hy₁_a hy₂_b hc₁_φ hc₂_φ s u w).1).mpr
          ⟨fun u' ↦ hw u' (Set.mem_univ u'), ht_sub⟩
      rw [insertCoord_dropCoord, hfun_env, hchar.2.2.2.1 x] at hy_sub
      rw [mem_pairSingSet_iff]
      constructor
      · by_contra h_emp
        rw [Set.not_nonempty_iff_eq_empty] at h_emp
        have hsub_C₂ : subdifferential (innerₗ _) (envelopeFun f C) x ∩ C ⊆ {z | b ≤ z j} := by
          rintro z ⟨hz_sub, hz₁ | hz₂⟩
          · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp h_emp) z ⟨hz_sub, hz₁⟩)
          · exact hC₂_ge z hz₂
        have hconv_B : Convex ℝ {z : EuclideanSpace ℝ (Fin (n + 1)) | b ≤ z j} :=
          fun p hp q hq α β hα hβ hαβ ↦ by
            have h1 := mul_le_mul_of_nonneg_left (show b ≤ p j from hp) hα
            have h2 := mul_le_mul_of_nonneg_left (show b ≤ q j from hq) hβ
            change b ≤ (α • p + β • q) j
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            nlinarith [show α * b + β * b = b by rw [← add_mul, hαβ, one_mul]]
        have hy_ge : b ≤ (insertCoord j r w) j := convexHull_min hsub_C₂ hconv_B hy_sub
        rw [insertCoord_apply_self] at hy_ge; linarith [hr_Ioo.2]
      · by_contra h_emp
        rw [Set.not_nonempty_iff_eq_empty] at h_emp
        have hsub_C₁ : subdifferential (innerₗ _) (envelopeFun f C) x ∩ C ⊆ {z | z j ≤ a} := by
          rintro z ⟨hz_sub, hz₁ | hz₂⟩
          · exact hC₁_le z hz₁
          · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp h_emp) z ⟨hz_sub, hz₂⟩)
        have hconv_A : Convex ℝ {z : EuclideanSpace ℝ (Fin (n + 1)) | z j ≤ a} :=
          fun p hp q hq α β hα hβ hαβ ↦ by
            have h1 := mul_le_mul_of_nonneg_left (show p j ≤ a from hp) hα
            have h2 := mul_le_mul_of_nonneg_left (show q j ≤ a from hq) hβ
            change (α • p + β • q) j ≤ a
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            nlinarith [show α * a + β * a = a by rw [← add_mul, hαβ, one_mul]]
        have hy_le : (insertCoord j r w) j ≤ a := convexHull_min hsub_C₁ hconv_A hy_sub
        rw [insertCoord_apply_self] at hy_le; linarith [hr_Ioo.1]
  have hdecomp : HasCCDecompWith j (rescaleSet j (C₂ - C₁)) h g₁ g₂ := by
    rw [hasCCDecompWith_def]
    refine ⟨hg₁_conv, hg₁_lin, hg₂_conv, hg₂_lin, fun _ ↦ rfl, fun x hx_dom ↦ ?_⟩
    set u : EuclideanSpace ℝ (Fin n) := dropCoord j x
    set x' : EuclideanSpace ℝ (Fin (n + 1)) := insertCoord j (-(g₁ u - g₂ u)) u
    have hx'_zero : h x' = 0 := by
      dsimp only [h, x']; simp only [insertCoord_apply_self, dropCoord_insertCoord]; ring
    have hx'_pair := (hpair_eq_zero x').mpr hx'_zero
    rw [mem_pairSingSet_iff] at hx'_pair
    obtain ⟨z₁, hz₁⟩ := hx'_pair.1
    obtain ⟨z₂, hz₂⟩ := hx'_pair.2
    have hz₁_a : z₁ j ≤ a := hC₁_le z₁ hz₁.2
    have hz₂_b : b ≤ z₂ j := hC₂_ge z₂ hz₂.2
    have hdz_pos : 0 < z₂ j - z₁ j := by linarith
    set w₁ : EuclideanSpace ℝ (Fin n) :=
      ((z₂ j - r₁) / (z₂ j - z₁ j)) • dropCoord j z₁ +
        ((r₁ - z₁ j) / (z₂ j - z₁ j)) • dropCoord j z₂
    set w₂ : EuclideanSpace ℝ (Fin n) :=
      ((z₂ j - r₂) / (z₂ j - z₁ j)) • dropCoord j z₁ +
        ((r₂ - z₁ j) / (z₂ j - z₁ j)) • dropCoord j z₂
    have hs₁ := ((saddleFun_subdiff_iff j hconv_φ hlin_φ hr₁_Ioo hy₁_a hy₂_b hc₁_φ hc₂_φ
      (x' j) (dropCoord j x') w₁).1).mp (hinterp x' z₁ z₂ r₁ hz₁ hz₂ hr₁_Ioo)
    have hs₂ := ((saddleFun_subdiff_iff j hconv_φ hlin_φ hr₂_Ioo hy₁_a hy₂_b hc₁_φ hc₂_φ
      (x' j) (dropCoord j x') w₂).1).mp (hinterp x' z₁ z₂ r₂ hz₁ hz₂ hr₂_Ioo)
    have hw₁_sub : (r₂ - r₁)⁻¹ • w₁ ∈ subdifferential (innerₗ _) (fun z ↦ (g₂ z : EReal)) u :=
      mem_subdifferential_smul_of_pos (inv_pos.mpr hr_sub_pos) (by simpa [x'] using hs₁.1)
    have hw₂_sub : (r₂ - r₁)⁻¹ • w₂ ∈ subdifferential (innerₗ _) (fun z ↦ (g₁ z : EReal)) u :=
      mem_subdifferential_smul_of_pos (inv_pos.mpr hr_sub_pos) (by simpa [x'] using hs₂.1)
    have hdiff₁ : DifferentiableAt ℝ g₁ u := mem_domGradReal_iff.mp hx_dom.1
    have hdiff₂ : DifferentiableAt ℝ g₂ u := mem_domGradReal_iff.mp hx_dom.2
    have hgrad₁ : gradient g₁ u = (r₂ - r₁)⁻¹ • w₂ := by
      simpa [EReal.toReal_coe] using gradient_toReal_eq_of_mem_subdifferential hw₂_sub
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
        (by simpa [EReal.toReal_coe] using hdiff₁)
    have hgrad₂ : gradient g₂ u = (r₂ - r₁)⁻¹ • w₁ := by
      simpa [EReal.toReal_coe] using gradient_toReal_eq_of_mem_subdifferential hw₁_sub
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
        (by simpa [EReal.toReal_coe] using hdiff₂)
    have hw_diff : (r₂ - r₁)⁻¹ • w₂ - (r₂ - r₁)⁻¹ • w₁ =
        ((z₂ - z₁) j)⁻¹ • (dropCoord j z₂ - dropCoord j z₁) := by
      dsimp only [w₁, w₂]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hr_sub_pos.ne', hdz_pos.ne']
      ring
    have hres : insertCoord j 1 (((z₂ - z₁) j)⁻¹ • (dropCoord j z₂ - dropCoord j z₁)) =
        ((z₂ - z₁) j)⁻¹ • (z₂ - z₁) := by
      have hj : ((z₂ - z₁) j)⁻¹ * (z₂ - z₁) j = 1 := inv_mul_cancel₀ hdz_pos.ne'
      nth_rw 1 [← hj]; rw [← dropCoord_sub, insertCoord_smul, insertCoord_dropCoord]
    have hgrad_h := (gradient_add_comp_dropCoord j g₁ g₂ x hdiff₁ hdiff₂).2
    change gradient h x ∈ rescaleSet j (C₂ - C₁)
    rw [hgrad_h, hgrad₁, hgrad₂, hw_diff, hres]
    exact mem_rescaleSet_iff.mpr ⟨z₂ - z₁, Set.sub_mem_sub hz₂.2 hz₁.2, rfl⟩
  refine ⟨h, mem_ccSurfaceFamily_iff.mpr ⟨g₁, g₂, hdecomp⟩, fun x hx ↦ ?_⟩
  rw [mem_pairSingSet_iff] at hx
  obtain ⟨w₁, hw₁_sub, hw₁_C₁⟩ := hx.1
  obtain ⟨w₂, hw₂_sub, hw₂_C₂⟩ := hx.2
  have hx_C : (subdifferential (innerₗ _) f x ∩ C).Nonempty :=
    ⟨w₁, hw₁_sub, Set.mem_union_left C₂ hw₁_C₁⟩
  have hsub_eq := (hchar.2.2.2.2.1 x).2.mp ((hchar.2.2.2.2.1 x).1.mp hx_C)
  have hw₁_mem : w₁ ∈ subdifferential (innerₗ _) f x ∩ C :=
    ⟨hw₁_sub, Set.mem_union_left C₂ hw₁_C₁⟩
  have hw₂_mem : w₂ ∈ subdifferential (innerₗ _) f x ∩ C :=
    ⟨hw₂_sub, Set.mem_union_right C₁ hw₂_C₂⟩
  rw [hsub_eq] at hw₁_mem hw₂_mem
  exact (hpair_eq_zero x).mp (mem_pairSingSet_iff.mpr ⟨⟨w₁, hw₁_mem.1, hw₁_C₁⟩,
    ⟨w₂, hw₂_mem.1, hw₂_C₂⟩⟩)

/-- Pairwise singular-set covering: for a closed convex function `f : ℝ^{n+1} → ℝ ∪ {+∞}`,
coordinate `j`, and nonempty compact sets `C₁, C₂` with `y^j > 0` for all `y ∈ C₂ - C₁`, there
exists a `c-c` surface `h ∈ ℋ^j_{θ^j(C₂ - C₁)}` whose zero set contains `Σ_{C₁, C₂}(∂f)`. -/
theorem exists_ccSurfaceFamily_pairSingSet {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) (j : Fin (n + 1))
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hC₁_comp : IsCompact C₁) (hC₁_ne : C₁.Nonempty)
    (hC₂_comp : IsCompact C₂) (hC₂_ne : C₂.Nonempty)
    (hpos : ∀ y ∈ C₂ - C₁, 0 < y j) :
    ∃ h ∈ ccSurfaceFamily j (rescaleSet j (C₂ - C₁)),
      pairSingSet (subdifferential (innerₗ _) f) C₁ C₂ ⊆ {x | h x = 0} := by
  by_cases hne : (pairSingSet (subdifferential (innerₗ _) f) C₁ C₂).Nonempty
  · exact exists_ccSurfaceFamily_pairSingSet_nonempty hconv hlsc hbot j hC₁_comp hC₁_ne hC₂_comp
      hC₂_ne hpos hne
  · exact exists_ccSurfaceFamily_pairSingSet_empty j hC₁_ne hC₂_ne hpos hne

end

end Papers.arxiv_2212_09954

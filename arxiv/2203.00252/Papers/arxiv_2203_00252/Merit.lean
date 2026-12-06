module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v1), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00252.Defs
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.Minimax.SionMinimax
public import PaperLib.Optimization.TrustRegion.Stationarity

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Primal–Dual Merit Functions and Infimal-Convolution Representations (Section 2.3)

Formalizes Section 2.3 of Xin Jiang and Lieven Vandenberghe,
*"Bregman three-operator splitting methods"* (`arXiv:2203.00252`):

* Unconstrained duality gap `dualityGap` `(e-gap2)` and restricted primal–dual merit function
  `meritFun` `(e-merit)`.
* Infimal-convolution representations `iSup_mem_erealLagrangian_eq_infConv`,
  `iInf_mem_erealLagrangian_eq_infConv`, `meritFun_eq_infConv`, and `meritFun_eq_iInf_infConv`
  `(e-min-gap-prob)`.
* Bounded-domain collapse `meritFun_eq_dualityGap_of_subset`.
* Nonnegativity, vanishing at optimal solutions, normal-cone inclusion, and exact optimality
  characterization `isOptimalPair_of_meritFun_eq_zero` when `x⋆ ∈ interior X` and
  `z⋆ ∈ interior Z`.
-/

public section

noncomputable section

open Filter Set Topology
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 charIndicator infConv supportFun)
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00252

section PrivateHelpers

private lemma add_biSup_coe {α : Type*} {s : Set α} (hs : s.Nonempty) (c : ℝ) (φ : α → EReal) :
    (c : EReal) + (⨆ a ∈ s, φ a) = ⨆ a ∈ s, ((c : EReal) + φ a) := by
  have : Nonempty s := hs.to_subtype; simp only [iSup_subtype', EReal.add_iSup_coe]

private lemma ereal_sub_neg_add_neg {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    -(-a - b) = a + b := by
  cases a <;> cases b <;> simp_all [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, add_comm]

private lemma iInf_add_ereal {ι : Type*} (u : ι → EReal) (c : EReal) (hu : ∀ i, u i ≠ ⊥)
    (hc : c ≠ ⊥) (hiu : (⨅ i, u i) ≠ ⊥) : (⨅ i, u i) + c = ⨅ i, (u i + c) := by
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · rw [EReal.add_top_of_ne_bot hiu]
    exact (eq_top_iff.2 (le_iInf fun i ↦ by rw [EReal.add_top_of_ne_bot (hu i)])).symm
  · rw [← EReal.coe_toReal hc_top hc, EReal.iInf_add_coe]

private lemma iInf_add_iInf_ereal {ι κ : Type*} (u : ι → EReal) (v : κ → EReal)
    (hu : ∀ i, u i ≠ ⊥) (hv : ∀ j, v j ≠ ⊥) (hiu : (⨅ i, u i) ≠ ⊥) (hiv : (⨅ j, v j) ≠ ⊥) :
    (⨅ i, u i) + (⨅ j, v j) = ⨅ i, ⨅ j, (u i + v j) := by
  rw [iInf_add_ereal u _ hu hiv hiu]; refine iInf_congr fun i ↦ ?_
  rw [add_comm, iInf_add_ereal v (u i) hv (hu i) hiv]; exact iInf_congr fun j ↦ add_comm _ _

private lemma add_extDomFun_eq_top {E : Type*} {f : E → EReal} {D : Set E} {h : E → ℝ}
    (hf_bot : ∀ u, f u ≠ ⊥) {x : E} (hx : x ∉ effDom f ∩ D) : (f + extDomFun D h) x = ⊤ := by
  simp only [mem_inter_iff, mem_effDom_iff, not_and] at hx; rw [Pi.add_apply]
  by_cases hfx : f x = ⊤
  · rw [hfx, EReal.top_add_of_ne_bot (extDomFun_ne_bot D h x)]
  · rw [extDomFun_of_notMem (hx hfx), EReal.add_top_of_ne_bot (hf_bot x)]

private lemma add_extDomFun_ne_bot {E : Type*} {f : E → EReal} {D : Set E} {h : E → ℝ}
    (hf_bot : ∀ u, f u ≠ ⊥) {x : E} (hxD : x ∈ D) : (f + extDomFun D h) x ≠ ⊥ := by
  rw [Pi.add_apply, extDomFun_of_mem hxD]
  exact EReal.add_ne_bot_iff.2 ⟨hf_bot x, EReal.coe_ne_bot _⟩

private lemma add_extDomFun_ne_top {E : Type*} {f : E → EReal} {D : Set E} {h : E → ℝ}
    {x : E} (hx : x ∈ effDom f ∩ D) : (f + extDomFun D h) x ≠ ⊤ := by
  rw [Pi.add_apply, extDomFun_of_mem hx.2]
  exact EReal.add_ne_top (mem_effDom_iff.1 hx.1) (EReal.coe_ne_top _)

private lemma supportFun_ne_bot_of {G H : Type*} [AddCommMonoid G] [Module ℝ G]
    [AddCommMonoid H] [Module ℝ H] (B : G →ₗ[ℝ] H →ₗ[ℝ] ℝ) {K : Set G} (hK : K.Nonempty)
    (y : H) : supportFun B K y ≠ ⊥ := fun hb ↦
  let ⟨_, hu⟩ := hK
  EReal.coe_ne_bot _ (le_bot_iff.1 ((VariationalAnalysis.le_supportFun B hu y).trans_eq hb))

private lemma inner_sub_toReal_le_fenchelConjugate {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {φ : G → EReal} {x y : G} (hx_top : φ x ≠ ⊤) (hx_bot : φ x ≠ ⊥)
    (hy_top : fenchelConjugate (innerₗ G) φ y ≠ ⊤)
    (hy_bot : fenchelConjugate (innerₗ G) φ y ≠ ⊥) :
    ⟪x, y⟫_ℝ - (φ x).toReal ≤ (fenchelConjugate (innerₗ G) φ y).toReal := by
  have h := TauCeti.sub_le_fenchelConjugate (innerₗ G) φ x y
  rwa [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot,
    innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h

private lemma inner_le_add_fenchelConjugate {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {φ : G → EReal} {x y : G} (hx : φ x ≠ ⊥)
    (hy : fenchelConjugate (innerₗ G) φ y ≠ ⊥) :
    (⟪x, y⟫_ℝ : EReal) ≤ φ x + fenchelConjugate (innerₗ G) φ y := by
  simpa [innerₗ_apply_apply] using TauCeti.le_add_fenchelConjugate (innerₗ G) hx hy

private lemma inner_le_add_extDomFun_fenchelConjugate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {D : Set E} {h : E → ℝ} (hf : ∀ u, f u ≠ ⊥)
    {x₀ : E} (hx₀ : x₀ ∈ effDom f ∩ D) (x y : E) :
    (⟪x, y⟫_ℝ : EReal) ≤
      f x + extDomFun D h x + fenchelConjugate (innerₗ E) (f + extDomFun D h) y := by
  have hbot := TauCeti.fenchelConjugate_ne_bot (innerₗ E) (add_extDomFun_ne_top (h := h) hx₀) y
  by_cases hx : x ∈ effDom f ∩ D
  · exact inner_le_add_fenchelConjugate (add_extDomFun_ne_bot hf hx.2) hbot
  · rw [← Pi.add_apply, add_extDomFun_eq_top hf hx, EReal.top_add_of_ne_bot hbot]; exact le_top

private lemma le_coe_pair_of_add_le_zero {a b : ℝ} {σ₁ σ₂ : EReal} (h1 : (a : EReal) ≤ σ₁)
    (h2 : (b : EReal) ≤ σ₂) (hle : ((-(a + b) : ℝ) : EReal) + σ₁ + σ₂ ≤ 0) :
    σ₁ ≤ (a : EReal) ∧ σ₂ ≤ (b : EReal) := by
  have hbot₁ : σ₁ ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot a (le_bot_iff.1 (h1.trans_eq hb))
  have hbot₂ : σ₂ ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot b (le_bot_iff.1 (h2.trans_eq hb))
  have htop₁ : σ₁ ≠ ⊤ := fun ht ↦ EReal.coe_ne_top 0 (top_le_iff.1 (by rwa [ht,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot hbot₂] at hle))
  have htop₂ : σ₂ ≠ ⊤ := fun ht ↦ EReal.coe_ne_top 0 (top_le_iff.1 (by rwa [ht,
    EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hbot₁⟩)] at hle))
  rw [← EReal.coe_toReal htop₁ hbot₁, EReal.coe_le_coe_iff] at h1
  rw [← EReal.coe_toReal htop₂ hbot₂, EReal.coe_le_coe_iff] at h2
  rw [← EReal.coe_toReal htop₁ hbot₁, ← EReal.coe_toReal htop₂ hbot₂] at hle ⊢
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_nonpos] at hle
  exact ⟨EReal.coe_le_coe_iff.2 (by linarith), EReal.coe_le_coe_iff.2 (by linarith)⟩

private lemma normalCone_mem_of_supportFun_le {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {K : Set G} {p w : G} (hp : p ∈ K)
    (hle : supportFun (innerₗ G) K w ≤ (⟪p, w⟫_ℝ : EReal)) :
    w ∈ Optimization.normalCone K p := ⟨hp, fun q hq ↦ by
  have h1 := (VariationalAnalysis.le_supportFun (innerₗ G) hq w).trans hle
  rw [innerₗ_apply_apply, EReal.coe_le_coe_iff] at h1; rw [inner_sub_right, sub_nonpos]
  linarith [real_inner_comm w q, real_inner_comm w p]⟩

private lemma interior_segment_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set V} {p : V} (hp : p ∈ interior K) (q : V) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (1 - t) • p + t • q ∈ K := by
  have ht0 : Tendsto (fun t : ℝ ↦ (1 - t) • p + t • q) (𝓝 0) (𝓝 p) := by
    simpa using (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) • p + t • q).tendsto 0
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 - t) • p + t • q ∈ interior K :=
    nhdsWithin_le_nhds (ht0 (isOpen_interior.mem_nhds hp))
  obtain ⟨t, htK, ht01⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨t, ht01, interior_subset htK⟩

private lemma biconjugate_le_self {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (φ : G → EReal) : fenchelConjugate (innerₗ G) (fenchelConjugate (innerₗ G) φ) ≤ φ := by
  have h := TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ G) φ; rwa [flip_innerₗ] at h

private lemma real_le_of_convexOn_interior_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K D : Set V} {φ : V → ℝ} (hconv : ConvexOn ℝ D φ) {p : V}
    (hpK : p ∈ interior K) (hpD : p ∈ D) (b : ℝ) (hb : φ p ≤ b)
    (hbd : ∀ q ∈ K ∩ D, b ≤ φ q) {q : V} (hqD : q ∈ D) : b ≤ φ q := by
  obtain ⟨t, ht, htK⟩ := interior_segment_mem hpK q
  have hle := (hbd _ ⟨htK, hconv.1 hpD hqD (sub_nonneg.2 ht.2.le) ht.1.le
    (sub_add_cancel 1 t)⟩).trans (hconv.2 hpD hqD (sub_nonneg.2 ht.2.le) ht.1.le
    (sub_add_cancel 1 t))
  simp only [smul_eq_mul] at hle
  exact (mul_le_mul_iff_right₀ ht.1).1 (by
    linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.2 ht.2.le)])

private lemma biconjugate_infConv_supportFun_eq {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {φ : G → EReal} {K : Set G} (hφ_lsc : LowerSemicontinuous φ)
    (hφ_conv : Convex ℝ {p : G × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hφ_bot : ∀ y, φ y ≠ ⊥)
    (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (w : G) :
    (⨆ v ∈ K, ((⟪v, w⟫_ℝ : EReal) - fenchelConjugate (innerₗ G) φ v)) =
      infConv φ (supportFun (innerₗ G) K) w := by
  let L : G → G → EReal := fun y v ↦ φ y + ((⟪v, w - y⟫_ℝ : ℝ) : EReal)
  have hL_top {y} (ht : φ y = ⊤) : (fun v ↦ L y v) = fun _ ↦ ⊤ := funext fun _ ↦ by
    dsimp only [L]; rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  have hL_coe (y : G) (hne : φ y ≠ ⊤) : (fun v ↦ L y v) =
      fun v ↦ (((φ y).toReal + ⟪v, w - y⟫_ℝ : ℝ) : EReal) := funext fun _ ↦ by
    dsimp only [L]; conv_lhs => rw [← EReal.coe_toReal hne (hφ_bot y), ← EReal.coe_add]
  have hlsc : ∀ v ∈ K, LowerSemicontinuousOn (fun y ↦ L y v) univ := fun v _ ↦
    (hφ_lsc.add' (continuous_coe_real_ereal.comp (continuous_const.inner
      (continuous_const.sub continuous_id))).lowerSemicontinuous fun y ↦ EReal.continuousAt_add
      (.inr (EReal.coe_ne_bot _)) (.inl (hφ_bot y))).lowerSemicontinuousOn univ
  have hqconv : ∀ v ∈ K, QuasiconvexOn ℝ univ (fun y ↦ L y v) := fun v _ ↦ by
    refine Convex.quasiconvexOn_of_convex_le convex_univ fun b y₁ hy₁ y₂ hy₂ c d hc hd hcd ↦ ?_
    rcases eq_or_ne b (⊤ : EReal) with rfl | hb_top; · exact le_top (a := L (c • y₁ + d • y₂) v)
    have hb_bot : b ≠ ⊥ := fun hb ↦ (EReal.add_ne_bot_iff.2
      ⟨hφ_bot y₁, EReal.coe_ne_bot _⟩) (le_bot_iff.1 (hy₁.trans_eq hb))
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : EReal) = b := ⟨b.toReal, EReal.coe_toReal hb_top hb_bot⟩
    have hcoe {y} (hy : L y v ≤ (r : EReal)) : φ y ≠ ⊤ ∧ (φ y).toReal + ⟪v, w - y⟫_ℝ ≤ r :=
      let hnt : φ y ≠ ⊤ :=
        fun ht ↦ EReal.coe_ne_top r (top_le_iff.1 ((congrFun (hL_top ht) v).symm.trans_le hy))
      ⟨hnt, EReal.coe_le_coe_iff.1 ((congrFun (hL_coe y hnt) v).symm.trans_le hy)⟩
    obtain ⟨hy₁', hr₁⟩ := hcoe hy₁; obtain ⟨hy₂', hr₂⟩ := hcoe hy₂
    have hcomb := (TauCeti.convexOn_toReal hφ_conv hφ_bot).2 hy₁' hy₂' hc hd hcd
    change L (c • y₁ + d • y₂) v ≤ (r : EReal)
    rw [congrFun (hL_coe _ (TauCeti.convex_setOf_ne_top hφ_conv hy₁' hy₂' hc hd hcd)) v,
      EReal.coe_le_coe_iff, show w - (c • y₁ + d • y₂) = c • (w - y₁) + d • (w - y₂) by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hcd, one_smul],
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [smul_eq_mul] at hcomb
    linarith [mul_le_mul_of_nonneg_left hr₁ hc, mul_le_mul_of_nonneg_left hr₂ hd,
      show c * r + d * r = r by rw [← add_mul, hcd, one_mul]]
  have husc : ∀ y ∈ (univ : Set G), UpperSemicontinuousOn (fun v ↦ L y v) K := fun y _ ↦ by
    rcases eq_or_ne (φ y) ⊤ with htop | hne
    · rw [hL_top htop]; exact upperSemicontinuousOn_const
    · rw [hL_coe y hne]; exact (continuous_coe_real_ereal.comp (continuous_const.add
        (continuous_id.inner continuous_const))).continuousOn.upperSemicontinuousOn
  have hqconc : ∀ y ∈ (univ : Set G), QuasiconcaveOn ℝ K (fun v ↦ L y v) := fun y _ ↦ by
    rcases eq_or_ne (φ y) ⊤ with htop | hne
    · exact fun b v₁ hv₁ v₂ hv₂ c d hc hd _ ↦ ⟨hK_conv hv₁.1 hv₂.1 hc hd ‹_›, by
        rw [hL_top htop]; exact le_top⟩
    · have hconc : ConcaveOn ℝ K (fun v ↦ (φ y).toReal + ⟪v, w - y⟫_ℝ) :=
        ⟨hK_conv, fun v₁ _ v₂ _ c d _ _ hcd ↦ (by
          simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
          linarith [show (c + d) * (φ y).toReal = (φ y).toReal by rw [hcd, one_mul]])⟩
      have hL : (fun v ↦ L y v) = (Real.toEReal ∘ fun v ↦ (φ y).toReal + ⟪v, w - y⟫_ℝ) :=
        hL_coe y hne
      rw [hL]; exact hconc.quasiconcaveOn.monotone_comp EReal.coe_strictMono.monotone
  have hlhs : (⨆ v ∈ K, ⨅ y ∈ (univ : Set G), L y v) =
      ⨆ v ∈ K, ((⟪v, w⟫_ℝ : EReal) - fenchelConjugate (innerₗ G) φ v) :=
    iSup_congr fun v ↦ iSup_congr fun _ ↦ by
      simp only [mem_univ, ciInf_unique, TauCeti.fenchelConjugate_apply, innerₗ_apply_apply]
      rw [sub_eq_add_neg, EReal.neg_iSup, EReal.add_iInf_coe]; refine iInf_congr fun y ↦ ?_
      rw [EReal.neg_coe_sub, sub_eq_add_neg (φ y), add_left_comm, ← EReal.coe_neg,
        ← EReal.coe_add]
      dsimp only [L]; congr 2; rw [inner_sub_right, real_inner_comm y v, sub_eq_add_neg]
  have hrhs : (⨅ y ∈ (univ : Set G), ⨆ v ∈ K, L y v) = infConv φ (supportFun (innerₗ G) K) w := by
    simp only [mem_univ, ciInf_unique, VariationalAnalysis.infConv_apply,
      VariationalAnalysis.supportFun_apply, innerₗ_apply_apply]
    refine iInf_congr fun y ↦ ?_
    rcases eq_or_ne (φ y) ⊤ with htop | hne
    · obtain ⟨v₀, hv₀⟩ := hK_ne
      have hsb := supportFun_ne_bot_of (innerₗ G) ⟨v₀, hv₀⟩ (w - y)
      simp only [VariationalAnalysis.supportFun_apply, innerₗ_apply_apply] at hsb
      simp only [L, htop, EReal.top_add_of_ne_bot hsb,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_antisymm le_top (le_biSup (fun _ ↦ (⊤ : EReal)) hv₀)
    · dsimp only [L]; rw [← EReal.coe_toReal hne (hφ_bot y), add_biSup_coe hK_ne]
  rw [← hlhs, ← hrhs]
  exact Optimization.iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_complete
    (X := (univ : Set G)) (Y := K) (L := L) hK_ne hK_conv hK_comp hlsc hqconv husc hqconc

private lemma convexOn_tangent_le_merit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {D : Set E} {h : E → ℝ} (hh : ConvexOn ℝ D h)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) (hd : DifferentiableAt ℝ h x) :
    h x + ⟪gradient h x, y - x⟫_ℝ ≤ h y := by
  let g : ℝ → ℝ := fun t ↦ h (x + t • (y - x))
  have hg : HasDerivAt g ⟪gradient h x, y - x⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hf' : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • (y - x)) := by
      simpa using hd.hasFDerivAt
    have hcomp : HasDerivAt g (fderiv ℝ h x (y - x)) 0 := hf'.comp_hasDerivAt 0 hline
    rwa [hd.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply] at hcomp
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1, slope g 0 t ≤ h y - h x := fun t ht ↦ by
    have hmem := hh.2 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by module] at hmem
    simp only [slope_def_field, g, sub_zero, zero_smul, add_zero, smul_eq_mul] at hmem ⊢
    rw [div_le_iff₀ ht.1]; linarith
  linarith [le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    hg.hasDerivWithinAt) (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)]

private lemma extDomFun_affine_minorant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {D : Set E} {h : E → ℝ} (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) {x₀ : E} (hx₀ : x₀ ∈ D) (z : E) :
    ((innerₗ E z (gradient h x₀) + (h x₀ - ⟪x₀, gradient h x₀⟫_ℝ) : ℝ) : EReal) ≤
      extDomFun D h z := by
  by_cases hz : z ∈ D
  · rw [extDomFun_of_mem hz, EReal.coe_le_coe_iff, innerₗ_apply_apply]
    have htang := convexOn_tangent_le_merit hh_conv hx₀ hz (hh_diff x₀ hx₀)
    rw [inner_sub_right] at htang
    linarith [real_inner_comm z (gradient h x₀), real_inner_comm x₀ (gradient h x₀)]
  · rw [extDomFun_of_notMem hz]; exact le_top

private lemma biconjugate_extDomFun_eq_on {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {D : Set E} {h : E → ℝ} (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) :
    (∀ u ∈ D, fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) (extDomFun D h)) u =
        (h u : EReal)) ∧
      (∀ u ∉ closure D,
        fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) (extDomFun D h)) u = ⊤) := by
  refine ⟨fun u hu ↦ le_antisymm ?_ ?_, fun u hu ↦ ?_⟩
  · simpa [extDomFun_of_mem hu] using biconjugate_le_self (extDomFun D h) u
  · have hb := TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate (innerₗ E)
      (extDomFun_affine_minorant hh_conv hh_diff hu) u
    rw [flip_innerₗ, innerₗ_apply_apply] at hb; simpa using hb
  · by_cases hD_ne : D.Nonempty
    · obtain ⟨x₀, hx₀D⟩ := hD_ne; let y₀ := gradient h x₀; let c₀ := h x₀ - ⟪x₀, y₀⟫_ℝ
      let μ : E → EReal :=
        fun z ↦ ((innerₗ E z y₀ + c₀ : ℝ) : EReal) + charIndicator (closure D) z
      have hμ_le : μ ≤ extDomFun D h := fun z ↦ by
        by_cases hz : z ∈ D
        · dsimp only [μ]
          rw [VariationalAnalysis.charIndicator_of_mem (subset_closure hz), add_zero]
          exact extDomFun_affine_minorant hh_conv hh_diff hx₀D z
        · rw [extDomFun_of_notMem hz]; exact le_top
      have hμ_gamma : InGamma0 μ := by
        simpa [μ, add_comm, innerₗ_apply_apply] using
          (VariationalAnalysis.inGamma0_charIndicator_iff.2 ⟨⟨x₀, subset_closure hx₀D⟩,
            isClosed_closure, hh_conv.1.closure⟩).add_affine y₀ c₀
      have hmono := TauCeti.fenchelConjugate_antitone (innerₗ E)
        (TauCeti.fenchelConjugate_antitone (innerₗ E) hμ_le) u
      rw [hμ_gamma.biconjugate_eq] at hmono
      simpa [μ, VariationalAnalysis.charIndicator_of_notMem hu,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] using hmono
    · have htop : extDomFun D h = ⊤ := by ext z; simp [Set.not_nonempty_iff_eq_empty.1 hD_ne]
      rw [htop, funext (TauCeti.fenchelConjugate_top (innerₗ E))]
      exact TauCeti.fenchelConjugate_bot (innerₗ E) u

private lemma biSup_sub_eq_biSup_sub_biconjugate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → EReal} {D K : Set E} {h : E → ℝ}
    (hf : InGamma0 f) (hD_open : IsOpen D) (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) (hK_conv : Convex ℝ K)
    (hqual : (effDom f ∩ D ∩ K).Nonempty) (w : E) :
    (⨆ x' ∈ K, ((⟪x', w⟫_ℝ : EReal) - (f + extDomFun D h) x')) =
      ⨆ x' ∈ K, ((⟪x', w⟫_ℝ : EReal) -
        fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) (f + extDomFun D h)) x') := by
  set φ : E → EReal := f + extDomFun D h
  refine le_antisymm
    (iSup₂_mono fun x' _ ↦ EReal.sub_le_sub le_rfl (biconjugate_le_self φ x')) ?_
  obtain ⟨x₀, ⟨hx₀f, hx₀D⟩, hx₀K⟩ := hqual
  obtain ⟨hD_eq, hcl_top⟩ := biconjugate_extDomFun_eq_on hh_conv hh_diff
  set hcl := fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) (extDomFun D h))
  have hbiconj_split : fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) φ) = f + hcl := by
    rw [fenchelConjugate_add_extDomFun_eq_infConv hf hD_open hh_conv hh_diff ⟨x₀, hx₀f, hx₀D⟩,
      VariationalAnalysis.fenchelConjugate_infConv (innerₗ E)
        (TauCeti.fenchelConjugate_ne_bot (innerₗ E) (mem_effDom_iff.1 hx₀f))
        (TauCeti.fenchelConjugate_ne_bot (innerₗ E)
          (by rw [extDomFun_of_mem hx₀D]; exact EReal.coe_ne_top _)), hf.biconjugate_eq]
  have hhcl_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ E)
    (fenchelConjugate (innerₗ E) (extDomFun D h))
  have hhcl_bot : ∀ z, hcl z ≠ ⊥ := fun z hb ↦ EReal.coe_ne_bot _ (le_bot_iff.1 (by
    have h1 := TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate (innerₗ E)
      (extDomFun_affine_minorant hh_conv hh_diff hx₀D) z
    rw [flip_innerₗ] at h1; exact h1.trans_eq hb))
  refine iSup₂_le fun u huK ↦ ?_; rw [hbiconj_split, Pi.add_apply]
  rcases eq_or_ne (f u) ⊤ with hfu_top | hfu
  · rw [hfu_top, EReal.top_add_of_ne_bot (hhcl_bot u), EReal.sub_top]; exact bot_le
  rcases eq_or_ne (hcl u) ⊤ with hhcl_u_top | hhcl_u
  · rw [hhcl_u_top, EReal.add_top_of_ne_bot (hf.ne_bot u), EReal.sub_top]; exact bot_le
  have hu_cl : u ∈ closure D := by_contra fun hnot ↦ hhcl_u (hcl_top u hnot)
  set S := ⨆ x' ∈ K, ((⟪x', w⟫_ℝ : EReal) - φ x')
  have hφ_eq {y} (hyf : y ∈ effDom f) (hyD : y ∈ D) :
      φ y = (((f y).toReal + h y : ℝ) : EReal) := by
    dsimp only [φ]; rw [Pi.add_apply, extDomFun_of_mem hyD,
      ← EReal.coe_toReal (mem_effDom_iff.1 hyf) (hf.ne_bot y), EReal.toReal_coe, EReal.coe_add]
  have hS_bot : S ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.1 (by
    have h0 := (le_biSup (fun x' ↦ (⟪x', w⟫_ℝ : EReal) - φ x') hx₀K).trans_eq hb
    rwa [hφ_eq hx₀f hx₀D, ← EReal.coe_sub] at h0))
  rcases eq_or_ne S ⊤ with hS_top | hS_top; · rw [hS_top]; exact le_top
  have hs_val := EReal.coe_toReal hS_top hS_bot
  rw [← EReal.coe_toReal hfu (hf.ne_bot u), ← EReal.coe_toReal hhcl_u (hhcl_bot u),
    ← EReal.coe_add, ← EReal.coe_sub, ← hs_val, EReal.coe_le_coe_iff]
  have hf_on : ConvexOn ℝ (effDom f) (fun z ↦ (f z).toReal) := by
    simpa [effDom_def] using TauCeti.convexOn_toReal hf.convex_epigraph hf.ne_bot
  have hhcl_on := TauCeti.convexOn_toReal hhcl_conv hhcl_bot
  have hseg : ∀ t ∈ Ioo (0 : ℝ) 1, ⟪(1 - t) • u + t • x₀, w⟫_ℝ -
      ((1 - t) * ((f u).toReal + (hcl u).toReal) + t * ((f x₀).toReal + h x₀)) ≤ S.toReal := by
    intro t ht; have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
    have hts : (1 - t) + t = 1 := sub_add_cancel 1 t; let xt := (1 - t) • u + t • x₀
    have hxt_D : xt ∈ D := by
      have hint := hh_conv.1.combo_interior_closure_mem_interior
        (by rwa [hD_open.interior_eq]) hu_cl ht.1 ht1 (add_comm (1 - t) t ▸ hts)
      rwa [add_comm (t • x₀) ((1 - t) • u), hD_open.interior_eq] at hint
    have hxt_f := hf_on.1 (mem_effDom_iff.2 hfu) hx₀f ht1 ht.1.le hts
    have hf_t := hf_on.2 (mem_effDom_iff.2 hfu) hx₀f ht1 ht.1.le hts
    have hx₀_hcl : fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) (extDomFun D h)) x₀ ≠
        ⊤ := by change hcl x₀ ≠ ⊤; rw [hD_eq x₀ hx₀D]; exact EReal.coe_ne_top _
    have hh_t := hhcl_on.2 hhcl_u hx₀_hcl ht1 ht.1.le hts
    simp only [smul_eq_mul] at hf_t hh_t
    change (hcl xt).toReal ≤ (1 - t) * (hcl u).toReal + t * (hcl x₀).toReal at hh_t
    rw [hD_eq xt hxt_D, hD_eq x₀ hx₀D, EReal.toReal_coe, EReal.toReal_coe] at hh_t
    have hxt_le : _ ≤ S := le_biSup (fun x' ↦ (⟪x', w⟫_ℝ : EReal) - φ x')
      (hK_conv huK hx₀K ht1 ht.1.le hts)
    rw [hφ_eq hxt_f hxt_D, ← hs_val, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hxt_le; linarith
  have hcont : Continuous (fun t : ℝ ↦ ⟪(1 - t) • u + t • x₀, w⟫_ℝ -
      ((1 - t) * ((f u).toReal + (hcl u).toReal) + t * ((f x₀).toReal + h x₀))) := by fun_prop
  simpa using le_of_tendsto ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hseg)

private lemma infConv_supportFun_ne_bot_of {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {φ : G → EReal} {K : Set G} {x₀ : G}
    (hφ : fenchelConjugate (innerₗ G) φ x₀ ≠ ⊤) (hx₀K : x₀ ∈ K) (v : G) :
    infConv φ (supportFun (innerₗ G) K) v ≠ ⊥ := by
  have hsup : fenchelConjugate (innerₗ G) (supportFun (innerₗ G) K) x₀ ≠ ⊤ := by
    rw [← VariationalAnalysis.fenchelConjugate_charIndicator (innerₗ G) K]
    exact ne_top_of_le_ne_top (by
      rw [VariationalAnalysis.charIndicator_of_mem hx₀K]; exact EReal.zero_ne_top)
      (biconjugate_le_self (charIndicator K) x₀)
  exact VariationalAnalysis.infConv_ne_bot_of_fenchelConjugate_ne_top (innerₗ G) hφ hsup v

private lemma biconjugate_add_extDomFun_ne_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {D : Set E} {h : E → ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ effDom f ∩ D) :
    fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) (f + extDomFun D h)) x₀ ≠ ⊤ :=
  ne_top_of_le_ne_top (add_extDomFun_ne_top hx₀) (biconjugate_le_self (f + extDomFun D h) x₀)

end PrivateHelpers

section MeritBasic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The unconstrained primal–dual duality gap:
`(⨆ z' : F, erealLagrangian f g D h A x z') - (⨅ x' : E, erealLagrangian f g D h A x' z)`. -/
def dualityGap (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (x : E) (z : F) : EReal :=
  (⨆ z' : F, erealLagrangian f g D h A x z') - (⨅ x' : E, erealLagrangian f g D h A x' z)

theorem dualityGap_def (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (x : E) (z : F) : dualityGap f g D h A x z =
      (⨆ z' : F, erealLagrangian f g D h A x z') - (⨅ x' : E, erealLagrangian f g D h A x' z) :=
  (rfl)

@[simp, grind =] theorem dualityGap_apply (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ)
    (A : E →L[ℝ] F) (x : E) (z : F) : dualityGap f g D h A x z =
      (⨆ z' : F, erealLagrangian f g D h A x z') - (⨅ x' : E, erealLagrangian f g D h A x' z) :=
  (rfl)

/-- The restricted primal–dual merit function `η(x, z)`:
`(⨆ z' ∈ Z, erealLagrangian f g D h A x z') - (⨅ x' ∈ X, erealLagrangian f g D h A x' z)`. -/
def meritFun (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (X : Set E) (Z : Set F) (x : E) (z : F) : EReal :=
  (⨆ z' ∈ Z, erealLagrangian f g D h A x z') - (⨅ x' ∈ X, erealLagrangian f g D h A x' z)

theorem meritFun_def (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (X : Set E) (Z : Set F) (x : E) (z : F) : meritFun f g D h A X Z x z =
      (⨆ z' ∈ Z, erealLagrangian f g D h A x z') - (⨅ x' ∈ X, erealLagrangian f g D h A x' z) :=
  (rfl)

@[simp, grind =] theorem meritFun_apply (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ)
    (A : E →L[ℝ] F) (X : Set E) (Z : Set F) (x : E) (z : F) : meritFun f g D h A X Z x z =
      (⨆ z' ∈ Z, erealLagrangian f g D h A x z') - (⨅ x' ∈ X, erealLagrangian f g D h A x' z) :=
  (rfl)

/-- Infimal-convolution representation of the dual supremum in `meritFun`: for `g ∈ Γ₀(F)`,
nonempty compact convex `Z`, and `x ∈ effDom f ∩ D`,
`⨆ z' ∈ Z, erealLagrangian f g D h A x z' = f x + extDomFun D h x + (g □ σ_Z)(A x)`. -/
theorem iSup_mem_erealLagrangian_eq_infConv {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {Z : Set F} (hf_bot : ∀ u, f u ≠ ⊥) (hg : InGamma0 g)
    (hZ_ne : Z.Nonempty) (hZ_conv : Convex ℝ Z) (hZ_comp : IsCompact Z) {x : E}
    (hx : x ∈ effDom f ∩ D) :
    (⨆ z' ∈ Z, erealLagrangian f g D h A x z') =
      f x + extDomFun D h x + infConv g (supportFun (innerₗ F) Z) (A x) := by
  have hgs_bot (z : F) : fenchelConjugate (innerₗ F) g z ≠ ⊥ :=
    let ⟨_, hy₀⟩ := hg.exists_ne_top; TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ z
  have hsup : (⨆ z' ∈ Z, erealLagrangian f g D h A x z') =
      (((f x).toReal + h x : ℝ) : EReal) +
        ⨆ z' ∈ Z, ((⟪z', A x⟫_ℝ : EReal) - fenchelConjugate (innerₗ F) g z') := by
    rw [add_biSup_coe hZ_ne]; refine iSup_congr fun z' ↦ iSup_congr fun _ ↦ ?_
    by_cases hz' : z' ∈ effDom (fenchelConjugate (innerₗ F) g)
    · rw [erealLagrangian_of_mem_mem hx hz', lagrangian_apply,
        ← EReal.coe_toReal (mem_effDom_iff.1 hz') (hgs_bot z'), EReal.toReal_coe]
      simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
    · have htop : fenchelConjugate (innerₗ F) g z' = ⊤ := by simpa using hz'
      rw [erealLagrangian_of_mem_notMem hx hz', htop, EReal.sub_top, EReal.add_bot]
  rw [hsup, biconjugate_infConv_supportFun_eq hg.lowerSemicontinuous hg.convex_epigraph hg.ne_bot
    hZ_ne hZ_conv hZ_comp (A x), EReal.coe_add,
    EReal.coe_toReal (mem_effDom_iff.1 hx.1) (hf_bot x), extDomFun_of_mem hx.2]

/-- When `dom g⋆ ⊆ Z`, restricting the dual supremum in `meritFun` to `Z` is redundant on
`effDom f ∩ D`. -/
theorem iSup_mem_erealLagrangian_eq_of_subset {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {Z : Set F}
    (hZ : effDom (fenchelConjugate (innerₗ F) g) ⊆ Z) {x : E} (hx : x ∈ effDom f ∩ D) :
    (⨆ z' ∈ Z, erealLagrangian f g D h A x z') = ⨆ z' : F, erealLagrangian f g D h A x z' := by
  refine le_antisymm (iSup₂_le fun z' _ ↦ le_iSup _ z') (iSup_le fun z' ↦ ?_)
  by_cases hz' : z' ∈ effDom (fenchelConjugate (innerₗ F) g)
  · exact le_biSup (fun w ↦ erealLagrangian f g D h A x w) (hZ hz')
  · rw [erealLagrangian_of_mem_notMem hx hz']; exact bot_le

/-- When `dom f ∩ D ⊆ X`, restricting the primal infimum in `meritFun` to `X` is redundant. -/
theorem iInf_mem_erealLagrangian_eq_of_subset {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {X : Set E} (hX : effDom f ∩ D ⊆ X) {z : F} :
    (⨅ x' ∈ X, erealLagrangian f g D h A x' z) = ⨅ x' : E, erealLagrangian f g D h A x' z := by
  refine le_antisymm (le_iInf fun x' ↦ ?_) (le_iInf₂ fun x' _ ↦ iInf_le _ x')
  by_cases hx' : x' ∈ effDom f ∩ D
  · exact biInf_le (fun w ↦ erealLagrangian f g D h A w z) (hX hx')
  · rw [erealLagrangian_of_notMem hx']; exact le_top

/-- When `dom f ∩ D ⊆ X` and `dom g⋆ ⊆ Z`, `meritFun` collapses to `dualityGap` on
`effDom f ∩ D × F`. -/
theorem meritFun_eq_dualityGap_of_subset {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    {A : E →L[ℝ] F} {X : Set E} {Z : Set F} (hX : effDom f ∩ D ⊆ X)
    (hZ : effDom (fenchelConjugate (innerₗ F) g) ⊆ Z) {x : E} (hx : x ∈ effDom f ∩ D) (z : F) :
    meritFun f g D h A X Z x z = dualityGap f g D h A x z := by
  rw [meritFun_apply, dualityGap_apply, iSup_mem_erealLagrangian_eq_of_subset hZ hx,
    iInf_mem_erealLagrangian_eq_of_subset hX]

/-- If `(x⋆, z⋆)` is a saddle point in `X × Z`, then `meritFun` is everywhere nonnegative. -/
theorem meritFun_nonneg_of_mem {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    {A : E →L[ℝ] F} {X : Set E} {Z : Set F} {xStar : E} {zStar : F}
    (hsad : IsSaddlePoint f g D h A xStar zStar) (hxStar : xStar ∈ X) (hzStar : zStar ∈ Z)
    (x : E) (z : F) : 0 ≤ meritFun f g D h A X Z x z := by
  obtain ⟨hxS, hzS, hmax, hmin⟩ := isSaddlePoint_iff.1 hsad
  have hI := (biInf_le (fun x' ↦ erealLagrangian f g D h A x' z) hxStar).trans (hmax z)
  have hS := (hmin x).trans (le_biSup (fun z' ↦ erealLagrangian f g D h A x z') hzStar)
  have hL := erealLagrangian_of_mem_mem (f := f) (g := g) (h := h) (A := A) hxS hzS
  rw [meritFun_apply, sub_eq_add_neg]
  set S := ⨆ z' ∈ Z, erealLagrangian f g D h A x z'
  set I := ⨅ x' ∈ X, erealLagrangian f g D h A x' z
  have hS_bot : S ≠ ⊥ := fun hb ↦
    EReal.coe_ne_bot _ (le_bot_iff.1 ((hL.symm.trans_le hS).trans_eq hb))
  have hI_top : I ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top _ (top_le_iff.1 ((hI.trans_eq hL).trans_eq' ht))
  cases hS_eq : S with
  | bot => exact absurd hS_eq hS_bot
  | top => cases hI_eq : I with
    | bot => simp | top => exact absurd hI_eq hI_top | coe _ => simp
  | coe s => cases hI_eq : I with
    | bot => simp | top => exact absurd hI_eq hI_top
    | coe i =>
      have hIS : I ≤ S := hI.trans hS; rw [hS_eq, hI_eq, EReal.coe_le_coe_iff] at hIS
      rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_nonneg]; linarith

private lemma meritFun_eq_zero_of_isSaddlePoint_pair {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {X : Set E} {Z : Set F} {xStar xHat : E} {zStar zHat : F}
    (hsad : IsSaddlePoint f g D h A xStar zStar) (hxStar : xStar ∈ X) (hzStar : zStar ∈ Z)
    (hsadHat : IsSaddlePoint f g D h A xHat zHat) : meritFun f g D h A X Z xHat zHat = 0 := by
  obtain ⟨_, _, hmax1, hmin1⟩ := isSaddlePoint_iff.1 hsad
  obtain ⟨hxH, hzH, hmax2, hmin2⟩ := isSaddlePoint_iff.1 hsadHat
  have heq : erealLagrangian f g D h A xStar zStar = erealLagrangian f g D h A xHat zHat :=
    le_antisymm ((hmin1 xHat).trans (hmax2 zStar)) ((hmin2 xStar).trans (hmax1 zHat))
  have hS : (⨆ z' ∈ Z, erealLagrangian f g D h A xHat z') = erealLagrangian f g D h A xHat zHat :=
    le_antisymm (iSup₂_le fun z' _ ↦ hmax2 z') ((le_antisymm (hmax2 zStar) (heq ▸ hmin1 xHat)) ▸
      le_biSup (fun z' ↦ erealLagrangian f g D h A xHat z') hzStar)
  have hI : (⨅ x' ∈ X, erealLagrangian f g D h A x' zHat) = erealLagrangian f g D h A xHat zHat :=
    le_antisymm ((le_antisymm (heq ▸ hmax1 zHat) (hmin2 xStar)) ▸
      biInf_le (fun x' ↦ erealLagrangian f g D h A x' zHat) hxStar) (le_iInf₂ fun x' _ ↦ hmin2 x')
  rw [meritFun_apply, hS, hI, erealLagrangian_of_mem_mem hxH hzH, ← EReal.coe_sub, sub_self,
    EReal.coe_zero]

/-- At a saddle point `(x⋆, z⋆) ∈ X × Z`, `meritFun` vanishes. -/
theorem meritFun_eq_zero_of_isSaddlePoint {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    {A : E →L[ℝ] F} {X : Set E} {Z : Set F} {xStar : E} {zStar : F}
    (hsad : IsSaddlePoint f g D h A xStar zStar) (hxStar : xStar ∈ X) (hzStar : zStar ∈ Z) :
    meritFun f g D h A X Z xStar zStar = 0 :=
  meritFun_eq_zero_of_isSaddlePoint_pair hsad hxStar hzStar hsad

/-- **Zero-merit saddle-point characterization**: if `(x⋆, z⋆)` is a saddle point in
`interior X × interior Z`, then any `(x̂, ẑ) ∈ (effDom f ∩ D) × effDom g⋆` with
`meritFun ... x̂ ẑ = 0` is itself a saddle point. -/
theorem isSaddlePoint_of_meritFun_eq_zero {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hh_conv : ConvexOn ℝ D h) {A : E →L[ℝ] F} {X : Set E} {Z : Set F}
    {xStar : E} {zStar : F} (hsad : IsSaddlePoint f g D h A xStar zStar)
    (hxStar : xStar ∈ interior X) (hzStar : zStar ∈ interior Z) {xHat : E} {zHat : F}
    (hxHat : xHat ∈ effDom f ∩ D) (hzHat : zHat ∈ effDom (fenchelConjugate (innerₗ F) g))
    (hzero : meritFun f g D h A X Z xHat zHat = 0) : IsSaddlePoint f g D h A xHat zHat := by
  obtain ⟨hxS, hzS, hmax, hmin⟩ := isSaddlePoint_iff.1 hsad
  set S := ⨆ z' ∈ Z, erealLagrangian f g D h A xHat z'
  set I := ⨅ x' ∈ X, erealLagrangian f g D h A x' zHat
  have hI_le := biInf_le (fun x' ↦ erealLagrangian f g D h A x' zHat) (interior_subset hxStar)
  have hL_le := (hmax zHat).trans (hmin xHat)
  have hS_ge := le_biSup (fun z' ↦ erealLagrangian f g D h A xHat z') (interior_subset hzStar)
  have hL1 := erealLagrangian_of_mem_mem (f := f) (g := g) (h := h) (A := A) hxS hzHat
  have hL2 := erealLagrangian_of_mem_mem (f := f) (g := g) (h := h) (A := A) hxHat hzS
  have hS_bot : S ≠ ⊥ := fun hb ↦
    EReal.coe_ne_bot _ (le_bot_iff.1 ((hL2.symm.trans_le hS_ge).trans_eq hb))
  have hI_top : I ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top _ (top_le_iff.1 ((hI_le.trans_eq hL1).trans_eq' ht))
  have h0 : S - I = 0 := by rwa [meritFun_apply] at hzero
  have hS_top : S ≠ ⊤ := fun ht ↦ by cases hI_eq : I <;> simp_all
  have hI_bot : I ≠ ⊥ := fun hb ↦ by cases hSt : S <;> simp_all
  have hs := EReal.coe_toReal hS_top hS_bot; have hi := EReal.coe_toReal hI_top hI_bot
  have hsi : S.toReal = I.toReal := by
    rw [← hs, ← hi, ← EReal.coe_sub, EReal.coe_eq_zero] at h0; linarith
  have hS_eq : lagrangian f g h A xHat zStar = S.toReal := le_antisymm
    (EReal.coe_le_coe_iff.1 (by
      have h' : erealLagrangian f g D h A xHat zStar ≤ S := hS_ge
      rwa [hL2, ← hs] at h'))
    (EReal.coe_le_coe_iff.1 (by
      have h' : I ≤ erealLagrangian f g D h A xHat zStar := hI_le.trans hL_le
      rwa [← hi, ← hsi, hL2] at h'))
  have hI_eq : lagrangian f g h A xStar zHat = I.toReal := le_antisymm
    (EReal.coe_le_coe_iff.1 (by
      have h' : erealLagrangian f g D h A xStar zHat ≤ S := hL_le.trans hS_ge
      rwa [hL1, ← hs, hsi] at h'))
    (EReal.coe_le_coe_iff.1 (by
      have h' : I ≤ erealLagrangian f g D h A xStar zHat := hI_le
      rwa [← hi, hL1] at h'))
  have hconc := lagrangian_concave_right (f := f) (g := g) (h := h) A hg_prop xHat
  have hconv := lagrangian_convex_left (f := f) (g := g) (h := h) (D := D) A hf_bot hf_conv
    hh_conv zHat
  have hmax_zStar : ∀ z : F, erealLagrangian f g D h A xHat z ≤
      erealLagrangian f g D h A xHat zStar := fun z ↦ by
    by_cases hz : z ∈ effDom (fenchelConjugate (innerₗ F) g)
    · rw [erealLagrangian_of_mem_mem hxHat hz, hL2, EReal.coe_le_coe_iff, hS_eq, ← neg_le_neg_iff]
      exact real_le_of_convexOn_interior_le hconc.neg hzStar hzS (-S.toReal)
        (by change -(lagrangian f g h A xHat zStar) ≤ -S.toReal; linarith [hS_eq])
        (fun z' hz' ↦ EReal.coe_le_coe_iff.1 (by
          have hle := (erealLagrangian_of_mem_mem hxHat hz'.2).symm.trans_le
            (le_biSup (fun w ↦ erealLagrangian f g D h A xHat w) hz'.1)
          change _ ≤ S at hle; rwa [← hs, ← EReal.neg_le_neg_iff, ← EReal.coe_neg] at hle)) hz
    · rw [erealLagrangian_of_mem_notMem hxHat hz]; exact bot_le
  have hmin_xStar : ∀ x : E, erealLagrangian f g D h A xStar zHat ≤
      erealLagrangian f g D h A x zHat := fun x ↦ by
    by_cases hx : x ∈ effDom f ∩ D
    · rw [hL1, erealLagrangian_of_mem_mem hx hzHat, EReal.coe_le_coe_iff, hI_eq]
      exact real_le_of_convexOn_interior_le hconv hxStar hxS I.toReal (by linarith [hI_eq])
        (fun x' hx' ↦ EReal.coe_le_coe_iff.1 (by
          have hge := (biInf_le (fun w ↦ erealLagrangian f g D h A w zHat) hx'.1).trans_eq
            (erealLagrangian_of_mem_mem hx'.2 hzHat)
          change I ≤ _ at hge; rwa [← hi] at hge)) hx
    · rw [erealLagrangian_of_notMem hx]; exact le_top
  have hmid1 := EReal.coe_le_coe_iff.1
    ((erealLagrangian_of_mem_mem hxHat hzHat).symm.trans_le ((hmax_zStar zHat).trans_eq hL2))
  have hmid2 := EReal.coe_le_coe_iff.1
    ((hL1.symm.trans_le (hmin_xStar xHat)).trans_eq (erealLagrangian_of_mem_mem hxHat hzHat))
  have hL_eq : erealLagrangian f g D h A xHat zStar = erealLagrangian f g D h A xHat zHat ∧
      erealLagrangian f g D h A xStar zHat = erealLagrangian f g D h A xHat zHat := by
    rw [hL2, hL1, erealLagrangian_of_mem_mem hxHat hzHat]
    exact ⟨by congr 1; linarith, by congr 1; linarith⟩
  exact isSaddlePoint_iff.2 ⟨hxHat, hzHat, fun z ↦ (hmax_zStar z).trans_eq hL_eq.1,
    fun x ↦ hL_eq.2.symm.trans_le (hmin_xStar x)⟩

end MeritBasic

section MeritCompletePrimal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Finiteness of `meritFun` on `effDom f ∩ D × effDom g⋆` when `X` and `Z` are compact and
intersect the respective effective domains. -/
theorem meritFun_ne_top_and_bot {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    {A : E →L[ℝ] F} {X : Set E} {Z : Set F} (hf : InGamma0 f) (hg : InGamma0 g)
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hX_comp : IsCompact X) (hZ_comp : IsCompact Z) (hqual_X : (effDom f ∩ D ∩ X).Nonempty)
    (hqual_Z : (effDom (fenchelConjugate (innerₗ F) g) ∩ Z).Nonempty) {x : E}
    (hx : x ∈ effDom f ∩ D) {z : F} (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g)) :
    meritFun f g D h A X Z x z ≠ ⊤ ∧ meritFun f g D h A X Z x z ≠ ⊥ := by
  obtain ⟨z₀, hz₀g, hz₀Z⟩ := hqual_Z; obtain ⟨y₀, hy₀_top⟩ := hg.exists_ne_top
  have hgs_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀_top
  have hS_fin : (⨆ z' ∈ Z, erealLagrangian f g D h A x z') ≠ ⊤ ∧
      (⨆ z' ∈ Z, erealLagrangian f g D h A x z') ≠ ⊥ := by
    refine ⟨fun htop ↦ ?_, fun hbot ↦ EReal.coe_ne_bot _ (le_bot_iff.1
      (((erealLagrangian_of_mem_mem hx hz₀g).symm.trans_le
        (le_biSup (fun z' ↦ erealLagrangian f g D h A x z') hz₀Z)).trans_eq hbot))⟩
    obtain ⟨RZ, _, hRZ⟩ := hZ_comp.isBounded.exists_pos_norm_le
    let CZ : ℝ := (f x).toReal + h x + RZ * (‖A x‖ + ‖y₀‖) + (g y₀).toReal
    exact EReal.coe_ne_top CZ (top_le_iff.1 (htop.symm.trans_le (iSup₂_le fun z' hz'Z ↦ by
      by_cases hz' : z' ∈ effDom (fenchelConjugate (innerₗ F) g)
      · rw [erealLagrangian_of_mem_mem hx hz', lagrangian_apply, EReal.coe_le_coe_iff]
        have hfy := inner_sub_toReal_le_fenchelConjugate hy₀_top (hg.ne_bot y₀)
          (mem_effDom_iff.1 hz') (hgs_bot z')
        have h1 := (real_inner_le_norm z' (A x)).trans
          (mul_le_mul_of_nonneg_right (hRZ z' hz'Z) (norm_nonneg _))
        have h2 := (abs_real_inner_le_norm y₀ z').trans
          (mul_le_mul_of_nonneg_left (hRZ z' hz'Z) (norm_nonneg _))
        linarith [neg_le_abs (⟪y₀, z'⟫_ℝ)]
      · rw [erealLagrangian_of_mem_notMem hx hz']; exact bot_le)))
  obtain ⟨x₀, ⟨hx₀f, hx₀D⟩, hx₀X⟩ := hqual_X
  have hI_fin : (⨅ x' ∈ X, erealLagrangian f g D h A x' z) ≠ ⊤ ∧
      (⨅ x' ∈ X, erealLagrangian f g D h A x' z) ≠ ⊥ := by
    refine ⟨fun htop ↦ EReal.coe_ne_top _ (top_le_iff.1 (htop ▸ ((iInf₂_le x₀ hx₀X).trans_eq
      (erealLagrangian_of_mem_mem ⟨hx₀f, hx₀D⟩ hz)))), fun hbot ↦ ?_⟩
    obtain ⟨w₀, hw₀⟩ := hf.fenchelConjugate.exists_ne_top
    have hw₀_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ E) (mem_effDom_iff.1 hx₀f) w₀
    obtain ⟨RX, _, hRX⟩ := hX_comp.isBounded.exists_pos_norm_le
    let CX : ℝ := -(fenchelConjugate (innerₗ E) f w₀).toReal + h x₀ - ⟪gradient h x₀, x₀⟫_ℝ -
      (fenchelConjugate (innerₗ F) g z).toReal -
      (‖w₀‖ * RX + ‖gradient h x₀‖ * RX + ‖A‖ * ‖z‖ * RX)
    have hge : (CX : EReal) ≤ ⨅ x' ∈ X, erealLagrangian f g D h A x' z :=
      le_iInf₂ fun x' hx'X ↦ by
        by_cases hx' : x' ∈ effDom f ∩ D
        · rw [erealLagrangian_of_mem_mem hx' hz, lagrangian_apply, EReal.coe_le_coe_iff]
          have hf_sub := inner_sub_toReal_le_fenchelConjugate (mem_effDom_iff.1 hx'.1)
            (hf.ne_bot x') hw₀ hw₀_bot
          have hh_tang := convexOn_tangent_le_merit hh_conv hx₀D hx'.2 (hh_diff x₀ hx₀D)
          rw [inner_sub_right] at hh_tang
          have hbd (v : E) : -(‖v‖ * RX) ≤ ⟪v, x'⟫_ℝ := by
            linarith [(abs_real_inner_le_norm v x').trans
              (mul_le_mul_of_nonneg_left (hRX x' hx'X) (norm_nonneg v)), neg_le_abs (⟪v, x'⟫_ℝ)]
          have h3 : -(‖A‖ * ‖z‖ * RX) ≤ ⟪z, A x'⟫_ℝ := by
            have hcs := (abs_real_inner_le_norm z (A x')).trans
              (mul_le_mul_of_nonneg_left (A.le_opNorm x') (norm_nonneg z))
            have hRx := mul_le_mul_of_nonneg_left (hRX x' hx'X)
              (mul_nonneg (norm_nonneg z) (norm_nonneg A))
            linarith [neg_le_abs (⟪z, A x'⟫_ℝ)]
          dsimp only [CX]; linarith [hbd w₀, hbd (gradient h x₀), real_inner_comm x' w₀]
        · rw [erealLagrangian_of_notMem hx']; exact le_top
    exact EReal.coe_ne_bot CX (le_bot_iff.1 (hge.trans_eq hbot))
  rw [meritFun_apply, ← EReal.coe_toReal hS_fin.1 hS_fin.2,
    ← EReal.coe_toReal hI_fin.1 hI_fin.2, ← EReal.coe_sub]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Infimal-convolution representation of the primal infimum in `meritFun`: for `f ∈ Γ₀(E)`,
`h` convex differentiable on an open set `D`, nonempty compact convex `X` with
`(effDom f ∩ D ∩ X).Nonempty`, and `z ∈ effDom g⋆`,
`⨅ x' ∈ X, erealLagrangian f g D h A x' z = -g⋆(z) - ((f + extDomFun D h)⋆ □ σ_X)(-Aᵀ z)`. -/
theorem iInf_mem_erealLagrangian_eq_infConv [CompleteSpace F] {f : E → EReal} {g : F → EReal}
    {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F} {X : Set E} (hf : InGamma0 f)
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hD_open : IsOpen D) (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hX_comp : IsCompact X) (hqual : (effDom f ∩ D ∩ X).Nonempty) {z : F}
    (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g)) :
    (⨅ x' ∈ X, erealLagrangian f g D h A x' z) = -fenchelConjugate (innerₗ F) g z -
      infConv (fenchelConjugate (innerₗ E) (f + extDomFun D h))
        (supportFun (innerₗ E) X) (-ContinuousLinearMap.adjoint A z) := by
  obtain ⟨y₀, hy₀⟩ := hg_prop; obtain ⟨x₀, hx₀, hx₀X⟩ := hqual
  have hψ_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ E) (add_extDomFun_ne_top (h := h) hx₀)
  have hinf : (⨅ x' ∈ X, erealLagrangian f g D h A x' z) =
      -((fenchelConjugate (innerₗ F) g z).toReal : EReal) -
        ⨆ x' ∈ X, ((⟪x', -ContinuousLinearMap.adjoint A z⟫_ℝ : EReal) -
          (f + extDomFun D h) x') := by
    rw [sub_eq_add_neg, iSup_subtype', iInf_subtype', EReal.neg_iSup, ← EReal.coe_neg,
      EReal.add_iInf_coe]
    refine iInf_congr fun x' ↦ ?_; rw [EReal.coe_neg, ← sub_eq_add_neg]
    by_cases hx' : x'.1 ∈ effDom f ∩ D
    · rw [erealLagrangian_of_mem_mem hx' hz, lagrangian_apply, Pi.add_apply,
        extDomFun_of_mem hx'.2, ← EReal.coe_toReal (mem_effDom_iff.1 hx'.1) (hf.ne_bot x'.1),
        EReal.toReal_coe, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
        real_inner_comm z (A x'.1)]
      simp only [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
    · rw [erealLagrangian_of_notMem hx', add_extDomFun_eq_top hf.ne_bot hx', EReal.sub_top]
      simp [← EReal.coe_neg]
  rw [hinf, EReal.coe_toReal (mem_effDom_iff.1 hz)
      (TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ z),
    biSup_sub_eq_biSup_sub_biconjugate hf hD_open hh_conv hh_diff hX_conv ⟨x₀, hx₀, hx₀X⟩,
    biconjugate_infConv_supportFun_eq (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _)
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) _) hψ_bot hX_ne hX_conv hX_comp]

/-- Infimal-convolution formula for `meritFun` on `effDom f ∩ D × effDom g⋆`. -/
theorem meritFun_eq_infConv [CompleteSpace F] {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {X : Set E} {Z : Set F} (hf : InGamma0 f) (hg : InGamma0 g)
    (hD_open : IsOpen D) (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_comp : IsCompact X)
    (hZ_ne : Z.Nonempty) (hZ_conv : Convex ℝ Z) (hZ_comp : IsCompact Z)
    (hqual_X : (effDom f ∩ D ∩ X).Nonempty) {x : E} (hx : x ∈ effDom f ∩ D) {z : F}
    (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g)) :
    meritFun f g D h A X Z x z = f x + extDomFun D h x +
      infConv g (supportFun (innerₗ F) Z) (A x) + fenchelConjugate (innerₗ F) g z +
      infConv (fenchelConjugate (innerₗ E) (f + extDomFun D h))
        (supportFun (innerₗ E) X) (-ContinuousLinearMap.adjoint A z) := by
  obtain ⟨x₀, hx₀, hx₀X⟩ := hqual_X; obtain ⟨y₀, hy₀⟩ := hg.exists_ne_top
  rw [meritFun_apply, iSup_mem_erealLagrangian_eq_infConv hf.ne_bot hg hZ_ne hZ_conv hZ_comp hx,
    iInf_mem_erealLagrangian_eq_infConv hf hg.exists_ne_top hD_open hh_conv hh_diff hX_ne
      hX_conv hX_comp ⟨x₀, hx₀, hx₀X⟩ hz,
    sub_eq_add_neg, ereal_sub_neg_add_neg (TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ z)
      (infConv_supportFun_ne_bot_of (biconjugate_add_extDomFun_ne_top (h := h) hx₀) hx₀X _)]
  simp only [add_assoc]

/-- Expanded four-variable infimum representation of `meritFun` on `effDom f ∩ D × effDom g⋆`. -/
theorem meritFun_eq_iInf_infConv [CompleteSpace F] {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {X : Set E} {Z : Set F} (hf : InGamma0 f) (hg : InGamma0 g)
    (hD_open : IsOpen D) (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_comp : IsCompact X)
    (hZ_ne : Z.Nonempty) (hZ_conv : Convex ℝ Z) (hZ_comp : IsCompact Z)
    (hqual_X : (effDom f ∩ D ∩ X).Nonempty)
    (hqual_Z : (effDom (fenchelConjugate (innerₗ F) g) ∩ Z).Nonempty) {x : E}
    (hx : x ∈ effDom f ∩ D) {z : F} (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g)) :
    meritFun f g D h A X Z x z = ⨅ (y : F) (w : E),
      f x + extDomFun D h x + g y + supportFun (innerₗ F) Z (A x - y) +
        fenchelConjugate (innerₗ F) g z + fenchelConjugate (innerₗ E) (f + extDomFun D h) w +
        supportFun (innerₗ E) X (-ContinuousLinearMap.adjoint A z - w) := by
  obtain ⟨x₀, hx₀, hx₀X⟩ := hqual_X; obtain ⟨z₀, hz₀g, hz₀Z⟩ := hqual_Z
  obtain ⟨y₀, hy₀⟩ := hg.exists_ne_top
  let ψ : E → EReal := fenchelConjugate (innerₗ E) (f + extDomFun D h)
  have hinf1_bot := infConv_supportFun_ne_bot_of (mem_effDom_iff.1 hz₀g) hz₀Z (A x)
  have hinf2_bot := infConv_supportFun_ne_bot_of
    (biconjugate_add_extDomFun_ne_top (h := h) hx₀) hx₀X (-ContinuousLinearMap.adjoint A z)
  rw [VariationalAnalysis.infConv_apply] at hinf1_bot hinf2_bot
  let c : ℝ := (f x).toReal + h x + (fenchelConjugate (innerₗ F) g z).toReal
  have hc_split : ∀ a b : EReal, f x + extDomFun D h x + a + fenchelConjugate (innerₗ F) g z + b =
      (c : EReal) + (a + b) := fun a b ↦ by
    rw [← EReal.coe_toReal (mem_effDom_iff.1 hx.1) (hf.ne_bot x), extDomFun_of_mem hx.2,
      ← EReal.coe_toReal (mem_effDom_iff.1 hz) (TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ z)]
    simp only [c, EReal.coe_add]; ac_rfl
  have hsum_inf := iInf_add_iInf_ereal
    (fun y : F ↦ g y + supportFun (innerₗ F) Z (A x - y))
    (fun w : E ↦ ψ w + supportFun (innerₗ E) X (-ContinuousLinearMap.adjoint A z - w))
    (fun y ↦ EReal.add_ne_bot_iff.2 ⟨hg.ne_bot y, supportFun_ne_bot_of (innerₗ F) hZ_ne _⟩)
    (fun w ↦ EReal.add_ne_bot_iff.2 ⟨TauCeti.fenchelConjugate_ne_bot (innerₗ E)
      (add_extDomFun_ne_top hx₀) w, supportFun_ne_bot_of (innerₗ E) hX_ne _⟩) hinf1_bot hinf2_bot
  rw [meritFun_eq_infConv hf hg hD_open hh_conv hh_diff hX_ne hX_conv hX_comp hZ_ne hZ_conv
      hZ_comp ⟨x₀, hx₀, hx₀X⟩ hx hz, hc_split, VariationalAnalysis.infConv_apply,
    VariationalAnalysis.infConv_apply, hsum_inf, EReal.add_iInf_coe c]
  refine iInf_congr fun y ↦ ?_; rw [EReal.add_iInf_coe c]
  exact iInf_congr fun w ↦ by dsimp only [ψ]; rw [← hc_split]; ac_rfl

end MeritCompletePrimal

section MeritCompleteBoth

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Explicit conjugate expression for `dualityGap`:
`f x + extDomFun D h x + g (A x) + (f + extDomFun D h)⋆(-Aᵀ z) + g⋆ z`. -/
theorem dualityGap_eq {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    (hf_bot : ∀ u, f u ≠ ⊥) (hg : InGamma0 g) (hdom : (effDom f ∩ D).Nonempty)
    (A : E →L[ℝ] F) (x : E) (z : F) :
    dualityGap f g D h A x z = f x + extDomFun D h x + g (A x) +
      fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A z) +
      fenchelConjugate (innerₗ F) g z := by
  obtain ⟨_, hy₀⟩ := hg.exists_ne_top; obtain ⟨x₀, hx₀⟩ := hdom
  rw [dualityGap_apply, iSup_erealLagrangian_eq hg A hf_bot x,
    iInf_erealLagrangian_eq hf_bot hg.exists_ne_top ⟨x₀, hx₀⟩ A z, sub_eq_add_neg,
    ereal_sub_neg_add_neg
      (TauCeti.fenchelConjugate_ne_bot (innerₗ E) (add_extDomFun_ne_top hx₀) _)
      (TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ z)]
  simp only [add_assoc]

/-- **Zero-merit optimality characterization**: if `(x⋆, z⋆)` is optimal and lies in
`interior X × interior Z`, then for `(x̂, ẑ) ∈ (effDom f ∩ D) × effDom g⋆`,
`meritFun ... x̂ ẑ = 0 ↔ IsOptimalPair ... x̂ ẑ`. -/
theorem meritFun_eq_zero_iff_isOptimalPair {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hD_open : IsOpen D) (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) {A : E →L[ℝ] F} {X : Set E} {Z : Set F}
    {xStar : E} {zStar : F} (hopt : IsOptimalPair f g D h A xStar zStar)
    (hxStar : xStar ∈ interior X) (hzStar : zStar ∈ interior Z) {xHat : E} {zHat : F}
    (hxHat : xHat ∈ effDom f ∩ D) (hzHat : zHat ∈ effDom (fenchelConjugate (innerₗ F) g)) :
    meritFun f g D h A X Z xHat zHat = 0 ↔ IsOptimalPair f g D h A xHat zHat := by
  have hiff := isOptimalPair_iff_isSaddlePoint hf_bot hf_conv hg_prop hD_open hh_conv hh_diff A
  exact ⟨fun hz ↦ (hiff xHat zHat).2 (isSaddlePoint_of_meritFun_eq_zero hf_bot hf_conv hg_prop
      hh_conv ((hiff xStar zStar).1 hopt) hxStar hzStar hxHat hzHat hz),
    fun ho ↦ meritFun_eq_zero_of_isSaddlePoint_pair ((hiff xStar zStar).1 hopt)
      (interior_subset hxStar) (interior_subset hzStar) ((hiff xHat zHat).1 ho)⟩

/-- Optimality direction: `meritFun ... x̂ ẑ = 0` implies `IsOptimalPair ... x̂ ẑ` when a
saddle point `(x⋆, z⋆)` lies in `interior X × interior Z`. -/
theorem isOptimalPair_of_meritFun_eq_zero {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ}
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hD_open : IsOpen D) (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) {A : E →L[ℝ] F} {X : Set E} {Z : Set F}
    {xStar : E} {zStar : F} (hopt : IsOptimalPair f g D h A xStar zStar)
    (hxStar : xStar ∈ interior X) (hzStar : zStar ∈ interior Z) {xHat : E} {zHat : F}
    (hxHat : xHat ∈ effDom f ∩ D) (hzHat : zHat ∈ effDom (fenchelConjugate (innerₗ F) g))
    (hzero : meritFun f g D h A X Z xHat zHat = 0) : IsOptimalPair f g D h A xHat zHat :=
  (meritFun_eq_zero_iff_isOptimalPair hf_bot hf_conv hg_prop hD_open hh_conv hh_diff hopt
    hxStar hzStar hxHat hzHat).1 hzero

/-- **Normal-cone inclusion** for minimizers of the expanded merit problem: if `(x̂, ŷ, ẑ, ŵ)`
achieves expanded objective `≤ 0` and `(x⋆, z⋆) ∈ X × Z` is a saddle point, then
`A x̂ - ŷ ∈ N_Z(z⋆)` and `-Aᵀ ẑ - ŵ ∈ N_X(x⋆)`. -/
theorem normalCone_mem_of_expanded_meritFun_eq_zero {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} (hf : InGamma0 f) (hg : InGamma0 g) {A : E →L[ℝ] F} {X : Set E} {Z : Set F}
    {xStar : E} {zStar : F} (hsad : IsSaddlePoint f g D h A xStar zStar) (hxStar : xStar ∈ X)
    (hzStar : zStar ∈ Z) {xHat wHat : E} {yHat zHat : F}
    (hle0 : f xHat + extDomFun D h xHat + g yHat + supportFun (innerₗ F) Z (A xHat - yHat) +
        fenchelConjugate (innerₗ F) g zHat +
        fenchelConjugate (innerₗ E) (f + extDomFun D h) wHat +
        supportFun (innerₗ E) X (-ContinuousLinearMap.adjoint A zHat - wHat) ≤ 0) :
    A xHat - yHat ∈ Optimization.normalCone Z zStar ∧
      -ContinuousLinearMap.adjoint A zHat - wHat ∈ Optimization.normalCone X xStar := by
  obtain ⟨hxS, hzS, _, _⟩ := isSaddlePoint_iff.1 hsad; obtain ⟨y₀, hy₀⟩ := hg.exists_ne_top
  have hgap0 : dualityGap f g D h A xStar zStar = 0 := by
    have hm := saddlePoint_minimax_eq hsad
    rw [dualityGap_apply, hm.2.1, erealLagrangian_of_mem_mem hxS hzS, ← hm.2.2.1,
      erealLagrangian_of_mem_mem hxS hzS, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  rw [dualityGap_eq hf.ne_bot hg ⟨xStar, hxS⟩] at hgap0
  have hfy1 := inner_le_add_extDomFun_fenchelConjugate (h := h) hf.ne_bot hxS xStar wHat
  have hfy2 : (-⟪zStar, A xHat⟫_ℝ : EReal) ≤ f xHat + extDomFun D h xHat +
      fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A zStar) := by
    simpa [inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm zStar (A xHat)] using inner_le_add_extDomFun_fenchelConjugate (h := h)
        hf.ne_bot hxS xHat (-ContinuousLinearMap.adjoint A zStar)
  have hfy3 := inner_le_add_fenchelConjugate (hg.ne_bot yHat)
    (TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ zStar)
  have hfy4 := inner_le_add_fenchelConjugate (hg.ne_bot (A xStar))
    (TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ zHat)
  have hsum_fy := (add_le_add (add_le_add hfy1 hfy2) (add_le_add hfy3 hfy4)).trans_eq (by
    rw [show (f xStar + extDomFun D h xStar +
          fenchelConjugate (innerₗ E) (f + extDomFun D h) wHat +
          (f xHat + extDomFun D h xHat + fenchelConjugate (innerₗ E) (f + extDomFun D h)
            (-ContinuousLinearMap.adjoint A zStar))) +
        (g yHat + fenchelConjugate (innerₗ F) g zStar +
          (g (A xStar) + fenchelConjugate (innerₗ F) g zHat)) =
        (f xStar + extDomFun D h xStar + g (A xStar) +
          fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A zStar) +
          fenchelConjugate (innerₗ F) g zStar) +
        (f xHat + extDomFun D h xHat + g yHat + fenchelConjugate (innerₗ F) g zHat +
          fenchelConjugate (innerₗ E) (f + extDomFun D h) wHat) from by ac_rfl,
      hgap0, zero_add])
  have hc : ((⟪xStar, wHat⟫_ℝ : EReal) + (-⟪zStar, A xHat⟫_ℝ : EReal) +
      ((⟪yHat, zStar⟫_ℝ : EReal) + (⟪A xStar, zHat⟫_ℝ : EReal))) =
      ((-(⟪zStar, A xHat - yHat⟫_ℝ +
        ⟪xStar, -ContinuousLinearMap.adjoint A zHat - wHat⟫_ℝ) : ℝ) : EReal) := by
    simp only [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff, inner_sub_right,
      inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    linarith [real_inner_comm yHat zStar, real_inner_comm (A xStar) zHat]
  rw [hc] at hsum_fy
  have hpair := le_coe_pair_of_add_le_zero
    (by simpa [innerₗ_apply_apply] using VariationalAnalysis.le_supportFun (innerₗ F) hzStar _)
    (by simpa [innerₗ_apply_apply] using VariationalAnalysis.le_supportFun (innerₗ E) hxStar _)
    (((add_le_add (add_le_add hsum_fy le_rfl) le_rfl).trans_eq (by ac_rfl)).trans hle0)
  exact ⟨normalCone_mem_of_supportFun_le hzStar hpair.1,
    normalCone_mem_of_supportFun_le hxStar hpair.2⟩

/-- When `(x⋆, z⋆) ∈ interior X × interior Z`, any minimizer `(x̂, ŷ, ẑ, ŵ)` of the expanded
merit problem with objective `≤ 0` satisfies `ŷ = A x̂` and `ŵ = -Aᵀ ẑ`. -/
theorem eq_of_expanded_meritFun_eq_zero_of_mem_interior {f : E → EReal} {g : F → EReal}
    {D : Set E} {h : E → ℝ} (hf : InGamma0 f) (hg : InGamma0 g) {A : E →L[ℝ] F}
    {X : Set E} {Z : Set F} {xStar : E} {zStar : F}
    (hsad : IsSaddlePoint f g D h A xStar zStar)
    (hxStar : xStar ∈ interior X) (hzStar : zStar ∈ interior Z)
    {xHat wHat : E} {yHat zHat : F}
    (hle0 : f xHat + extDomFun D h xHat + g yHat + supportFun (innerₗ F) Z (A xHat - yHat) +
        fenchelConjugate (innerₗ F) g zHat +
        fenchelConjugate (innerₗ E) (f + extDomFun D h) wHat +
        supportFun (innerₗ E) X (-ContinuousLinearMap.adjoint A zHat - wHat) ≤ 0) :
    yHat = A xHat ∧ wHat = -ContinuousLinearMap.adjoint A zHat := by
  have ⟨hzN, hxN⟩ := normalCone_mem_of_expanded_meritFun_eq_zero hf hg hsad
    (interior_subset hxStar) (interior_subset hzStar) hle0
  rw [Optimization.normalCone_eq_singleton_zero_of_mem_interior hzStar, mem_singleton_iff,
    sub_eq_zero] at hzN
  rw [Optimization.normalCone_eq_singleton_zero_of_mem_interior hxStar, mem_singleton_iff,
    sub_eq_zero] at hxN
  exact ⟨hzN.symm, hxN.symm⟩

/-- Expanded four-variable objective `(e-min-gap-prob)` (`breg-3op.tex:353–359`) for minimizing
`meritFun`: `f x + h x + g y + σ_Z(A x - y) + g⋆ z + (f + h)⋆ w + σ_X(-Aᵀ z - w)`. -/
def expandedMeritObj (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (X : Set E) (Z : Set F) (x : E) (y : F) (z : F) (w : E) : EReal :=
  f x + extDomFun D h x + g y + supportFun (innerₗ F) Z (A x - y) +
    fenchelConjugate (innerₗ F) g z + fenchelConjugate (innerₗ E) (f + extDomFun D h) w +
    supportFun (innerₗ E) X (-ContinuousLinearMap.adjoint A z - w)

theorem expandedMeritObj_def (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ)
    (A : E →L[ℝ] F) (X : Set E) (Z : Set F) :
    expandedMeritObj f g D h A X Z = fun x y z w ↦
      f x + extDomFun D h x + g y + supportFun (innerₗ F) Z (A x - y) +
        fenchelConjugate (innerₗ F) g z + fenchelConjugate (innerₗ E) (f + extDomFun D h) w +
        supportFun (innerₗ E) X (-ContinuousLinearMap.adjoint A z - w) := (rfl)

@[simp, grind =] theorem expandedMeritObj_apply (f : E → EReal) (g : F → EReal) (D : Set E)
    (h : E → ℝ) (A : E →L[ℝ] F) (X : Set E) (Z : Set F) (x : E) (y : F) (z : F) (w : E) :
    expandedMeritObj f g D h A X Z x y z w =
      f x + extDomFun D h x + g y + supportFun (innerₗ F) Z (A x - y) +
        fenchelConjugate (innerₗ F) g z + fenchelConjugate (innerₗ E) (f + extDomFun D h) w +
        supportFun (innerₗ E) X (-ContinuousLinearMap.adjoint A z - w) := (rfl)

/-- Dual objective `(e-min-gap-prob-dual)` (`breg-3op.tex:362–368`) of the expanded merit problem:
`-f x̄ - h x̄ - g(A x̄) - g⋆ z̄ - (f + h)⋆(-Aᵀ z̄)` for `(x̄, z̄) ∈ X × Z`, and `⊥` otherwise. -/
def expandedMeritDualObj (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ)
    (A : E →L[ℝ] F) (X : Set E) (Z : Set F) (xBar : E) (zBar : F) : EReal := by
  classical
  exact if xBar ∈ X ∧ zBar ∈ Z then
    -f xBar - extDomFun D h xBar - g (A xBar) - fenchelConjugate (innerₗ F) g zBar -
      fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A zBar)
  else ⊥

theorem expandedMeritDualObj_def (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ)
    (A : E →L[ℝ] F) (X : Set E) (Z : Set F) :
    expandedMeritDualObj f g D h A X Z = fun xBar zBar ↦ by
      classical
      exact if xBar ∈ X ∧ zBar ∈ Z then
        -f xBar - extDomFun D h xBar - g (A xBar) - fenchelConjugate (innerₗ F) g zBar -
          fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A zBar)
      else ⊥ := (rfl)

@[simp, grind =] theorem expandedMeritDualObj_of_mem {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {X : Set E} {Z : Set F} {xBar : E} {zBar : F}
    (hx : xBar ∈ X) (hz : zBar ∈ Z) :
    expandedMeritDualObj f g D h A X Z xBar zBar =
      -f xBar - extDomFun D h xBar - g (A xBar) - fenchelConjugate (innerₗ F) g zBar -
        fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A zBar) := by
  classical simp [expandedMeritDualObj, hx, hz]

@[simp, grind =] theorem expandedMeritDualObj_of_notMem {f : E → EReal} {g : F → EReal}
    {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F} {X : Set E} {Z : Set F} {xBar : E} {zBar : F}
    (hnot : ¬(xBar ∈ X ∧ zBar ∈ Z)) :
    expandedMeritDualObj f g D h A X Z xBar zBar = ⊥ := by
  classical simp [expandedMeritDualObj, hnot]

private lemma neg_add_eq_sub_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    -(a + b) = -a - b := by
  cases a <;> cases b <;> simp_all [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add]
  ring

private lemma sub_sub_comm_ereal (a b c : EReal) : a - b - c = a - c - b := by
  simp only [sub_eq_add_neg, add_right_comm]

private lemma toReal_add_ereal {a b : EReal} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥)
    (hb_top : b ≠ ⊤) (hb_bot : b ≠ ⊥) :
    (a + b).toReal = a.toReal + b.toReal := by
  conv_lhs =>
    rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot, ← EReal.coe_add]
  rw [EReal.toReal_coe]

/-- On `X × Z`, `expandedMeritDualObj` equals `-dualityGap`. -/
theorem expandedMeritDualObj_eq_neg_dualityGap {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} (hf_bot : ∀ u, f u ≠ ⊥) (hg : InGamma0 g) (hdom : (effDom f ∩ D).Nonempty)
    (A : E →L[ℝ] F) {X : Set E} {Z : Set F} {xBar : E} {zBar : F}
    (hx : xBar ∈ X) (hz : zBar ∈ Z) :
    expandedMeritDualObj f g D h A X Z xBar zBar = -dualityGap f g D h A xBar zBar := by
  obtain ⟨_, hy₀⟩ := hg.exists_ne_top; obtain ⟨x₀, hx₀⟩ := hdom
  rw [expandedMeritDualObj_of_mem hx hz, dualityGap_eq hf_bot hg ⟨x₀, hx₀⟩]
  have h1 : f xBar ≠ ⊥ := hf_bot xBar
  have h2 : extDomFun D h xBar ≠ ⊥ := extDomFun_ne_bot D h xBar
  have h3 : g (A xBar) ≠ ⊥ := hg.ne_bot (A xBar)
  have h4 : fenchelConjugate (innerₗ E) (f + extDomFun D h)
      (-ContinuousLinearMap.adjoint A zBar) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) (add_extDomFun_ne_top hx₀) _
  have h5 : fenchelConjugate (innerₗ F) g zBar ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ zBar
  have h12 : f xBar + extDomFun D h xBar ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨h1, h2⟩
  have h123 : f xBar + extDomFun D h xBar + g (A xBar) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨h12, h3⟩
  have h1234 : f xBar + extDomFun D h xBar + g (A xBar) +
      fenchelConjugate (innerₗ E) (f + extDomFun D h)
        (-ContinuousLinearMap.adjoint A zBar) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨h123, h4⟩
  rw [neg_add_eq_sub_of_ne_bot h1234 h5, neg_add_eq_sub_of_ne_bot h123 h4,
    neg_add_eq_sub_of_ne_bot h12 h3, neg_add_eq_sub_of_ne_bot h1 h2, sub_sub_comm_ereal]

/-- **Weak duality** between `(e-min-gap-prob-dual)` and `(e-min-gap-prob)`
(`breg-3op.tex:353–368`): for any `(x̄, z̄)` and `(x, y, z, w)`,
`expandedMeritDualObj f g D h A X Z xBar zBar ≤ expandedMeritObj f g D h A X Z x y z w`. -/
theorem expandedMeritDualObj_le_expandedMeritObj {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hdom : (effDom f ∩ D).Nonempty) (A : E →L[ℝ] F)
    (X : Set E) (Z : Set F) (xBar : E) (zBar : F) (x : E) (y : F) (z : F) (w : E) :
    expandedMeritDualObj f g D h A X Z xBar zBar ≤ expandedMeritObj f g D h A X Z x y z w := by
  by_cases hmem : xBar ∈ X ∧ zBar ∈ Z
  · obtain ⟨hxBar, hzBar⟩ := hmem
    obtain ⟨y₀, hy₀⟩ := hg_prop; obtain ⟨x₀, hx₀⟩ := hdom
    rw [expandedMeritDualObj_of_mem hxBar hzBar, expandedMeritObj_apply]
    have hfxB_bot : f xBar ≠ ⊥ := hf_bot xBar
    have hhxB_bot : extDomFun D h xBar ≠ ⊥ := extDomFun_ne_bot D h xBar
    have hgAxB_bot : g (A xBar) ≠ ⊥ := hg_bot (A xBar)
    have hgzB_bot : fenchelConjugate (innerₗ F) g zBar ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ zBar
    have hfhB_bot : fenchelConjugate (innerₗ E) (f + extDomFun D h)
        (-ContinuousLinearMap.adjoint A zBar) ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ E) (add_extDomFun_ne_top hx₀) _
    rcases eq_or_ne (f xBar) ⊤ with hfxB | hfxB
    · simp [hfxB, sub_eq_add_neg]
    rcases eq_or_ne (extDomFun D h xBar) ⊤ with hhxB | hhxB
    · simp [hhxB, sub_eq_add_neg]
    rcases eq_or_ne (g (A xBar)) ⊤ with hgAxB | hgAxB
    · simp [hgAxB, sub_eq_add_neg]
    rcases eq_or_ne (fenchelConjugate (innerₗ F) g zBar) ⊤ with hgzB | hgzB
    · simp [hgzB, sub_eq_add_neg]
    rcases eq_or_ne (fenchelConjugate (innerₗ E) (f + extDomFun D h)
        (-ContinuousLinearMap.adjoint A zBar)) ⊤ with hfhB | hfhB
    · simp [hfhB, sub_eq_add_neg]
    have hfx_bot : f x ≠ ⊥ := hf_bot x
    have hhx_bot : extDomFun D h x ≠ ⊥ := extDomFun_ne_bot D h x
    have hgy_bot : g y ≠ ⊥ := hg_bot y
    have hsZ_bot : supportFun (innerₗ F) Z (A x - y) ≠ ⊥ :=
      supportFun_ne_bot_of (innerₗ F) ⟨zBar, hzBar⟩ _
    have hgz_bot : fenchelConjugate (innerₗ F) g z ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ z
    have hfhw_bot : fenchelConjugate (innerₗ E) (f + extDomFun D h) w ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ E) (add_extDomFun_ne_top hx₀) w
    have hsX_bot : supportFun (innerₗ E) X (-ContinuousLinearMap.adjoint A z - w) ≠ ⊥ :=
      supportFun_ne_bot_of (innerₗ E) ⟨xBar, hxBar⟩ _
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [hfx, EReal.top_add_of_ne_bot hhx_bot, EReal.top_add_of_ne_bot hgy_bot,
        EReal.top_add_of_ne_bot hsZ_bot, EReal.top_add_of_ne_bot hgz_bot,
        EReal.top_add_of_ne_bot hfhw_bot, EReal.top_add_of_ne_bot hsX_bot]; exact le_top
    rcases eq_or_ne (extDomFun D h x) ⊤ with hhx | hhx
    · rw [hhx, EReal.add_top_of_ne_bot hfx_bot, EReal.top_add_of_ne_bot hgy_bot,
        EReal.top_add_of_ne_bot hsZ_bot, EReal.top_add_of_ne_bot hgz_bot,
        EReal.top_add_of_ne_bot hfhw_bot, EReal.top_add_of_ne_bot hsX_bot]; exact le_top
    rcases eq_or_ne (g y) ⊤ with hgy | hgy
    · rw [hgy, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨hfx_bot, hhx_bot⟩),
        EReal.top_add_of_ne_bot hsZ_bot, EReal.top_add_of_ne_bot hgz_bot,
        EReal.top_add_of_ne_bot hfhw_bot, EReal.top_add_of_ne_bot hsX_bot]; exact le_top
    rcases eq_or_ne (supportFun (innerₗ F) Z (A x - y)) ⊤ with hsZ | hsZ
    · rw [hsZ, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2
          ⟨EReal.add_ne_bot_iff.2 ⟨hfx_bot, hhx_bot⟩, hgy_bot⟩),
        EReal.top_add_of_ne_bot hgz_bot, EReal.top_add_of_ne_bot hfhw_bot,
        EReal.top_add_of_ne_bot hsX_bot]; exact le_top
    rcases eq_or_ne (fenchelConjugate (innerₗ F) g z) ⊤ with hgz | hgz
    · rw [hgz, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2
          ⟨EReal.add_ne_bot_iff.2 ⟨hfx_bot, hhx_bot⟩, hgy_bot⟩, hsZ_bot⟩),
        EReal.top_add_of_ne_bot hfhw_bot, EReal.top_add_of_ne_bot hsX_bot]; exact le_top
    rcases eq_or_ne (fenchelConjugate (innerₗ E) (f + extDomFun D h) w) ⊤ with hfhw | hfhw
    · rw [hfhw, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2
          ⟨EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨hfx_bot, hhx_bot⟩, hgy_bot⟩,
            hsZ_bot⟩, hgz_bot⟩),
        EReal.top_add_of_ne_bot hsX_bot]; exact le_top
    rcases eq_or_ne (supportFun (innerₗ E) X (-ContinuousLinearMap.adjoint A z - w)) ⊤
        with hsX | hsX
    · rw [hsX, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2
          ⟨EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2
            ⟨hfx_bot, hhx_bot⟩, hgy_bot⟩, hsZ_bot⟩, hgz_bot⟩, hfhw_bot⟩)]; exact le_top
    have hfh_xB_top : (f + extDomFun D h) xBar ≠ ⊤ := EReal.add_ne_top hfxB hhxB
    have hfh_xB_bot : (f + extDomFun D h) xBar ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hfxB_bot, hhxB_bot⟩
    have hfh_x_top : (f + extDomFun D h) x ≠ ⊤ := EReal.add_ne_top hfx hhx
    have hfh_x_bot : (f + extDomFun D h) x ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hfx_bot, hhx_bot⟩
    have hfy1 := inner_sub_toReal_le_fenchelConjugate hfh_xB_top hfh_xB_bot hfhw hfhw_bot
    have hfy2 := inner_sub_toReal_le_fenchelConjugate hfh_x_top hfh_x_bot hfhB hfhB_bot
    have hfy3 := inner_sub_toReal_le_fenchelConjugate hgy hgy_bot hgzB hgzB_bot
    have hfy4 := inner_sub_toReal_le_fenchelConjugate hgAxB hgAxB_bot hgz hgz_bot
    rw [Pi.add_apply, toReal_add_ereal hfxB hfxB_bot hhxB hhxB_bot] at hfy1
    rw [Pi.add_apply, toReal_add_ereal hfx hfx_bot hhx hhx_bot, inner_neg_right,
      ContinuousLinearMap.adjoint_inner_right] at hfy2
    have hs1 := VariationalAnalysis.le_supportFun (innerₗ F) hzBar (A x - y)
    rw [innerₗ_apply_apply, ← EReal.coe_toReal hsZ hsZ_bot, EReal.coe_le_coe_iff,
      inner_sub_right] at hs1
    have hs2 := VariationalAnalysis.le_supportFun (innerₗ E) hxBar
      (-ContinuousLinearMap.adjoint A z - w)
    rw [innerₗ_apply_apply, ← EReal.coe_toReal hsX hsX_bot, EReal.coe_le_coe_iff,
      inner_sub_right, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at hs2
    rw [← EReal.coe_toReal hfxB hfxB_bot, ← EReal.coe_toReal hhxB hhxB_bot,
      ← EReal.coe_toReal hgAxB hgAxB_bot, ← EReal.coe_toReal hgzB hgzB_bot,
      ← EReal.coe_toReal hfhB hfhB_bot, ← EReal.coe_toReal hfx hfx_bot,
      ← EReal.coe_toReal hhx hhx_bot, ← EReal.coe_toReal hgy hgy_bot,
      ← EReal.coe_toReal hsZ hsZ_bot, ← EReal.coe_toReal hgz hgz_bot,
      ← EReal.coe_toReal hfhw hfhw_bot, ← EReal.coe_toReal hsX hsX_bot]
    simp only [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [real_inner_comm y zBar, real_inner_comm (A xBar) z,
      real_inner_comm zBar (A x), real_inner_comm xBar (ContinuousLinearMap.adjoint A z)]
  · rw [expandedMeritDualObj_of_notMem hmem]; exact bot_le

/-- **Strong duality and primal–dual attainment** for `(e-min-gap-prob)` and
`(e-min-gap-prob-dual)` (`breg-3op.tex:353–368`): if `(x⋆, z⋆) ∈ X × Z` is a saddle point, then
`(x⋆, A x⋆, z⋆, -Aᵀ z⋆)` solves `(e-min-gap-prob)` and `(x⋆, z⋆)` solves
`(e-min-gap-prob-dual)`, both with optimal value `0`. -/
theorem expandedMerit_strong_duality_of_isSaddlePoint {f : E → EReal} {g : F → EReal}
    {D : Set E} {h : E → ℝ} (hf_bot : ∀ u, f u ≠ ⊥) (hg : InGamma0 g) {A : E →L[ℝ] F}
    {X : Set E} {Z : Set F} {xStar : E} {zStar : F}
    (hsad : IsSaddlePoint f g D h A xStar zStar)
    (hxStar : xStar ∈ X) (hzStar : zStar ∈ Z) :
    (⨅ (x : E) (y : F) (z : F) (w : E), expandedMeritObj f g D h A X Z x y z w) =
        expandedMeritObj f g D h A X Z xStar (A xStar) zStar
          (-ContinuousLinearMap.adjoint A zStar) ∧
      expandedMeritObj f g D h A X Z xStar (A xStar) zStar
          (-ContinuousLinearMap.adjoint A zStar) = 0 ∧
      (0 : EReal) = expandedMeritDualObj f g D h A X Z xStar zStar ∧
      expandedMeritDualObj f g D h A X Z xStar zStar =
        ⨆ (xBar : E) (zBar : F), expandedMeritDualObj f g D h A X Z xBar zBar := by
  obtain ⟨hxS, hzS, _, _⟩ := isSaddlePoint_iff.1 hsad
  have hgap0 : dualityGap f g D h A xStar zStar = 0 := by
    have hm := saddlePoint_minimax_eq hsad
    rw [dualityGap_apply, hm.2.1, erealLagrangian_of_mem_mem hxS hzS, ← hm.2.2.1,
      erealLagrangian_of_mem_mem hxS hzS, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  have hdual0 : expandedMeritDualObj f g D h A X Z xStar zStar = 0 := by
    rw [expandedMeritDualObj_eq_neg_dualityGap hf_bot hg ⟨xStar, hxS⟩ A hxStar hzStar,
      hgap0, neg_zero]
  have hprim0 : expandedMeritObj f g D h A X Z xStar (A xStar) zStar
      (-ContinuousLinearMap.adjoint A zStar) = 0 := by
    rw [expandedMeritObj_apply, sub_self, sub_self,
      VariationalAnalysis.supportFun_zero_right (innerₗ F) ⟨zStar, hzStar⟩,
      VariationalAnalysis.supportFun_zero_right (innerₗ E) ⟨xStar, hxStar⟩,
      add_zero, add_zero]
    rw [dualityGap_eq hf_bot hg ⟨xStar, hxS⟩] at hgap0
    simpa only [add_assoc, add_comm] using hgap0
  have hweak : (⨆ (xBar : E) (zBar : F), expandedMeritDualObj f g D h A X Z xBar zBar) ≤
      ⨅ (x : E) (y : F) (z : F) (w : E), expandedMeritObj f g D h A X Z x y z w :=
    iSup₂_le fun xBar zBar ↦ le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun z ↦ le_iInf fun w ↦
      expandedMeritDualObj_le_expandedMeritObj hf_bot hg.ne_bot hg.exists_ne_top ⟨xStar, hxS⟩
        A X Z xBar zBar x y z w
  have hsup_ge : (0 : EReal) ≤
      ⨆ (xBar : E) (zBar : F), expandedMeritDualObj f g D h A X Z xBar zBar :=
    hdual0 ▸ (le_iSup (fun zBar ↦ expandedMeritDualObj f g D h A X Z xStar zBar) zStar).trans
      (le_iSup (fun xBar ↦ ⨆ zBar, expandedMeritDualObj f g D h A X Z xBar zBar) xStar)
  have hinf_le : (⨅ (x : E) (y : F) (z : F) (w : E),
      expandedMeritObj f g D h A X Z x y z w) ≤ 0 :=
    (iInf_le_of_le xStar <| iInf_le_of_le (A xStar) <| iInf_le_of_le zStar <|
      iInf_le _ (-ContinuousLinearMap.adjoint A zStar)).trans_eq hprim0
  have hinf0 : (⨅ (x : E) (y : F) (z : F) (w : E), expandedMeritObj f g D h A X Z x y z w) = 0 :=
    le_antisymm hinf_le (hsup_ge.trans hweak)
  have hsup0 : (⨆ (xBar : E) (zBar : F), expandedMeritDualObj f g D h A X Z xBar zBar) = 0 :=
    le_antisymm (hweak.trans hinf_le) hsup_ge
  exact ⟨hinf0.trans hprim0.symm, hprim0, hdual0.symm, hdual0.trans hsup0.symm⟩

/-- **Optimality from nonpositive expanded merit objective**: when
`(x⋆, z⋆) ∈ interior X × interior Z` is a saddle point and `(x̂, ŷ, ẑ, ŵ)` satisfies
`expandedMeritObj f g D h A X Z xHat yHat zHat wHat ≤ 0`, we have `ŷ = A x̂`, `ŵ = -Aᵀ ẑ`,
`dualityGap f g D h A xHat zHat = 0`, and `IsOptimalPair f g D h A xHat zHat`. -/
theorem isOptimalPair_of_expandedMeritObj_le_zero {f : E → EReal} {g : F → EReal}
    {D : Set E} {h : E → ℝ} (hf : InGamma0 f) (hg : InGamma0 g) (hD_open : IsOpen D)
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    {A : E →L[ℝ] F} {X : Set E} {Z : Set F} {xStar : E} {zStar : F}
    (hsad : IsSaddlePoint f g D h A xStar zStar)
    (hxStar : xStar ∈ interior X) (hzStar : zStar ∈ interior Z)
    {xHat : E} {yHat zHat : F} {wHat : E}
    (hle0 : expandedMeritObj f g D h A X Z xHat yHat zHat wHat ≤ 0) :
    (yHat = A xHat ∧ wHat = -ContinuousLinearMap.adjoint A zHat) ∧
      dualityGap f g D h A xHat zHat = 0 ∧
      IsOptimalPair f g D h A xHat zHat := by
  obtain ⟨hxS, hzS, _, _⟩ := isSaddlePoint_iff.1 hsad
  obtain ⟨_, hy₀⟩ := hg.exists_ne_top
  obtain ⟨hy_eq, hw_eq⟩ := eq_of_expanded_meritFun_eq_zero_of_mem_interior hf hg hsad
    hxStar hzStar (by simpa [expandedMeritObj_apply] using hle0)
  have hgap_le : dualityGap f g D h A xHat zHat ≤ 0 := by
    have hle' := hle0
    rw [expandedMeritObj_apply, hy_eq, hw_eq, sub_self, sub_self,
      VariationalAnalysis.supportFun_zero_right (innerₗ F) ⟨zStar, interior_subset hzStar⟩,
      VariationalAnalysis.supportFun_zero_right (innerₗ E) ⟨xStar, interior_subset hxStar⟩,
      add_zero, add_zero] at hle'
    rw [dualityGap_eq hf.ne_bot hg ⟨xStar, hxS⟩]
    simpa only [add_assoc, add_comm] using hle'
  have hgap_nonneg : 0 ≤ dualityGap f g D h A xHat zHat := by
    rw [dualityGap_eq hf.ne_bot hg ⟨xStar, hxS⟩]
    have hfx_bot : f xHat ≠ ⊥ := hf.ne_bot xHat
    have hhx_bot : extDomFun D h xHat ≠ ⊥ := extDomFun_ne_bot D h xHat
    have hgAx_bot : g (A xHat) ≠ ⊥ := hg.ne_bot (A xHat)
    have hfh_bot : fenchelConjugate (innerₗ E) (f + extDomFun D h)
        (-ContinuousLinearMap.adjoint A zHat) ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ E) (add_extDomFun_ne_top hxS) _
    have hgz_bot : fenchelConjugate (innerₗ F) g zHat ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ zHat
    rcases eq_or_ne (f xHat) ⊤ with hfx | hfx
    · rw [hfx, EReal.top_add_of_ne_bot hhx_bot, EReal.top_add_of_ne_bot hgAx_bot,
        EReal.top_add_of_ne_bot hfh_bot, EReal.top_add_of_ne_bot hgz_bot]; exact le_top
    rcases eq_or_ne (extDomFun D h xHat) ⊤ with hhx | hhx
    · rw [hhx, EReal.add_top_of_ne_bot hfx_bot, EReal.top_add_of_ne_bot hgAx_bot,
        EReal.top_add_of_ne_bot hfh_bot, EReal.top_add_of_ne_bot hgz_bot]; exact le_top
    rcases eq_or_ne (g (A xHat)) ⊤ with hgAx | hgAx
    · rw [hgAx, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨hfx_bot, hhx_bot⟩),
        EReal.top_add_of_ne_bot hfh_bot, EReal.top_add_of_ne_bot hgz_bot]; exact le_top
    rcases eq_or_ne (fenchelConjugate (innerₗ E) (f + extDomFun D h)
        (-ContinuousLinearMap.adjoint A zHat)) ⊤ with hfh | hfh
    · rw [hfh, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2
          ⟨hfx_bot, hhx_bot⟩, hgAx_bot⟩), EReal.top_add_of_ne_bot hgz_bot]; exact le_top
    rcases eq_or_ne (fenchelConjugate (innerₗ F) g zHat) ⊤ with hgz | hgz
    · rw [hgz, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2
          ⟨EReal.add_ne_bot_iff.2 ⟨hfx_bot, hhx_bot⟩, hgAx_bot⟩, hfh_bot⟩)]; exact le_top
    have hfy1 := inner_sub_toReal_le_fenchelConjugate (φ := f + extDomFun D h)
      (EReal.add_ne_top hfx hhx) (EReal.add_ne_bot_iff.2 ⟨hfx_bot, hhx_bot⟩) hfh hfh_bot
    have hfy2 := inner_sub_toReal_le_fenchelConjugate hgAx hgAx_bot hgz hgz_bot
    rw [Pi.add_apply, toReal_add_ereal hfx hfx_bot hhx hhx_bot, inner_neg_right,
      ContinuousLinearMap.adjoint_inner_right] at hfy1
    rw [← EReal.coe_toReal hfx hfx_bot, ← EReal.coe_toReal hhx hhx_bot,
      ← EReal.coe_toReal hgAx hgAx_bot, ← EReal.coe_toReal hfh hfh_bot,
      ← EReal.coe_toReal hgz hgz_bot]
    simp only [← EReal.coe_add, EReal.coe_nonneg]
    linarith [real_inner_comm zHat (A xHat)]
  have hgap0 : dualityGap f g D h A xHat zHat = 0 := le_antisymm hgap_le hgap_nonneg
  have hxHat : xHat ∈ effDom f ∩ D := by
    by_contra hnot
    have htop := add_extDomFun_eq_top (h := h) hf.ne_bot hnot
    rw [Pi.add_apply] at htop
    have hgap_top : dualityGap f g D h A xHat zHat = ⊤ := by
      rw [dualityGap_eq hf.ne_bot hg ⟨xStar, hxS⟩, htop,
        EReal.top_add_of_ne_bot (hg.ne_bot (A xHat)),
        EReal.top_add_of_ne_bot (TauCeti.fenchelConjugate_ne_bot (innerₗ E)
          (add_extDomFun_ne_top hxS) _),
        EReal.top_add_of_ne_bot (TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ zHat)]
    exact EReal.coe_ne_top 0 (hgap0.symm.trans hgap_top)
  have hzHat : zHat ∈ effDom (fenchelConjugate (innerₗ F) g) := by
    by_contra hnot
    have htop : fenchelConjugate (innerₗ F) g zHat = ⊤ := by simpa using hnot
    have hgap_top : dualityGap f g D h A xHat zHat = ⊤ := by
      have hne1 : f xHat + extDomFun D h xHat + g (A xHat) ≠ ⊥ :=
        EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨hf.ne_bot xHat,
          extDomFun_ne_bot D h xHat⟩, hg.ne_bot (A xHat)⟩
      have hne2 : fenchelConjugate (innerₗ E) (f + extDomFun D h)
          (-ContinuousLinearMap.adjoint A zHat) ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot (innerₗ E) (add_extDomFun_ne_top hxS) _
      rw [dualityGap_eq hf.ne_bot hg ⟨xStar, hxS⟩, htop,
        EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨hne1, hne2⟩)]
    exact EReal.coe_ne_top 0 (hgap0.symm.trans hgap_top)
  have hmerit_le : meritFun f g D h A X Z xHat zHat ≤ dualityGap f g D h A xHat zHat := by
    set SZ := ⨆ z' ∈ Z, erealLagrangian f g D h A xHat z'
    set S := ⨆ z' : F, erealLagrangian f g D h A xHat z'
    set IX := ⨅ x' ∈ X, erealLagrangian f g D h A x' zHat
    set I := ⨅ x' : E, erealLagrangian f g D h A x' zHat
    have hSZ_S : SZ ≤ S := iSup₂_le fun z' _ ↦ le_iSup _ z'
    have hI_IX : I ≤ IX := le_iInf₂ fun x' _ ↦ iInf_le _ x'
    have hSZ_bot : SZ ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.1
      (((erealLagrangian_of_mem_mem hxHat hzS).symm.trans_le
        (le_biSup (fun z' ↦ erealLagrangian f g D h A xHat z')
          (interior_subset hzStar))).trans_eq hb))
    have hS_bot : S ≠ ⊥ := fun hb ↦ hSZ_bot (le_bot_iff.1 (hSZ_S.trans_eq hb))
    have hIX_top : IX ≠ ⊤ := fun ht ↦ EReal.coe_ne_top _ (top_le_iff.1
      (((biInf_le (fun x' ↦ erealLagrangian f g D h A x' zHat) (interior_subset hxStar)).trans_eq
        (erealLagrangian_of_mem_mem hxS hzHat)).trans_eq' ht))
    have hI_top : I ≠ ⊤ := fun ht ↦ hIX_top (top_le_iff.1 (hI_IX.trans_eq' ht))
    have hSI0 : S - I = 0 := by rwa [dualityGap_apply] at hgap0
    have hS_top : S ≠ ⊤ := fun ht ↦ by cases hI_eq : I <;> simp_all
    have hI_bot : I ≠ ⊥ := fun hb ↦ by cases hSt : S <;> simp_all
    have hSZ_top : SZ ≠ ⊤ := ne_top_of_le_ne_top hS_top hSZ_S
    have hIX_bot : IX ≠ ⊥ := fun hb ↦ hI_bot (le_bot_iff.1 (hI_IX.trans_eq hb))
    rw [meritFun_apply, dualityGap_apply]
    change SZ - IX ≤ S - I
    rw [← EReal.coe_toReal hSZ_top hSZ_bot, ← EReal.coe_toReal hIX_top hIX_bot,
      ← EReal.coe_toReal hS_top hS_bot, ← EReal.coe_toReal hI_top hI_bot,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [← EReal.coe_toReal hS_top hS_bot, ← EReal.coe_toReal hSZ_top hSZ_bot,
      EReal.coe_le_coe_iff] at hSZ_S
    rw [← EReal.coe_toReal hI_top hI_bot, ← EReal.coe_toReal hIX_top hIX_bot,
      EReal.coe_le_coe_iff] at hI_IX
    linarith
  have hmerit0 : meritFun f g D h A X Z xHat zHat = 0 :=
    le_antisymm (hmerit_le.trans_eq hgap0)
      (meritFun_nonneg_of_mem hsad (interior_subset hxStar) (interior_subset hzStar) xHat zHat)
  have hopt := (isOptimalPair_iff_isSaddlePoint hf.ne_bot hf.convex_epigraph hg.exists_ne_top
    hD_open hh_conv hh_diff A xStar zStar).2 hsad
  have hoptHat := isOptimalPair_of_meritFun_eq_zero hf.ne_bot hf.convex_epigraph
    hg.exists_ne_top hD_open hh_conv hh_diff hopt hxStar hzStar hxHat hzHat hmerit0
  exact ⟨⟨hy_eq, hw_eq⟩, hgap0, hoptHat⟩

end MeritCompleteBoth

end Papers.arxiv_2203_00252

end

end

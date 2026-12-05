module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhi-zhong Sun,
   "Optimal convergence rate of the explicit Euler method for convection-diffusion equations II:
   high dimensional cases", arXiv:2205.05864v1, https://arxiv.org/abs/2205.05864. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_05864.Smoothness
import TauCeti.Analysis.Calculus.FDeriv.MixedPartial
import Mathlib.Topology.Separation.Hausdorff

/-!
# Schwarz Mixed-Partial Commutativity and Uniform Closed-Box Bounds

This module proves Schwarz symmetry of mixed partial derivatives (`wordDeriv2D_perm` and
`wordDeriv3D_perm`) on rectangular space-time cylinders under `MemSmooth2D` / `MemSmooth3D`
and extracts uniform supremum bounds (`wordDeriv2D_bound`, `wordDeriv3D_bound`).

## Main declarations

* `Papers.arxiv_2205_05864.wordDeriv2D_perm`
* `Papers.arxiv_2205_05864.wordDeriv3D_perm`
* `Papers.arxiv_2205_05864.wordDeriv2D_bound`
* `Papers.arxiv_2205_05864.wordDeriv3D_bound`

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 2 (lines 176--215), Section 4
  (lines 404--479), and Section 6 (lines 615--624), `arXiv:2205.05864v1`.
-/

public section

namespace Papers.arxiv_2205_05864

open Set Filter
open scoped Topology

private lemma schwarz_Icc {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {w wx wy wxy wyx : ℝ → ℝ → ℝ}
    (hwx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivWithinAt (fun s ↦ w s y) (wx x y) (Icc a b) x)
    (hwy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivWithinAt (fun r ↦ w x r) (wy x y) (Icc c d) y)
    (hwxy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivWithinAt (fun r ↦ wx x r) (wxy x y) (Icc c d) y)
    (hwyx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivWithinAt (fun s ↦ wy s y) (wyx x y) (Icc a b) x)
    (hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ wxy p.1 p.2) (Icc a b ×ˢ Icc c d))
    (hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ wyx p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, wxy x y = wyx x y := by
  let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  have hL_eq : ∀ z : ℝ, L z = ContinuousLinearMap.toSpanSingleton ℝ z := by
    intro z; ext; simp [L, smul_eq_mul, mul_comm]
  have hint : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, wxy x y = wyx x y := by
    intro x hx y hy
    have hxIcc : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hmem_Ioo : Ioo a b ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
    have hv : ∀ᶠ p : ℝ × ℝ in 𝓝 x ×ˢ 𝓝[Icc c d] y,
        HasFDerivAt (fun z ↦ w z p.2) (L (wx p.1 p.2)) p.1 := by
      filter_upwards [Filter.prod_mem_prod hmem_Ioo self_mem_nhdsWithin] with p hp
      have hd := hwx p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 hp.2
      simpa only [← hL_eq] using (hd.hasDerivAt (Icc_mem_nhds hp.1.1 hp.1.2)).hasFDerivAt
    have hw : ∀ᶠ p : ℝ × ℝ in 𝓝 x ×ˢ 𝓝[Icc c d] y,
        HasDerivWithinAt (fun r ↦ L (wx p.1 r)) (L (wxy p.1 p.2)) (Icc c d) p.2 := by
      filter_upwards [Filter.prod_mem_prod hmem_Ioo self_mem_nhdsWithin] with p hp
      have hd := hwxy p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 hp.2
      exact L.hasFDerivAt.comp_hasDerivWithinAt p.2 hd
    have hwc :
        ContinuousWithinAt (fun p : ℝ × ℝ ↦ L (wxy p.1 p.2)) (univ ×ˢ Icc c d) (x, y) := by
      have hsub : Icc a b ×ˢ Icc c d ∈ 𝓝[univ ×ˢ Icc c d] (x, y) := by
        rw [nhdsWithin_prod_eq, nhdsWithin_univ]
        exact Filter.prod_mem_prod hxIcc self_mem_nhdsWithin
      have hcw := hc1 (x, y) ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩
      exact (L.continuous.continuousAt.comp_continuousWithinAt hcw).mono_of_mem_nhdsWithin hsub
    have hg : ∀ᶠ z in 𝓝 x, HasDerivWithinAt (w z) (wy z y) (Icc c d) y := by
      filter_upwards [hxIcc] with z hz
      exact hwy z hz y ⟨hy.1.le, hy.2.le⟩
    have hf := TauCeti.hasFDerivAt_timeDeriv_of_continuousWithinAt
      (u := w) (v := fun z r ↦ L (wx z r)) (w := fun z r ↦ L (wxy z r)) (g := fun z ↦ wy z y)
      (s := Icc c d) (x := x) (t := y)
      (convex_Icc c d) ⟨hy.1.le, hy.2.le⟩ ((uniqueDiffOn_Icc hcd) y ⟨hy.1.le, hy.2.le⟩)
      hv hw hwc hg
    have hf2 : HasFDerivAt (fun s ↦ wy s y) (L (wyx x y)) x := by
      simpa only [← hL_eq] using
        ((hwyx x ⟨hx.1.le, hx.2.le⟩ y ⟨hy.1.le, hy.2.le⟩).hasDerivAt hxIcc).hasFDerivAt
    have heq := hf.unique hf2
    simpa [L] using DFunLike.congr_fun heq 1
  intro x hx y hy
  have hmem : (x, y) ∈ closure (Ioo a b ×ˢ Ioo c d) := by
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]
    exact ⟨hx, hy⟩
  have hsub : Ioo a b ×ˢ Ioo c d ⊆ Icc a b ×ˢ Icc c d := by
    rintro ⟨p1, p2⟩ ⟨hp1, hp2⟩
    exact ⟨⟨hp1.1.le, hp1.2.le⟩, ⟨hp2.1.le, hp2.2.le⟩⟩
  have heq_f : EqOn (fun p : ℝ × ℝ ↦ wxy p.1 p.2) (fun p : ℝ × ℝ ↦ wyx p.1 p.2)
      (Ioo a b ×ˢ Ioo c d) := fun p hp ↦ hint p.1 hp.1 p.2 hp.2
  have h1 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ wxy p.1 p.2)
      (Ioo a b ×ˢ Ioo c d) (x, y) := (hc1 (x, y) ⟨hx, hy⟩).mono hsub
  have h2 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ wyx p.1 p.2)
      (Ioo a b ×ˢ Ioo c d) (x, y) := (hc2 (x, y) ⟨hx, hy⟩).mono hsub
  have hne : (𝓝[Ioo a b ×ˢ Ioo c d] (x, y)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  exact tendsto_nhds_unique (h1.tendsto) ((h2.tendsto).congr'
    (eventually_mem_nhdsWithin.mono fun _ hp ↦ (heq_f hp).symm))

private lemma schwarz_word2D {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ} {u : (ℝ × ℝ) → ℝ → ℝ}
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    {w wx wy wxy wyx : ℝ → ℝ → ℝ}
    {dsxy dsyx : List Coord2D}
    (hx_xy : dsxy.count .x ≤ px) (hy_xy : dsxy.count .y ≤ py) (ht_xy : dsxy.count .t ≤ pt)
    (hx_yx : dsyx.count .x ≤ px) (hy_yx : dsyx.count .y ≤ py) (ht_yx : dsyx.count .t ≤ pt)
    (hwx : ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
      HasDerivWithinAt (fun s ↦ w s q) (wx p q) (Icc a b) p)
    (hwy : ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
      HasDerivWithinAt (fun r ↦ w p r) (wy p q) (Icc c d) q)
    (hwxy : ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
      HasDerivWithinAt (fun r ↦ wx p r) (wxy p q) (Icc c d) q)
    (hwyx : ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
      HasDerivWithinAt (fun s ↦ wy s q) (wyx p q) (Icc a b) p)
    (embed : ℝ → ℝ → (ℝ × ℝ) × ℝ)
    (hembed_cont : Continuous embed.uncurry)
    (hembed_mem : ∀ p ∈ Icc a b, ∀ q ∈ Icc c d, embed p q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T)
    (hew1 : ∀ p q, wxy p q = wordDeriv2D L₁ R₁ L₂ R₂ T dsxy u (embed p q).1 (embed p q).2)
    (hew2 : ∀ p q, wyx p q = wordDeriv2D L₁ R₁ L₂ R₂ T dsyx u (embed p q).1 (embed p q).2) :
    ∀ p ∈ Icc a b, ∀ q ∈ Icc c d, wxy p q = wyx p q := by
  rw [memSmooth2D_def] at hu
  have hc1 : ContinuousOn (fun pq : ℝ × ℝ ↦ wxy pq.1 pq.2) (Icc a b ×ˢ Icc c d) := by
    have hcont := (hu dsxy hx_xy hy_xy ht_xy).1
    have heq : (fun pq : ℝ × ℝ ↦ wxy pq.1 pq.2) =
        (Function.uncurry (wordDeriv2D L₁ R₁ L₂ R₂ T dsxy u)) ∘ embed.uncurry := by
      ext ⟨p, q⟩; exact hew1 p q
    rw [heq]
    exact hcont.comp hembed_cont.continuousOn fun pq hpq ↦ hembed_mem pq.1 hpq.1 pq.2 hpq.2
  have hc2 : ContinuousOn (fun pq : ℝ × ℝ ↦ wyx pq.1 pq.2) (Icc a b ×ˢ Icc c d) := by
    have hcont := (hu dsyx hx_yx hy_yx ht_yx).1
    have heq : (fun pq : ℝ × ℝ ↦ wyx pq.1 pq.2) =
        (Function.uncurry (wordDeriv2D L₁ R₁ L₂ R₂ T dsyx u)) ∘ embed.uncurry := by
      ext ⟨p, q⟩; exact hew2 p q
    rw [heq]
    exact hcont.comp hembed_cont.continuousOn fun pq hpq ↦ hembed_mem pq.1 hpq.1 pq.2 hpq.2
  exact schwarz_Icc hab hcd hwx hwy hwxy hwyx hc1 hc2

private lemma schwarz_word2D_at {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (da db : Coord2D) (ds : List Coord2D)
    (hcnt1 : (db :: da :: ds).count .x ≤ px ∧ (db :: da :: ds).count .y ≤ py ∧
      (db :: da :: ds).count .t ≤ pt)
    (hcnt2 : (da :: db :: ds).count .x ≤ px ∧ (da :: db :: ds).count .y ≤ py ∧
      (da :: db :: ds).count .t ≤ pt)
    (embed : ℝ → ℝ → (ℝ × ℝ) × ℝ) (hembed_cont : Continuous embed.uncurry)
    (hembed_mem : ∀ p ∈ Icc a b, ∀ q ∈ Icc c d, embed p q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T)
    (hwa : ∀ ds' : List Coord2D, (da :: ds').count .x ≤ px → (da :: ds').count .y ≤ py →
      (da :: ds').count .t ≤ pt → ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
        HasDerivWithinAt
          (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds' u (embed s q).1 (embed s q).2)
          (wordDeriv2D L₁ R₁ L₂ R₂ T (da :: ds') u (embed p q).1 (embed p q).2)
          (Icc a b) p)
    (hwb : ∀ ds' : List Coord2D, (db :: ds').count .x ≤ px → (db :: ds').count .y ≤ py →
      (db :: ds').count .t ≤ pt → ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
        HasDerivWithinAt
          (fun r ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds' u (embed p r).1 (embed p r).2)
          (wordDeriv2D L₁ R₁ L₂ R₂ T (db :: ds') u (embed p q).1 (embed p q).2)
          (Icc c d) q)
    {p₀ q₀ : ℝ} (hp₀ : p₀ ∈ Icc a b) (hq₀ : q₀ ∈ Icc c d) :
    wordDeriv2D L₁ R₁ L₂ R₂ T (da :: db :: ds) u (embed p₀ q₀).1 (embed p₀ q₀).2 =
      wordDeriv2D L₁ R₁ L₂ R₂ T (db :: da :: ds) u (embed p₀ q₀).1 (embed p₀ q₀).2 := by
  have hca : (da :: ds).count .x ≤ px ∧ (da :: ds).count .y ≤ py ∧
      (da :: ds).count .t ≤ pt := by
    refine ⟨?_, ?_, ?_⟩ <;> [have h := hcnt1.1; have h := hcnt1.2.1; have h := hcnt1.2.2] <;>
      simp only [List.count_cons] at h ⊢ <;> omega
  have hcb : (db :: ds).count .x ≤ px ∧ (db :: ds).count .y ≤ py ∧
      (db :: ds).count .t ≤ pt := by
    refine ⟨?_, ?_, ?_⟩ <;> [have h := hcnt1.1; have h := hcnt1.2.1; have h := hcnt1.2.2] <;>
      simp only [List.count_cons] at h ⊢ <;> omega
  exact (schwarz_word2D hab hcd hu
    (w := fun p q ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (embed p q).1 (embed p q).2)
    (wx := fun p q ↦ wordDeriv2D L₁ R₁ L₂ R₂ T (da :: ds) u (embed p q).1 (embed p q).2)
    (wy := fun p q ↦ wordDeriv2D L₁ R₁ L₂ R₂ T (db :: ds) u (embed p q).1 (embed p q).2)
    (wxy := fun p q ↦
      wordDeriv2D L₁ R₁ L₂ R₂ T (db :: da :: ds) u (embed p q).1 (embed p q).2)
    (wyx := fun p q ↦
      wordDeriv2D L₁ R₁ L₂ R₂ T (da :: db :: ds) u (embed p q).1 (embed p q).2)
    (dsxy := db :: da :: ds) (dsyx := da :: db :: ds)
    hcnt1.1 hcnt1.2.1 hcnt1.2.2 hcnt2.1 hcnt2.2.1 hcnt2.2.2
    (hwa ds hca.1 hca.2.1 hca.2.2) (hwb ds hcb.1 hcb.2.1 hcb.2.2)
    (hwb (da :: ds) hcnt1.1 hcnt1.2.1 hcnt1.2.2)
    (hwa (db :: ds) hcnt2.1 hcnt2.2.1 hcnt2.2.2)
    embed hembed_cont hembed_mem (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p₀ hp₀ q₀ hq₀).symm

private lemma derivX2_memSmooth2D {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    (ds : List Coord2D) (hx : (.x :: ds).count .x ≤ px) (hy : (.x :: ds).count .y ≤ py)
    (ht : (.x :: ds).count .t ≤ pt) {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂)
    {t : ℝ} (ht_mem : t ∈ Icc 0 T) {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) :
    HasDerivWithinAt (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (s, y) t)
      (wordDeriv2D L₁ R₁ L₂ R₂ T (.x :: ds) u (x, y) t) (Icc L₁ R₁) x := by
  rw [memSmooth2D_def] at hu
  simp at hx hy ht
  simpa only [wordDeriv2D_cons_x, pderivX_apply] using ((hu ds (by omega) hy ht).2.1
    (by omega) y hy_mem t ht_mem x hx_mem).hasDerivWithinAt

private lemma derivY2_memSmooth2D {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    (ds : List Coord2D) (hx : (.y :: ds).count .x ≤ px) (hy : (.y :: ds).count .y ≤ py)
    (ht : (.y :: ds).count .t ≤ pt) {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁)
    {t : ℝ} (ht_mem : t ∈ Icc 0 T) {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂) :
    HasDerivWithinAt (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, s) t)
      (wordDeriv2D L₁ R₁ L₂ R₂ T (.y :: ds) u (x, y) t) (Icc L₂ R₂) y := by
  rw [memSmooth2D_def] at hu
  simp at hx hy ht
  simpa only [wordDeriv2D_cons_y, pderivY_apply] using ((hu ds hx (by omega) ht).2.2.1
    (by omega) x hx_mem t ht_mem y hy_mem).hasDerivWithinAt

private lemma derivT2_memSmooth2D {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    (ds : List Coord2D) (hx : (.t :: ds).count .x ≤ px) (hy : (.t :: ds).count .y ≤ py)
    (ht : (.t :: ds).count .t ≤ pt) {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁)
    {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂) {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) s)
      (wordDeriv2D L₁ R₁ L₂ R₂ T (.t :: ds) u (x, y) t) (Icc 0 T) t := by
  rw [memSmooth2D_def] at hu
  simp at hx hy ht
  simpa only [wordDeriv2D_cons_t, pderivT_apply] using ((hu ds hx hy (by omega)).2.2.2
    (by omega) x hx_mem y hy_mem t ht_mem).hasDerivWithinAt

private lemma wordDeriv2D_swap_xy {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    (ds : List Coord2D) (hx : ds.count .x + 1 ≤ px) (hy : ds.count .y + 1 ≤ py)
    (ht : ds.count .t ≤ pt) {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T) :
    wordDeriv2D L₁ R₁ L₂ R₂ T (.x :: .y :: ds) u q.1 q.2 =
      wordDeriv2D L₁ R₁ L₂ R₂ T (.y :: .x :: ds) u q.1 q.2 := by
  rcases q with ⟨⟨x₀, y₀⟩, t₀⟩
  rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx₀, hy₀⟩, ht₀⟩
  exact schwarz_word2D_at h₁ h₂ hu .x .y ds (by simp; omega) (by simp; omega)
    (fun x y ↦ ((x, y), t₀)) ((continuous_fst.prodMk continuous_snd).prodMk continuous_const)
    (fun p hp q hq' ↦ mem_closedCylinder2D_iff.mpr ⟨⟨hp, hq'⟩, ht₀⟩)
    (fun ds' c1 c2 c3 x hx' y hy' ↦ derivX2_memSmooth2D hu ds' c1 c2 c3 hy' ht₀ hx')
    (fun ds' c1 c2 c3 x hx' y hy' ↦ derivY2_memSmooth2D hu ds' c1 c2 c3 hx' ht₀ hy')
    hx₀ hy₀

private lemma wordDeriv2D_swap_xt {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (hT : 0 < T)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    (ds : List Coord2D) (hx : ds.count .x + 1 ≤ px) (hy : ds.count .y ≤ py)
    (ht : ds.count .t + 1 ≤ pt) {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T) :
    wordDeriv2D L₁ R₁ L₂ R₂ T (.x :: .t :: ds) u q.1 q.2 =
      wordDeriv2D L₁ R₁ L₂ R₂ T (.t :: .x :: ds) u q.1 q.2 := by
  rcases q with ⟨⟨x₀, y₀⟩, t₀⟩
  rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx₀, hy₀⟩, ht₀⟩
  exact schwarz_word2D_at h₁ hT hu .x .t ds (by simp; omega) (by simp; omega)
    (fun x t ↦ ((x, y₀), t)) ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    (fun p hp q hq' ↦ mem_closedCylinder2D_iff.mpr ⟨⟨hp, hy₀⟩, hq'⟩)
    (fun ds' c1 c2 c3 x hx' t ht' ↦ derivX2_memSmooth2D hu ds' c1 c2 c3 hy₀ ht' hx')
    (fun ds' c1 c2 c3 x hx' t ht' ↦ derivT2_memSmooth2D hu ds' c1 c2 c3 hx' hy₀ ht')
    hx₀ ht₀

private lemma wordDeriv2D_swap_yt {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    (ds : List Coord2D) (hx : ds.count .x ≤ px) (hy : ds.count .y + 1 ≤ py)
    (ht : ds.count .t + 1 ≤ pt) {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T) :
    wordDeriv2D L₁ R₁ L₂ R₂ T (.y :: .t :: ds) u q.1 q.2 =
      wordDeriv2D L₁ R₁ L₂ R₂ T (.t :: .y :: ds) u q.1 q.2 := by
  rcases q with ⟨⟨x₀, y₀⟩, t₀⟩
  rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx₀, hy₀⟩, ht₀⟩
  exact schwarz_word2D_at h₂ hT hu .y .t ds (by simp; omega) (by simp; omega)
    (fun y t ↦ ((x₀, y), t)) ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    (fun p hp q hq' ↦ mem_closedCylinder2D_iff.mpr ⟨⟨hx₀, hp⟩, hq'⟩)
    (fun ds' c1 c2 c3 y hy' t ht' ↦ derivY2_memSmooth2D hu ds' c1 c2 c3 hx₀ ht' hy')
    (fun ds' c1 c2 c3 y hy' t ht' ↦ derivT2_memSmooth2D hu ds' c1 c2 c3 hx₀ hy' ht')
    hy₀ ht₀

private lemma wordDeriv2D_congr_on_box {L₁ R₁ L₂ R₂ T : ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (d : Coord2D) (ds₁ ds₂ : List Coord2D)
    (heq : ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T ds₁ u q.1 q.2 = wordDeriv2D L₁ R₁ L₂ R₂ T ds₂ u q.1 q.2) :
    ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T (d :: ds₁) u q.1 q.2 =
        wordDeriv2D L₁ R₁ L₂ R₂ T (d :: ds₂) u q.1 q.2 := by
  intro q hq
  rcases q with ⟨⟨x₀, y₀⟩, t₀⟩
  rw [mem_closedCylinder2D_iff] at hq
  rcases hq with ⟨⟨hx₀, hy₀⟩, ht₀⟩
  cases d with
  | x =>
    simp only [wordDeriv2D_cons_x, pderivX_apply]
    exact derivWithin_congr (fun s hs ↦
      heq ((s, y₀), t₀) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy₀⟩, ht₀⟩))
      (heq ((x₀, y₀), t₀) (mem_closedCylinder2D_iff.mpr ⟨⟨hx₀, hy₀⟩, ht₀⟩))
  | y =>
    simp only [wordDeriv2D_cons_y, pderivY_apply]
    exact derivWithin_congr (fun s hs ↦
      heq ((x₀, s), t₀) (mem_closedCylinder2D_iff.mpr ⟨⟨hx₀, hs⟩, ht₀⟩))
      (heq ((x₀, y₀), t₀) (mem_closedCylinder2D_iff.mpr ⟨⟨hx₀, hy₀⟩, ht₀⟩))
  | t =>
    simp only [wordDeriv2D_cons_t, pderivT_apply]
    exact derivWithin_congr (fun s hs ↦
      heq ((x₀, y₀), s) (mem_closedCylinder2D_iff.mpr ⟨⟨hx₀, hy₀⟩, hs⟩))
      (heq ((x₀, y₀), t₀) (mem_closedCylinder2D_iff.mpr ⟨⟨hx₀, hy₀⟩, ht₀⟩))

private lemma wordDeriv2D_swap_adj {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (a b : Coord2D) (ds : List Coord2D)
    (hx : (a :: b :: ds).count .x ≤ px) (hy : (a :: b :: ds).count .y ≤ py)
    (ht : (a :: b :: ds).count .t ≤ pt) :
    ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T (a :: b :: ds) u q.1 q.2 =
        wordDeriv2D L₁ R₁ L₂ R₂ T (b :: a :: ds) u q.1 q.2 := by
  intro q hq
  cases a <;> cases b
  · rfl
  · exact wordDeriv2D_swap_xy h₁ h₂ hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using ht) hq
  · exact wordDeriv2D_swap_xt h₁ hT hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using ht) hq
  · exact (wordDeriv2D_swap_xy h₁ h₂ hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using ht) hq).symm
  · rfl
  · exact wordDeriv2D_swap_yt h₂ hT hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using ht) hq
  · exact (wordDeriv2D_swap_xt h₁ hT hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using ht) hq).symm
  · exact (wordDeriv2D_swap_yt h₂ hT hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using ht) hq).symm
  · rfl

/-- Schwarz symmetry of mixed partial derivatives in `MemSmooth2D`: any permutation of a
coordinate word gives the same `wordDeriv2D` value throughout $\bar{\Omega} \times [0, T]$. -/
theorem wordDeriv2D_perm {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) {ds₁ ds₂ : List Coord2D}
    (hperm : ds₁.Perm ds₂) (hx : ds₁.count .x ≤ px) (hy : ds₁.count .y ≤ py)
    (ht : ds₁.count .t ≤ pt) :
    ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T ds₁ u q.1 q.2 = wordDeriv2D L₁ R₁ L₂ R₂ T ds₂ u q.1 q.2 := by
  induction hperm with
  | nil => intro _ _; rfl
  | cons a _ ih =>
    simp only [List.count_cons] at hx hy ht
    exact wordDeriv2D_congr_on_box a _ _ (ih (by omega) (by omega) (by omega))
  | swap a b ds =>
    exact wordDeriv2D_swap_adj h₁ h₂ hT hu b a ds
      (by simpa [List.count_cons, add_comm] using hx)
      (by simpa [List.count_cons, add_comm] using hy)
      (by simpa [List.count_cons, add_comm] using ht)
  | trans hp₁ _ ih₁ ih₂ =>
    have hx₂ := hp₁.count_eq .x ▸ hx
    have hy₂ := hp₁.count_eq .y ▸ hy
    have ht₂ := hp₁.count_eq .t ▸ ht
    intro q hq
    exact (ih₁ hx hy ht q hq).trans (ih₂ hx₂ hy₂ ht₂ q hq)

private lemma schwarz_word3D {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u)
    {w wx wy wxy wyx : ℝ → ℝ → ℝ}
    {dsxy dsyx : List Coord3D}
    (hx1 : dsxy.count .x ≤ px) (hy1 : dsxy.count .y ≤ py)
    (hz1 : dsxy.count .z ≤ pz) (ht1 : dsxy.count .t ≤ pt)
    (hx2 : dsyx.count .x ≤ px) (hy2 : dsyx.count .y ≤ py)
    (hz2 : dsyx.count .z ≤ pz) (ht2 : dsyx.count .t ≤ pt)
    (hwx : ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
      HasDerivWithinAt (fun s ↦ w s q) (wx p q) (Icc a b) p)
    (hwy : ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
      HasDerivWithinAt (fun r ↦ w p r) (wy p q) (Icc c d) q)
    (hwxy : ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
      HasDerivWithinAt (fun r ↦ wx p r) (wxy p q) (Icc c d) q)
    (hwyx : ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
      HasDerivWithinAt (fun s ↦ wy s q) (wyx p q) (Icc a b) p)
    (embed : ℝ → ℝ → (ℝ × ℝ × ℝ) × ℝ)
    (hembed_cont : Continuous embed.uncurry)
    (hembed_mem : ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
      embed p q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T)
    (hew1 : ∀ p q, wxy p q = wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T dsxy u (embed p q).1 (embed p q).2)
    (hew2 : ∀ p q, wyx p q = wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T dsyx u (embed p q).1 (embed p q).2) :
    ∀ p ∈ Icc a b, ∀ q ∈ Icc c d, wxy p q = wyx p q := by
  rw [memSmooth3D_def] at hu
  have hc1 : ContinuousOn (fun pq : ℝ × ℝ ↦ wxy pq.1 pq.2) (Icc a b ×ˢ Icc c d) := by
    have hcont := (hu dsxy hx1 hy1 hz1 ht1).1
    have heq : (fun pq : ℝ × ℝ ↦ wxy pq.1 pq.2) =
        (Function.uncurry (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T dsxy u)) ∘ embed.uncurry := by
      ext ⟨p, q⟩; exact hew1 p q
    rw [heq]
    exact hcont.comp hembed_cont.continuousOn fun pq hpq ↦ hembed_mem pq.1 hpq.1 pq.2 hpq.2
  have hc2 : ContinuousOn (fun pq : ℝ × ℝ ↦ wyx pq.1 pq.2) (Icc a b ×ˢ Icc c d) := by
    have hcont := (hu dsyx hx2 hy2 hz2 ht2).1
    have heq : (fun pq : ℝ × ℝ ↦ wyx pq.1 pq.2) =
        (Function.uncurry (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T dsyx u)) ∘ embed.uncurry := by
      ext ⟨p, q⟩; exact hew2 p q
    rw [heq]
    exact hcont.comp hembed_cont.continuousOn fun pq hpq ↦ hembed_mem pq.1 hpq.1 pq.2 hpq.2
  exact schwarz_Icc hab hcd hwx hwy hwxy hwyx hc1 hc2

private lemma schwarz_word3D_at {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) (da db : Coord3D) (ds : List Coord3D)
    (hcnt1 : (db :: da :: ds).count .x ≤ px ∧ (db :: da :: ds).count .y ≤ py ∧
      (db :: da :: ds).count .z ≤ pz ∧ (db :: da :: ds).count .t ≤ pt)
    (hcnt2 : (da :: db :: ds).count .x ≤ px ∧ (da :: db :: ds).count .y ≤ py ∧
      (da :: db :: ds).count .z ≤ pz ∧ (da :: db :: ds).count .t ≤ pt)
    (embed : ℝ → ℝ → (ℝ × ℝ × ℝ) × ℝ) (hembed_cont : Continuous embed.uncurry)
    (hembed_mem : ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
      embed p q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T)
    (hwa : ∀ ds' : List Coord3D, (da :: ds').count .x ≤ px → (da :: ds').count .y ≤ py →
      (da :: ds').count .z ≤ pz → (da :: ds').count .t ≤ pt →
      ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
        HasDerivWithinAt
          (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds' u (embed s q).1 (embed s q).2)
          (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (da :: ds') u (embed p q).1 (embed p q).2)
          (Icc a b) p)
    (hwb : ∀ ds' : List Coord3D, (db :: ds').count .x ≤ px → (db :: ds').count .y ≤ py →
      (db :: ds').count .z ≤ pz → (db :: ds').count .t ≤ pt →
      ∀ p ∈ Icc a b, ∀ q ∈ Icc c d,
        HasDerivWithinAt
          (fun r ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds' u (embed p r).1 (embed p r).2)
          (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (db :: ds') u (embed p q).1 (embed p q).2)
          (Icc c d) q)
    {p₀ q₀ : ℝ} (hp₀ : p₀ ∈ Icc a b) (hq₀ : q₀ ∈ Icc c d) :
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (da :: db :: ds) u (embed p₀ q₀).1 (embed p₀ q₀).2 =
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (db :: da :: ds) u (embed p₀ q₀).1 (embed p₀ q₀).2 := by
  have hca : (da :: ds).count .x ≤ px ∧ (da :: ds).count .y ≤ py ∧
      (da :: ds).count .z ≤ pz ∧ (da :: ds).count .t ≤ pt := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      [have h := hcnt1.1; have h := hcnt1.2.1; have h := hcnt1.2.2.1; have h := hcnt1.2.2.2] <;>
      simp only [List.count_cons] at h ⊢ <;> omega
  have hcb : (db :: ds).count .x ≤ px ∧ (db :: ds).count .y ≤ py ∧
      (db :: ds).count .z ≤ pz ∧ (db :: ds).count .t ≤ pt := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      [have h := hcnt1.1; have h := hcnt1.2.1; have h := hcnt1.2.2.1; have h := hcnt1.2.2.2] <;>
      simp only [List.count_cons] at h ⊢ <;> omega
  exact (schwarz_word3D hab hcd hu
    (w := fun p q ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (embed p q).1 (embed p q).2)
    (wx := fun p q ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (da :: ds) u (embed p q).1 (embed p q).2)
    (wy := fun p q ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (db :: ds) u (embed p q).1 (embed p q).2)
    (wxy := fun p q ↦
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (db :: da :: ds) u (embed p q).1 (embed p q).2)
    (wyx := fun p q ↦
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (da :: db :: ds) u (embed p q).1 (embed p q).2)
    (dsxy := db :: da :: ds) (dsyx := da :: db :: ds)
    hcnt1.1 hcnt1.2.1 hcnt1.2.2.1 hcnt1.2.2.2 hcnt2.1 hcnt2.2.1 hcnt2.2.2.1 hcnt2.2.2.2
    (hwa ds hca.1 hca.2.1 hca.2.2.1 hca.2.2.2) (hwb ds hcb.1 hcb.2.1 hcb.2.2.1 hcb.2.2.2)
    (hwb (da :: ds) hcnt1.1 hcnt1.2.1 hcnt1.2.2.1 hcnt1.2.2.2)
    (hwa (db :: ds) hcnt2.1 hcnt2.2.1 hcnt2.2.2.1 hcnt2.2.2.2)
    embed hembed_cont hembed_mem (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p₀ hp₀ q₀ hq₀).symm

private lemma derivX3_memSmooth3D {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u)
    (ds : List Coord3D) (hx : (.x :: ds).count .x ≤ px) (hy : (.x :: ds).count .y ≤ py)
    (hz : (.x :: ds).count .z ≤ pz) (ht : (.x :: ds).count .t ≤ pt)
    {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂) {z : ℝ} (hz_mem : z ∈ Icc L₃ R₃) {t : ℝ}
    (ht_mem : t ∈ Icc 0 T) {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) :
    HasDerivWithinAt (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (s, y, z) t)
      (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.x :: ds) u (x, y, z) t) (Icc L₁ R₁) x := by
  rw [memSmooth3D_def] at hu
  simp at hx hy hz ht
  simpa only [wordDeriv3D_cons_x, pderivX3_apply] using ((hu ds (by omega) hy hz ht).2.1
    (by omega) y hy_mem z hz_mem t ht_mem x hx_mem).hasDerivWithinAt

private lemma derivY3_memSmooth3D {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u)
    (ds : List Coord3D) (hx : (.y :: ds).count .x ≤ px) (hy : (.y :: ds).count .y ≤ py)
    (hz : (.y :: ds).count .z ≤ pz) (ht : (.y :: ds).count .t ≤ pt)
    {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) {z : ℝ} (hz_mem : z ∈ Icc L₃ R₃) {t : ℝ}
    (ht_mem : t ∈ Icc 0 T) {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂) :
    HasDerivWithinAt (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, s, z) t)
      (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.y :: ds) u (x, y, z) t) (Icc L₂ R₂) y := by
  rw [memSmooth3D_def] at hu
  simp at hx hy hz ht
  simpa only [wordDeriv3D_cons_y, pderivY3_apply] using ((hu ds hx (by omega) hz ht).2.2.1
    (by omega) x hx_mem z hz_mem t ht_mem y hy_mem).hasDerivWithinAt

private lemma derivZ3_memSmooth3D {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u)
    (ds : List Coord3D) (hx : (.z :: ds).count .x ≤ px) (hy : (.z :: ds).count .y ≤ py)
    (hz : (.z :: ds).count .z ≤ pz) (ht : (.z :: ds).count .t ≤ pt)
    {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂) {t : ℝ}
    (ht_mem : t ∈ Icc 0 T) {z : ℝ} (hz_mem : z ∈ Icc L₃ R₃) :
    HasDerivWithinAt (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, s) t)
      (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.z :: ds) u (x, y, z) t) (Icc L₃ R₃) z := by
  rw [memSmooth3D_def] at hu
  simp at hx hy hz ht
  simpa only [wordDeriv3D_cons_z, pderivZ3_apply] using ((hu ds hx hy (by omega) ht).2.2.2.1
    (by omega) x hx_mem y hy_mem t ht_mem z hz_mem).hasDerivWithinAt

private lemma derivT3_memSmooth3D {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u)
    (ds : List Coord3D) (hx : (.t :: ds).count .x ≤ px) (hy : (.t :: ds).count .y ≤ py)
    (hz : (.t :: ds).count .z ≤ pz) (ht : (.t :: ds).count .t ≤ pt)
    {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂) {z : ℝ}
    (hz_mem : z ∈ Icc L₃ R₃) {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) s)
      (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.t :: ds) u (x, y, z) t) (Icc 0 T) t := by
  rw [memSmooth3D_def] at hu
  simp at hx hy hz ht
  simpa only [wordDeriv3D_cons_t, pderivT3_apply] using ((hu ds hx hy hz (by omega)).2.2.2.2
    (by omega) x hx_mem y hy_mem z hz_mem t ht_mem).hasDerivWithinAt

private lemma wordDeriv3D_swap_xy {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) (ds : List Coord3D)
    (hx : ds.count .x + 1 ≤ px) (hy : ds.count .y + 1 ≤ py) (hz : ds.count .z ≤ pz)
    (ht : ds.count .t ≤ pt) {q : (ℝ × ℝ × ℝ) × ℝ}
    (hq : q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T) :
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.x :: .y :: ds) u q.1 q.2 =
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.y :: .x :: ds) u q.1 q.2 := by
  rcases q with ⟨⟨x₀, y₀, z₀⟩, t₀⟩
  rcases mem_closedCylinder3D_iff.mp hq with ⟨⟨hx₀, hy₀, hz₀⟩, ht₀⟩
  exact schwarz_word3D_at h₁ h₂ hu .x .y ds (by simp; omega) (by simp; omega)
    (fun x y ↦ ((x, y, z₀), t₀))
    ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).prodMk continuous_const)
    (fun p hp q hq' ↦ mem_closedCylinder3D_iff.mpr ⟨⟨hp, hq', hz₀⟩, ht₀⟩)
    (fun ds' c1 c2 c3 c4 x hx' y hy' ↦ derivX3_memSmooth3D hu ds' c1 c2 c3 c4 hy' hz₀ ht₀ hx')
    (fun ds' c1 c2 c3 c4 x hx' y hy' ↦ derivY3_memSmooth3D hu ds' c1 c2 c3 c4 hx' hz₀ ht₀ hy')
    hx₀ hy₀

private lemma wordDeriv3D_swap_xz {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₃ : L₃ < R₃)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) (ds : List Coord3D)
    (hx : ds.count .x + 1 ≤ px) (hy : ds.count .y ≤ py) (hz : ds.count .z + 1 ≤ pz)
    (ht : ds.count .t ≤ pt) {q : (ℝ × ℝ × ℝ) × ℝ}
    (hq : q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T) :
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.x :: .z :: ds) u q.1 q.2 =
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.z :: .x :: ds) u q.1 q.2 := by
  rcases q with ⟨⟨x₀, y₀, z₀⟩, t₀⟩
  rcases mem_closedCylinder3D_iff.mp hq with ⟨⟨hx₀, hy₀, hz₀⟩, ht₀⟩
  exact schwarz_word3D_at h₁ h₃ hu .x .z ds (by simp; omega) (by simp; omega)
    (fun x z ↦ ((x, y₀, z), t₀))
    ((continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).prodMk continuous_const)
    (fun p hp q hq' ↦ mem_closedCylinder3D_iff.mpr ⟨⟨hp, hy₀, hq'⟩, ht₀⟩)
    (fun ds' c1 c2 c3 c4 x hx' z hz' ↦ derivX3_memSmooth3D hu ds' c1 c2 c3 c4 hy₀ hz' ht₀ hx')
    (fun ds' c1 c2 c3 c4 x hx' z hz' ↦ derivZ3_memSmooth3D hu ds' c1 c2 c3 c4 hx' hy₀ ht₀ hz')
    hx₀ hz₀

private lemma wordDeriv3D_swap_yz {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₂ : L₂ < R₂) (h₃ : L₃ < R₃)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) (ds : List Coord3D)
    (hx : ds.count .x ≤ px) (hy : ds.count .y + 1 ≤ py) (hz : ds.count .z + 1 ≤ pz)
    (ht : ds.count .t ≤ pt) {q : (ℝ × ℝ × ℝ) × ℝ}
    (hq : q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T) :
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.y :: .z :: ds) u q.1 q.2 =
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.z :: .y :: ds) u q.1 q.2 := by
  rcases q with ⟨⟨x₀, y₀, z₀⟩, t₀⟩
  rcases mem_closedCylinder3D_iff.mp hq with ⟨⟨hx₀, hy₀, hz₀⟩, ht₀⟩
  exact schwarz_word3D_at h₂ h₃ hu .y .z ds (by simp; omega) (by simp; omega)
    (fun y z ↦ ((x₀, y, z), t₀))
    ((continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).prodMk continuous_const)
    (fun p hp q hq' ↦ mem_closedCylinder3D_iff.mpr ⟨⟨hx₀, hp, hq'⟩, ht₀⟩)
    (fun ds' c1 c2 c3 c4 y hy' z hz' ↦ derivY3_memSmooth3D hu ds' c1 c2 c3 c4 hx₀ hz' ht₀ hy')
    (fun ds' c1 c2 c3 c4 y hy' z hz' ↦ derivZ3_memSmooth3D hu ds' c1 c2 c3 c4 hx₀ hy' ht₀ hz')
    hy₀ hz₀

private lemma wordDeriv3D_swap_xt {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (hT : 0 < T)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) (ds : List Coord3D)
    (hx : ds.count .x + 1 ≤ px) (hy : ds.count .y ≤ py) (hz : ds.count .z ≤ pz)
    (ht : ds.count .t + 1 ≤ pt) {q : (ℝ × ℝ × ℝ) × ℝ}
    (hq : q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T) :
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.x :: .t :: ds) u q.1 q.2 =
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.t :: .x :: ds) u q.1 q.2 := by
  rcases q with ⟨⟨x₀, y₀, z₀⟩, t₀⟩
  rcases mem_closedCylinder3D_iff.mp hq with ⟨⟨hx₀, hy₀, hz₀⟩, ht₀⟩
  exact schwarz_word3D_at h₁ hT hu .x .t ds (by simp; omega) (by simp; omega)
    (fun x t ↦ ((x, y₀, z₀), t))
    ((continuous_fst.prodMk (continuous_const.prodMk continuous_const)).prodMk continuous_snd)
    (fun p hp q hq' ↦ mem_closedCylinder3D_iff.mpr ⟨⟨hp, hy₀, hz₀⟩, hq'⟩)
    (fun ds' c1 c2 c3 c4 x hx' t ht' ↦ derivX3_memSmooth3D hu ds' c1 c2 c3 c4 hy₀ hz₀ ht' hx')
    (fun ds' c1 c2 c3 c4 x hx' t ht' ↦ derivT3_memSmooth3D hu ds' c1 c2 c3 c4 hx' hy₀ hz₀ ht')
    hx₀ ht₀

private lemma wordDeriv3D_swap_yt {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) (ds : List Coord3D)
    (hx : ds.count .x ≤ px) (hy : ds.count .y + 1 ≤ py) (hz : ds.count .z ≤ pz)
    (ht : ds.count .t + 1 ≤ pt) {q : (ℝ × ℝ × ℝ) × ℝ}
    (hq : q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T) :
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.y :: .t :: ds) u q.1 q.2 =
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.t :: .y :: ds) u q.1 q.2 := by
  rcases q with ⟨⟨x₀, y₀, z₀⟩, t₀⟩
  rcases mem_closedCylinder3D_iff.mp hq with ⟨⟨hx₀, hy₀, hz₀⟩, ht₀⟩
  exact schwarz_word3D_at h₂ hT hu .y .t ds (by simp; omega) (by simp; omega)
    (fun y t ↦ ((x₀, y, z₀), t))
    ((continuous_const.prodMk (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)
    (fun p hp q hq' ↦ mem_closedCylinder3D_iff.mpr ⟨⟨hx₀, hp, hz₀⟩, hq'⟩)
    (fun ds' c1 c2 c3 c4 y hy' t ht' ↦ derivY3_memSmooth3D hu ds' c1 c2 c3 c4 hx₀ hz₀ ht' hy')
    (fun ds' c1 c2 c3 c4 y hy' t ht' ↦ derivT3_memSmooth3D hu ds' c1 c2 c3 c4 hx₀ hy' hz₀ ht')
    hy₀ ht₀

private lemma wordDeriv3D_swap_zt {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) (ds : List Coord3D)
    (hx : ds.count .x ≤ px) (hy : ds.count .y ≤ py) (hz : ds.count .z + 1 ≤ pz)
    (ht : ds.count .t + 1 ≤ pt) {q : (ℝ × ℝ × ℝ) × ℝ}
    (hq : q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T) :
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.z :: .t :: ds) u q.1 q.2 =
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.t :: .z :: ds) u q.1 q.2 := by
  rcases q with ⟨⟨x₀, y₀, z₀⟩, t₀⟩
  rcases mem_closedCylinder3D_iff.mp hq with ⟨⟨hx₀, hy₀, hz₀⟩, ht₀⟩
  exact schwarz_word3D_at h₃ hT hu .z .t ds (by simp; omega) (by simp; omega)
    (fun z t ↦ ((x₀, y₀, z), t))
    ((continuous_const.prodMk (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
    (fun p hp q hq' ↦ mem_closedCylinder3D_iff.mpr ⟨⟨hx₀, hy₀, hp⟩, hq'⟩)
    (fun ds' c1 c2 c3 c4 z hz' t ht' ↦ derivZ3_memSmooth3D hu ds' c1 c2 c3 c4 hx₀ hy₀ ht' hz')
    (fun ds' c1 c2 c3 c4 z hz' t ht' ↦ derivT3_memSmooth3D hu ds' c1 c2 c3 c4 hx₀ hy₀ hz' ht')
    hz₀ ht₀

private lemma wordDeriv3D_congr_on_box {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (d : Coord3D) (ds₁ ds₂ : List Coord3D)
    (heq : ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds₁ u q.1 q.2 =
        wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds₂ u q.1 q.2) :
    ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (d :: ds₁) u q.1 q.2 =
        wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (d :: ds₂) u q.1 q.2 := by
  intro q hq
  rcases q with ⟨⟨x₀, y₀, z₀⟩, t₀⟩
  rw [mem_closedCylinder3D_iff] at hq
  rcases hq with ⟨⟨hx₀, hy₀, hz₀⟩, ht₀⟩
  cases d with
  | x =>
    simp only [wordDeriv3D_cons_x, pderivX3_apply]
    exact derivWithin_congr (fun s hs ↦
      heq ((s, y₀, z₀), t₀) (mem_closedCylinder3D_iff.mpr ⟨⟨hs, hy₀, hz₀⟩, ht₀⟩))
      (heq ((x₀, y₀, z₀), t₀) (mem_closedCylinder3D_iff.mpr ⟨⟨hx₀, hy₀, hz₀⟩, ht₀⟩))
  | y =>
    simp only [wordDeriv3D_cons_y, pderivY3_apply]
    exact derivWithin_congr (fun s hs ↦
      heq ((x₀, s, z₀), t₀) (mem_closedCylinder3D_iff.mpr ⟨⟨hx₀, hs, hz₀⟩, ht₀⟩))
      (heq ((x₀, y₀, z₀), t₀) (mem_closedCylinder3D_iff.mpr ⟨⟨hx₀, hy₀, hz₀⟩, ht₀⟩))
  | z =>
    simp only [wordDeriv3D_cons_z, pderivZ3_apply]
    exact derivWithin_congr (fun s hs ↦
      heq ((x₀, y₀, s), t₀) (mem_closedCylinder3D_iff.mpr ⟨⟨hx₀, hy₀, hs⟩, ht₀⟩))
      (heq ((x₀, y₀, z₀), t₀) (mem_closedCylinder3D_iff.mpr ⟨⟨hx₀, hy₀, hz₀⟩, ht₀⟩))
  | t =>
    simp only [wordDeriv3D_cons_t, pderivT3_apply]
    exact derivWithin_congr (fun s hs ↦
      heq ((x₀, y₀, z₀), s) (mem_closedCylinder3D_iff.mpr ⟨⟨hx₀, hy₀, hz₀⟩, hs⟩))
      (heq ((x₀, y₀, z₀), t₀) (mem_closedCylinder3D_iff.mpr ⟨⟨hx₀, hy₀, hz₀⟩, ht₀⟩))

private lemma wordDeriv3D_swap_adj {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) (a b : Coord3D) (ds : List Coord3D)
    (hx : (a :: b :: ds).count .x ≤ px) (hy : (a :: b :: ds).count .y ≤ py)
    (hz : (a :: b :: ds).count .z ≤ pz) (ht : (a :: b :: ds).count .t ≤ pt) :
    ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (a :: b :: ds) u q.1 q.2 =
        wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (b :: a :: ds) u q.1 q.2 := by
  intro q hq
  cases a <;> cases b
  · rfl
  · exact wordDeriv3D_swap_xy h₁ h₂ hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using hz) (by simpa using ht) hq
  · exact wordDeriv3D_swap_xz h₁ h₃ hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using hz) (by simpa using ht) hq
  · exact wordDeriv3D_swap_xt h₁ hT hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using hz) (by simpa using ht) hq
  · exact (wordDeriv3D_swap_xy h₁ h₂ hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using hz) (by simpa using ht) hq).symm
  · rfl
  · exact wordDeriv3D_swap_yz h₂ h₃ hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using hz) (by simpa using ht) hq
  · exact wordDeriv3D_swap_yt h₂ hT hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using hz) (by simpa using ht) hq
  · exact (wordDeriv3D_swap_xz h₁ h₃ hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using hz) (by simpa using ht) hq).symm
  · exact (wordDeriv3D_swap_yz h₂ h₃ hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using hz) (by simpa using ht) hq).symm
  · rfl
  · exact wordDeriv3D_swap_zt h₃ hT hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using hz) (by simpa using ht) hq
  · exact (wordDeriv3D_swap_xt h₁ hT hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using hz) (by simpa using ht) hq).symm
  · exact (wordDeriv3D_swap_yt h₂ hT hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using hz) (by simpa using ht) hq).symm
  · exact (wordDeriv3D_swap_zt h₃ hT hu ds (by simpa using hx) (by simpa using hy)
      (by simpa using hz) (by simpa using ht) hq).symm
  · rfl

/-- Schwarz symmetry of mixed partial derivatives in `MemSmooth3D`: any permutation of a
coordinate word gives the same `wordDeriv3D` value throughout $\bar{\Omega} \times [0, T]$. -/
theorem wordDeriv3D_perm {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) {ds₁ ds₂ : List Coord3D}
    (hperm : ds₁.Perm ds₂) (hx : ds₁.count .x ≤ px) (hy : ds₁.count .y ≤ py)
    (hz : ds₁.count .z ≤ pz) (ht : ds₁.count .t ≤ pt) :
    ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds₁ u q.1 q.2 =
        wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds₂ u q.1 q.2 := by
  induction hperm with
  | nil => intro _ _; rfl
  | cons a _ ih =>
    simp only [List.count_cons] at hx hy hz ht
    exact wordDeriv3D_congr_on_box a _ _ (ih (by omega) (by omega) (by omega) (by omega))
  | swap a b ds =>
    exact wordDeriv3D_swap_adj h₁ h₂ h₃ hT hu b a ds
      (by simpa [List.count_cons, add_comm] using hx)
      (by simpa [List.count_cons, add_comm] using hy)
      (by simpa [List.count_cons, add_comm] using hz)
      (by simpa [List.count_cons, add_comm] using ht)
  | trans hp₁ _ ih₁ ih₂ =>
    have hx₂ := hp₁.count_eq .x ▸ hx
    have hy₂ := hp₁.count_eq .y ▸ hy
    have hz₂ := hp₁.count_eq .z ▸ hz
    have ht₂ := hp₁.count_eq .t ▸ ht
    intro q hq
    exact (ih₁ hx hy hz ht q hq).trans (ih₂ hx₂ hy₂ hz₂ ht₂ q hq)

/-- Extracts a uniform non-negative bound on `|wordDeriv2D ... ds u|` over `closedCylinder2D`. -/
theorem wordDeriv2D_bound {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    (ds : List Coord2D) (hx : ds.count .x ≤ px) (hy : ds.count .y ≤ py)
    (ht : ds.count .t ≤ pt) :
    ∃ M ≥ 0, ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      |wordDeriv2D L₁ R₁ L₂ R₂ T ds u q.1 q.2| ≤ M := by
  rw [memSmooth2D_def] at hu
  exact exists_bound_on_closedCylinder2D (hu ds hx hy ht).1

/-- Extracts a uniform non-negative bound on `|wordDeriv3D ... ds u|` over `closedCylinder3D`. -/
theorem wordDeriv3D_bound {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u)
    (ds : List Coord3D) (hx : ds.count .x ≤ px) (hy : ds.count .y ≤ py)
    (hz : ds.count .z ≤ pz) (ht : ds.count .t ≤ pt) :
    ∃ M ≥ 0, ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      |wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u q.1 q.2| ≤ M := by
  rw [memSmooth3D_def] at hu
  exact exists_bound_on_closedCylinder3D (hu ds hx hy hz ht).1

end Papers.arxiv_2205_05864

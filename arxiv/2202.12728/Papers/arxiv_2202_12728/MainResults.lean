module

public import PaperLib.Analysis.FixedPoint.AsymptoticallyNonexpansive
public import Papers.arxiv_2202_12728.Defs

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Weak Iteration Convergence for Asymptotically $G$-Nonexpansive Maps

This module formalizes the main theorems, remarks, and corollaries of Sections 3 and 4 of
Asrifa Sultana, *Weak convergence of the iterations for asymptotically $G$-nonexpansive maps on
Banach spaces with a graph* (`arXiv:2202.12728v1`), establishing weak convergence of Picard
iterations to fixed points in uniformly convex real Banach spaces admitting a weakly continuous
duality mapping:

- **Complete-digraph equivalence**: `isAsymptoticallyGNonexpansiveOn_top_iff` identifies
  asymptotically $G$-nonexpansive maps on `⊤ : Digraph E` with standard asymptotically nonexpansive
  maps, and `exists_fixedPoint_tendsto_toWeakSpace_of_top` recovers Bose's weak convergence theorem
  at `G = ⊤`.
- **Subsequential and eventual-edge asymptotic center engine**: along any weakly convergent orbit
  subsequence $T^{\varphi(k)}(x_0) \rightharpoonup y^*$ eventually $G$-adjacent to $y^*$,
  $T^p(y^*) \to y^*$ strongly in norm, and once $y^* \in K \cap \mathrm{Fix}(T)$, $y^*$ attains the
  full-orbit asymptotic radius and equals the asymptotic center of $\{T^n(x_0)\}_n$ in $K$.
- **Graph-inclusion, walk-reachability, monotone, and locally nonexpansive convergence**: weak
  orbit convergence holds without continuity when $G$ contains the graph of $T$ on $K$, and under
  `ContinuousOn T K` it holds under eventual subsequence-to-limit $G$-adjacency, $K$-internal walk
  reachability (`Digraph.walkLengthSetOn`), ambient walk reachability (`Digraph.walkLengthSet`)
  with global $G$-edge preservation, monotone asymptotic nonexpansiveness on `Digraph.leDigraph E`,
  and uniform local nonexpansiveness on `Digraph.ltDistDigraph E ε` when the orbit asymptotic
  radius in $K$ is strictly below $\varepsilon$.

## Main declarations

- `isAsymptoticallyGNonexpansiveOn_top_iff`,
  `IsAsymptoticallyNonexpansiveOn.isAsymptoticallyGNonexpansiveOn_top`,
  `Digraph.mem_walkLengthSet_iterate`
- `IsAsymptoticallyGNonexpansiveOn.tendsto_iterate_of_tendsto_subseq_toWeakSpace`,
  `IsAsymptoticallyGNonexpansiveOn.asymptoticRadiusFun_eq_of_mem_fixedPointsOn`,
  `IsAsymptoticallyGNonexpansiveOn.eq_asymptoticCenter_of_mem_fixedPointsOn`
- `IsAsymptoticallyGNonexpansiveOn.tendsto_toWeakSpace_asymptoticCenter`,
  `IsAsymptoticallyGNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace`,
  `exists_fixedPoint_tendsto_toWeakSpace_of_top`
- `IsAsymptoticallyGNonexpansiveOn.tendsto_weak_asymptoticCenter_of_eventually_adj`,
  `IsAsymptoticallyGNonexpansiveOn.exists_fixedPoint_tendsto_weak_of_eventually_adj`,
  `IsAsymptoticallyGNonexpansiveOn.tendsto_weak_asymptoticCenter_of_walkLengthSetOn`,
  `IsAsymptoticallyGNonexpansiveOn.exists_fixedPoint_tendsto_weak_of_walkLengthSetOn`,
  `exists_fixedPoint_tendsto_toWeakSpace_of_walkLengthSet_of_adj`
- `IsMonotoneAsymptoticallyNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace`,
  `IsUniformlyLocallyNonexpansiveOn.exists_iterate_mem_walkLengthSetOn_ltDistDigraph`,
  `IsUniformlyLocallyNonexpansiveOn.tendsto_toWeakSpace_asymptoticCenter`,
  `IsUniformlyLocallyNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2202.12728v1`).
- Section 3, Remark 3.2 (lines 214–216): `isAsymptoticallyGNonexpansiveOn_top_iff`,
  `IsAsymptoticallyNonexpansiveOn.isAsymptoticallyGNonexpansiveOn_top`.
- Section 3, Theorem 3.1 (lines 247–307):
  `IsAsymptoticallyGNonexpansiveOn.tendsto_iterate_of_tendsto_subseq_toWeakSpace`,
  `IsAsymptoticallyGNonexpansiveOn.asymptoticRadiusFun_eq_of_mem_fixedPointsOn`,
  `IsAsymptoticallyGNonexpansiveOn.eq_asymptoticCenter_of_mem_fixedPointsOn`,
  `IsAsymptoticallyGNonexpansiveOn.tendsto_toWeakSpace_asymptoticCenter`,
  `IsAsymptoticallyGNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace`.
- Section 3, Remark 3.3 (lines 308–310, recovering Theorem 1.1):
  `exists_fixedPoint_tendsto_toWeakSpace_of_top`.
- Section 3, Theorem 3.2 (lines 322–335):
  `Digraph.mem_walkLengthSet_iterate`,
  `IsAsymptoticallyGNonexpansiveOn.tendsto_weak_asymptoticCenter_of_eventually_adj`,
  `IsAsymptoticallyGNonexpansiveOn.exists_fixedPoint_tendsto_weak_of_eventually_adj`,
  `IsAsymptoticallyGNonexpansiveOn.tendsto_weak_asymptoticCenter_of_walkLengthSetOn`,
  `IsAsymptoticallyGNonexpansiveOn.exists_fixedPoint_tendsto_weak_of_walkLengthSetOn`,
  `exists_fixedPoint_tendsto_toWeakSpace_of_walkLengthSet_of_adj`.
- Section 3, Corollary 3.1 (lines 338–345):
  `IsMonotoneAsymptoticallyNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace`.
- Section 4, Theorem 4.1 (lines 350–359):
  `IsUniformlyLocallyNonexpansiveOn.exists_iterate_mem_walkLengthSetOn_ltDistDigraph`,
  `IsUniformlyLocallyNonexpansiveOn.tendsto_toWeakSpace_asymptoticCenter`,
  `IsUniformlyLocallyNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace`.
-/

@[expose] public section

open Bornology Filter Set
open scoped Topology

namespace Papers.arxiv_2202_12728

section CompleteDigraph
variable {E : Type*} [SeminormedAddCommGroup E]

/-- A map `T` is asymptotically `G`-nonexpansive on `K` for `⊤ : Digraph E` if and only if `T` is
asymptotically nonexpansive on `K`. -/
@[grind =]
theorem isAsymptoticallyGNonexpansiveOn_top_iff {K : Set E} {T : E → E} :
    IsAsymptoticallyGNonexpansiveOn (⊤ : Digraph E) K T ↔ IsAsymptoticallyNonexpansiveOn K T := by
  simp [isAsymptoticallyGNonexpansiveOn_iff, isAsymptoticallyNonexpansiveOn_iff]

/-- Every asymptotically nonexpansive map on `K` is asymptotically `G`-nonexpansive on `K` for
`⊤ : Digraph E`. -/
theorem IsAsymptoticallyNonexpansiveOn.isAsymptoticallyGNonexpansiveOn_top {K : Set E} {T : E → E}
    (hT : IsAsymptoticallyNonexpansiveOn K T) :
    IsAsymptoticallyGNonexpansiveOn (⊤ : Digraph E) K T :=
  isAsymptoticallyGNonexpansiveOn_top_iff.mpr hT

end CompleteDigraph

namespace Digraph

/-- Every globally edge-preserving self-map `T : V → V` pushes directed walks of length `L` in `G`
forward under all iterates `T^[n]`. -/
theorem mem_walkLengthSet_iterate {V : Type*} {G : Digraph V} {T : V → V}
    (hAdj : ∀ ⦃x y : V⦄, G.Adj x y → G.Adj (T x) (T y)) {L : ℕ} {x y : V}
    (hy : y ∈ walkLengthSet G L x) (n : ℕ) : T^[n] y ∈ walkLengthSet G L (T^[n] x) := by
  have hIterAdj : ∀ {u v : V}, G.Adj u v → ∀ m : ℕ, G.Adj (T^[m] u) (T^[m] v) := fun huv m ↦ by
    induction m with
    | zero => exact huv
    | succ m ih => simpa only [Function.iterate_succ_apply'] using hAdj ih
  rw [mem_walkLengthSet_iff_exists_fin] at hy ⊢; rcases hy with ⟨p, hp0, hpl, hp⟩
  exact ⟨fun i ↦ T^[n] (p i), congrArg (T^[n]) hp0, congrArg (T^[n]) hpl,
    fun i ↦ hIterAdj (hp i) n⟩

end Digraph

section NormedHelpers
variable {E : Type*} [NormedAddCommGroup E]

private lemma bddBelow_eventualNormBounds_aux (x : ℕ → E) (y : E) :
    BddBelow (eventualNormBounds x y) := ⟨0, fun _ hR ↦ (mem_eventualNormBounds_iff.mp hR).1⟩

private lemma nonempty_eventualNormBounds_aux {x : ℕ → E} (hx : IsBounded (range x)) (y : E) :
    (eventualNormBounds x y).Nonempty := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx
  exact ⟨max M 0 + ‖y‖, mem_eventualNormBounds_iff.mpr
    ⟨add_nonneg (le_max_right M 0) (norm_nonneg y), 0, fun n _ ↦ (norm_sub_le (x n) y).trans
      (add_le_add ((hM (x n) (mem_range_self n)).trans (le_max_left M 0)) le_rfl)⟩⟩

private lemma asymptoticRadiusFun_le_of_eventually {x : ℕ → E} {y : E} {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : ∃ N : ℕ, ∀ n ≥ N, ‖x n - y‖ ≤ R) : asymptoticRadiusFun x y ≤ R := by
  rw [asymptoticRadiusFun_def]
  exact csInf_le (bddBelow_eventualNormBounds_aux x y) (mem_eventualNormBounds_iff.mpr ⟨hR₀, hR⟩)

private lemma exists_forall_norm_sub_le_add {x : ℕ → E} (hx : IsBounded (range x)) (y : E)
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ‖x n - y‖ ≤ asymptoticRadiusFun x y + ε := by
  have hlt : sInf (eventualNormBounds x y) < asymptoticRadiusFun x y + ε := by
    rw [← asymptoticRadiusFun_def]; linarith
  obtain ⟨R, hRmem, hRlt⟩ := (csInf_lt_iff (bddBelow_eventualNormBounds_aux x y)
    (nonempty_eventualNormBounds_aux hx y)).mp hlt
  obtain ⟨_, N, hN⟩ := mem_eventualNormBounds_iff.mp hRmem
  exact ⟨N, fun n hn ↦ (hN n hn).trans hRlt.le⟩

private lemma eventually_norm_sub_lt_of_asymptoticRadiusFun_lt {x : ℕ → E}
    (hx : IsBounded (range x)) {y : E} {ε : ℝ} (h : asymptoticRadiusFun x y < ε) :
    ∀ᶠ n in atTop, ‖x n - y‖ < ε := by
  obtain ⟨N, hN⟩ := exists_forall_norm_sub_le_add hx y (half_pos (sub_pos.mpr h))
  exact eventually_atTop.mpr ⟨N, fun n hn ↦ by linarith [hN n hn]⟩

private lemma isFixedPt_of_tendsto_iterate_on {K : Set E} {T : E → E} (hMaps : MapsTo T K K)
    (hCont : ContinuousOn T K) {y : E} (hyK : y ∈ K)
    (hy : Tendsto (fun p ↦ T^[p] y) atTop (𝓝 y)) : Function.IsFixedPt T y := by
  have hTy : Tendsto (fun p ↦ T (T^[p] y)) atTop (𝓝 (T y)) :=
    (hCont y hyK).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy
      (Eventually.of_forall fun p ↦ hMaps.iterate p hyK))
  exact tendsto_nhds_unique hTy
    ((hy.comp (tendsto_add_atTop_nat 1)).congr fun p ↦ Function.iterate_succ_apply' T p y)

end NormedHelpers

section FixedPointAsymptoticRadius
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace.HasWeaklyContinuousDualityMap E]

/-- If `T` maps a closed, convex, bounded set `K` into itself, is asymptotically `G`-nonexpansive
on `K`, and `T^[φ k] x₀` (`x₀ ∈ K`) converges weakly to `y_star ∈ fixedPointsOn K T` with
`G.Adj (T^[φ k] x₀) y_star` eventually, then `y_star` attains `asymptoticRadiusOn K (T^[·] x₀)`. -/
theorem IsAsymptoticallyGNonexpansiveOn.asymptoticRadiusFun_eq_of_mem_fixedPointsOn
    {G : Digraph E} {K : Set E} (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K)
    {T : E → E} (hMaps : MapsTo T K K) (hT : IsAsymptoticallyGNonexpansiveOn G K T) {x₀ : E}
    (hx₀ : x₀ ∈ K) {φ : ℕ → ℕ} (hφ : StrictMono φ) {y_star : E}
    (hy : Tendsto (fun k ↦ toWeakSpace ℝ E (T^[φ k] x₀)) atTop (𝓝 (toWeakSpace ℝ E y_star)))
    (hadj : ∀ᶠ k in atTop, G.Adj (T^[φ k] x₀) y_star) (hy_fp : y_star ∈ fixedPointsOn K T) :
    asymptoticRadiusFun (fun n ↦ T^[n] x₀) y_star = asymptoticRadiusOn K (fun n ↦ T^[n] x₀) := by
  set u : ℕ → E := fun n ↦ T^[n] x₀
  have huK : ∀ n, u n ∈ K := fun n ↦ hMaps.iterate n hx₀
  have hu_bdd : IsBounded (range u) := hKbdd.subset (range_subset_iff.mpr huK)
  obtain ⟨hyK, hfp⟩ := mem_fixedPointsOn_iff.mp hy_fp
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hadj
  let ψ : ℕ → ℕ := fun j ↦ φ (j + K₀)
  have hψ : StrictMono ψ := hφ.comp fun _ _ h ↦ Nat.add_lt_add_right h K₀
  have hψ_adj : ∀ j, G.Adj (u (ψ j)) y_star := fun j ↦ hK₀ (j + K₀) (Nat.le_add_left K₀ j)
  have hy_ψ : Tendsto (fun j ↦ toWeakSpace ℝ E ((u ∘ ψ) j)) atTop (𝓝 (toWeakSpace ℝ E y_star)) :=
    Tendsto.comp (g := fun k ↦ toWeakSpace ℝ E (T^[φ k] x₀)) hy (tendsto_add_atTop_nat K₀)
  have hv_bdd : IsBounded (range (u ∘ ψ)) := hu_bdd.subset (range_comp_subset_range ψ u)
  have hv_rad : asymptoticRadiusFun (u ∘ ψ) y_star = asymptoticRadiusOn K (u ∘ ψ) :=
    asymptoticRadiusFun_eq_asymptoticRadiusOn_of_tendsto_toWeakSpace hKcl hKconv
      (fun j ↦ huK (ψ j)) hy_ψ
  have hρ_le : asymptoticRadiusOn K (u ∘ ψ) ≤ asymptoticRadiusOn K u :=
    asymptoticRadiusOn_subseq_le ⟨x₀, hx₀⟩ hu_bdd hψ
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (asymptoticRadiusOn_le hu_bdd hyK)
  obtain ⟨N, hN⟩ := exists_forall_norm_sub_le_add hv_bdd y_star (half_pos hε)
  have hN_le : ‖u (ψ N) - y_star‖ ≤ asymptoticRadiusOn K (u ∘ ψ) + ε / 2 := by
    simpa only [Function.comp_apply, hv_rad] using hN N le_rfl
  obtain ⟨α, hα0, hα_lim, hα⟩ := hT.exists_nonneg_modulus
  set ρ : ℝ := asymptoticRadiusOn K (u ∘ ψ)
  have hmul_lim : Tendsto (fun m ↦ α m * (ρ + ε / 2)) atTop (𝓝 (ρ + ε / 2)) := by
    simpa using hα_lim.mul_const (ρ + ε / 2)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hmul_lim.eventually (Iio_mem_nhds (by linarith : ρ + ε / 2 < ρ + ε)))
  let M : ℕ := max M₀ 1
  refine asymptoticRadiusFun_le_of_eventually
    (by positivity [asymptoticRadiusOn_nonneg ⟨x₀, hx₀⟩ hu_bdd]) ⟨ψ N + M, fun n hn ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  let m : ℕ := M + d
  calc ‖u (ψ N + M + d) - y_star‖
      = ‖T^[m] (u (ψ N)) - T^[m] y_star‖ := by
        rw [show ψ N + M + d = m + ψ N by omega, (hfp.iterate m).eq]
        dsimp [u]; rw [Function.iterate_add_apply]
    _ ≤ α m * ‖u (ψ N) - y_star‖ :=
        hα m ((le_max_right M₀ 1).trans (Nat.le_add_right M d)) (huK (ψ N)) hyK (hψ_adj N)
    _ ≤ α m * (ρ + ε / 2) := mul_le_mul_of_nonneg_left hN_le (hα0 m)
    _ ≤ ρ + ε := (hM₀ m ((le_max_left M₀ 1).trans (Nat.le_add_right M d))).le
    _ ≤ asymptoticRadiusOn K u + ε := by linarith

end FixedPointAsymptoticRadius

section SubsequentialEventualEdgeEngine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
  [CompleteSpace E] [NormedSpace.HasWeaklyContinuousDualityMap E]

/-- In a uniformly convex real Banach space admitting a weakly continuous duality mapping, if `T`
maps a closed convex set `K` into itself, is asymptotically `G`-nonexpansive and asymptotically
regular on `K`, and `T^[φ k] x₀` (`x₀ ∈ K`) converges weakly to `y_star` with
`G.Adj (T^[φ k] x₀) y_star` eventually, then `y_star ∈ K` and `T^[p] y_star → y_star` in norm. -/
theorem IsAsymptoticallyGNonexpansiveOn.tendsto_iterate_of_tendsto_subseq_toWeakSpace
    {G : Digraph E} {K : Set E} (hKcl : IsClosed K) (hKconv : Convex ℝ K) {T : E → E}
    (hMaps : MapsTo T K K) (hT : IsAsymptoticallyGNonexpansiveOn G K T)
    (hReg : IsAsymptoticallyRegularOn K T) {x₀ : E} (hx₀ : x₀ ∈ K) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {y_star : E}
    (hy : Tendsto (fun k ↦ toWeakSpace ℝ E (T^[φ k] x₀)) atTop (𝓝 (toWeakSpace ℝ E y_star)))
    (hadj : ∀ᶠ k in atTop, G.Adj (T^[φ k] x₀) y_star) :
    y_star ∈ K ∧ Tendsto (fun p ↦ T^[p] y_star) atTop (𝓝 y_star) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hadj
  let ψ : ℕ → ℕ := fun j ↦ φ (j + K₀)
  have hψ : StrictMono ψ := hφ.comp fun _ _ h ↦ Nat.add_lt_add_right h K₀
  have hψ_adj : ∀ j, G.Adj (T^[ψ j] x₀) y_star := fun j ↦ hK₀ (j + K₀) (Nat.le_add_left K₀ j)
  set v : ℕ → E := fun j ↦ T^[ψ j] x₀
  have hy_ψ : Tendsto (fun j ↦ toWeakSpace ℝ E (v j)) atTop (𝓝 (toWeakSpace ℝ E y_star)) :=
    Tendsto.comp (g := fun k ↦ toWeakSpace ℝ E (T^[φ k] x₀)) hy (tendsto_add_atTop_nat K₀)
  have hvK : ∀ j, v j ∈ K := fun j ↦ hMaps.iterate (ψ j) hx₀
  have hv_bdd : IsBounded (range v) := hy_ψ.isBounded_range_of_toWeakSpace
  obtain ⟨hyK, hv_rad⟩ := mem_and_asymptoticRadiusFun_eq_of_tendsto_toWeakSpace hKcl hKconv hvK hy_ψ
  have hcenter : y_star = asymptoticCenter ⟨y_star, hyK⟩ hKcl hKconv hv_bdd :=
    eq_asymptoticCenter_of_mem_of_eq ⟨y_star, hyK⟩ hKcl hKconv hv_bdd hyK hv_rad
  obtain ⟨α, hα0, hα_lim, hα⟩ := hT.exists_nonneg_modulus
  let α' : ℕ → ℝ := fun p ↦ if p = 0 then 1 else α p
  have hα'_lim : Tendsto α' atTop (𝓝 1) := by
    refine hα_lim.congr' ?_; filter_upwards [eventually_ne_atTop 0] with p hp; simp [α', hp]
  have hle : ∀ p : ℕ, asymptoticRadiusFun v (T^[p] y_star) ≤ α' p * asymptoticRadiusOn K v := by
    intro p; rcases eq_or_ne p 0 with rfl | hp0
    · simp [α', hv_rad]
    · have hp1 : p ≥ 1 := Nat.one_le_iff_ne_zero.mpr hp0
      simp only [α', hp0, ↓reduceIte, ← hv_rad]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N₁, hN₁⟩ := exists_forall_norm_sub_le_add hv_bdd y_star
        (div_pos (half_pos hε) (by linarith [hα0 p]) : 0 < (ε / 2) / (α p + 1))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
        (((hReg.tendsto_norm_iterate_add_sub hx₀ p).comp hψ.tendsto_atTop).eventually
          (Iio_mem_nhds (half_pos hε)))
      refine asymptoticRadiusFun_le_of_eventually
        (by positivity [asymptoticRadiusFun_nonneg hv_bdd y_star, hα0 p]) ⟨max N₁ N₂, fun j hj ↦ ?_⟩
      have hstep : ‖T^[ψ j + p] x₀ - T^[ψ j] x₀‖ < ε / 2 := hN₂ j ((le_max_right N₁ N₂).trans hj)
      have hαp_div : α p * ((ε / 2) / (α p + 1)) ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith [hα0 p])]; linarith
      calc ‖v j - T^[p] y_star‖
          = ‖(T^[ψ j] x₀ - T^[ψ j + p] x₀) + (T^[p] (v j) - T^[p] y_star)‖ := by
            dsimp [v]; rw [Nat.add_comm (ψ j) p, Function.iterate_add_apply, sub_add_sub_cancel]
        _ ≤ ‖T^[ψ j + p] x₀ - T^[ψ j] x₀‖ + ‖T^[p] (v j) - T^[p] y_star‖ := by
            simpa [norm_sub_rev] using
              norm_add_le (T^[ψ j] x₀ - T^[ψ j + p] x₀) (T^[p] (v j) - T^[p] y_star)
        _ ≤ ε / 2 + α p * (asymptoticRadiusFun v y_star + (ε / 2) / (α p + 1)) :=
            add_le_add hstep.le ((hα p hp1 (hvK j) hyK (hψ_adj j)).trans
              (mul_le_mul_of_nonneg_left (hN₁ j ((le_max_left N₁ N₂).trans hj)) (hα0 p)))
        _ ≤ α p * asymptoticRadiusFun v y_star + ε := by linarith
  have hrad : Tendsto (fun p ↦ asymptoticRadiusFun v (T^[p] y_star)) atTop
      (𝓝 (asymptoticRadiusOn K v)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hα'_lim.mul_const (asymptoticRadiusOn K v))
      (fun p ↦ asymptoticRadiusOn_le hv_bdd (hMaps.iterate p hyK)) hle
  have hstrong := tendsto_asymptoticCenter_of_tendsto_asymptoticRadiusFun ⟨y_star, hyK⟩
    hKcl hKconv hv_bdd (fun p ↦ hMaps.iterate p hyK) hrad
  rw [← hcenter] at hstrong; exact ⟨hyK, hstrong⟩

/-- If `T` maps a closed, convex, bounded set `K` into itself, is asymptotically `G`-nonexpansive
on `K`, and `T^[φ k] x₀` (`x₀ ∈ K`) converges weakly to `y_star ∈ fixedPointsOn K T` with
`G.Adj (T^[φ k] x₀) y_star` eventually, then `y_star` equals the asymptotic center of `T^[·] x₀`
in `K`. -/
theorem IsAsymptoticallyGNonexpansiveOn.eq_asymptoticCenter_of_mem_fixedPointsOn
    {G : Digraph E} {K : Set E} (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K)
    {T : E → E} (hMaps : MapsTo T K K) (hT : IsAsymptoticallyGNonexpansiveOn G K T) {x₀ : E}
    (hx₀ : x₀ ∈ K) {φ : ℕ → ℕ} (hφ : StrictMono φ) {y_star : E}
    (hy : Tendsto (fun k ↦ toWeakSpace ℝ E (T^[φ k] x₀)) atTop (𝓝 (toWeakSpace ℝ E y_star)))
    (hadj : ∀ᶠ k in atTop, G.Adj (T^[φ k] x₀) y_star) (hy_fp : y_star ∈ fixedPointsOn K T) :
    y_star = asymptoticCenter ⟨x₀, hx₀⟩ hKcl hKconv
      (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx₀)) :=
  eq_asymptoticCenter_of_mem_of_eq ⟨x₀, hx₀⟩ hKcl hKconv
    (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx₀))
    (mem_fixedPointsOn_iff.mp hy_fp).1
    (hT.asymptoticRadiusFun_eq_of_mem_fixedPointsOn hKcl hKconv hKbdd hMaps hx₀ hφ hy hadj hy_fp)

private lemma tendsto_toWeakSpace_asymptoticCenter_aux {G : Digraph E} {K : Set E}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K) {T : E → E}
    (hMaps : MapsTo T K K) (hT : IsAsymptoticallyGNonexpansiveOn G K T) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hSubseq : ∀ ⦃y_star : E⦄ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ E (T^[φ k] x₀)) atTop (𝓝 (toWeakSpace ℝ E y_star)) →
      y_star ∈ fixedPointsOn K T ∧ ∀ᶠ k in atTop, G.Adj (T^[φ k] x₀) y_star) :
    asymptoticCenter ⟨x₀, hx₀⟩ hKcl hKconv
        (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx₀)) ∈ fixedPointsOn K T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ E
        (asymptoticCenter ⟨x₀, hx₀⟩ hKcl hKconv
          (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx₀))))) := by
  set u : ℕ → E := fun n ↦ T^[n] x₀
  have huK : ∀ n, u n ∈ K := fun n ↦ hMaps.iterate n hx₀
  have hu_bdd : IsBounded (range u) := hKbdd.subset (range_subset_iff.mpr huK)
  have heq : ∀ (y_star : E) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E y_star)) →
      y_star = asymptoticCenter ⟨x₀, hx₀⟩ hKcl hKconv hu_bdd := fun y_star φ hφ hy ↦
    hT.eq_asymptoticCenter_of_mem_fixedPointsOn hKcl hKconv hKbdd hMaps hx₀ hφ hy
      (hSubseq hφ hy).2 (hSubseq hφ hy).1
  obtain ⟨y₀, -, φ₀, hφ₀, hlim₀⟩ :=
    tendsto_subseq_toWeakSpace_of_uniformConvexSpace hKcl hKconv hKbdd huK
  exact ⟨heq y₀ φ₀ hφ₀ hlim₀ ▸ (hSubseq hφ₀ hlim₀).1,
    (tendsto_toWeakSpace_of_forall_subseq hKcl hKconv hKbdd huK heq).2⟩

/-- For an asymptotically `G`-nonexpansive, asymptotically regular self-map `T` of a closed,
convex, bounded set `K ⊆ E` with `G.Adj z (T z)` on `K`, if weak limits of `G`-monotone sequences
in `K` inherit `G`-edges from their convergent subsequences, then for every `x ∈ K` the asymptotic
center of `T^[·] x` in `K` lies in `fixedPointsOn K T` and `T^[n] x` converges weakly to it. -/
theorem IsAsymptoticallyGNonexpansiveOn.tendsto_toWeakSpace_asymptoticCenter {G : Digraph E}
    {K : Set E} (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K) {T : E → E}
    (hMaps : MapsTo T K K) (hT : IsAsymptoticallyGNonexpansiveOn G K T)
    (hWeakAdj : ∀ ⦃y : ℕ → E⦄, (∀ n, y n ∈ K) → (∀ n, G.Adj (y n) (y (n + 1))) →
      ∀ ⦃y_star : E⦄ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
        Tendsto (fun k ↦ toWeakSpace ℝ E (y (φ k))) atTop (𝓝 (toWeakSpace ℝ E y_star)) →
        ∀ k, G.Adj (y (φ k)) y_star)
    (hGraph : ∀ z ∈ K, G.Adj z (T z)) (hReg : IsAsymptoticallyRegularOn K T) {x : E} (hx : x ∈ K) :
    asymptoticCenter ⟨x, hx⟩ hKcl hKconv
        (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx)) ∈ fixedPointsOn K T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x)) atTop (𝓝 (toWeakSpace ℝ E
        (asymptoticCenter ⟨x, hx⟩ hKcl hKconv
          (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx))))) := by
  refine tendsto_toWeakSpace_asymptoticCenter_aux hKcl hKconv hKbdd hMaps hT hx fun y_star φ hφ hy ↦
    ?_
  have hadj : ∀ᶠ k in atTop, G.Adj (T^[φ k] x) y_star := Eventually.of_forall
    (hWeakAdj (fun n ↦ hMaps.iterate n hx) (hT.adj_orbit_succ hMaps hGraph hx) hφ hy)
  obtain ⟨hyK, hp_strong⟩ :=
    hT.tendsto_iterate_of_tendsto_subseq_toWeakSpace hKcl hKconv hMaps hReg hx hφ hy hadj
  have hp_adj : ∀ p, G.Adj (T^[p] y_star) y_star :=
    hWeakAdj (fun p ↦ hMaps.iterate p hyK) (hT.adj_orbit_succ hMaps hGraph hyK) strictMono_id
      (((toWeakSpaceCLM ℝ E).continuous.tendsto y_star).comp hp_strong)
  obtain ⟨α, -, -, hα⟩ := hT.exists_nonneg_modulus
  have hnorm_zero : Tendsto (fun p ↦ ‖T^[p] y_star - y_star‖) atTop (𝓝 0) := by
    simpa using (hp_strong.sub_const y_star).norm
  have hrhs_zero : Tendsto (fun p ↦ α 1 * ‖T^[p] y_star - y_star‖ + ‖T^[p + 1] y_star - y_star‖)
      atTop (𝓝 0) := by
    simpa using (hnorm_zero.const_mul (α 1)).add (hnorm_zero.comp (tendsto_add_atTop_nat 1))
  have hbound : ∀ p : ℕ,
      ‖T y_star - y_star‖ ≤ α 1 * ‖T^[p] y_star - y_star‖ + ‖T^[p + 1] y_star - y_star‖ := fun p ↦
    calc ‖T y_star - y_star‖
        = ‖(T y_star - T (T^[p] y_star)) + (T^[p + 1] y_star - y_star)‖ := by
          rw [Function.iterate_succ_apply' T p y_star, sub_add_sub_cancel]
      _ ≤ ‖T (T^[p] y_star) - T y_star‖ + ‖T^[p + 1] y_star - y_star‖ := by
          simpa [norm_sub_rev] using
            norm_add_le (T y_star - T (T^[p] y_star)) (T^[p + 1] y_star - y_star)
      _ ≤ α 1 * ‖T^[p] y_star - y_star‖ + ‖T^[p + 1] y_star - y_star‖ :=
          add_le_add (hα 1 le_rfl (hMaps.iterate p hyK) hyK (hp_adj p)) le_rfl
  have hfp : Function.IsFixedPt T y_star := sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_zero (Eventually.of_forall hbound)))
  exact ⟨mem_fixedPointsOn_iff.mpr ⟨hyK, hfp⟩, hadj⟩

/-- For an asymptotically `G`-nonexpansive, asymptotically regular self-map `T` of a closed,
convex, bounded set `K ⊆ E` with `G.Adj z (T z)` on `K`, if weak limits of `G`-monotone sequences
in `K` inherit `G`-edges from their convergent subsequences, then `T^[n] x` (`x ∈ K`) converges
weakly to a fixed point of `T` in `K`. -/
theorem IsAsymptoticallyGNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace {G : Digraph E}
    {K : Set E} (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K) {T : E → E}
    (hMaps : MapsTo T K K) (hT : IsAsymptoticallyGNonexpansiveOn G K T)
    (hWeakAdj : ∀ ⦃y : ℕ → E⦄, (∀ n, y n ∈ K) → (∀ n, G.Adj (y n) (y (n + 1))) →
      ∀ ⦃y_star : E⦄ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
        Tendsto (fun k ↦ toWeakSpace ℝ E (y (φ k))) atTop (𝓝 (toWeakSpace ℝ E y_star)) →
        ∀ k, G.Adj (y (φ k)) y_star)
    (hGraph : ∀ z ∈ K, G.Adj z (T z)) (hReg : IsAsymptoticallyRegularOn K T) {x : E} (hx : x ∈ K) :
    ∃ x_star ∈ fixedPointsOn K T,
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x)) atTop (𝓝 (toWeakSpace ℝ E x_star)) :=
  let hc := hT.tendsto_toWeakSpace_asymptoticCenter hKcl hKconv hKbdd hMaps hWeakAdj hGraph hReg hx
  ⟨_, hc.1, hc.2⟩

/-- Specializing `IsAsymptoticallyGNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace` to
`⊤ : Digraph E` recovers Bose's weak iteration convergence theorem. -/
theorem exists_fixedPoint_tendsto_toWeakSpace_of_top {K : Set E} (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (hKbdd : IsBounded K) {T : E → E} (hMaps : MapsTo T K K)
    (hT : IsAsymptoticallyNonexpansiveOn K T) (hReg : IsAsymptoticallyRegularOn K T) {x : E}
    (hx : x ∈ K) : ∃ x_star ∈ fixedPointsOn K T,
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x)) atTop (𝓝 (toWeakSpace ℝ E x_star)) :=
  (IsAsymptoticallyNonexpansiveOn.isAsymptoticallyGNonexpansiveOn_top
    hT).exists_fixedPoint_tendsto_toWeakSpace hKcl hKconv hKbdd
    hMaps (fun _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ ↦ trivial) hReg hx

/-- For a continuous, asymptotically `G`-nonexpansive, asymptotically regular self-map `T` of a
closed, convex, bounded set `K ⊆ E`, eventual subsequence-to-limit `G`-adjacency implies that the
asymptotic center of `T^[·] x₀` in `K` lies in `fixedPointsOn K T` and `T^[n] x₀` converges weakly
to it. -/
theorem IsAsymptoticallyGNonexpansiveOn.tendsto_weak_asymptoticCenter_of_eventually_adj
    {G : Digraph E} {K : Set E} (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K)
    {T : E → E} (hMaps : MapsTo T K K) (hT : IsAsymptoticallyGNonexpansiveOn G K T)
    (hCont : ContinuousOn T K) (hReg : IsAsymptoticallyRegularOn K T) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hEvAdj : ∀ ⦃y_star : E⦄ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ E (T^[φ k] x₀)) atTop (𝓝 (toWeakSpace ℝ E y_star)) →
      ∀ᶠ k in atTop, G.Adj (T^[φ k] x₀) y_star) :
    asymptoticCenter ⟨x₀, hx₀⟩ hKcl hKconv
        (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx₀)) ∈ fixedPointsOn K T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ E
        (asymptoticCenter ⟨x₀, hx₀⟩ hKcl hKconv
          (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx₀))))) := by
  refine tendsto_toWeakSpace_asymptoticCenter_aux hKcl hKconv hKbdd hMaps hT hx₀ fun _ φ hφ hy ↦ ?_
  obtain ⟨hyK, hp⟩ :=
    hT.tendsto_iterate_of_tendsto_subseq_toWeakSpace hKcl hKconv hMaps hReg hx₀ hφ hy (hEvAdj hφ hy)
  exact ⟨mem_fixedPointsOn_iff.mpr ⟨hyK, isFixedPt_of_tendsto_iterate_on hMaps hCont hyK hp⟩,
    hEvAdj hφ hy⟩

/-- For a continuous, asymptotically `G`-nonexpansive, asymptotically regular self-map `T` of a
closed, convex, bounded set `K ⊆ E`, eventual subsequence-to-limit `G`-adjacency implies weak
convergence of `T^[n] x₀` to a fixed point of `T` in `K`. -/
theorem IsAsymptoticallyGNonexpansiveOn.exists_fixedPoint_tendsto_weak_of_eventually_adj
    {G : Digraph E} {K : Set E} (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K)
    {T : E → E} (hMaps : MapsTo T K K) (hT : IsAsymptoticallyGNonexpansiveOn G K T)
    (hCont : ContinuousOn T K) (hReg : IsAsymptoticallyRegularOn K T) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hEvAdj : ∀ ⦃y_star : E⦄ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ E (T^[φ k] x₀)) atTop (𝓝 (toWeakSpace ℝ E y_star)) →
      ∀ᶠ k in atTop, G.Adj (T^[φ k] x₀) y_star) :
    ∃ x_star ∈ fixedPointsOn K T,
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ E x_star)) :=
  let hc := hT.tendsto_weak_asymptoticCenter_of_eventually_adj hKcl hKconv hKbdd hMaps
    hCont hReg hx₀ hEvAdj
  ⟨_, hc.1, hc.2⟩

/-- For a continuous, asymptotically `G`-nonexpansive, asymptotically regular self-map `T` of a
closed, convex, bounded set `K ⊆ E`, `T x₀ ∈ Digraph.walkLengthSetOn G K L x₀` and the conditional
orbit walk weak-limit edge property imply that the asymptotic center of `T^[·] x₀` in `K` lies in
`fixedPointsOn K T` and `T^[n] x₀` converges weakly to it. -/
theorem IsAsymptoticallyGNonexpansiveOn.tendsto_weak_asymptoticCenter_of_walkLengthSetOn
    {G : Digraph E} {K : Set E} (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K)
    {T : E → E} (hMaps : MapsTo T K K) (hT : IsAsymptoticallyGNonexpansiveOn G K T)
    (hCont : ContinuousOn T K) (hReg : IsAsymptoticallyRegularOn K T) {L : ℕ} {x₀ : E}
    (hx₀ : x₀ ∈ K) (hWalk₀ : T x₀ ∈ Digraph.walkLengthSetOn G K L x₀)
    (hWalkAdj : (∀ n ≥ 1, T^[n] x₀ ∈ Digraph.walkLengthSetOn G K L (T^[n - 1] x₀)) →
      ∀ ⦃y_star : E⦄ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
        Tendsto (fun k ↦ toWeakSpace ℝ E (T^[φ k] x₀)) atTop (𝓝 (toWeakSpace ℝ E y_star)) →
        ∀ k, G.Adj (T^[φ k] x₀) y_star) :
    asymptoticCenter ⟨x₀, hx₀⟩ hKcl hKconv
        (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx₀)) ∈ fixedPointsOn K T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ E
        (asymptoticCenter ⟨x₀, hx₀⟩ hKcl hKconv
          (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx₀))))) := by
  have hWalkOrbit : ∀ n ≥ 1, T^[n] x₀ ∈ Digraph.walkLengthSetOn G K L (T^[n - 1] x₀) := by
    rintro (_ | m) hn; · cases hn
    simpa only [Nat.add_sub_cancel, Function.iterate_succ_apply] using
      hT.mem_walkLengthSetOn_iterate hMaps hWalk₀ m
  exact hT.tendsto_weak_asymptoticCenter_of_eventually_adj hKcl hKconv hKbdd hMaps hCont
    hReg hx₀ fun _ _ hφ hy ↦ Eventually.of_forall (hWalkAdj hWalkOrbit hφ hy)

/-- For a continuous, asymptotically `G`-nonexpansive, asymptotically regular self-map `T` of a
closed, convex, bounded set `K ⊆ E`, `T x₀ ∈ Digraph.walkLengthSetOn G K L x₀` and the conditional
orbit walk weak-limit edge property imply weak convergence of `T^[n] x₀` to a fixed point of `T` in
`K`. -/
theorem IsAsymptoticallyGNonexpansiveOn.exists_fixedPoint_tendsto_weak_of_walkLengthSetOn
    {G : Digraph E} {K : Set E} (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K)
    {T : E → E} (hMaps : MapsTo T K K) (hT : IsAsymptoticallyGNonexpansiveOn G K T)
    (hCont : ContinuousOn T K) (hReg : IsAsymptoticallyRegularOn K T) {L : ℕ} {x₀ : E}
    (hx₀ : x₀ ∈ K) (hWalk₀ : T x₀ ∈ Digraph.walkLengthSetOn G K L x₀)
    (hWalkAdj : (∀ n ≥ 1, T^[n] x₀ ∈ Digraph.walkLengthSetOn G K L (T^[n - 1] x₀)) →
      ∀ ⦃y_star : E⦄ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
        Tendsto (fun k ↦ toWeakSpace ℝ E (T^[φ k] x₀)) atTop (𝓝 (toWeakSpace ℝ E y_star)) →
        ∀ k, G.Adj (T^[φ k] x₀) y_star) :
    ∃ x_star ∈ fixedPointsOn K T,
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ E x_star)) :=
  let hc := hT.tendsto_weak_asymptoticCenter_of_walkLengthSetOn hKcl hKconv hKbdd hMaps
    hCont hReg hx₀ hWalk₀ hWalkAdj
  ⟨_, hc.1, hc.2⟩

/-- Ambient-walk variant under global edge preservation: if `T` preserves `G`-edges across `E`,
`T x₀ ∈ Digraph.walkLengthSet G L x₀`, and ambient length-`L` orbit walk reachability implies
`G`-adjacency from every weakly convergent subsequence to its weak limit, then `T^[n] x₀` converges
weakly to a fixed point of `T` in `K`. -/
theorem exists_fixedPoint_tendsto_toWeakSpace_of_walkLengthSet_of_adj {G : Digraph E} {K : Set E}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K) {T : E → E}
    (hMaps : MapsTo T K K) (hT : IsAsymptoticallyGNonexpansiveOn G K T)
    (hGlobalAdj : ∀ ⦃x y : E⦄, G.Adj x y → G.Adj (T x) (T y)) (hCont : ContinuousOn T K)
    (hReg : IsAsymptoticallyRegularOn K T) {L : ℕ} {x₀ : E} (hx₀ : x₀ ∈ K)
    (hWalk₀ : T x₀ ∈ Digraph.walkLengthSet G L x₀)
    (hWalkAdj : (∀ n ≥ 1, T^[n] x₀ ∈ Digraph.walkLengthSet G L (T^[n - 1] x₀)) →
      ∀ ⦃y_star : E⦄ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
        Tendsto (fun k ↦ toWeakSpace ℝ E (T^[φ k] x₀)) atTop (𝓝 (toWeakSpace ℝ E y_star)) →
        ∀ k, G.Adj (T^[φ k] x₀) y_star) :
    ∃ x_star ∈ fixedPointsOn K T,
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ E x_star)) := by
  have hWalkOrbit : ∀ n ≥ 1, T^[n] x₀ ∈ Digraph.walkLengthSet G L (T^[n - 1] x₀) := by
    rintro (_ | m) hn; · cases hn
    simpa only [Nat.add_sub_cancel, Function.iterate_succ_apply] using
      Digraph.mem_walkLengthSet_iterate hGlobalAdj hWalk₀ m
  exact hT.exists_fixedPoint_tendsto_weak_of_eventually_adj hKcl hKconv hKbdd hMaps hCont
    hReg hx₀ fun _ _ hφ hy ↦ Eventually.of_forall (hWalkAdj hWalkOrbit hφ hy)

end SubsequentialEventualEdgeEngine

section MonotoneWeakConvergence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
  [CompleteSpace E] [NormedSpace.HasWeaklyContinuousDualityMap E] [PartialOrder E]

/-- In a partially ordered uniformly convex real Banach space admitting a weakly continuous duality
mapping, if `T` is a continuous, asymptotically regular, monotone asymptotically nonexpansive
self-map of a closed, convex, bounded set `K ⊆ E`, `x₀ ∈ K` satisfies `x₀ ≤ T x₀`, and order
monotonicity of `T^[·] x₀` implies `T^[φ k] x₀ ≤ x_star` along every weakly convergent subsequence
`T^[φ k] x₀ ⇀ x_star`, then `T^[n] x₀` converges weakly to a fixed point of `T` in `K`. -/
theorem IsMonotoneAsymptoticallyNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace {K : Set E}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K) {T : E → E}
    (hMaps : MapsTo T K K) (hT : IsMonotoneAsymptoticallyNonexpansiveOn K T)
    (hCont : ContinuousOn T K) (hReg : IsAsymptoticallyRegularOn K T) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hle₀ : x₀ ≤ T x₀)
    (hWeakOrder : (∀ n : ℕ, T^[n] x₀ ≤ T^[n + 1] x₀) →
      ∀ ⦃x_star : E⦄ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
        Tendsto (fun k ↦ toWeakSpace ℝ E (T^[φ k] x₀)) atTop (𝓝 (toWeakSpace ℝ E x_star)) →
        ∀ k, T^[φ k] x₀ ≤ x_star) :
    ∃ x_star ∈ fixedPointsOn K T,
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ E x_star)) := by
  have hG : IsAsymptoticallyGNonexpansiveOn (Digraph.leDigraph E) K T :=
    hT.isAsymptoticallyGNonexpansiveOn_leDigraph
  refine hG.exists_fixedPoint_tendsto_weak_of_walkLengthSetOn hKcl hKconv hKbdd hMaps hCont
    hReg (L := 1) hx₀ (Digraph.mem_walkLengthSetOn_one_iff.mpr ⟨hx₀, hMaps hx₀, hle₀⟩)
    fun hWalk ↦ hWeakOrder fun n ↦ ?_
  have hstep := hWalk (n + 1) (Nat.succ_pos n)
  rw [Nat.add_sub_cancel, Digraph.mem_walkLengthSetOn_one_iff, Digraph.leDigraph_adj] at hstep
  exact hstep.2.2

end MonotoneWeakConvergence

section UniformlyLocallyNonexpansiveWalk
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along any `K`-invariant Picard orbit starting at `x₀` in a convex subset `K` of a real
seminormed space, a uniformly locally nonexpansive map at threshold `0 < ε` admits `L ≥ 1` such
that consecutive orbit points are joined in `K` by length-`L` walks in `Digraph.ltDistDigraph E ε`.
-/
theorem IsUniformlyLocallyNonexpansiveOn.exists_iterate_mem_walkLengthSetOn_ltDistDigraph
    {K : Set E} (hKconv : Convex ℝ K) {T : E → E} (hMaps : MapsTo T K K) {ε : ℝ} (hε : 0 < ε)
    (hT : IsUniformlyLocallyNonexpansiveOn K ε T) {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ L ≥ 1, ∀ n ≥ 1,
      T^[n] x₀ ∈ Digraph.walkLengthSetOn (Digraph.ltDistDigraph E ε) K L (T^[n - 1] x₀) := by
  obtain ⟨L, hL1, hWalk₀⟩ :=
    exists_mem_walkLengthSetOn_ltDistDigraph_of_convex hKconv hx₀ (hMaps hx₀) hε
  refine ⟨L, hL1, ?_⟩
  rintro (_ | m) hn; · cases hn
  simpa only [Nat.add_sub_cancel, Function.iterate_succ_apply] using
    (hT.isAsymptoticallyGNonexpansiveOn_ltDistDigraph hMaps).mem_walkLengthSetOn_iterate
      hMaps hWalk₀ m

end UniformlyLocallyNonexpansiveWalk

section UniformlyLocallyNonexpansiveWeakConvergence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
  [CompleteSpace E] [NormedSpace.HasWeaklyContinuousDualityMap E]

/-- In a uniformly convex real Banach space admitting a weakly continuous duality mapping, if
`K ⊆ E` is closed, convex, and bounded, `T` maps `K` into `K` and is asymptotically regular and
uniformly locally nonexpansive on `K` at threshold `0 < ε`, and `x₀ ∈ K` satisfies
`asymptoticRadiusOn K (fun n ↦ T^[n] x₀) < ε`, then the asymptotic center of `T^[·] x₀` in `K`
lies in `fixedPointsOn K T` and `T^[n] x₀` converges weakly to it. -/
theorem IsUniformlyLocallyNonexpansiveOn.tendsto_toWeakSpace_asymptoticCenter {K : Set E}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K) {T : E → E}
    (hMaps : MapsTo T K K) (hReg : IsAsymptoticallyRegularOn K T) {ε : ℝ} (hε : 0 < ε)
    (hT : IsUniformlyLocallyNonexpansiveOn K ε T) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hρ : asymptoticRadiusOn K (fun n ↦ T^[n] x₀) < ε) :
    asymptoticCenter ⟨x₀, hx₀⟩ hKcl hKconv
        (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx₀)) ∈ fixedPointsOn K T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ E
        (asymptoticCenter ⟨x₀, hx₀⟩ hKcl hKconv
          (hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx₀))))) := by
  set u : ℕ → E := fun n ↦ T^[n] x₀
  have hu_bdd : IsBounded (range u) :=
    hKbdd.subset (range_subset_iff.mpr fun n ↦ hMaps.iterate n hx₀)
  refine (hT.isAsymptoticallyGNonexpansiveOn_ltDistDigraph
    hMaps).tendsto_weak_asymptoticCenter_of_eventually_adj hKcl hKconv hKbdd hMaps
    (hT.continuousOn hε) hReg hx₀ fun x_star φ hφ hx_star ↦ ?_
  have hv_bdd : IsBounded (range (u ∘ φ)) := hu_bdd.subset (range_comp_subset_range φ u)
  have hrad_lt : asymptoticRadiusFun (u ∘ φ) x_star < ε := by
    rw [asymptoticRadiusFun_eq_asymptoticRadiusOn_of_tendsto_toWeakSpace (y := u ∘ φ) hKcl hKconv
      (fun k ↦ hMaps.iterate (φ k) hx₀) hx_star]
    exact (asymptoticRadiusOn_subseq_le ⟨x₀, hx₀⟩ hu_bdd hφ).trans_lt hρ
  filter_upwards [eventually_norm_sub_lt_of_asymptoticRadiusFun_lt hv_bdd hrad_lt] with k hk
  exact Digraph.ltDistDigraph_adj_iff_norm_sub_lt.mpr hk

/-- In a uniformly convex real Banach space admitting a weakly continuous duality mapping, if
`K ⊆ E` is closed, convex, and bounded, `T` maps `K` into `K` and is asymptotically regular and
uniformly locally nonexpansive on `K` at threshold `0 < ε`, and `x₀ ∈ K` satisfies
`asymptoticRadiusOn K (fun n ↦ T^[n] x₀) < ε`, then `T^[n] x₀` converges weakly to a fixed point
of `T` in `K`. -/
theorem IsUniformlyLocallyNonexpansiveOn.exists_fixedPoint_tendsto_toWeakSpace {K : Set E}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKbdd : IsBounded K) {T : E → E}
    (hMaps : MapsTo T K K) (hReg : IsAsymptoticallyRegularOn K T) {ε : ℝ} (hε : 0 < ε)
    (hT : IsUniformlyLocallyNonexpansiveOn K ε T) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hρ : asymptoticRadiusOn K (fun n ↦ T^[n] x₀) < ε) :
    ∃ x_star ∈ fixedPointsOn K T,
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ E x_star)) :=
  let hc := hT.tendsto_toWeakSpace_asymptoticCenter hKcl hKconv hKbdd hMaps hReg hε hx₀ hρ
  ⟨_, hc.1, hc.2⟩

end UniformlyLocallyNonexpansiveWeakConvergence

end Papers.arxiv_2202_12728

end

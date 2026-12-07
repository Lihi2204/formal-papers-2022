module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramanpreet Kaur, "Baker Domain for a
   transcendental skew-product", arXiv:2212.04426, https://arxiv.org/abs/2212.04426. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04426.FatouDefs

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.Analysis.SeveralComplexVariables.Marty
import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Fatou Set Invariance, Identity Principle, Baker Domains, and Absorbing Domains

This module establishes forward/backward invariance of `fatouSet`, the holomorphic identity
principle for $\mathbb{C}\mathbb{P}^2$-valued maps, upgrade of locally uniform convergence across
preconnected normal regions, and the definitions and basic properties of Fatou components,
essential singularities at infinity, Baker domains, and absorbing domains for Section 1 and
Section 2 of Ramanpreet Kaur, *Baker domain for a transcendental skew-product*
(`arXiv:2212.04426v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04426.isNormalFamilyCP2On_of_tendstoLocallyUniformlyOn_const`,
  `Papers.arxiv_2212_04426.subset_fatouSet_of_tendstoLocallyUniformlyOn_const`: normality and
  Fatou membership from locally uniform convergence to a constant in $\mathbb{C}\mathbb{P}^2$.
* `Papers.arxiv_2212_04426.preimage_fatouSet_subset`,
  `Papers.arxiv_2212_04426.mapsTo_fatouSet_of_isOpenMap`,
  `Papers.arxiv_2212_04426.preimage_fatouSet_eq`: complete invariance of `fatouSet` for open
  entire maps on $\mathbb{C}^2$.
* `Papers.arxiv_2212_04426.eqOn_const_of_contMDiffOn_cp2`,
  `Papers.arxiv_2212_04426.tendstoLocallyUniformlyOn_of_isNormalFamilyCP2On_of_open_subset`:
  identity principle and convergence propagation on open preconnected sets.
* `Papers.arxiv_2212_04426.IsFatouComponent`,
  `Papers.arxiv_2212_04426.IsEssentialSingularityAtInfty`,
  `Papers.arxiv_2212_04426.IsBakerDomain`,
  `Papers.arxiv_2212_04426.IsAbsorbingDomain`: dynamical domain predicates for the paper.

## Source correspondence

* `main.tex`, Section 1 (lines 45--74) and Section 2 (lines
  115--116).

## Formalization notes

* In `arXiv:2212.04426v2`, Section 1, line 73 swaps the roles of $[p : q : 0]$ and $[s : t : 0]$
  relative to Arosio et al. (`Math. Ann.` 373 (2019), 853--894) and lines 75--81 of the same
  section. `IsEssentialSingularityAtInfty` formalizes the standard definition of Arosio et al. used
  by the author in lines 75--81.
-/

public section
noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace Papers.arxiv_2212_04426

private lemma contDiff_of_differentiable_c2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ × ℂ → E} (hf : Differentiable ℂ f) : ContDiff ℂ ∞ f :=
  hf.contDiff_of_finiteDimensional

private lemma contMDiff_embedCP2_comp_iterate {F : ℂ × ℂ → ℂ × ℂ} (hf : Differentiable ℂ F)
    (n : ℕ) : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ (embedCP2 ∘ F^[n]) :=
  contMDiff_embedCP2.comp (contDiff_of_differentiable_c2 (hf.iterate n)).contMDiff

private lemma exists_const_or_strictMono_comp (k : ℕ → ℕ) :
    (∃ N : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, k (φ j) = N) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (k ∘ φ) := by
  classical
  by_cases hfin : (Set.range k).Finite
  · left
    have : Finite (Set.range k) := hfin
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber (fun n ↦ (⟨k n, ⟨n, rfl⟩⟩ : Set.range k))
    have hinf : {n : ℕ | k n = y.1}.Infinite :=
      (Set.infinite_coe_iff.mp hy).mono fun _ hn ↦ congrArg Subtype.val (mem_singleton_iff.mp hn)
    exact ⟨y.1, Nat.nth (fun n ↦ k n = y.1), Nat.nth_strictMono hinf,
      fun j ↦ Nat.nth_mem_of_infinite hinf j⟩
  · right
    have hinf : (Set.range k).Infinite := Set.not_finite.mp hfin
    have hchoose : ∀ M : ℕ, ∃ j > M, k M < k j := fun M ↦ by
      obtain ⟨y, ⟨j, rfl⟩, hy⟩ := hinf.exists_gt (Finset.sup (Finset.range (M + 1)) k)
      refine ⟨j, ?_, (Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_self M))).trans_lt
        hy⟩
      by_contra hle
      exact hy.not_ge
        (Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))))
    choose next hnext_gt hnext_k using hchoose
    let φ : ℕ → ℕ := fun j ↦ next^[j] 0
    refine ⟨φ, strictMono_nat_of_lt_succ fun j ↦ ?_, strictMono_nat_of_lt_succ fun j ↦ ?_⟩
    · simpa [φ, Function.iterate_succ_apply'] using hnext_gt (φ j)
    · simpa [φ, Function.iterate_succ_apply'] using hnext_k (φ j)

private lemma tendstoLocallyUniformlyOn_const_seq {α β : Type*} [TopologicalSpace α]
    [UniformSpace β] (f : α → β) (U : Set α) :
    TendstoLocallyUniformlyOn (fun _ : ℕ ↦ f) f atTop U :=
  (show TendstoUniformlyOn (fun _ : ℕ ↦ f) f atTop U from
    fun _ hu ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu).tendstoLocallyUniformlyOn

/-- If `F` is entire and `embedCP2 ∘ F^[n]` converges locally uniformly on `U` to a constant point
`q ∈ ℙ ℂ (Fin 3 → ℂ)`, then the family of iterates is normal on `U`. -/
theorem isNormalFamilyCP2On_of_tendstoLocallyUniformlyOn_const {F : ℂ × ℂ → ℂ × ℂ}
    {U : Set (ℂ × ℂ)} {q : ℙ ℂ (Fin 3 → ℂ)} (hf : Differentiable ℂ F)
    (hconv : TendstoLocallyUniformlyOn (fun n : ℕ ↦ embedCP2 ∘ F^[n]) (fun _ ↦ q) atTop U) :
    IsNormalFamilyCP2On (Set.range fun n : ℕ ↦ embedCP2 ∘ F^[n]) U := by
  rw [isNormalFamilyCP2On_iff]
  intro g hg
  choose k hk using hg
  rcases exists_const_or_strictMono_comp k with ⟨N, φ, hφ, hconst⟩ | ⟨φ, hφ, hkφ⟩
  · refine ⟨φ, embedCP2 ∘ F^[N], hφ, (contMDiff_embedCP2_comp_iterate hf N).contMDiffOn, ?_⟩
    refine (tendstoLocallyUniformlyOn_const_seq (embedCP2 ∘ F^[N]) U).congr fun j x _ ↦ ?_
    have hgk : embedCP2 ∘ F^[k (φ j)] = g (φ j) := hk (φ j)
    rw [← hgk, hconst j]
  · refine ⟨φ, fun _ ↦ q, hφ, contMDiffOn_const, ?_⟩
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto] at hconv ⊢
    intro x hx
    have hsub := (hconv x hx).comp (hkφ.tendsto_atTop.prodMap tendsto_id)
    refine hsub.congr fun p ↦ ?_
    have hgk : embedCP2 ∘ F^[k (φ p.1)] = g (φ p.1) := hk (φ p.1)
    simp [Function.comp_apply, ← hgk]

/-- Sufficient criterion for `U ⊆ fatouSet F` from locally uniform convergence of `embedCP2 ∘ F^[n]`
to a constant point `q ∈ ℙ ℂ (Fin 3 → ℂ)` on an open set `U`. -/
theorem subset_fatouSet_of_tendstoLocallyUniformlyOn_const {F : ℂ × ℂ → ℂ × ℂ}
    {U : Set (ℂ × ℂ)} {q : ℙ ℂ (Fin 3 → ℂ)} (hf : Differentiable ℂ F) (hU : IsOpen U)
    (hconv : TendstoLocallyUniformlyOn (fun n : ℕ ↦ embedCP2 ∘ F^[n]) (fun _ ↦ q) atTop U) :
    U ⊆ fatouSet F :=
  subset_fatouSet_of_isNormalFamilyCP2On hU
    (isNormalFamilyCP2On_of_tendstoLocallyUniformlyOn_const hf hconv)

/-- Backward invariance of the Fatou set: for every entire map $F : \mathbb{C}^2 \to \mathbb{C}^2$,
$F^{-1}(\mathscr{F}(F)) \subseteq \mathscr{F}(F)$. -/
theorem preimage_fatouSet_subset {F : ℂ × ℂ → ℂ × ℂ} (hf : Differentiable ℂ F) :
    F ⁻¹' fatouSet F ⊆ fatouSet F := by
  intro p₀ hp₀
  rw [mem_preimage, mem_fatouSet_iff, isNormalAtCP2_iff] at hp₀
  rcases hp₀ with ⟨W, hWo, hFp₀W, hWnorm⟩
  let V : Set (ℂ × ℂ) := F ⁻¹' W
  have hVo : IsOpen V := hWo.preimage hf.continuous
  have hmaps : MapsTo F V W := mapsTo_preimage F W
  rw [mem_fatouSet_iff, isNormalAtCP2_iff]
  refine ⟨V, hVo, hFp₀W, isNormalFamilyCP2On_iff.mpr fun g hg ↦ ?_⟩
  choose k hk using hg
  by_cases hk0 : {j : ℕ | k j = 0}.Infinite
  · classical
    let φ : ℕ → ℕ := Nat.nth (fun j ↦ k j = 0)
    refine ⟨φ, embedCP2, Nat.nth_strictMono hk0, contMDiff_embedCP2.contMDiffOn, ?_⟩
    refine (tendstoLocallyUniformlyOn_const_seq embedCP2 V).congr fun j x _ ↦ ?_
    have hj0 : k (φ j) = 0 := Nat.nth_mem_of_infinite hk0 j
    have hgk : embedCP2 ∘ F^[k (φ j)] = g (φ j) := hk (φ j)
    rw [← hgk, hj0, Function.iterate_zero, Function.comp_id]
  · have hfin0 : {j : ℕ | k j = 0}.Finite := Set.not_infinite.mp hk0
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j ≥ N, 0 < k j := by
      by_cases hne : {j : ℕ | k j = 0}.Nonempty
      · refine ⟨Finset.max' hfin0.toFinset (hfin0.toFinset_nonempty.mpr hne) + 1, fun j hj ↦ ?_⟩
        by_contra hle
        exact (Nat.lt_succ_of_le (Finset.le_max' _ j
          (hfin0.mem_toFinset.mpr (Nat.eq_zero_of_le_zero (not_lt.mp hle))))).not_ge hj
      · exact ⟨0, fun j _ ↦ Nat.pos_of_ne_zero fun h0 ↦ hne ⟨j, h0⟩⟩
    let m : ℕ → ℕ := fun j ↦ k (j + N) - 1
    obtain ⟨ψ, h, hψ, hh_sm, hh_conv⟩ :=
      (isNormalFamilyCP2On_iff.mp hWnorm) (fun j ↦ embedCP2 ∘ F^[m j]) fun j ↦ ⟨m j, rfl⟩
    let φ : ℕ → ℕ := fun l ↦ ψ l + N
    have hφ : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N
    have hF_sm : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ F V :=
      (contDiff_of_differentiable_c2 hf).contMDiff.contMDiffOn
    refine ⟨φ, h ∘ F, hφ, hh_sm.comp hF_sm hmaps, ?_⟩
    refine (hh_conv.comp F hmaps hf.continuous.continuousOn).congr fun l x _ ↦ ?_
    have hm_eq : m (ψ l) + 1 = k (φ l) :=
      Nat.sub_add_cancel (hN (ψ l + N) (Nat.le_add_left N (ψ l)))
    have hgk : embedCP2 ∘ F^[k (φ l)] = g (φ l) := hk (φ l)
    change embedCP2 (F^[m (ψ l)] (F x)) = g (φ l) x
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, hm_eq,
      ← Function.comp_apply (f := embedCP2), hgk]

private lemma contMDiffOn_cp2_of_tendstoLocallyUniformlyOn {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    {G : ℕ → (ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ)} {h : (ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ)}
    (hG : ∀ k, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ (G k) W)
    (hconv : TendstoLocallyUniformlyOn G h atTop W) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ h W := by
  have hh_cont : ContinuousOn h W :=
    hconv.continuousOn (Frequently.of_forall fun k ↦ (hG k).continuousOn)
  intro w₀ hw₀
  obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen (h w₀)
  let Ai : Set (ℙ ℂ (Fin 3 → ℂ)) := Projectivization.affineOpen (K := ℂ) i
  have hAi : IsOpen Ai := Projectivization.isOpen_affineOpen i
  obtain ⟨δ₀, hδ₀, hballAi⟩ := Metric.isOpen_iff.mp hAi (h w₀) hi
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  let D : Set (ℙ ℂ (Fin 3 → ℂ)) := closedBall (h w₀) δ
  have hDAi : D ⊆ Ai := (closedBall_subset_ball (half_lt_self hδ₀)).trans hballAi
  have hD_cpt : IsCompact D := isClosed_closedBall.isCompact
  have hh_at : ContinuousAt h w₀ := hh_cont.continuousAt (hW.mem_nhds hw₀)
  obtain ⟨r₁, hr₁, hballW⟩ := Metric.isOpen_iff.mp hW w₀ hw₀
  obtain ⟨r₂, hr₂, hr₂_dist⟩ :=
    Metric.continuousAt_iff.mp hh_at (δ / 2) (half_pos hδ)
  let ρ : ℝ := min (r₁ / 2) (r₂ / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr₁) (half_pos hr₂)
  let K : Set (ℂ × ℂ) := closedBall w₀ ρ
  have hKW : K ⊆ W :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₁))).trans hballW
  have hK_cpt : IsCompact K := isCompact_closedBall w₀ ρ
  have hhD : ∀ y ∈ K, h y ∈ D := fun y hy ↦ by
    have hyd : dist y w₀ < r₂ :=
      (mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂))
    exact mem_closedBall.mpr ((hr₂_dist hyd).le.trans (half_le_self hδ.le))
  have hunifK : TendstoUniformlyOn G h atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hW).mp hconv K hKW hK_cpt
  have hevD : ∀ᶠ k in atTop, ∀ y ∈ K, G k y ∈ D := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunifK) (δ / 2) (half_pos hδ)] with k hk y hy
    have h1 : dist (h y) (G k y) < δ / 2 := hk y hy
    have hyd : dist y w₀ < r₂ :=
      (mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂))
    have h2 : dist (h y) (h w₀) < δ / 2 := hr₂_dist hyd
    rw [mem_closedBall]
    calc
      dist (G k y) (h w₀) ≤ dist (G k y) (h y) + dist (h y) (h w₀) := dist_triangle _ _ _
      _ = dist (h y) (G k y) + dist (h y) (h w₀) := by rw [dist_comm (G k y)]
      _ ≤ δ / 2 + δ / 2 := add_le_add h1.le h2.le
      _ = δ := add_halves δ
  let chart : ℙ ℂ (Fin 3 → ℂ) → Fin 2 → ℂ := Projectivization.affineChart (K := ℂ) i
  have huc : UniformContinuousOn chart D :=
    hD_cpt.uniformContinuousOn_of_continuous
      ((Projectivization.continuousOn_affineChart i).mono hDAi)
  have hunif_chart : TendstoUniformlyOn (fun k ↦ chart ∘ G k) (chart ∘ h) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunifK) η hη, hevD] with k hk hkD y hy
    exact hη_uc (h y) (hhD y hy) (G k y) (hkD y hy) (hk y hy)
  have hloc_ball : TendstoLocallyUniformlyOn (fun k ↦ chart ∘ G k) (chart ∘ h) atTop
      (ball w₀ ρ) := (hunif_chart.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hev_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (chart ∘ G k) (ball w₀ ρ) := by
    filter_upwards [hevD] with k hkD
    have hmaps_k : MapsTo (G k) (ball w₀ ρ) Ai :=
      fun y hy ↦ hDAi (hkD y (ball_subset_closedBall hy))
    have hsm_k : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ (chart ∘ G k) (ball w₀ ρ) :=
      (Projectivization.contMDiffOn_affineChart (𝕜 := ℂ) i ∞).comp
        ((hG k).mono (ball_subset_closedBall.trans hKW)) hmaps_k
    exact (contMDiffOn_iff_contDiffOn.mp hsm_k).differentiableOn (by simp)
  have hdiff_lim : DifferentiableOn ℂ (chart ∘ h) (ball w₀ ρ) :=
    Complex.tendstoLocallyUniformlyOn_differentiableOn hloc_ball hev_diff isOpen_ball
  have hcd_lim : ContDiffOn ℂ ∞ (chart ∘ h) (ball w₀ ρ) :=
    hdiff_lim.contDiffOn_of_finiteDimensional isOpen_ball
  have hsm_comp : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞
      ((Projectivization.affineChart (K := ℂ) i).symm ∘ (chart ∘ h)) (ball w₀ ρ) :=
    (Projectivization.contMDiff_affineChart_symm (𝕜 := ℂ) i ∞).comp_contMDiffOn
      hcd_lim.contMDiffOn
  have hsm_ball : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ h (ball w₀ ρ) :=
    hsm_comp.congr fun y hy ↦ by
      dsimp only [Function.comp_apply, chart]
      exact
        (affineChart_left_inv_of_mem_affineOpen i (hDAi (hhD y (ball_subset_closedBall hy)))).symm
  exact (hsm_ball.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).contMDiffWithinAt

/-- Forward invariance of the Fatou set for open entire maps $F : \mathbb{C}^2 \to \mathbb{C}^2$. -/
theorem mapsTo_fatouSet_of_isOpenMap {F : ℂ × ℂ → ℂ × ℂ} (hf : Differentiable ℂ F)
    (hopen : IsOpenMap F) : MapsTo F (fatouSet F) (fatouSet F) := by
  intro p₀ hp₀
  rw [mem_fatouSet_iff, isNormalAtCP2_iff] at hp₀ ⊢
  rcases hp₀ with ⟨V, hVo, hp₀V, hVnorm⟩
  obtain ⟨r, hr, hballV⟩ := Metric.isOpen_iff.mp hVo p₀ hp₀V
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hsub : closedBall p₀ δ ⊆ V := (closedBall_subset_ball (half_lt_self hr)).trans hballV
  let W : Set (ℂ × ℂ) := F '' ball p₀ δ
  have hWo : IsOpen W := hopen (ball p₀ δ) isOpen_ball
  refine ⟨W, hWo, mem_image_of_mem F (mem_ball_self hδ), isNormalFamilyCP2On_iff.mpr fun g hg ↦ ?_⟩
  classical
  choose k hk using hg
  obtain ⟨φ, h, hφ, _, hh_conv⟩ :=
    (isNormalFamilyCP2On_iff.mp hVnorm) (fun j ↦ embedCP2 ∘ F^[k j + 1]) fun j ↦ ⟨k j + 1, rfl⟩
  have hG_eq : ∀ l, embedCP2 ∘ F^[k (φ l) + 1] = g (φ l) ∘ F := fun l ↦ by
    ext x
    have hgk : embedCP2 ∘ F^[k (φ l)] = g (φ l) := hk (φ l)
    change embedCP2 (F^[k (φ l) + 1] x) = g (φ l) (F x)
    rw [Function.iterate_succ_apply, ← Function.comp_apply (f := embedCP2), hgk]
  have hh_conv' : TendstoLocallyUniformlyOn (fun l ↦ g (φ l) ∘ F) h atTop V :=
    hh_conv.congr fun l x _ ↦ by rw [← hG_eq l]
  have hfiber : ∀ z₁ ∈ V, ∀ z₂ ∈ V, F z₁ = F z₂ → h z₁ = h z₂ := fun z₁ hz₁ z₂ hz₂ hFz ↦ by
    have hl₁ := hh_conv'.tendsto_at hz₁
    have heq : (fun l ↦ (g (φ l) ∘ F) z₁) = fun l ↦ (g (φ l) ∘ F) z₂ := by
      funext l; simp [Function.comp_apply, hFz]
    rw [heq] at hl₁
    exact tendsto_nhds_unique hl₁ (hh_conv'.tendsto_at hz₂)
  let htilde : (ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ) :=
    fun w ↦ if hw : ∃ z ∈ ball p₀ δ, F z = w then h hw.choose else oneOneZero
  have hhtilde_eq : ∀ z ∈ closedBall p₀ δ, F z ∈ W → htilde (F z) = h z := fun z hz hw ↦ by
    have hex : ∃ z' ∈ ball p₀ δ, F z' = F z := by simpa [W] using hw
    have hdite : htilde (F z) = h hex.choose := by dsimp only [htilde]; split_ifs; rfl
    rw [hdite]
    exact hfiber _ (hsub (ball_subset_closedBall hex.choose_spec.1)) _ (hsub hz) hex.choose_spec.2
  have hconvW : TendstoLocallyUniformlyOn (fun l ↦ g (φ l)) htilde atTop W := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hWo]
    intro L hLW hL
    let K : Set (ℂ × ℂ) := closedBall p₀ δ ∩ F ⁻¹' L
    have hconvK : TendstoUniformlyOn (fun l ↦ g (φ l) ∘ F) h atTop K :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hVo).mp hh_conv' K
        (inter_subset_left.trans hsub)
        ((isCompact_closedBall p₀ δ).inter_right (hL.isClosed.preimage hf.continuous))
    rw [Metric.tendstoUniformlyOn_iff] at hconvK ⊢
    intro ε hε
    filter_upwards [hconvK ε hε] with l hl w hw
    obtain ⟨z, hz_ball, rfl⟩ : ∃ z ∈ ball p₀ δ, F z = w := hLW hw
    have hht : htilde (F z) = h z := hhtilde_eq z (ball_subset_closedBall hz_ball) (hLW hw)
    simpa [hht, Function.comp_apply] using hl z ⟨ball_subset_closedBall hz_ball, hw⟩
  have hsmW : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ htilde W :=
    contMDiffOn_cp2_of_tendstoLocallyUniformlyOn hWo
      (fun l ↦ by
        rw [← hk (φ l)]
        exact (contMDiff_embedCP2_comp_iterate hf (k (φ l))).contMDiffOn) hconvW
  exact ⟨φ, htilde, hφ, hsmW, hconvW⟩

/-- Complete invariance of the Fatou set for open entire maps $F : \mathbb{C}^2 \to \mathbb{C}^2$:
$F^{-1}(\mathscr{F}(F)) = \mathscr{F}(F)$. -/
theorem preimage_fatouSet_eq {F : ℂ × ℂ → ℂ × ℂ} (hf : Differentiable ℂ F) (hopen : IsOpenMap F) :
    F ⁻¹' fatouSet F = fatouSet F :=
  Subset.antisymm (preimage_fatouSet_subset hf)
    (mapsTo_fatouSet_of_isOpenMap hf hopen).subset_preimage

/-- Identity principle for holomorphic maps $U \to \mathbb{C}\mathbb{P}^2$ on an open preconnected
subset $U \subseteq \mathbb{C}^2$: if $h$ is constant equal to $q$ on a nonempty open subset
$W \subseteq U$, then $h$ equals $q$ throughout $U$. -/
theorem eqOn_const_of_contMDiffOn_cp2 {U W : Set (ℂ × ℂ)} {h : (ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ)}
    {q : ℙ ℂ (Fin 3 → ℂ)} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hh : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ h U)
    (hW : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty) (hWq : ∀ x ∈ W, h x = q) :
    ∀ x ∈ U, h x = q := by
  classical
  let O : Set (ℂ × ℂ) := interior {x ∈ U | h x = q}
  obtain ⟨w₀, hw₀W⟩ := hWne
  have hw₀O : w₀ ∈ O := mem_interior_iff_mem_nhds.mpr <| by
    filter_upwards [hW.mem_nhds hw₀W] with x hx using ⟨hWU hx, hWq x hx⟩
  have hcl : closure O ∩ U ⊆ O := by
    intro x₀ ⟨hx₀_cl, hx₀U⟩
    have hh_cont : ContinuousAt h x₀ := hh.continuousOn.continuousAt (hU.mem_nhds hx₀U)
    have hhx₀ : h x₀ = q := by
      by_contra hne
      obtain ⟨V₁, V₂, hV₁, hV₂, hqx, hqq, hdisj⟩ := t2_separation hne
      obtain ⟨y, hy_pre, hyO⟩ :=
        mem_closure_iff_nhds.mp hx₀_cl (h ⁻¹' V₁) (hh_cont.preimage_mem_nhds (hV₁.mem_nhds hqx))
      have hyq : h y = q := (interior_subset hyO).2
      exact Set.disjoint_left.mp hdisj hy_pre (hyq.symm ▸ hqq)
    obtain ⟨i, hqi⟩ := Projectivization.exists_mem_affineOpen q
    let Ai : Set (ℙ ℂ (Fin 3 → ℂ)) := Projectivization.affineOpen (K := ℂ) i
    have hAi : IsOpen Ai := Projectivization.isOpen_affineOpen i
    have hmem_nhds : U ∩ h ⁻¹' Ai ∈ 𝓝 x₀ :=
      Filter.inter_mem (hU.mem_nhds hx₀U) (hh_cont.preimage_mem_nhds (hAi.mem_nhds (hhx₀ ▸ hqi)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem_nhds
    obtain ⟨z₀, hz₀_ball, hz₀O⟩ :=
      mem_closure_iff_nhds.mp hx₀_cl (ball x₀ r) (isOpen_ball.mem_nhds (mem_ball_self hr))
    let chart : ℙ ℂ (Fin 3 → ℂ) → Fin 2 → ℂ := Projectivization.affineChart (K := ℂ) i
    have hmaps : MapsTo h (ball x₀ r) Ai := fun y hy ↦ (hball hy).2
    have hsm_chart : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ (chart ∘ h) (ball x₀ r) :=
      (Projectivization.contMDiffOn_affineChart (𝕜 := ℂ) i ∞).comp
        (hh.mono fun y hy ↦ (hball hy).1) hmaps
    have hdiff_chart : DifferentiableOn ℂ (chart ∘ h) (ball x₀ r) :=
      (contMDiffOn_iff_contDiffOn.mp hsm_chart).differentiableOn (by simp)
    have hcoord_eq : ∀ j : Fin 2, ∀ y ∈ ball x₀ r, (chart (h y)) j = (chart q) j := fun j ↦ by
      have hdj : DifferentiableOn ℂ (fun y ↦ (chart (h y)) j) (ball x₀ r) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j).differentiable
          |>.comp_differentiableOn hdiff_chart)
      have hev_z₀ : (fun y ↦ (chart (h y)) j) =ᶠ[𝓝 z₀] fun _ ↦ (chart q) j := by
        filter_upwards [isOpen_interior.mem_nhds hz₀O] with y hy
        rw [(interior_subset hy).2]
      exact Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn isOpen_ball
        (convex_ball x₀ r).isPreconnected hdj hz₀_ball hev_z₀
    refine mem_interior_iff_mem_nhds.mpr <|
      mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr)) fun y hy ↦ ⟨(hball hy).1, ?_⟩
    have hchart_eq : chart (h y) = chart q := funext fun j ↦ hcoord_eq j y hy
    calc
      h y = (Projectivization.affineChart (K := ℂ) i).symm (chart (h y)) :=
        (affineChart_left_inv_of_mem_affineOpen i (hmaps hy)).symm
      _ = (Projectivization.affineChart (K := ℂ) i).symm (chart q) := by rw [hchart_eq]
      _ = q := affineChart_left_inv_of_mem_affineOpen i hqi
  have hsub_union : U ⊆ O ∪ (closure O)ᶜ := fun x hx ↦
    if hclx : x ∈ closure O then Or.inl (hcl ⟨hclx, hx⟩) else Or.inr hclx
  intro x hx
  have hx_not_compl : x ∉ (closure O)ᶜ := fun hxc ↦ by
    obtain ⟨y, _, hyO, hync⟩ := hconn O (closure O)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl hsub_union ⟨w₀, hWU hw₀W, hw₀O⟩ ⟨x, hx, hxc⟩
    exact hync (subset_closure hyO)
  exact (interior_subset (hcl ⟨not_not.mp hx_not_compl, hx⟩)).2

/-- Normality plus locally uniform convergence on a nonempty open subset $W \subseteq U$ upgrades
to locally uniform convergence on the entire open preconnected set $U$. -/
theorem tendstoLocallyUniformlyOn_of_isNormalFamilyCP2On_of_open_subset
    {F : ℂ × ℂ → ℂ × ℂ} {U W : Set (ℂ × ℂ)} {q : ℙ ℂ (Fin 3 → ℂ)}
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hnorm : IsNormalFamilyCP2On (Set.range fun n : ℕ ↦ embedCP2 ∘ F^[n]) U)
    (hW : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty)
    (hconvW : TendstoLocallyUniformlyOn (fun n : ℕ ↦ embedCP2 ∘ F^[n]) (fun _ ↦ q) atTop W) :
    TendstoLocallyUniformlyOn (fun n : ℕ ↦ embedCP2 ∘ F^[n]) (fun _ ↦ q) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  by_contra hnot
  rw [Metric.tendstoUniformlyOn_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ M : ℕ, ∃ n > M, ∃ x ∈ K, ε ≤ dist q (embedCP2 (F^[n] x)) := fun M ↦ by
    obtain ⟨n, hn, x, hx, hdist⟩ := Filter.frequently_atTop.mp hfreq (M + 1)
    exact ⟨n, Nat.lt_of_succ_le hn, x, hx, hdist⟩
  choose next hnext_gt x_sub hx_sub hdist_sub using hex
  let n_seq : ℕ → ℕ := fun k ↦ next^[k + 1] 0
  have hn_mono : StrictMono n_seq := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    simpa [n_seq, Function.iterate_succ_apply'] using hnext_gt (next^[k + 1] 0)
  let x_seq : ℕ → ℂ × ℂ := fun k ↦ x_sub (next^[k] 0)
  have hx_mem : ∀ k, x_seq k ∈ K := fun k ↦ hx_sub (next^[k] 0)
  have hdist_ge : ∀ k, ε ≤ dist q (embedCP2 (F^[n_seq k] (x_seq k))) := fun k ↦ by
    simpa [n_seq, x_seq, Function.iterate_succ_apply'] using hdist_sub (next^[k] 0)
  obtain ⟨φ, h, hφ, hh_sm, hh_conv⟩ :=
    (isNormalFamilyCP2On_iff.mp hnorm) (fun k ↦ embedCP2 ∘ F^[n_seq k]) fun k ↦ ⟨n_seq k, rfl⟩
  have hWq : ∀ x ∈ W, h x = q := fun x hx ↦ by
    have hl1 := (hh_conv.mono hWU).tendsto_at hx
    have hl2 := (hconvW.tendsto_at hx).comp (hn_mono.comp hφ).tendsto_atTop
    exact tendsto_nhds_unique hl1 hl2
  have hUq : ∀ x ∈ U, h x = q :=
    eqOn_const_of_contMDiffOn_cp2 hU hconn hh_sm hW hWU hWne hWq
  have hunifK : TendstoUniformlyOn (fun j ↦ embedCP2 ∘ F^[n_seq (φ j)]) h atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hh_conv K hKU hK
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunifK) ε hε)
  have hlt := hN N le_rfl (x_seq (φ N)) (hx_mem (φ N))
  rw [hUq (x_seq (φ N)) (hKU (hx_mem (φ N)))] at hlt
  exact hlt.not_ge (hdist_ge (φ N))

/-- A *Fatou component* of $F : \mathbb{C}^2 \to \mathbb{C}^2$ is a connected component of
$\mathscr{F}(F)$. -/
def IsFatouComponent (F : ℂ × ℂ → ℂ × ℂ) (U : Set (ℂ × ℂ)) : Prop :=
  ∃ p ∈ fatouSet F, U = connectedComponentIn (fatouSet F) p

/-- Definitional formula for `IsFatouComponent`. -/
theorem isFatouComponent_def (F : ℂ × ℂ → ℂ × ℂ) (U : Set (ℂ × ℂ)) :
    IsFatouComponent F U ↔ ∃ p ∈ fatouSet F, U = connectedComponentIn (fatouSet F) p := by
  rfl

/-- Simp characterization of `IsFatouComponent`. -/
@[simp, grind =]
theorem isFatouComponent_iff {F : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)} :
    IsFatouComponent F U ↔ ∃ p ∈ fatouSet F, U = connectedComponentIn (fatouSet F) p := by
  rfl

/-- Every Fatou component is open in `ℂ × ℂ`. -/
theorem IsFatouComponent.isOpen {F : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)}
    (hU : IsFatouComponent F U) : IsOpen U := by
  obtain ⟨p, _, rfl⟩ := hU
  exact (isOpen_fatouSet F).connectedComponentIn

/-- Every Fatou component is connected. -/
theorem IsFatouComponent.isConnected {F : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)}
    (hU : IsFatouComponent F U) : IsConnected U := by
  obtain ⟨p, hp, rfl⟩ := hU
  exact isConnected_connectedComponentIn_iff.mpr hp

/-- Every Fatou component is contained in `fatouSet F`. -/
theorem IsFatouComponent.subset_fatouSet {F : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)}
    (hU : IsFatouComponent F U) : U ⊆ fatouSet F := by
  obtain ⟨p, _, rfl⟩ := hU
  exact connectedComponentIn_subset (fatouSet F) p

/-- If `F` is an open entire map and maps at least one point of a Fatou component `U` back into
`U`, then `U` is forward invariant under `F` (`MapsTo F U U`). -/
theorem IsFatouComponent.mapsTo_of_exists_mem {F : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)}
    (hU : IsFatouComponent F U) (hf : Differentiable ℂ F) (hopen : IsOpenMap F)
    {x₀ : ℂ × ℂ} (hx₀ : x₀ ∈ U) (hFx₀ : F x₀ ∈ U) : MapsTo F U U := by
  obtain ⟨p, hp, rfl⟩ := hU
  have heq_Fx₀ : connectedComponentIn (fatouSet F) (F x₀) = connectedComponentIn (fatouSet F) p :=
    (connectedComponentIn_eq hFx₀).symm
  have himg_conn : IsPreconnected (F '' connectedComponentIn (fatouSet F) p) :=
    (isConnected_connectedComponentIn_iff.mpr hp).isPreconnected.image F hf.continuous.continuousOn
  have himg_sub : F '' connectedComponentIn (fatouSet F) p ⊆ fatouSet F :=
    image_subset_iff.mpr <|
      (connectedComponentIn_subset (fatouSet F) p).trans
        (mapsTo_fatouSet_of_isOpenMap hf hopen).subset_preimage
  have hsub_comp : F '' connectedComponentIn (fatouSet F) p ⊆
      connectedComponentIn (fatouSet F) (F x₀) :=
    himg_conn.subset_connectedComponentIn (mem_image_of_mem F hx₀) himg_sub
  rw [heq_Fx₀] at hsub_comp
  exact fun y hy ↦ hsub_comp (mem_image_of_mem F hy)

/-- A point $p = [p_0 : p_1 : 0] \in \mathrm{lineAtInfty}$ is an *essential singularity at infinity*
for $F : \mathbb{C}^2 \to \mathbb{C}^2$ if for every $q = [s : t : 0] \in \mathrm{lineAtInfty}$
there exists a sequence $u_n \in \mathbb{C}^2$ with $\mathrm{embedCP2}(u_n) \to p$ and
$\mathrm{embedCP2}(F(u_n)) \to q$. -/
def IsEssentialSingularityAtInfty (F : ℂ × ℂ → ℂ × ℂ) (p : ℙ ℂ (Fin 3 → ℂ)) : Prop :=
  p ∈ lineAtInfty ∧
    ∀ q ∈ lineAtInfty, ∃ u : ℕ → ℂ × ℂ,
      Tendsto (fun n ↦ embedCP2 (u n)) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ embedCP2 (F (u n))) atTop (𝓝 q)

/-- Definitional formula for `IsEssentialSingularityAtInfty`. -/
theorem isEssentialSingularityAtInfty_def (F : ℂ × ℂ → ℂ × ℂ) (p : ℙ ℂ (Fin 3 → ℂ)) :
    IsEssentialSingularityAtInfty F p ↔
      p ∈ lineAtInfty ∧
        ∀ q ∈ lineAtInfty, ∃ u : ℕ → ℂ × ℂ,
          Tendsto (fun n ↦ embedCP2 (u n)) atTop (𝓝 p) ∧
          Tendsto (fun n ↦ embedCP2 (F (u n))) atTop (𝓝 q) := by
  rfl

/-- Simp characterization of `IsEssentialSingularityAtInfty`. -/
@[simp, grind =]
theorem isEssentialSingularityAtInfty_iff {F : ℂ × ℂ → ℂ × ℂ} {p : ℙ ℂ (Fin 3 → ℂ)} :
    IsEssentialSingularityAtInfty F p ↔
      p ∈ lineAtInfty ∧
        ∀ q ∈ lineAtInfty, ∃ u : ℕ → ℂ × ℂ,
          Tendsto (fun n ↦ embedCP2 (u n)) atTop (𝓝 p) ∧
          Tendsto (fun n ↦ embedCP2 (F (u n))) atTop (𝓝 q) := by
  rfl

/-- An invariant Fatou component $U$ of $F : \mathbb{C}^2 \to \mathbb{C}^2$ is a *Baker domain* if
there exists an essential singularity at infinity $p \in \mathrm{lineAtInfty}$ for $F$ such that
$\mathrm{embedCP2} \circ F^n \to p$ locally uniformly on $U$. -/
def IsBakerDomain (F : ℂ × ℂ → ℂ × ℂ) (U : Set (ℂ × ℂ)) : Prop :=
  IsFatouComponent F U ∧ MapsTo F U U ∧
    ∃ p ∈ lineAtInfty, IsEssentialSingularityAtInfty F p ∧
      TendstoLocallyUniformlyOn (fun n : ℕ ↦ embedCP2 ∘ F^[n]) (fun _ ↦ p) atTop U

/-- Definitional formula for `IsBakerDomain`. -/
theorem isBakerDomain_def (F : ℂ × ℂ → ℂ × ℂ) (U : Set (ℂ × ℂ)) :
    IsBakerDomain F U ↔
      IsFatouComponent F U ∧ MapsTo F U U ∧
        ∃ p ∈ lineAtInfty, IsEssentialSingularityAtInfty F p ∧
          TendstoLocallyUniformlyOn (fun n : ℕ ↦ embedCP2 ∘ F^[n]) (fun _ ↦ p) atTop U := by
  rfl

/-- Simp characterization of `IsBakerDomain`. -/
@[simp, grind =]
theorem isBakerDomain_iff {F : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)} :
    IsBakerDomain F U ↔
      IsFatouComponent F U ∧ MapsTo F U U ∧
        ∃ p ∈ lineAtInfty, IsEssentialSingularityAtInfty F p ∧
          TendstoLocallyUniformlyOn (fun n : ℕ ↦ embedCP2 ∘ F^[n]) (fun _ ↦ p) atTop U := by
  rfl

/-- Every point of a Baker domain $U$ has its forward orbit converging to the limit essential
singularity $p \in \mathrm{lineAtInfty}$. -/
theorem IsBakerDomain.tendsto_orbit {F : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)}
    (hB : IsBakerDomain F U) :
    ∃ p ∈ lineAtInfty, IsEssentialSingularityAtInfty F p ∧
      ∀ x ∈ U, Tendsto (fun n : ℕ ↦ embedCP2 (F^[n] x)) atTop (𝓝 p) := by
  obtain ⟨_, _, p, hp_inf, hp_ess, hconv⟩ := hB
  exact ⟨p, hp_inf, hp_ess, fun x hx ↦ hconv.tendsto_at hx⟩

/-- An open connected forward-invariant subset $W \subseteq U$ is an *absorbing domain* for $U$
under $F$ if every point of $U$ eventually enters $W$, i.e.,
$U = \bigcup_{n \in \mathbb{N}} F^{-n}(W)$. -/
def IsAbsorbingDomain (F : ℂ × ℂ → ℂ × ℂ) (U W : Set (ℂ × ℂ)) : Prop :=
  IsOpen W ∧ IsConnected W ∧ W ⊆ U ∧ MapsTo F W W ∧ U = ⋃ n : ℕ, F^[n] ⁻¹' W

/-- Definitional formula for `IsAbsorbingDomain`. -/
theorem isAbsorbingDomain_def (F : ℂ × ℂ → ℂ × ℂ) (U W : Set (ℂ × ℂ)) :
    IsAbsorbingDomain F U W ↔
      IsOpen W ∧ IsConnected W ∧ W ⊆ U ∧ MapsTo F W W ∧ U = ⋃ n : ℕ, F^[n] ⁻¹' W := by
  rfl

/-- Simp characterization of `IsAbsorbingDomain`. -/
@[simp, grind =]
theorem isAbsorbingDomain_iff {F : ℂ × ℂ → ℂ × ℂ} {U W : Set (ℂ × ℂ)} :
    IsAbsorbingDomain F U W ↔
      IsOpen W ∧ IsConnected W ∧ W ⊆ U ∧ MapsTo F W W ∧ U = ⋃ n : ℕ, F^[n] ⁻¹' W := by
  rfl


end Papers.arxiv_2212_04426

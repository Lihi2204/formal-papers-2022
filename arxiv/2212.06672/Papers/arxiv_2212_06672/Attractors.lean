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

public import Papers.arxiv_2212_06672.MapAndAuxiliary
public import PaperLib.Dynamics.Attractor.Continuity

/-!
# Existence of Attractors for Multidimensional Hénon-Like Maps

This module formalizes the attractor existence theory from Sections 3–4 of
Grechko–Belykh–Barabash (`arXiv:2212.06672v1`):

1. **Closed trapping boxes and general trapping-region attractors**: compactness and nonemptiness
   of `closedDomainAlpha`, and the compact invariant Hausdorff-limit attractor
   `trappingAttractor T K = ⋂ m, T^[m] '' K` for any self-map `T` on a compact metric trapping
   region `K`.
2. **General trapping-box attractor existence**: forward invariance of `domainAlpha` and
   `closedDomainAlpha` under the $(n + 1)$-dimensional Hénon-like map `henonMap`, strict interior
   inclusion under strict clearance, and existence of a compact invariant attractor.
3. **Invariant interval transfer**: lifting a 1-D invariant interval condition with strict
   extreme-value clearance (for $b \neq 0$) to strict interior containment of the attractor in
   `domainAlpha`.
4. **Quadratic nonlinearity $f(x) = \mu - x^2$**: explicit parameters `quadraticAlpha` and
   `quadraticGamma` and attractor existence in the trapping box for
   $0 < \mu < 2 (1 - |b| / (1 - a))^2$ under $|b| < 1 - a$.
5. **Cubic nonlinearity $f(x) = x^3 - \mu x$**: inner and outer trapping-box parameters
   `cubicInnerAlpha`, `cubicInnerGamma`, `cubicOuterAlpha`, `cubicOuterGamma`, polynomial
   factorization $(p - 3)(p + 3/2)^2 = p^3 - \tfrac{27}{4} p - \tfrac{27}{4}$, attractor existence
   for $0 < \mu < 3$ and $|b| < (1 - a)(3 - \mu) / 3$, and comparison with the saddle-node
   bifurcation curve.

## Main declarations

- `Papers.arxiv_2212_06672.closedDomainAlpha`,
  `Papers.arxiv_2212_06672.isCompact_closedDomainAlpha`,
  `Papers.arxiv_2212_06672.nonempty_closedDomainAlpha`.
- `Papers.arxiv_2212_06672.trappingAttractor`,
  `Papers.arxiv_2212_06672.trappingAttractor_isCompact`,
  `Papers.arxiv_2212_06672.trappingAttractor_nonempty`,
  `Papers.arxiv_2212_06672.trappingAttractor_subset`,
  `Papers.arxiv_2212_06672.trappingAttractor_image_eq`,
  `Papers.arxiv_2212_06672.tendsto_hausdorffDist_trappingAttractor`,
  `Papers.arxiv_2212_06672.tendsto_infDist_trappingAttractor`.
- `Papers.arxiv_2212_06672.theorem_1_mapsTo_domainAlpha`,
  `Papers.arxiv_2212_06672.theorem_1_closedDomain_attractor`.
- `Papers.arxiv_2212_06672.lemma_2_attractor_domainAlpha`.
- `Papers.arxiv_2212_06672.quadraticAlpha`, `Papers.arxiv_2212_06672.quadraticGamma`,
  `Papers.arxiv_2212_06672.theorem_2_quadratic_attractor`.
- `Papers.arxiv_2212_06672.cubicInnerAlpha`, `Papers.arxiv_2212_06672.cubicInnerGamma`,
  `Papers.arxiv_2212_06672.cubicOuterAlpha`, `Papers.arxiv_2212_06672.cubicOuterGamma`,
  `Papers.arxiv_2212_06672.theorem_3_cubic_attractor`,
  `Papers.arxiv_2212_06672.cubic_saddle_node_outside_region`.

## Source correspondence

Corresponds to Sections 3–4 of `arXiv:2212.06672v1`:

- Theorem 1 (Eq. (11)):
  `theorem_1_mapsTo_domainAlpha`, `theorem_1_mapsTo_closedDomainAlpha`,
  `theorem_1_closedDomain_attractor`.
- Lemma 2 (Eqs. (12)–(13)):
  `lemma_2_attractor_domainAlpha`.
- Theorem 2 (Eqs. (15)–(16)): `quadraticAlpha`, `quadraticGamma`,
  `theorem_2_quadratic_attractor`.
- Theorem 3 (Eqs. (24)–(25)):
  `cubicInnerAlpha`, `cubicInnerGamma`, `cubicOuterAlpha`, `cubicOuterGamma`,
  `cubic_p_poly_factor`, `theorem_3_cubic_outer_attractor`, `theorem_3_cubic_attractor`.
- Cubic saddle-node remark (Eq. (34)): `cubic_saddle_node_outside_region`,
  `cubic_saddle_node_outside_region_strict`.

See `Papers/arxiv_2212_06672/README.md` (`## Formalization Notes`) for boundary and parameter
notes on Theorems 1–2 and Lemma 2.
-/

@[expose] public section

namespace Papers.arxiv_2212_06672

open Filter Set TopologicalSpace
open scoped Topology

/-! ### Closed trapping box and general trapping-region attractor -/

section ClosedDomainAndTrappingAttractor

private lemma alphaMax_symm {α : ℝ} (hα : 0 ≤ α) : alphaMax (-α) α = α := by
  rw [alphaMax_def, abs_neg, max_self, abs_of_nonneg hα]

/-- The closed trapping box
$\overline{D_\alpha} = [\alpha^-, \alpha^+] \times
\{y \in \mathbb{R}^n \mid \|y\|_1 \le \gamma\}$. -/
def closedDomainAlpha (n : ℕ) (αm αp γ : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  Set.Icc αm αp ×ˢ {y | Dynamics.l1Norm y ≤ γ}

/-- Definitional equality for `closedDomainAlpha`. -/
lemma closedDomainAlpha_def (n : ℕ) (αm αp γ : ℝ) :
    closedDomainAlpha n αm αp γ = Set.Icc αm αp ×ˢ {y | Dynamics.l1Norm y ≤ γ} :=
  rfl

/-- Membership characterization for `closedDomainAlpha`. -/
@[simp, grind =]
lemma mem_closedDomainAlpha_iff {n : ℕ} {αm αp γ : ℝ} {p : ℝ × (Fin n → ℝ)} :
    p ∈ closedDomainAlpha n αm αp γ ↔
      (αm ≤ p.1 ∧ p.1 ≤ αp) ∧ Dynamics.l1Norm p.2 ≤ γ :=
  Iff.rfl

/-- The open trapping box `domainAlpha` is contained in `closedDomainAlpha`. -/
lemma domainAlpha_subset_closedDomainAlpha (n : ℕ) (αm αp γ : ℝ) :
    domainAlpha n αm αp γ ⊆ closedDomainAlpha n αm αp γ :=
  fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, (mem_domainY_iff.mp hp.2).le⟩

/-- `closedDomainAlpha` is compact in `ℝ × (Fin n → ℝ)`. -/
theorem isCompact_closedDomainAlpha (n : ℕ) (αm αp γ : ℝ) :
    IsCompact (closedDomainAlpha n αm αp γ) := by
  refine isCompact_Icc.prod ?_
  have hclosed : IsClosed {y : Fin n → ℝ | Dynamics.l1Norm y ≤ γ} :=
    isClosed_le Dynamics.continuous_l1Norm continuous_const
  have hsub : {y : Fin n → ℝ | Dynamics.l1Norm y ≤ γ} ⊆
      Set.univ.pi fun _ : Fin n ↦ Set.Icc (-γ) γ := by
    intro y hy i _
    have hi : |y i| ≤ Dynamics.l1Norm y := by
      rw [Dynamics.l1Norm_def]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j)) (Finset.mem_univ i)
    exact abs_le.mp (hi.trans hy)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- `closedDomainAlpha` is nonempty whenever $\alpha^- \le \alpha^+$ and $0 \le \gamma$. -/
theorem nonempty_closedDomainAlpha {n : ℕ} {αm αp γ : ℝ} (hα : αm ≤ αp) (hγ : 0 ≤ γ) :
    (closedDomainAlpha n αm αp γ).Nonempty :=
  ⟨(αm, 0), ⟨⟨le_rfl, hα⟩, by simpa using hγ⟩⟩

/-- Global attractor $\bigcap_{m \ge 0} T^{[m]}(K)$ generated by iterating a trapping region $K$. -/
def trappingAttractor {X : Type*} (T : X → X) (K : Set X) : Set X :=
  ⋂ m : ℕ, T^[m] '' K

/-- Definitional equality for `trappingAttractor`. -/
lemma trappingAttractor_def {X : Type*} (T : X → X) (K : Set X) :
    trappingAttractor T K = ⋂ m : ℕ, T^[m] '' K :=
  rfl

/-- Membership characterization for `trappingAttractor`. -/
@[simp, grind =]
lemma mem_trappingAttractor_iff {X : Type*} {T : X → X} {K : Set X} {x : X} :
    x ∈ trappingAttractor T K ↔ ∀ m : ℕ, x ∈ T^[m] '' K :=
  Set.mem_iInter

/-- `trappingAttractor T K` is contained in the trapping region `K`. -/
theorem trappingAttractor_subset {X : Type*} (T : X → X) (K : Set X) :
    trappingAttractor T K ⊆ K := by
  intro x hx
  simpa using mem_trappingAttractor_iff.mp hx 0

/-- `trappingAttractor T K` is contained in every iterate image `T^[m] '' K`. -/
theorem trappingAttractor_subset_iterate_image {X : Type*} (T : X → X) (K : Set X) (m : ℕ) :
    trappingAttractor T K ⊆ T^[m] '' K :=
  Set.iInter_subset (fun k : ℕ ↦ T^[k] '' K) m

section TrappingMetric

variable {X : Type*} [MetricSpace X]

private lemma continuousOn_iterate {T : X → X} {K : Set X}
    (hT : ContinuousOn T K) (hmap : MapsTo T K K) :
    ∀ m : ℕ, ContinuousOn (T^[m]) K
  | 0 => continuousOn_id
  | m + 1 => by
    rw [Function.iterate_succ']
    exact hT.comp (continuousOn_iterate hT hmap m) fun x hx ↦ hmap.iterate m hx

private noncomputable def trappingIterateCompacts {T : X → X} {K : Set X}
    (hT : ContinuousOn T K) (hmap : MapsTo T K K) (hK : IsCompact K) (hKne : K.Nonempty)
    (m : ℕ) : NonemptyCompacts X :=
  ⟨⟨T^[m] '' K, hK.image_of_continuousOn (continuousOn_iterate hT hmap m)⟩, hKne.image (T^[m])⟩

private lemma trappingIterateCompacts_antitone {T : X → X} {K : Set X}
    (hT : ContinuousOn T K) (hmap : MapsTo T K K) (hK : IsCompact K) (hKne : K.Nonempty)
    (m : ℕ) :
    (trappingIterateCompacts hT hmap hK hKne (m + 1) : Set X) ⊆
      (trappingIterateCompacts hT hmap hK hKne m : Set X) := by
  change T^[m + 1] '' K ⊆ T^[m] '' K
  simpa only [Function.iterate_succ, Set.image_comp] using Set.image_mono hmap.image_subset

/-- The attractor `trappingAttractor T K` of a nonempty compact trapping region is compact. -/
theorem trappingAttractor_isCompact {T : X → X} {K : Set X}
    (hT : ContinuousOn T K) (hmap : MapsTo T K K) (hK : IsCompact K) (hKne : K.Nonempty) :
    IsCompact (trappingAttractor T K) :=
  Dynamics.isCompact_iInter_of_antitone_nonemptyCompacts
    (trappingIterateCompacts hT hmap hK hKne)

/-- The attractor `trappingAttractor T K` of a nonempty compact trapping region is nonempty. -/
theorem trappingAttractor_nonempty {T : X → X} {K : Set X}
    (hT : ContinuousOn T K) (hmap : MapsTo T K K) (hK : IsCompact K) (hKne : K.Nonempty) :
    (trappingAttractor T K).Nonempty :=
  Dynamics.nonempty_iInter_of_antitone_nonemptyCompacts
    (trappingIterateCompacts hT hmap hK hKne) (trappingIterateCompacts_antitone hT hmap hK hKne)

/-- The attractor `trappingAttractor T K` is strictly invariant under `T`: `T '' A = A`. -/
theorem trappingAttractor_image_eq {T : X → X} {K : Set X}
    (hT : ContinuousOn T K) (hmap : MapsTo T K K) (hK : IsCompact K) :
    T '' trappingAttractor T K = trappingAttractor T K := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_trappingAttractor_iff] at hx ⊢
    intro m
    cases m with
    | zero => simpa using hmap (by simpa using hx 0)
    | succ m =>
      obtain ⟨z, hzK, hzx⟩ := hx m
      exact ⟨z, hzK, by rw [Function.iterate_succ_apply', hzx]⟩
  · intro hy
    rw [mem_trappingAttractor_iff] at hy
    let S : ℕ → Set X := fun m ↦ (T^[m] '' K) ∩ (K ∩ T ⁻¹' {y})
    have hS_sub : ∀ m, S (m + 1) ⊆ S m := fun m ↦ by
      refine Set.inter_subset_inter_left _ ?_
      simpa only [Function.iterate_succ, Set.image_comp] using Set.image_mono hmap.image_subset
    have hS_ne : ∀ m, (S m).Nonempty := fun m ↦ by
      obtain ⟨z, hzK, hzy⟩ := hy (m + 1)
      refine ⟨T^[m] z, ⟨z, hzK, rfl⟩, hmap.iterate m hzK, ?_⟩
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, ← Function.iterate_succ_apply'] using hzy
    have hS_closed : ∀ m, IsClosed (S m) := fun m ↦ by
      have hm : ContinuousOn (T^[m]) K := continuousOn_iterate hT hmap m
      have hcomp_m : IsCompact (T^[m] '' K) := hK.image_of_continuousOn hm
      exact hcomp_m.isClosed.inter
        (hT.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
    have hS0 : IsCompact (S 0) :=
      hK.of_isClosed_subset (hS_closed 0) (Set.inter_subset_left.trans (by simp))
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S hS_sub hS_ne hS0 hS_closed
    have hxA : x ∈ trappingAttractor T K :=
      mem_trappingAttractor_iff.mpr fun m ↦ (Set.mem_iInter.mp hx m).1
    have hxy : T x = y := by
      have h0 := (Set.mem_iInter.mp hx 0).2.2
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using h0
    exact ⟨x, hxA, hxy⟩

/-- The iterates `T^[m] '' K` converge in Hausdorff distance to `trappingAttractor T K`. -/
theorem tendsto_hausdorffDist_trappingAttractor {T : X → X} {K : Set X}
    (hT : ContinuousOn T K) (hmap : MapsTo T K K) (hK : IsCompact K) (hKne : K.Nonempty) :
    Tendsto (fun m ↦ Metric.hausdorffDist (T^[m] '' K) (trappingAttractor T K))
      atTop (𝓝 0) :=
  Dynamics.tendsto_hausdorffDist_antitone_nonemptyCompacts_iInter
    (trappingIterateCompacts hT hmap hK hKne)
    (trappingIterateCompacts_antitone hT hmap hK hKne)

/-- Every point of the trapping region `K` is attracted to `trappingAttractor T K` in `infDist`. -/
theorem tendsto_infDist_trappingAttractor {T : X → X} {K : Set X}
    (hT : ContinuousOn T K) (hmap : MapsTo T K K) (hK : IsCompact K) (hKne : K.Nonempty)
    {p : X} (hp : p ∈ K) :
    Tendsto (fun m ↦ Metric.infDist (T^[m] p) (trappingAttractor T K)) atTop (𝓝 0) := by
  have hA_comp : IsCompact (trappingAttractor T K) :=
    trappingAttractor_isCompact hT hmap hK hKne
  have hA_ne : (trappingAttractor T K).Nonempty :=
    trappingAttractor_nonempty hT hmap hK hKne
  have hle : ∀ m : ℕ, Metric.infDist (T^[m] p) (trappingAttractor T K) ≤
      Metric.hausdorffDist (T^[m] '' K) (trappingAttractor T K) := by
    intro m
    have hm_comp : IsCompact (T^[m] '' K) :=
      hK.image_of_continuousOn (continuousOn_iterate hT hmap m)
    have hm_ne : (T^[m] '' K).Nonempty := hKne.image (T^[m])
    have hfin : Metric.hausdorffEDist (T^[m] '' K) (trappingAttractor T K) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hm_ne hA_ne
        hm_comp.isBounded hA_comp.isBounded
    exact (Metric.infDist_le_hausdorffSemidist hm_comp.isBounded ⟨p, hp, rfl⟩).trans
      (Metric.hausdorffSemidist_le_hausdorffDist hfin)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_hausdorffDist_trappingAttractor hT hmap hK hKne)
    (fun _ ↦ Metric.infDist_nonneg) hle

end TrappingMetric

end ClosedDomainAndTrappingAttractor

/-! ### General trapping-box attractor existence and interval transfer -/

section GeneralAttractor

/-- Forward invariance of the open trapping box `domainAlpha` under `henonMap` when
$\alpha^- + \gamma \le f(x) \le \alpha^+ - \gamma$ on $D_x$. -/
theorem theorem_1_mapsTo_domainAlpha {n : ℕ} [NeZero n] (f : ℝ → ℝ) {b aBound αm αp : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| < aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    (hf : ∀ x ∈ domainX αm αp,
      αm + gammaVal (alphaMax αm αp) b aBound ≤ f x ∧
        f x ≤ αp - gammaVal (alphaMax αm αp) b aBound) :
    let γ := gammaVal (alphaMax αm αp) b aBound
    MapsTo (henonMap n f b a) (domainAlpha n αm αp γ) (domainAlpha n αm αp γ) := by
  intro γ p hp
  have h1 := corollary_1_bounds f ha ha_nn ha1 hp
  obtain ⟨hlow, hupp⟩ := hf p.1 hp.1
  refine ⟨⟨?_, ?_⟩, h1.2.2.2⟩ <;> linarith

/-- Forward invariance of the closed trapping box `closedDomainAlpha` under `henonMap` when
$f$ is continuous, $\alpha^- < \alpha^+$, and $\alpha^- + \gamma \le f(x) \le \alpha^+ - \gamma$
on $D_x$. -/
theorem theorem_1_mapsTo_closedDomainAlpha {n : ℕ} [NeZero n] {f : ℝ → ℝ} (hf_cont : Continuous f)
    {b aBound αm αp : ℝ} {a : Fin (n - 1) → ℝ}
    (ha : ∀ i, |a i| < aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1) (hα : αm < αp)
    (hf : ∀ x ∈ domainX αm αp,
      αm + gammaVal (alphaMax αm αp) b aBound ≤ f x ∧
        f x ≤ αp - gammaVal (alphaMax αm αp) b aBound) :
    let γ := gammaVal (alphaMax αm αp) b aBound
    MapsTo (henonMap n f b a) (closedDomainAlpha n αm αp γ) (closedDomainAlpha n αm αp γ) := by
  intro γ p hp
  have hclosed : f ⁻¹' Set.Icc (αm + γ) (αp - γ) ⊇ Set.Icc αm αp := by
    rw [← closure_Ioo hα.ne]
    exact (isClosed_Icc.preimage hf_cont).closure_subset_iff.mpr hf
  obtain ⟨hlow, hupp⟩ := hclosed hp.1
  have hsum := abs_le.mp (abs_sum_le_l1Norm p.2)
  have hy := l1Norm_henonMap_snd_le_gamma f (fun i ↦ (ha i).le) ha_nn ha1
    (abs_le_alphaMax_of_mem_closure_domainX hp.1) hp.2
  have hfst : (henonMap n f b a p).1 = f p.1 + ∑ i : Fin n, p.2 i := henonMap_fst f b a p
  have hp2 : Dynamics.l1Norm p.2 ≤ gammaVal (alphaMax αm αp) b aBound := hp.2
  refine ⟨⟨?_, ?_⟩, hy⟩ <;> rw [hfst] <;> linarith

/-- Existence of a compact invariant attractor in `closedDomainAlpha` under non-strict trapping
bounds on $D_x$ and continuity of $f$. (Strict inclusion in `domainAlpha` can fail at boundary
points under non-strict $\le$, and holds under strict clearance.) -/
theorem theorem_1_closedDomain_attractor {n : ℕ} [NeZero n] {f : ℝ → ℝ} (hf_cont : Continuous f)
    {b aBound αm αp : ℝ} {a : Fin (n - 1) → ℝ}
    (ha : ∀ i, |a i| < aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1) (hα : αm < αp)
    (hf : ∀ x ∈ domainX αm αp,
      αm + gammaVal (alphaMax αm αp) b aBound ≤ f x ∧
        f x ≤ αp - gammaVal (alphaMax αm αp) b aBound) :
    let γ := gammaVal (alphaMax αm αp) b aBound
    let T := henonMap n f b a
    let K := closedDomainAlpha n αm αp γ
    let A := trappingAttractor T K
    MapsTo T K K ∧
      IsCompact A ∧ A.Nonempty ∧ A ⊆ K ∧ T '' A = A ∧
      Tendsto (fun m ↦ Metric.hausdorffDist (T^[m] '' K) A) atTop (𝓝 0) ∧
      ∀ p ∈ K, Tendsto (fun m ↦ Metric.infDist (T^[m] p) A) atTop (𝓝 0) := by
  intro γ T K A
  have hγ_nn : 0 ≤ γ := by
    dsimp only [γ]
    rw [gammaVal_def]
    have h1 : 0 ≤ alphaMax αm αp := le_max_of_le_left (abs_nonneg αm)
    have h2 : 0 < 1 - aBound := sub_pos.mpr ha1
    positivity
  have hmap : MapsTo T K K :=
    theorem_1_mapsTo_closedDomainAlpha hf_cont ha ha_nn ha1 hα hf
  have hT_cont : ContinuousOn T K := (continuous_henonMap hf_cont b a).continuousOn
  have hK_comp : IsCompact K := isCompact_closedDomainAlpha n αm αp γ
  have hK_ne : K.Nonempty := nonempty_closedDomainAlpha hα.le hγ_nn
  exact ⟨hmap,
    trappingAttractor_isCompact hT_cont hmap hK_comp hK_ne,
    trappingAttractor_nonempty hT_cont hmap hK_comp hK_ne,
    trappingAttractor_subset T K,
    trappingAttractor_image_eq hT_cont hmap hK_comp,
    tendsto_hausdorffDist_trappingAttractor hT_cont hmap hK_comp hK_ne,
    fun p hp ↦ tendsto_infDist_trappingAttractor hT_cont hmap hK_comp hK_ne hp⟩

/-- Strict-clearance absorption: when $b \neq 0$, $\alpha^- < \alpha^+$, and
$\alpha^- + \gamma < f(x) < \alpha^+ - \gamma$ on $[\alpha^-, \alpha^+]$, the second iterate
$T^{[2]}$ maps `closedDomainAlpha` into the open box `domainAlpha`, so the attractor satisfies
$A \subseteq D_\alpha$. -/
theorem strict_clearance_mapsTo_iterate_two {n : ℕ} [NeZero n] (f : ℝ → ℝ)
    {b aBound αm αp : ℝ} {a : Fin (n - 1) → ℝ}
    (ha : ∀ i, |a i| < aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1) (hb : b ≠ 0)
    (hf : ∀ x ∈ Set.Icc αm αp,
      αm + gammaVal (alphaMax αm αp) b aBound < f x ∧
        f x < αp - gammaVal (alphaMax αm αp) b aBound) :
    let γ := gammaVal (alphaMax αm αp) b aBound
    let T := henonMap n f b a
    MapsTo (T^[2]) (closedDomainAlpha n αm αp γ) (domainAlpha n αm αp γ) := by
  intro γ T p hp
  have hstep1 : ∀ q ∈ closedDomainAlpha n αm αp γ,
      (T q).1 ∈ domainX αm αp ∧ Dynamics.l1Norm (T q).2 ≤ γ := by
    intro q hq
    obtain ⟨hlow, hupp⟩ := hf q.1 hq.1
    have hsum := abs_le.mp (abs_sum_le_l1Norm q.2)
    have hfst : (T q).1 = f q.1 + ∑ i : Fin n, q.2 i := henonMap_fst f b a q
    have hy := l1Norm_henonMap_snd_le_gamma f (fun i ↦ (ha i).le) ha_nn ha1
      (abs_le_alphaMax_of_mem_closure_domainX hq.1) hq.2
    have hq2 : Dynamics.l1Norm q.2 ≤ gammaVal (alphaMax αm αp) b aBound := hq.2
    exact ⟨⟨by rw [hfst]; linarith, by rw [hfst]; linarith⟩, hy⟩
  have h1 := hstep1 p hp
  have hp1_closed : T p ∈ closedDomainAlpha n αm αp γ :=
    ⟨⟨h1.1.1.le, h1.1.2.le⟩, h1.2⟩
  have h2 := hstep1 (T p) hp1_closed
  have hlt : Dynamics.l1Norm (T (T p)).2 < γ := by
    have h1ma : 0 < 1 - aBound := sub_pos.mpr ha1
    have hlt' := l1Norm_henonMap_snd_lt f (fun i ↦ (ha i).le) ha_nn hb
      (abs_lt_alphaMax_of_mem_domainX h1.1)
    have hγ_eq : alphaMax αm αp * |b| + aBound * γ = γ := by
      dsimp only [γ]
      rw [gammaVal_def]
      field_simp
      ring
    have hay : aBound * Dynamics.l1Norm (T p).2 ≤ aBound * γ :=
      mul_le_mul_of_nonneg_left h1.2 ha_nn
    linarith
  simpa only [Function.iterate_succ_apply', Function.iterate_one] using ⟨h2.1, hlt⟩

/-- Lifting strict 1-D extreme-value clearance on $I = (\alpha_0^-, \alpha_0^+)$ (with $b \neq 0$
and continuous $f$) yields forward invariance of `domainAlpha` and `closedDomainAlpha`, second-step
absorption into `domainAlpha`, and strict containment $A \subseteq D_\alpha$ of the compact
invariant attractor. -/
theorem lemma_2_attractor_domainAlpha {n : ℕ} [NeZero n] {f : ℝ → ℝ} (hf_cont : Continuous f)
    {b aBound α0m α0p : ℝ} {a : Fin (n - 1) → ℝ}
    (ha : ∀ i, |a i| < aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1) (hb : b ≠ 0)
    (hα : α0m < α0p)
    (hlow : α0m + gammaVal (alphaMax α0m α0p) b aBound < sInf (f '' domainX α0m α0p))
    (hupp : sSup (f '' domainX α0m α0p) + gammaVal (alphaMax α0m α0p) b aBound < α0p) :
    let γ := gammaVal (alphaMax α0m α0p) b aBound
    let T := henonMap n f b a
    let K := closedDomainAlpha n α0m α0p γ
    let A := trappingAttractor T K
    MapsTo T (domainAlpha n α0m α0p γ) (domainAlpha n α0m α0p γ) ∧
      MapsTo T K K ∧
      MapsTo (T^[2]) K (domainAlpha n α0m α0p γ) ∧
      IsCompact A ∧ A.Nonempty ∧ A ⊆ domainAlpha n α0m α0p γ ∧ T '' A = A ∧
      Tendsto (fun m ↦ Metric.hausdorffDist (T^[m] '' K) A) atTop (𝓝 0) ∧
      ∀ p ∈ K, Tendsto (fun m ↦ Metric.infDist (T^[m] p) A) atTop (𝓝 0) := by
  intro γ T K A
  have hIcc_comp : IsCompact (f '' Set.Icc α0m α0p) :=
    isCompact_Icc.image hf_cont
  have hsub : f '' domainX α0m α0p ⊆ f '' Set.Icc α0m α0p :=
    Set.image_mono Set.Ioo_subset_Icc_self
  have hbb : BddBelow (f '' domainX α0m α0p) := hIcc_comp.bddBelow.mono hsub
  have hba : BddAbove (f '' domainX α0m α0p) := hIcc_comp.bddAbove.mono hsub
  have hIoo_bounds : ∀ x ∈ domainX α0m α0p,
      sInf (f '' domainX α0m α0p) ≤ f x ∧ f x ≤ sSup (f '' domainX α0m α0p) := by
    intro x hx
    exact ⟨csInf_le hbb ⟨x, hx, rfl⟩, le_csSup hba ⟨x, hx, rfl⟩⟩
  have hIcc_bounds : ∀ x ∈ Set.Icc α0m α0p,
      sInf (f '' domainX α0m α0p) ≤ f x ∧ f x ≤ sSup (f '' domainX α0m α0p) := by
    have hclosed : f ⁻¹' Set.Icc (sInf (f '' domainX α0m α0p)) (sSup (f '' domainX α0m α0p)) ⊇
        Set.Icc α0m α0p := by
      rw [← closure_Ioo hα.ne]
      exact (isClosed_Icc.preimage hf_cont).closure_subset_iff.mpr hIoo_bounds
    exact fun x hx ↦ hclosed hx
  have hstrict : ∀ x ∈ Set.Icc α0m α0p, α0m + γ < f x ∧ f x < α0p - γ := by
    intro x hx
    obtain ⟨hl, hu⟩ := hIcc_bounds x hx
    exact ⟨lt_of_lt_of_le hlow hl, by linarith⟩
  have hIoo_le : ∀ x ∈ domainX α0m α0p, α0m + γ ≤ f x ∧ f x ≤ α0p - γ := by
    intro x hx
    have h := hstrict x (Set.Ioo_subset_Icc_self hx)
    exact ⟨h.1.le, h.2.le⟩
  have hmap_open : MapsTo T (domainAlpha n α0m α0p γ) (domainAlpha n α0m α0p γ) :=
    theorem_1_mapsTo_domainAlpha f ha ha_nn ha1 hIoo_le
  have hmap2 : MapsTo (T^[2]) K (domainAlpha n α0m α0p γ) :=
    strict_clearance_mapsTo_iterate_two f ha ha_nn ha1 hb hstrict
  obtain ⟨hmapK, hcompA, hneA, _, himgA, hhaus, hinf⟩ :=
    theorem_1_closedDomain_attractor hf_cont ha ha_nn ha1 hα hIoo_le
  have hA_sub : A ⊆ domainAlpha n α0m α0p γ :=
    (trappingAttractor_subset_iterate_image T K 2).trans hmap2.image_subset
  exact ⟨hmap_open, hmapK, hmap2, hcompA, hneA, hA_sub, himgA, hhaus, hinf⟩

end GeneralAttractor

/-! ### Quadratic nonlinearity $f(x) = \mu - x^2$ -/

section QuadraticNonlinearity

/-- Outer $x$-radius $\alpha = \mu (1 - a) / (1 - a - |b|)$ for the quadratic Hénon map. -/
noncomputable def quadraticAlpha (μ b aBound : ℝ) : ℝ :=
  μ * (1 - aBound) / (1 - aBound - |b|)

/-- Definitional equality for `quadraticAlpha`. -/
lemma quadraticAlpha_def (μ b aBound : ℝ) :
    quadraticAlpha μ b aBound = μ * (1 - aBound) / (1 - aBound - |b|) :=
  rfl

/-- Critical $y$-radius $\gamma = \mu |b| / (1 - a - |b|)$ for the quadratic Hénon map. -/
noncomputable def quadraticGamma (μ b aBound : ℝ) : ℝ :=
  μ * |b| / (1 - aBound - |b|)

/-- Definitional equality for `quadraticGamma`. -/
lemma quadraticGamma_def (μ b aBound : ℝ) :
    quadraticGamma μ b aBound = μ * |b| / (1 - aBound - |b|) :=
  rfl

/-- Positivity of `quadraticAlpha` under $\mu > 0$, $a < 1$, and $|b| < 1 - a$. -/
lemma quadraticAlpha_pos {μ b aBound : ℝ} (hμ : 0 < μ) (ha1 : aBound < 1)
    (hb : |b| < 1 - aBound) :
    0 < quadraticAlpha μ b aBound := by
  have h1ma : 0 < 1 - aBound := sub_pos.mpr ha1
  have hden : 0 < 1 - aBound - |b| := sub_pos.mpr hb
  rw [quadraticAlpha_def]
  positivity

/-- Nonnegativity of `quadraticGamma` under $0 \le \mu$ and $|b| < 1 - a$. -/
lemma quadraticGamma_nonneg {μ b aBound : ℝ} (hμ : 0 ≤ μ) (hb : |b| < 1 - aBound) :
    0 ≤ quadraticGamma μ b aBound := by
  have hden : 0 < 1 - aBound - |b| := sub_pos.mpr hb
  rw [quadraticGamma_def]
  positivity

/-- Relation $\alpha = \mu + \gamma$ for the quadratic trapping parameters. -/
lemma quadraticAlpha_eq_add_quadraticGamma {μ b aBound : ℝ} (hb : |b| < 1 - aBound) :
    quadraticAlpha μ b aBound = μ + quadraticGamma μ b aBound := by
  have hden : 1 - aBound - |b| ≠ 0 := (sub_pos.mpr hb).ne'
  rw [quadraticAlpha_def, quadraticGamma_def]
  field_simp
  ring

/-- Consistency identity `gammaVal (alphaMax (-α) α) b aBound = γ` for the quadratic box. -/
lemma gammaVal_alphaMax_quadraticAlpha {μ b aBound : ℝ} (hμ : 0 < μ) (ha1 : aBound < 1)
    (hb : |b| < 1 - aBound) :
    let α := quadraticAlpha μ b aBound
    gammaVal (alphaMax (-α) α) b aBound = quadraticGamma μ b aBound := by
  intro α
  have hα : 0 < α := quadraticAlpha_pos hμ ha1 hb
  rw [alphaMax_symm hα.le, gammaVal_def]
  dsimp only [α]
  rw [quadraticAlpha_def, quadraticGamma_def]
  have h1ma : 1 - aBound ≠ 0 := (sub_pos.mpr ha1).ne'
  have hden : 1 - aBound - |b| ≠ 0 := (sub_pos.mpr hb).ne'
  field_simp

/-- Existence of a compact invariant attractor in the trapping box $[-\alpha, \alpha] \times
\{\|y\|_1 \le \gamma\}$ for the quadratic Hénon map $f(x) = \mu - x^2$ under
$0 < \mu < 2 (1 - |b| / (1 - a))^2$ and $|b| < 1 - a$. -/
theorem theorem_2_quadratic_attractor {n : ℕ} [NeZero n] {μ b aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| < aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    (hb : |b| < 1 - aBound) (hμ_pos : 0 < μ)
    (hμ_lt : μ < 2 * (1 - |b| / (1 - aBound)) ^ 2) :
    let f : ℝ → ℝ := fun x ↦ μ - x ^ 2
    let α := quadraticAlpha μ b aBound
    let γ := quadraticGamma μ b aBound
    let T := henonMap n f b a
    let K := closedDomainAlpha n (-α) α γ
    let A := trappingAttractor T K
    MapsTo T (domainAlpha n (-α) α γ) (domainAlpha n (-α) α γ) ∧
      MapsTo T K K ∧
      IsCompact A ∧ A.Nonempty ∧ A ⊆ K ∧ T '' A = A ∧
      Tendsto (fun m ↦ Metric.hausdorffDist (T^[m] '' K) A) atTop (𝓝 0) ∧
      ∀ p ∈ K, Tendsto (fun m ↦ Metric.infDist (T^[m] p) A) atTop (𝓝 0) := by
  intro f α γ T K A
  have hα_pos : 0 < α := quadraticAlpha_pos hμ_pos ha1 hb
  have hα_neg_lt : -α < α := by linarith
  have hγ_eq : gammaVal (alphaMax (-α) α) b aBound = γ :=
    gammaVal_alphaMax_quadraticAlpha hμ_pos ha1 hb
  have hα_add : α = μ + γ := quadraticAlpha_eq_add_quadraticGamma hb
  have h1ma : 0 < 1 - aBound := sub_pos.mpr ha1
  have hratio : 0 < 1 - |b| / (1 - aBound) := by
    rw [sub_pos, div_lt_one h1ma]
    exact hb
  have hα_sq : α ^ 2 < 2 * μ := by
    have hα_ratio : α = μ / (1 - |b| / (1 - aBound)) := by
      dsimp only [α, quadraticAlpha]
      field_simp [h1ma.ne']
    rw [hα_ratio, div_pow, div_lt_iff₀ (sq_pos_of_pos hratio)]
    have hmul := mul_lt_mul_of_pos_left hμ_lt hμ_pos
    linarith
  have hf_bounds : ∀ x ∈ domainX (-α) α,
      -α + gammaVal (alphaMax (-α) α) b aBound ≤ f x ∧
        f x ≤ α - gammaVal (alphaMax (-α) α) b aBound := by
    intro x hx
    rw [hγ_eq]
    have hx_abs : |x| < α := abs_lt.mpr hx
    have hx_sq : x ^ 2 ≤ α ^ 2 := by
      nlinarith [sq_abs x, abs_nonneg x]
    refine ⟨?_, ?_⟩ <;> dsimp only [f] <;> linarith [sq_nonneg x]
  have hf_cont : Continuous f := continuous_const.sub (continuous_pow 2)
  have hmap_open : MapsTo T (domainAlpha n (-α) α γ) (domainAlpha n (-α) α γ) := by
    rw [← hγ_eq]
    exact theorem_1_mapsTo_domainAlpha f ha ha_nn ha1 hf_bounds
  have hclosed := theorem_1_closedDomain_attractor hf_cont ha ha_nn ha1 hα_neg_lt hf_bounds
  rw [hγ_eq] at hclosed
  exact ⟨hmap_open, hclosed⟩

end QuadraticNonlinearity

/-! ### Cubic nonlinearity $f(x) = x^3 - \mu x$ and saddle-node comparison -/

section CubicNonlinearity

/-- Inner $x$-radius $\alpha_b = \tfrac{2}{3} \mu \sqrt{\mu / 3}
\left(1 + \frac{|b|}{1 - a - |b|}\right)$ for the cubic Hénon map. -/
noncomputable def cubicInnerAlpha (μ b aBound : ℝ) : ℝ :=
  (2 * Real.sqrt (μ / 3) * μ / 3) * (1 + |b| / (1 - aBound - |b|))

/-- Definitional equality for `cubicInnerAlpha`. -/
lemma cubicInnerAlpha_def (μ b aBound : ℝ) :
    cubicInnerAlpha μ b aBound =
      (2 * Real.sqrt (μ / 3) * μ / 3) * (1 + |b| / (1 - aBound - |b|)) :=
  rfl

/-- Inner $y$-radius $\gamma_b = \tfrac{2}{3} \mu \sqrt{\mu / 3}
\frac{|b|}{1 - a - |b|}$ for the cubic Hénon map. -/
noncomputable def cubicInnerGamma (μ b aBound : ℝ) : ℝ :=
  (2 * Real.sqrt (μ / 3) * μ / 3) * (|b| / (1 - aBound - |b|))

/-- Definitional equality for `cubicInnerGamma`. -/
lemma cubicInnerGamma_def (μ b aBound : ℝ) :
    cubicInnerGamma μ b aBound =
      (2 * Real.sqrt (μ / 3) * μ / 3) * (|b| / (1 - aBound - |b|)) :=
  rfl

/-- Outer $x$-radius $\alpha = 2 \sqrt{\mu / 3}$ for the cubic Hénon map. -/
noncomputable def cubicOuterAlpha (μ : ℝ) : ℝ :=
  2 * Real.sqrt (μ / 3)

/-- Definitional equality for `cubicOuterAlpha`. -/
lemma cubicOuterAlpha_def (μ : ℝ) :
    cubicOuterAlpha μ = 2 * Real.sqrt (μ / 3) :=
  rfl

/-- Outer $y$-radius $\gamma = 2 (1 - \mu / 3) \sqrt{\mu / 3}$ for the cubic Hénon map. -/
noncomputable def cubicOuterGamma (μ : ℝ) : ℝ :=
  2 * (1 - μ / 3) * Real.sqrt (μ / 3)

/-- Definitional equality for `cubicOuterGamma`. -/
lemma cubicOuterGamma_def (μ : ℝ) :
    cubicOuterGamma μ = 2 * (1 - μ / 3) * Real.sqrt (μ / 3) :=
  rfl

/-- Algebraic factorization $(p - 3)(p + 3/2)^2 = p^3 - \frac{27}{4} p - \frac{27}{4}$ used in the
cubic invariance criterion. -/
lemma cubic_p_poly_factor (p : ℝ) :
    (p - 3) * (p + 3 / 2) ^ 2 = p ^ 3 - 27 / 4 * p - 27 / 4 := by
  ring

private lemma cubic_den_pos {μ b aBound : ℝ} (hμ_pos : 0 < μ) (ha1 : aBound < 1)
    (hb : |b| < (1 - aBound) * (3 - μ) / 3) :
    0 < 1 - aBound - |b| := by
  have h1ma : 0 < 1 - aBound := sub_pos.mpr ha1
  have hlt : (1 - aBound) * (3 - μ) / 3 < 1 - aBound := by nlinarith
  linarith

/-- Positivity of `cubicInnerAlpha` under $0 < \mu$, $a < 1$, and
$|b| < (1 - a)(3 - \mu) / 3$. -/
lemma cubicInnerAlpha_pos {μ b aBound : ℝ} (hμ_pos : 0 < μ) (ha1 : aBound < 1)
    (hb : |b| < (1 - aBound) * (3 - μ) / 3) :
    0 < cubicInnerAlpha μ b aBound := by
  have hden : 0 < 1 - aBound - |b| := cubic_den_pos hμ_pos ha1 hb
  have hsqrt : 0 < Real.sqrt (μ / 3) := Real.sqrt_pos.mpr (by positivity)
  rw [cubicInnerAlpha_def]
  positivity

/-- Nonnegativity of `cubicInnerGamma` under $0 < \mu$, $a < 1$, and
$|b| < (1 - a)(3 - \mu) / 3$. -/
lemma cubicInnerGamma_nonneg {μ b aBound : ℝ} (hμ_pos : 0 < μ) (ha1 : aBound < 1)
    (hb : |b| < (1 - aBound) * (3 - μ) / 3) :
    0 ≤ cubicInnerGamma μ b aBound := by
  have hden : 0 < 1 - aBound - |b| := cubic_den_pos hμ_pos ha1 hb
  have hsqrt : 0 ≤ Real.sqrt (μ / 3) := Real.sqrt_nonneg _
  rw [cubicInnerGamma_def]
  positivity

/-- Positivity of `cubicOuterAlpha` for $0 < \mu$. -/
lemma cubicOuterAlpha_pos {μ : ℝ} (hμ_pos : 0 < μ) :
    0 < cubicOuterAlpha μ := by
  have hsqrt : 0 < Real.sqrt (μ / 3) := Real.sqrt_pos.mpr (by positivity)
  rw [cubicOuterAlpha_def]
  positivity

/-- Positivity of `cubicOuterGamma` for $0 < \mu < 3$. -/
lemma cubicOuterGamma_pos {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < 3) :
    0 < cubicOuterGamma μ := by
  have hsqrt : 0 < Real.sqrt (μ / 3) := Real.sqrt_pos.mpr (by positivity)
  have hfac : 0 < 1 - μ / 3 := by linarith
  rw [cubicOuterGamma_def]
  positivity

/-- Consistency identity `gammaVal (alphaMax (-αb) αb) b aBound = γb` for the cubic inner box. -/
lemma gammaVal_alphaMax_cubicInnerAlpha {μ b aBound : ℝ} (hμ_pos : 0 < μ) (ha1 : aBound < 1)
    (hb : |b| < (1 - aBound) * (3 - μ) / 3) :
    let αb := cubicInnerAlpha μ b aBound
    gammaVal (alphaMax (-αb) αb) b aBound = cubicInnerGamma μ b aBound := by
  intro αb
  have hα : 0 < αb := cubicInnerAlpha_pos hμ_pos ha1 hb
  have h1ma : 1 - aBound ≠ 0 := (sub_pos.mpr ha1).ne'
  have hden : (1 - aBound - |b|) ≠ 0 := (cubic_den_pos hμ_pos ha1 hb).ne'
  rw [alphaMax_symm hα.le, gammaVal_def]
  dsimp only [αb]
  rw [cubicInnerAlpha_def, cubicInnerGamma_def]
  field_simp
  ring

/-- Strict bound `cubicInnerAlpha μ b aBound < cubicOuterAlpha μ` under $0 < \mu < 3$ and
$|b| < (1 - a)(3 - \mu) / 3$. -/
lemma cubicInnerAlpha_lt_cubicOuterAlpha {μ b aBound : ℝ} (hμ_pos : 0 < μ)
    (ha1 : aBound < 1) (hb : |b| < (1 - aBound) * (3 - μ) / 3) :
    cubicInnerAlpha μ b aBound < cubicOuterAlpha μ := by
  have h1ma : 0 < 1 - aBound := sub_pos.mpr ha1
  have hden : 0 < 1 - aBound - |b| := cubic_den_pos hμ_pos ha1 hb
  have hp : μ * (1 + |b| / (1 - aBound - |b|)) < 3 := by
    have hmul : 3 * |b| < (1 - aBound) * (3 - μ) := by linarith
    have hnum : μ * (1 - aBound) < 3 * (1 - aBound - |b|) := by nlinarith
    have heq : μ * (1 + |b| / (1 - aBound - |b|)) =
        μ * (1 - aBound) / (1 - aBound - |b|) := by
      field_simp
      ring
    rw [heq, div_lt_iff₀ hden]
    exact hnum
  have hsqrt : 0 < Real.sqrt (μ / 3) := Real.sqrt_pos.mpr (by positivity)
  rw [cubicInnerAlpha_def, cubicOuterAlpha_def]
  have hmul : (2 * Real.sqrt (μ / 3) / 3) * (μ * (1 + |b| / (1 - aBound - |b|))) <
      (2 * Real.sqrt (μ / 3) / 3) * 3 :=
    mul_lt_mul_of_pos_left hp (by positivity)
  linarith

/-- Strict bound `cubicInnerGamma μ b aBound < cubicOuterGamma μ` under $0 < \mu < 3$ and
$|b| < (1 - a)(3 - \mu) / 3$. -/
lemma cubicInnerGamma_lt_cubicOuterGamma {μ b aBound : ℝ} (hμ_pos : 0 < μ)
    (ha1 : aBound < 1) (hb : |b| < (1 - aBound) * (3 - μ) / 3) :
    cubicInnerGamma μ b aBound < cubicOuterGamma μ := by
  have hlt := cubicInnerAlpha_lt_cubicOuterAlpha hμ_pos ha1 hb
  have hdiff_in : cubicInnerAlpha μ b aBound - cubicInnerGamma μ b aBound =
      2 * Real.sqrt (μ / 3) * μ / 3 := by
    rw [cubicInnerAlpha_def, cubicInnerGamma_def]
    ring
  have hdiff_out : cubicOuterAlpha μ - cubicOuterGamma μ = 2 * Real.sqrt (μ / 3) * μ / 3 := by
    rw [cubicOuterAlpha_def, cubicOuterGamma_def]
    ring
  linarith

/-- The inner closed cubic box `closedDomainAlpha n (-αb) αb γb` lies strictly inside the open
outer box `domainAlpha n (-αo) αo γo`. -/
lemma closedDomainAlpha_cubicInner_subset_domainAlpha_cubicOuter (n : ℕ) {μ b aBound : ℝ}
    (hμ_pos : 0 < μ) (ha1 : aBound < 1) (hb : |b| < (1 - aBound) * (3 - μ) / 3) :
    closedDomainAlpha n (-cubicInnerAlpha μ b aBound) (cubicInnerAlpha μ b aBound)
        (cubicInnerGamma μ b aBound) ⊆
      domainAlpha n (-cubicOuterAlpha μ) (cubicOuterAlpha μ) (cubicOuterGamma μ) := by
  intro p hp
  have hα := cubicInnerAlpha_lt_cubicOuterAlpha hμ_pos ha1 hb
  have hγ := cubicInnerGamma_lt_cubicOuterGamma hμ_pos ha1 hb
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, lt_of_le_of_lt hp.2 hγ⟩

/-- Algebraic equivalence between the cubic invariance inequality $\alpha_b^3 - \mu \alpha_b +
\gamma_b < \alpha_b$ and $p = \mu (1 + \beta) < 3$. -/
lemma cubic_invariance_iff_p_lt_three {μ b aBound : ℝ} (hμ_pos : 0 < μ)
    (ha1 : aBound < 1) (hb_den : 0 < 1 - aBound - |b|) :
    let αb := cubicInnerAlpha μ b aBound
    let γb := cubicInnerGamma μ b aBound
    let p := μ * (1 + |b| / (1 - aBound - |b|))
    αb ^ 3 - μ * αb + γb < αb ↔ p < 3 := by
  intro αb γb p
  let ξ := Real.sqrt (μ / 3)
  have hξ_pos : 0 < ξ := Real.sqrt_pos.mpr (by positivity)
  have hξ_sq : ξ ^ 2 = μ / 3 := Real.sq_sqrt (by positivity)
  have hμ_eq : μ = 3 * ξ ^ 2 := by linarith
  have hαb_eq : αb = (2 * ξ / 3) * p := by
    dsimp only [αb, cubicInnerAlpha, p, ξ]
    ring
  have hdiff : αb - γb = 2 * ξ ^ 3 := by
    have h1 : αb - γb = 2 * ξ * μ / 3 := by
      dsimp only [αb, γb, cubicInnerAlpha, cubicInnerGamma, ξ]
      ring
    rw [h1, hμ_eq]
    ring
  have hid : αb ^ 3 - μ * αb + γb - αb =
      (2 * ξ / 3) ^ 3 * ((p - 3) * (p + 3 / 2) ^ 2) := by
    rw [cubic_p_poly_factor, show αb ^ 3 - μ * αb + γb - αb = αb ^ 3 - μ * αb - (αb - γb) by
      ring, hdiff, hαb_eq, hμ_eq]
    ring
  have hp_pos : 0 < p := by
    have h1ma : 0 < 1 - aBound := sub_pos.mpr ha1
    have hfac : 0 ≤ |b| / (1 - aBound - |b|) := div_nonneg (abs_nonneg b) hb_den.le
    dsimp only [p]
    positivity
  have hsq_pos : 0 < (p + 3 / 2) ^ 2 := sq_pos_of_pos (by linarith)
  have hc_pos : 0 < (2 * ξ / 3) ^ 3 := pow_pos (by positivity) 3
  rw [← sub_lt_zero, hid, mul_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · rw [mul_neg_iff] at hneg
      rcases hneg with ⟨_, hbad⟩ | ⟨hlt, _⟩
      · exact absurd hsq_pos hbad.not_gt
      · linarith
    · exact absurd hc_pos hneg.not_gt
  · intro hp3
    left
    exact ⟨hc_pos, mul_neg_of_neg_of_pos (sub_neg.mpr hp3) hsq_pos⟩

private lemma cubic_f_bounds {μ x : ℝ} (hμ_pos : 0 < μ) (hx : |x| ≤ 2 * Real.sqrt (μ / 3)) :
    -(2 * Real.sqrt (μ / 3) * μ / 3) ≤ x ^ 3 - μ * x ∧
      x ^ 3 - μ * x ≤ 2 * Real.sqrt (μ / 3) * μ / 3 := by
  set ξ := Real.sqrt (μ / 3)
  have hξ_sq : ξ ^ 2 = μ / 3 := Real.sq_sqrt (by positivity)
  have hμ_eq : μ = 3 * ξ ^ 2 := by linarith
  obtain ⟨hx_low, hx_upp⟩ := abs_le.mp hx
  have hid_upp : (x ^ 3 - μ * x) - 2 * ξ * μ / 3 = (x + ξ) ^ 2 * (x - 2 * ξ) := by
    rw [hμ_eq]
    ring
  have hid_low : (x ^ 3 - μ * x) + 2 * ξ * μ / 3 = (x - ξ) ^ 2 * (x + 2 * ξ) := by
    rw [hμ_eq]
    ring
  have h1 : (x + ξ) ^ 2 * (x - 2 * ξ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ (x - ξ) ^ 2 * (x + 2 * ξ) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Forward invariance and attractor containment inside the outer cubic box
`domainAlpha n (-αo) αo γo` directly on the closed outer box `closedDomainAlpha n (-αo) αo γo`. -/
theorem theorem_3_cubic_outer_attractor {n : ℕ} [NeZero n] {μ b aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| < aBound) (ha_nn : 0 ≤ aBound)
    (hμ_pos : 0 < μ) (hμ_lt : μ < 3) (hb : |b| < (1 - aBound) * (3 - μ) / 3) :
    let f : ℝ → ℝ := fun x ↦ x ^ 3 - μ * x
    let αo := cubicOuterAlpha μ
    let γo := cubicOuterGamma μ
    let T := henonMap n f b a
    let Ko := closedDomainAlpha n (-αo) αo γo
    let Ao := trappingAttractor T Ko
    MapsTo T (domainAlpha n (-αo) αo γo) (domainAlpha n (-αo) αo γo) ∧
      MapsTo T Ko Ko ∧
      MapsTo (T^[2]) Ko (domainAlpha n (-αo) αo γo) ∧
      IsCompact Ao ∧ Ao.Nonempty ∧ Ao ⊆ domainAlpha n (-αo) αo γo ∧ T '' Ao = Ao ∧
      Tendsto (fun m ↦ Metric.hausdorffDist (T^[m] '' Ko) Ao) atTop (𝓝 0) ∧
      ∀ p ∈ Ko, Tendsto (fun m ↦ Metric.infDist (T^[m] p) Ao) atTop (𝓝 0) := by
  intro f αo γo T Ko Ao
  have hαo_pos : 0 < αo := cubicOuterAlpha_pos hμ_pos
  have hγo_pos : 0 < γo := cubicOuterGamma_pos hμ_pos hμ_lt
  have hdiff_o : αo - γo = 2 * Real.sqrt (μ / 3) * μ / 3 := by
    dsimp only [αo, γo, cubicOuterAlpha, cubicOuterGamma]
    ring
  have hb_strict : |b| * αo < (1 - aBound) * γo := by
    have hsqrt : 0 < Real.sqrt (μ / 3) := Real.sqrt_pos.mpr (by positivity)
    have hmul := mul_lt_mul_of_pos_right hb (by positivity : 0 < 2 * Real.sqrt (μ / 3))
    have h_eq1 : (1 - aBound) * (3 - μ) / 3 * (2 * Real.sqrt (μ / 3)) =
        (1 - aBound) * γo := by
      dsimp only [γo, cubicOuterGamma]
      ring
    have h_eq2 : |b| * (2 * Real.sqrt (μ / 3)) = |b| * αo := rfl
    linarith
  have hy_strict : ∀ p ∈ Ko, Dynamics.l1Norm (T p).2 < γo := by
    intro p hp
    have hx_abs : |p.1| ≤ αo := abs_le.mpr hp.1
    have hle := l1Norm_henonMap_snd_le_bound f b (fun i ↦ (ha i).le) ha_nn p
    have hbx : |b| * |p.1| ≤ |b| * αo := mul_le_mul_of_nonneg_left hx_abs (abs_nonneg b)
    have hay : aBound * Dynamics.l1Norm p.2 ≤ aBound * γo :=
      mul_le_mul_of_nonneg_left hp.2 ha_nn
    linarith
  have hmap_open_o : MapsTo T (domainAlpha n (-αo) αo γo) (domainAlpha n (-αo) αo γo) := by
    intro p hp
    have hx_abs : |p.1| ≤ 2 * Real.sqrt (μ / 3) := (abs_lt.mpr hp.1).le
    have hbnds := cubic_f_bounds hμ_pos hx_abs
    have hsum := abs_le.mp (abs_sum_le_l1Norm p.2)
    have hfst : (T p).1 = f p.1 + ∑ i : Fin n, p.2 i := henonMap_fst f b a p
    dsimp only [f] at hfst
    have hy_lt : Dynamics.l1Norm p.2 < γo := mem_domainY_iff.mp hp.2
    have h1 : -αo < (T p).1 := by
      rw [hfst]
      linarith
    have h2 : (T p).1 < αo := by
      rw [hfst]
      linarith
    exact ⟨⟨h1, h2⟩, hy_strict p (domainAlpha_subset_closedDomainAlpha n (-αo) αo γo hp)⟩
  have hmap_closed_o : MapsTo T Ko Ko := by
    intro p hp
    have hx_abs : |p.1| ≤ 2 * Real.sqrt (μ / 3) := abs_le.mpr hp.1
    have hbnds := cubic_f_bounds hμ_pos hx_abs
    have hsum := abs_le.mp (abs_sum_le_l1Norm p.2)
    have hfst : (T p).1 = f p.1 + ∑ i : Fin n, p.2 i := henonMap_fst f b a p
    dsimp only [f] at hfst
    have hp2 : Dynamics.l1Norm p.2 ≤ γo := hp.2
    exact ⟨⟨by rw [hfst]; linarith, by rw [hfst]; linarith⟩, (hy_strict p hp).le⟩
  have hmap2_o : MapsTo (T^[2]) Ko (domainAlpha n (-αo) αo γo) := by
    intro p hp
    have hTp : T p ∈ Ko := hmap_closed_o hp
    have hx_abs : |(T p).1| ≤ 2 * Real.sqrt (μ / 3) := abs_le.mpr hTp.1
    have hbnds := cubic_f_bounds hμ_pos hx_abs
    have hsum := abs_le.mp (abs_sum_le_l1Norm (T p).2)
    have hfst : (T (T p)).1 = f (T p).1 + ∑ i : Fin n, (T p).2 i := henonMap_fst f b a (T p)
    dsimp only [f] at hfst
    have hy_lt : Dynamics.l1Norm (T p).2 < γo := hy_strict p hp
    have h1 : -αo < (T (T p)).1 := by
      rw [hfst]
      linarith
    have h2 : (T (T p)).1 < αo := by
      rw [hfst]
      linarith
    have hmem : T (T p) ∈ domainAlpha n (-αo) αo γo := ⟨⟨h1, h2⟩, hy_strict (T p) hTp⟩
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using hmem
  have hf_cont : Continuous f := (continuous_pow 3).sub (continuous_const.mul continuous_id)
  have hT_cont : ContinuousOn T Ko := (continuous_henonMap hf_cont b a).continuousOn
  have hK_comp : IsCompact Ko := isCompact_closedDomainAlpha n (-αo) αo γo
  have hK_ne : Ko.Nonempty := nonempty_closedDomainAlpha (by linarith) hγo_pos.le
  have hAo_sub : Ao ⊆ domainAlpha n (-αo) αo γo :=
    (trappingAttractor_subset_iterate_image T Ko 2).trans hmap2_o.image_subset
  exact ⟨hmap_open_o, hmap_closed_o, hmap2_o,
    trappingAttractor_isCompact hT_cont hmap_closed_o hK_comp hK_ne,
    trappingAttractor_nonempty hT_cont hmap_closed_o hK_comp hK_ne,
    hAo_sub,
    trappingAttractor_image_eq hT_cont hmap_closed_o hK_comp,
    tendsto_hausdorffDist_trappingAttractor hT_cont hmap_closed_o hK_comp hK_ne,
    fun p hp ↦ tendsto_infDist_trappingAttractor hT_cont hmap_closed_o hK_comp hK_ne hp⟩

/-- Existence of a compact invariant attractor for the cubic Hénon map $f(x) = x^3 - \mu x$
under $0 < \mu < 3$ and $|b| < (1 - a)(3 - \mu) / 3$, establishing invariance of both the inner
box `(-αb, αb) ×ˢ domainY n γb` and outer box `(-αo, αo) ×ˢ domainY n γo`, containment of the
attractor inside `domainAlpha n (-αo) αo γo`, and the outer-box attractor properties. -/
theorem theorem_3_cubic_attractor {n : ℕ} [NeZero n] {μ b aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| < aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    (hμ_pos : 0 < μ) (hμ_lt : μ < 3) (hb : |b| < (1 - aBound) * (3 - μ) / 3) :
    let f : ℝ → ℝ := fun x ↦ x ^ 3 - μ * x
    let αb := cubicInnerAlpha μ b aBound
    let γb := cubicInnerGamma μ b aBound
    let αo := cubicOuterAlpha μ
    let γo := cubicOuterGamma μ
    let T := henonMap n f b a
    let Kb := closedDomainAlpha n (-αb) αb γb
    let Ab := trappingAttractor T Kb
    let Ko := closedDomainAlpha n (-αo) αo γo
    let Ao := trappingAttractor T Ko
    MapsTo T (domainAlpha n (-αb) αb γb) (domainAlpha n (-αb) αb γb) ∧
      MapsTo T Kb Kb ∧
      Kb ⊆ domainAlpha n (-αo) αo γo ∧
      MapsTo T (domainAlpha n (-αo) αo γo) (domainAlpha n (-αo) αo γo) ∧
      IsCompact Ab ∧ Ab.Nonempty ∧ Ab ⊆ Kb ∧ Ab ⊆ domainAlpha n (-αo) αo γo ∧
      T '' Ab = Ab ∧
      Tendsto (fun m ↦ Metric.hausdorffDist (T^[m] '' Kb) Ab) atTop (𝓝 0) ∧
      (∀ p ∈ Kb, Tendsto (fun m ↦ Metric.infDist (T^[m] p) Ab) atTop (𝓝 0)) ∧
      MapsTo T Ko Ko ∧ IsCompact Ao ∧ Ao.Nonempty ∧ Ao ⊆ domainAlpha n (-αo) αo γo ∧
      T '' Ao = Ao := by
  intro f αb γb αo γo T Kb Ab Ko Ao
  have hαb_pos : 0 < αb := cubicInnerAlpha_pos hμ_pos ha1 hb
  have hαb_lt : αb < αo := cubicInnerAlpha_lt_cubicOuterAlpha hμ_pos ha1 hb
  have hγb_eq : gammaVal (alphaMax (-αb) αb) b aBound = γb :=
    gammaVal_alphaMax_cubicInnerAlpha hμ_pos ha1 hb
  have hdiff_b : αb - γb = 2 * Real.sqrt (μ / 3) * μ / 3 := by
    dsimp only [αb, γb, cubicInnerAlpha, cubicInnerGamma]
    ring
  have hf_bounds_b : ∀ x ∈ domainX (-αb) αb,
      -αb + gammaVal (alphaMax (-αb) αb) b aBound ≤ f x ∧
        f x ≤ αb - gammaVal (alphaMax (-αb) αb) b aBound := by
    intro x hx
    rw [hγb_eq]
    have hx_abs : |x| ≤ 2 * Real.sqrt (μ / 3) := by
      have hx1 : |x| < αb := abs_lt.mpr hx
      have h2 : αb < 2 * Real.sqrt (μ / 3) := hαb_lt
      linarith
    have hbnds := cubic_f_bounds hμ_pos hx_abs
    dsimp only [f]
    exact ⟨by linarith, by linarith⟩
  have hf_cont : Continuous f := (continuous_pow 3).sub (continuous_const.mul continuous_id)
  have hmap_open_b : MapsTo T (domainAlpha n (-αb) αb γb) (domainAlpha n (-αb) αb γb) := by
    rw [← hγb_eq]
    exact theorem_1_mapsTo_domainAlpha f ha ha_nn ha1 hf_bounds_b
  have hKb_sub : Kb ⊆ domainAlpha n (-αo) αo γo :=
    closedDomainAlpha_cubicInner_subset_domainAlpha_cubicOuter n hμ_pos ha1 hb
  obtain ⟨hmap_open_o, hmapKo, _, hcompAo, hneAo, hAo_sub, himgAo, _, _⟩ :=
    theorem_3_cubic_outer_attractor ha ha_nn hμ_pos hμ_lt hb
  obtain ⟨hmapKb, hcompAb, hneAb, hAb_sub_Kb, himgAb, hhaus, hinf⟩ :=
    theorem_1_closedDomain_attractor hf_cont ha ha_nn ha1 (by linarith) hf_bounds_b
  rw [hγb_eq] at hmapKb hcompAb hneAb hAb_sub_Kb himgAb hhaus hinf
  exact ⟨hmap_open_b, hmapKb, hKb_sub, hmap_open_o, hcompAb, hneAb, hAb_sub_Kb,
    hAb_sub_Kb.trans hKb_sub, himgAb, hhaus, hinf, hmapKo, hcompAo, hneAo, hAo_sub, himgAo⟩

private lemma cubic_saddle_node_poly_id (μ : ℝ) :
    (1 + μ) ^ 3 - μ * (3 - μ) ^ 2 = (3 * μ - 1) ^ 2 := by
  ring

private lemma cubic_saddle_node_core_le {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < 3) :
    (3 - μ) * μ ^ (3 / 2 : ℝ) ≤ μ * (1 + μ) ^ (3 / 2 : ℝ) := by
  have h1 : 0 ≤ (3 - μ) * μ ^ (3 / 2 : ℝ) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hμ_pos.le _)
  have h2 : 0 ≤ μ * (1 + μ) ^ (3 / 2 : ℝ) :=
    mul_nonneg hμ_pos.le (Real.rpow_nonneg (by linarith) _)
  rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2]
  refine Real.sqrt_le_sqrt ?_
  have hr1 : (μ ^ (3 / 2 : ℝ)) ^ 2 = μ ^ 3 := by
    rw [← Real.rpow_natCast (μ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hμ_pos.le]
    norm_num
  have hr2 : ((1 + μ) ^ (3 / 2 : ℝ)) ^ 2 = (1 + μ) ^ 3 := by
    rw [← Real.rpow_natCast ((1 + μ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [mul_pow, mul_pow, hr1, hr2]
  have hid := cubic_saddle_node_poly_id μ
  nlinarith [sq_nonneg (3 * μ - 1), sq_nonneg μ]

private lemma cubic_saddle_node_core_lt {μ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < 3)
    (hμ_ne : μ ≠ 1 / 3) :
    (3 - μ) * μ ^ (3 / 2 : ℝ) < μ * (1 + μ) ^ (3 / 2 : ℝ) := by
  have h1 : 0 ≤ (3 - μ) * μ ^ (3 / 2 : ℝ) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hμ_pos.le _)
  have h2 : 0 ≤ μ * (1 + μ) ^ (3 / 2 : ℝ) :=
    mul_nonneg hμ_pos.le (Real.rpow_nonneg (by linarith) _)
  rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  have hr1 : (μ ^ (3 / 2 : ℝ)) ^ 2 = μ ^ 3 := by
    rw [← Real.rpow_natCast (μ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hμ_pos.le]
    norm_num
  have hr2 : ((1 + μ) ^ (3 / 2 : ℝ)) ^ 2 = (1 + μ) ^ 3 := by
    rw [← Real.rpow_natCast ((1 + μ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [mul_pow, mul_pow, hr1, hr2]
  have hid := cubic_saddle_node_poly_id μ
  have hsq : 0 < (3 * μ - 1) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hμ_ne; linarith)
  have hdiff : μ ^ 2 * (1 + μ) ^ 3 - (3 - μ) ^ 2 * μ ^ 3 = μ ^ 2 * (3 * μ - 1) ^ 2 := by
    linear_combination μ ^ 2 * hid
  have hpos : 0 < μ ^ 2 * (3 * μ - 1) ^ 2 := mul_pos (sq_pos_of_pos hμ_pos) hsq
  linarith

/-- Comparison showing the saddle-node bifurcation curve lies outside the open cubic trapping
parameter region $|b| < (1 - a)(3 - \mu) / 3$ for all $0 < \mu < 3$ and $a < 1$ (in particular
$0 \le a < 1$). -/
theorem cubic_saddle_node_outside_region {μ aBound : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < 3)
    (ha1 : aBound < 1) :
    (1 - aBound) * (3 - μ) / 3 ≤
      (1 - aBound) * (1 + μ) ^ (3 / 2 : ℝ) /
        (μ ^ (3 / 2 : ℝ) + (1 + μ) ^ (3 / 2 : ℝ)) := by
  have h1ma : 0 < 1 - aBound := sub_pos.mpr ha1
  have hden : 0 < μ ^ (3 / 2 : ℝ) + (1 + μ) ^ (3 / 2 : ℝ) :=
    add_pos (Real.rpow_pos_of_pos hμ_pos _) (Real.rpow_pos_of_pos (by linarith) _)
  rw [div_le_div_iff₀ (by norm_num) hden]
  have hcore := cubic_saddle_node_core_le hμ_pos hμ_lt
  nlinarith

/-- Strict inequality showing the saddle-node bifurcation curve lies strictly above
$(1 - a)(3 - \mu) / 3$ whenever $\mu \neq 1/3$ and $a < 1$. -/
theorem cubic_saddle_node_outside_region_strict {μ aBound : ℝ} (hμ_pos : 0 < μ)
    (hμ_lt : μ < 3) (hμ_ne : μ ≠ 1 / 3) (ha1 : aBound < 1) :
    (1 - aBound) * (3 - μ) / 3 <
      (1 - aBound) * (1 + μ) ^ (3 / 2 : ℝ) /
        (μ ^ (3 / 2 : ℝ) + (1 + μ) ^ (3 / 2 : ℝ)) := by
  have h1ma : 0 < 1 - aBound := sub_pos.mpr ha1
  have hden : 0 < μ ^ (3 / 2 : ℝ) + (1 + μ) ^ (3 / 2 : ℝ) :=
    add_pos (Real.rpow_pos_of_pos hμ_pos _) (Real.rpow_pos_of_pos (by linarith) _)
  rw [div_lt_div_iff₀ (by norm_num) hden]
  have hcore := cubic_saddle_node_core_lt hμ_pos hμ_lt hμ_ne
  nlinarith

end CubicNonlinearity

end Papers.arxiv_2212_06672

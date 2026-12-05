module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pachl, "An embedding theorem for
   uniform measures on topological groups", arXiv:2207.01956 (v2),
   https://arxiv.org/abs/2207.01956. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01956.Pseudometrics
public import Papers.arxiv_2207_01956.UniformMeasures
public import Papers.arxiv_2207_01956.UniformMeasureProperties

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Topology.Metrizable.Uniformity

/-!
# General Embedding Theorem for Spaces of Uniform Measures

Formalization of Section 3 of Jan Pachl, *"An embedding theorem for uniform measures on
topological groups"* (`arXiv:2207.01956v2`, lines 508–831).

## Main declarations
- `lemma_suffcond`: finite-maximum approximation of nonnegative functions in $\mathsf{U}_b(X)^+$
  from below by functions in $\mathsf{U}_b(Y)^+$ relative to a uniform measure $\mathfrak{m}$
  when $X$ is induced by a point-separating set of pseudometrics whose spike functions are
  uniformly continuous on the coarser space $Y$.
- `theorem_prep_injective`, `theorem_prep_isEmbedding_positive`, `theorem_prep_posPart_negPart`,
  `theorem_prep`: injectivity of $\mathfrak{M}_u(\iota) : \mathfrak{M}_u(X) \to \mathfrak{M}_u(Y)$,
  topological embedding of $\mathfrak{M}_u(X)^+$ into $\mathfrak{M}_u(Y)^+$ in the
  $\mathsf{UEB}$ topologies, and preservation of Riesz–Kantorovich parts $\mathfrak{m}^+$ and
  $\mathfrak{m}^-$.
- `theorem_embedgen_injective`, `theorem_embedgen_isEmbedding_positive`,
  `theorem_embedgen_range_inter`, `theorem_embedgen`: general embedding theorem for the lattice
  diagram of $X_\vee = X_0 \vee X_1$, $X_0$, $X_1$, and $X_\wedge = X_0 \wedge X_1$, including the
  intersection identity
  $\overline{\iota_{\vee\wedge}}(\mathfrak{M}_u(X_\vee)) =
   \overline{\iota_{0\wedge}}(\mathfrak{M}_u(X_0)) \cap
   \overline{\iota_{1\wedge}}(\mathfrak{M}_u(X_1))$.

## Source correspondence
- `main.tex` Section 3 (`\ref{sec:general}`, lines 508–831):
  Lemma 3.1 (`\ref{lem:suffcond}`), Theorem 3.2 (`\ref{th:prep}`), and Theorem 3.3
  (`\ref{th:embedgen}`, equation `\ref{eq:coinspec}`).

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Set Topology
open scoped BoundedContinuousFunction NNReal Pointwise UniformConvergence Uniformity

namespace Papers.arxiv_2207_01956

private abbrev UbSpace (S : Type*) (u : UniformSpace S) :=
  @BoundedUniformContinuousFunction S u
private abbrev DualSpace (S : Type*) (u : UniformSpace S) :=
  @UbDual S u
private abbrev UmSpace (S : Type*) (u : UniformSpace S) :=
  @UniformMeasure S u
private abbrev PosUmSpace (S : Type*) (u : UniformSpace S) :=
  @PositiveUniformMeasure S u
private abbrev uebPosTop (S : Type*) (u : UniformSpace S) : TopologicalSpace (PosUmSpace S u) :=
  @instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S u))
private abbrev weakPosTop (S : Type*) (u : UniformSpace S) : TopologicalSpace (PosUmSpace S u) :=
  @instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (@weakUbTopologicalSpace S u))
private abbrev precompId {S : Type*} {uX uY : UniformSpace S} (hle : uX ≤ uY) :
    UbSpace S uY →L[ℝ] UbSpace S uX :=
  @BoundedUniformContinuousFunction.precomp S uX S uY id (Filter.tendsto_id'.2 hle)
private abbrev dualMapId {S : Type*} {uX uY : UniformSpace S} (hle : uX ≤ uY) :
    DualSpace S uX →L[ℝ] DualSpace S uY :=
  @ubDualMap S S uX uY id (Filter.tendsto_id'.2 hle)
private abbrev umMapId {S : Type*} {uX uY : UniformSpace S} (hle : uX ≤ uY) :
    UmSpace S uX →ₗ[ℝ] UmSpace S uY :=
  @UniformMeasure.map S S uX uY id (Filter.tendsto_id'.2 hle)
private abbrev posUmMapId {S : Type*} {uX uY : UniformSpace S} (hle : uX ≤ uY) :
    PosUmSpace S uX → PosUmSpace S uY :=
  @positiveUniformMeasureMap S S uX uY id (Filter.tendsto_id'.2 hle)

/-! ### Finite-maximum approximation (`lem:suffcond`) -/

section SuffCond

private lemma uniformEquicontinuous_real_iff_ge {X ι : Type*} [UniformSpace X] (F : ι → X → ℝ) :
    UniformEquicontinuous F ↔
      ∀ ε > 0, ∃ U ∈ 𝓤 X, ∀ {x y : X}, (x, y) ∈ U → ∀ i : ι, dist (F i x) (F i y) < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVH⟩ := Filter.eventually_iff_exists_mem.1 (h _ (Metric.dist_mem_uniformity hε))
    exact ⟨V, hV, fun hxy i ↦ hVH _ hxy i⟩
  · obtain ⟨ε, hε, hεU⟩ := (Metric.uniformity_basis_dist (α := ℝ)).mem_iff.1 hU
    obtain ⟨V, hV, hVH⟩ := h ε hε
    filter_upwards [hV] with p hp i
    exact hεU (hVH hp i)

private lemma uniformContinuous_real_iff_ge {X : Type*} [UniformSpace X] (f : X → ℝ) :
    UniformContinuous f ↔ ∀ ε > 0, {p : X × X | |f p.1 - f p.2| < ε} ∈ 𝓤 X := by
  have hbas : 𝓤[(inferInstance : UniformSpace ℝ)].HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {p : ℝ × ℝ | |p.1 - p.2| < ε}) := by
    simpa only [Real.dist_eq] using (Metric.uniformity_basis_dist (α := ℝ))
  rw [UniformContinuous, hbas.tendsto_right_iff]
  rfl

private lemma uniformContinuous_max_real {X : Type*} [UniformSpace X] {f g : X → ℝ}
    (hf : UniformContinuous f) (hg : UniformContinuous g) :
    UniformContinuous (fun x ↦ max (f x) (g x)) := by
  have huc : UniformContinuous (fun x : X ↦ (1 / 2 : ℝ) • (f x + g x + ‖f x - g x‖)) :=
    (uniformContinuous_const_smul (1 / 2 : ℝ)).comp
      ((hf.add hg).add (uniformContinuous_norm.comp (hf.sub hg)))
  convert huc using 1
  ext x
  simp only [Real.norm_eq_abs, smul_eq_mul]
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring

private lemma finsetSupPseudometric_eq_sup' {S : Type*} {F : Finset (S → S → ℝ)}
    (hF : F.Nonempty) (hF_ps : ∀ Δ ∈ F, IsPseudometric Δ) (x y : S) :
    finsetSupPseudometric F x y = F.sup' hF (fun Δ ↦ Δ x y) := by
  apply le_antisymm
  · rw [finsetSupPseudometric_def]
    have hnonneg : 0 ≤ F.sup' hF (fun d ↦ d x y) := by
      obtain ⟨Δ₀, hΔ₀⟩ := hF
      exact ((hF_ps Δ₀ hΔ₀).nonneg x y).trans (Finset.le_sup' (fun d ↦ d x y) hΔ₀)
    rw [← Real.coe_toNNReal _ hnonneg, NNReal.coe_le_coe]
    exact Finset.sup_le fun Δ hΔ ↦ Real.toNNReal_mono (Finset.le_sup' (fun d ↦ d x y) hΔ)
  · exact Finset.sup'_le hF _ fun Δ hΔ ↦ le_finsetSupPseudometric hΔ x y

private lemma uniformContinuous_finset_sup' {S : Type*} {u : UniformSpace S} {ι : Type*}
    {K : Finset ι} (hK : K.Nonempty) {φ : ι → S → ℝ}
    (hφ : ∀ i ∈ K, @UniformContinuous S ℝ u inferInstance (φ i)) :
    @UniformContinuous S ℝ u inferInstance (fun y ↦ K.sup' hK (fun i ↦ φ i y)) := by
  let _ : UniformSpace S := u
  have huc : UniformContinuous (K.sup' hK φ) :=
    Finset.sup'_induction hK φ
      (p := fun ψ : S → ℝ ↦ UniformContinuous ψ)
      (fun _ ha _ hb ↦ uniformContinuous_max_real ha hb) hφ
  have heq : (fun y ↦ K.sup' hK (fun i ↦ φ i y)) = K.sup' hK φ := by
    ext y
    refine le_antisymm
      (Finset.sup'_le hK _ fun i hi ↦ Finset.le_sup' φ hi y)
      (Finset.sup'_induction hK φ
        (p := fun ψ : S → ℝ ↦ ψ y ≤ K.sup' hK (fun i ↦ φ i y))
        (fun _ h₁ _ h₂ ↦ max_le h₁ h₂)
        (fun i hi ↦ Finset.le_sup' (fun j ↦ φ j y) hi))
  rwa [heq]

private lemma uniformContinuous_spikeMaxTerm {S : Type*} {P : Set (S → S → ℝ)}
    (hP : ∀ Δ ∈ P, IsPseudometric Δ) {uY : UniformSpace S}
    (hspike : ∀ Δ ∈ P, ∀ z : S, @UniformContinuous S ℝ uY inferInstance (spikeFun Δ z))
    {F : Finset (S → S → ℝ)} (hF : F.Nonempty) (hFP : (↑F : Set (S → S → ℝ)) ⊆ P)
    (c r : ℝ) (x : S) :
    @UniformContinuous S ℝ uY inferInstance
      (fun y ↦ max (c - r * finsetSupPseudometric F x y) 0) := by
  let _ : UniformSpace S := uY
  have hΔ_uc : UniformContinuous (fun y ↦ finsetSupPseudometric F x y) := by
    have heq : (fun y ↦ finsetSupPseudometric F x y) =
        fun y ↦ F.sup' hF (fun d ↦ spikeFun d x y) := by
      ext y
      rw [finsetSupPseudometric_eq_sup' hF (fun d hd ↦ hP d (hFP hd)) x y]
      refine Finset.sup'_congr hF rfl fun d hd ↦ ?_
      rw [spikeFun_apply, (hP d (hFP hd)).comm x y]
    rw [heq]
    exact uniformContinuous_finset_sup' hF fun d hd ↦ hspike d (hFP hd) x
  have houter : UniformContinuous (fun t : ℝ ↦ max (c - r * t) 0) :=
    uniformContinuous_max_real (uniformContinuous_const.sub (uniformContinuous_const_smul r))
      uniformContinuous_const
  exact houter.comp hΔ_uc

private structure FiniteMaxApprox {S : Type*} (P : Set (S → S → ℝ)) (uY : UniformSpace S) where
  hP : ∀ Δ ∈ P, IsPseudometric Δ
  hspike : ∀ Δ ∈ P, ∀ z : S, @UniformContinuous S ℝ uY inferInstance (spikeFun Δ z)
  F : Finset (S → S → ℝ)
  hF : F.Nonempty
  hFP : (↑F : Set (S → S → ℝ)) ⊆ P
  f : S → ℝ
  M : ℝ
  hf_nonneg : ∀ x, 0 ≤ f x
  hf_bound : ∀ x, f x ≤ M
  hM : 0 ≤ M
  ε' : ℝ
  r : ℝ
  hε' : 0 < ε'
  hr : 0 < r
  hf_mod : ∀ x y, |f x - f y| < max ε' (r * finsetSupPseudometric F x y)

private def FiniteMaxApprox.approxVal {S : Type*} {P : Set (S → S → ℝ)} {uY : UniformSpace S}
    (sp : FiniteMaxApprox P uY) (K : Finset S) (y : S) : ℝ :=
  if hK : K.Nonempty then
    K.sup' hK (fun x ↦ max (sp.f x - sp.ε' - sp.r * finsetSupPseudometric sp.F x y) 0) else 0

private def FiniteMaxApprox.approxFun {S : Type*} {P : Set (S → S → ℝ)} {uY : UniformSpace S}
    (sp : FiniteMaxApprox P uY) (K : Finset S) : UbSpace S uY where
  toFun := sp.approxVal K
  uniformContinuous_toFun := by
    by_cases hK : K.Nonempty
    · have heq : sp.approxVal K = fun y ↦
          K.sup' hK (fun x ↦ max (sp.f x - sp.ε' - sp.r * finsetSupPseudometric sp.F x y) 0) :=
        funext fun y ↦ by simp only [FiniteMaxApprox.approxVal, hK, ↓reduceDIte]
      rw [heq]
      exact uniformContinuous_finset_sup' hK fun x _ ↦
        uniformContinuous_spikeMaxTerm sp.hP sp.hspike sp.hF sp.hFP (sp.f x - sp.ε') sp.r x
    · have heq : sp.approxVal K = fun _ ↦ (0 : ℝ) :=
        funext fun y ↦ by simp only [FiniteMaxApprox.approxVal, hK, ↓reduceDIte]
      rw [heq]
      exact @uniformContinuous_const S ℝ uY inferInstance 0
  map_bounded' := by
    have hΔ := IsPseudometric.finsetSup fun d hd ↦ sp.hP d (sp.hFP hd)
    have hbounds : ∀ y : S, 0 ≤ sp.approxVal K y ∧ sp.approxVal K y ≤ sp.M := by
      intro y
      dsimp only [FiniteMaxApprox.approxVal]
      by_cases hK : K.Nonempty
      · simp only [hK, ↓reduceDIte]
        have hK' : ∃ x, x ∈ K := hK
        obtain ⟨x₀, hx₀⟩ := hK'
        constructor
        · exact (le_max_right _ _).trans
            (Finset.le_sup'
              (fun x ↦ max (sp.f x - sp.ε' - sp.r * finsetSupPseudometric sp.F x y) 0) hx₀)
        · refine (Finset.sup'_le hK _ fun x _ ↦ max_le ?_ (sp.hf_nonneg y)).trans (sp.hf_bound y)
          have hlt := sp.hf_mod x y
          have hmax : max sp.ε' (sp.r * finsetSupPseudometric sp.F x y) ≤
              sp.ε' + sp.r * finsetSupPseudometric sp.F x y :=
            max_le (by linarith [mul_nonneg sp.hr.le (hΔ.nonneg x y)]) (by linarith [sp.hε'])
          linarith [(abs_le.1 hlt.le).2]
      · simp only [hK, ↓reduceDIte]; exact ⟨le_rfl, sp.hM⟩
    refine ⟨sp.M, fun y₁ y₂ ↦ ?_⟩; rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(hbounds y₁).1, (hbounds y₂).2],
      by linarith [(hbounds y₂).1, (hbounds y₁).2]⟩

private lemma FiniteMaxApprox.approxVal_nonneg {S : Type*} {P : Set (S → S → ℝ)}
    {uY : UniformSpace S} (sp : FiniteMaxApprox P uY) (K : Finset S) (y : S) :
    0 ≤ sp.approxVal K y := by
  dsimp only [FiniteMaxApprox.approxVal]; by_cases hK : K.Nonempty
  · simp only [hK, ↓reduceDIte]; rcases hK with ⟨x₀, hx₀⟩
    exact (le_max_right _ _).trans
      (Finset.le_sup'
        (fun x ↦ max (sp.f x - sp.ε' - sp.r * finsetSupPseudometric sp.F x y) 0) hx₀)
  · simp only [hK, ↓reduceDIte]; exact le_rfl

private lemma FiniteMaxApprox.approxVal_le {S : Type*} {P : Set (S → S → ℝ)} {uY : UniformSpace S}
    (sp : FiniteMaxApprox P uY) (K : Finset S) (y : S) :
    sp.approxVal K y ≤ sp.f y := by
  have hΔ := IsPseudometric.finsetSup fun d hd ↦ sp.hP d (sp.hFP hd)
  dsimp only [FiniteMaxApprox.approxVal]; by_cases hK : K.Nonempty
  · simp only [hK, ↓reduceDIte]
    refine Finset.sup'_le hK _ fun x _ ↦ max_le ?_ (sp.hf_nonneg y)
    have hlt := sp.hf_mod x y
    have hmax : max sp.ε' (sp.r * finsetSupPseudometric sp.F x y) ≤
        sp.ε' + sp.r * finsetSupPseudometric sp.F x y :=
      max_le (by linarith [mul_nonneg sp.hr.le (hΔ.nonneg x y)]) (by linarith [sp.hε'])
    linarith [(abs_le.1 hlt.le).2]
  · simp only [hK, ↓reduceDIte]; exact sp.hf_nonneg y

private lemma FiniteMaxApprox.approxVal_mono {S : Type*} {P : Set (S → S → ℝ)}
    {uY : UniformSpace S} (sp : FiniteMaxApprox P uY) {K₁ K₂ : Finset S} (hsub : K₁ ⊆ K₂) (y : S) :
    sp.approxVal K₁ y ≤ sp.approxVal K₂ y := by
  by_cases hK₁ : K₁.Nonempty
  · have hK₂ : K₂.Nonempty := hK₁.mono hsub
    dsimp only [FiniteMaxApprox.approxVal]; simp only [hK₁, hK₂, ↓reduceDIte]
    exact Finset.sup'_mono
      (fun x ↦ max (sp.f x - sp.ε' - sp.r * finsetSupPseudometric sp.F x y) 0) hsub hK₁
  · have h0 : sp.approxVal K₁ y = 0 := by
      dsimp only [FiniteMaxApprox.approxVal]; simp only [hK₁, ↓reduceDIte]
    rw [h0]; exact sp.approxVal_nonneg K₂ y

private lemma FiniteMaxApprox.sub_le_approxVal_singleton {S : Type*} {P : Set (S → S → ℝ)}
    {uY : UniformSpace S} (sp : FiniteMaxApprox P uY) (y : S) :
    sp.f y - sp.ε' ≤ sp.approxVal {y} y := by
  have hΔ := IsPseudometric.finsetSup fun d hd ↦ sp.hP d (sp.hFP hd)
  dsimp only [FiniteMaxApprox.approxVal]
  simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton, hΔ.self y, mul_zero,
    sub_zero]
  exact le_max_left _ _

private lemma FiniteMaxApprox.approxVal_lipschitz {S : Type*} {P : Set (S → S → ℝ)}
    {uY : UniformSpace S} (sp : FiniteMaxApprox P uY) (K : Finset S) (y z : S) :
    |sp.approxVal K y - sp.approxVal K z| ≤ sp.r * finsetSupPseudometric sp.F y z := by
  have hΔ := IsPseudometric.finsetSup fun d hd ↦ sp.hP d (sp.hFP hd)
  dsimp only [FiniteMaxApprox.approxVal]
  by_cases hK : K.Nonempty
  · simp only [hK, ↓reduceDIte]
    have step : ∀ a b : S,
        K.sup' hK (fun x ↦ max (sp.f x - sp.ε' - sp.r * finsetSupPseudometric sp.F x a) 0) -
          K.sup' hK (fun x ↦ max (sp.f x - sp.ε' - sp.r * finsetSupPseudometric sp.F x b) 0) ≤
          sp.r * finsetSupPseudometric sp.F a b := by
      intro a b
      rw [sub_le_iff_le_add]
      refine Finset.sup'_le hK _ fun x hx ↦ ?_
      have hab0 := abs_max_sub_max_le_abs
        (sp.f x - sp.ε' - sp.r * finsetSupPseudometric sp.F x a)
        (sp.f x - sp.ε' - sp.r * finsetSupPseudometric sp.F x b) 0
      have hab1 : |(sp.f x - sp.ε' - sp.r * finsetSupPseudometric sp.F x a) -
          (sp.f x - sp.ε' - sp.r * finsetSupPseudometric sp.F x b)| =
          sp.r * |finsetSupPseudometric sp.F x b - finsetSupPseudometric sp.F x a| := by
        rw [show (sp.f x - sp.ε' - sp.r * finsetSupPseudometric sp.F x a) -
            (sp.f x - sp.ε' - sp.r * finsetSupPseudometric sp.F x b) =
            sp.r * (finsetSupPseudometric sp.F x b - finsetSupPseudometric sp.F x a) by ring,
          abs_mul, abs_of_pos sp.hr]
      have hab2 : sp.r * |finsetSupPseudometric sp.F x b - finsetSupPseudometric sp.F x a| ≤
          sp.r * finsetSupPseudometric sp.F a b :=
        mul_le_mul_of_nonneg_left
          ((hΔ.abs_sub_le_right b a x).trans_eq (hΔ.comm b a)) sp.hr.le
      have hsup_le := Finset.le_sup'
        (fun w ↦ max (sp.f w - sp.ε' - sp.r * finsetSupPseudometric sp.F w b) 0) hx
      linarith [(abs_le.1 hab0).2]
    rw [abs_sub_le_iff]
    exact ⟨by linarith [step y z], by rw [hΔ.comm y z]; linarith [step z y]⟩
  · simp only [hK, ↓reduceDIte, sub_self, abs_zero]
    exact mul_nonneg sp.hr.le (hΔ.nonneg y z)

private lemma FiniteMaxApprox.isUEB_range_precomp {S : Type*} {P : Set (S → S → ℝ)}
    {uY : UniformSpace S} (sp : FiniteMaxApprox P uY) {uX : UniformSpace S} (hle : uX ≤ uY)
    (hF_up : finsetSupPseudometric sp.F ∈ @uniformPseudometrics S uX) :
    @IsUEB S uX (Set.range fun K : Finset S ↦ precompId hle (sp.approxFun K)) := by
  let _ : UniformSpace S := uX
  refine ⟨?_, isBounded_iff_forall_norm_le.2 ⟨sp.M, ?_⟩⟩
  · rw [uniformEquicontinuous_real_iff_ge]
    intro η hη
    refine ⟨{p : S × S | finsetSupPseudometric sp.F p.1 p.2 < η / sp.r},
      hF_up.2 (η / sp.r) (div_pos hη sp.hr), ?_⟩
    rintro x y hxy ⟨_, K, rfl⟩
    rw [Real.dist_eq]
    have hp' : finsetSupPseudometric sp.F x y < η / sp.r := hxy
    have hlt : sp.r * finsetSupPseudometric sp.F x y < η := by
      rwa [lt_div_iff₀ sp.hr, mul_comm] at hp'
    exact (sp.approxVal_lipschitz K x y).trans_lt hlt
  · rintro _ ⟨K, rfl⟩
    rw [BoundedUniformContinuousFunction.norm_le sp.hM]
    intro y
    change |sp.approxVal K y| ≤ sp.M
    rw [abs_of_nonneg (sp.approxVal_nonneg K y)]
    exact (sp.approxVal_le K y).trans (sp.hf_bound y)

private def FiniteMaxApprox.pointwiseSupFun {S : Type*} {P : Set (S → S → ℝ)}
    {uY : UniformSpace S} (sp : FiniteMaxApprox P uY) (uX : UniformSpace S)
    (hF_up : finsetSupPseudometric sp.F ∈ @uniformPseudometrics S uX) : UbSpace S uX where
  toFun y := sSup (Set.range fun K : Finset S ↦ sp.approxVal K y)
  uniformContinuous_toFun := by
    let _ : UniformSpace S := uX
    have hbdd : ∀ y : S, BddAbove (Set.range fun K : Finset S ↦ sp.approxVal K y) :=
      fun y ↦ ⟨sp.f y, by rintro _ ⟨K, rfl⟩; exact sp.approxVal_le K y⟩
    have hlip : ∀ y z : S,
        |sSup (Set.range fun K : Finset S ↦ sp.approxVal K y) -
          sSup (Set.range fun K : Finset S ↦ sp.approxVal K z)| ≤
          sp.r * finsetSupPseudometric sp.F y z := by
      have step : ∀ a b : S,
          sSup (Set.range fun K : Finset S ↦ sp.approxVal K a) -
            sSup (Set.range fun K : Finset S ↦ sp.approxVal K b) ≤
            sp.r * finsetSupPseudometric sp.F a b := by
        intro a b
        rw [sub_le_iff_le_add]
        refine csSup_le ⟨sp.approxVal ∅ a, Set.mem_range_self ∅⟩ ?_
        rintro _ ⟨K, rfl⟩
        have h1 := (abs_le.1 (sp.approxVal_lipschitz K a b)).2
        have h2 := le_csSup (hbdd b) ⟨K, rfl⟩
        linarith
      intro y z
      rw [abs_sub_le_iff]
      exact ⟨step y z, by rw [hF_up.1.comm y z]; exact step z y⟩
    rw [uniformContinuous_real_iff_ge]
    intro η hη
    refine Filter.mem_of_superset (hF_up.2 (η / sp.r) (div_pos hη sp.hr)) fun p hp ↦ ?_
    have hp' : finsetSupPseudometric sp.F p.1 p.2 < η / sp.r := hp
    have hlt : sp.r * finsetSupPseudometric sp.F p.1 p.2 < η := by
      rwa [lt_div_iff₀ sp.hr, mul_comm] at hp'
    exact (hlip p.1 p.2).trans_lt hlt
  map_bounded' := by
    have hbounds : ∀ y : S, 0 ≤ sSup (Set.range fun K : Finset S ↦ sp.approxVal K y) ∧
        sSup (Set.range fun K : Finset S ↦ sp.approxVal K y) ≤ sp.M := by
      intro y
      have hbdd : BddAbove (Set.range fun K : Finset S ↦ sp.approxVal K y) :=
        ⟨sp.f y, by rintro _ ⟨K, rfl⟩; exact sp.approxVal_le K y⟩
      refine ⟨(sp.approxVal_nonneg ∅ y).trans (le_csSup hbdd ⟨∅, rfl⟩), ?_⟩
      exact (csSup_le ⟨sp.approxVal ∅ y, Set.mem_range_self ∅⟩
        (by rintro _ ⟨K, rfl⟩; exact sp.approxVal_le K y)).trans (sp.hf_bound y)
    refine ⟨sp.M, fun y₁ y₂ ↦ ?_⟩
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(hbounds y₁).1, (hbounds y₂).2],
      by linarith [(hbounds y₂).1, (hbounds y₁).2]⟩

private lemma FiniteMaxApprox.tendsto_pointwiseUb {S : Type*} {P : Set (S → S → ℝ)}
    {uY : UniformSpace S} (sp : FiniteMaxApprox P uY) {uX : UniformSpace S} (hle : uX ≤ uY)
    (hF_up : finsetSupPseudometric sp.F ∈ @uniformPseudometrics S uX) :
    Filter.Tendsto (fun K : Finset S ↦ precompId hle (sp.approxFun K))
      Filter.atTop (@nhds (UbSpace S uX) (@pointwiseUbTopology S uX)
        (sp.pointwiseSupFun uX hF_up)) := by
  let _ : TopologicalSpace (UbSpace S uX) := @pointwiseUbTopology S uX
  rw [(@isEmbedding_coeFn_pointwiseUb S uX).tendsto_nhds_iff, tendsto_pi_nhds]
  intro y
  let s := sSup (Set.range fun K : Finset S ↦ sp.approxVal K y)
  have hbdd : BddAbove (Set.range fun K : Finset S ↦ sp.approxVal K y) :=
    ⟨sp.f y, by rintro _ ⟨K, rfl⟩; exact sp.approxVal_le K y⟩
  change Filter.Tendsto (fun K : Finset S ↦ sp.approxVal K y) Filter.atTop (𝓝 s)
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨_, ⟨K₀, rfl⟩, hK₀⟩ :=
    (lt_csSup_iff hbdd ⟨sp.approxVal ∅ y, Set.mem_range_self ∅⟩).1 (sub_lt_self s hη)
  rw [Filter.eventually_atTop]
  refine ⟨K₀, fun K hKK₀ ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hle_s : sp.approxVal K y ≤ s := le_csSup hbdd ⟨K, rfl⟩
  have hge_K₀ : sp.approxVal K₀ y ≤ sp.approxVal K y := sp.approxVal_mono hKK₀ y
  exact ⟨by linarith, by linarith⟩

/-- Approximation of nonnegative functions in $\mathsf{U}_b(X)^+$ from below by functions in
$\mathsf{U}_b(Y)^+$ relative to a uniform measure $\mathfrak{m} \in \mathfrak{M}_u(X)$ when $X$ is
induced by a point-separating set of pseudometrics whose spike functions are uniformly continuous
on the coarser space $Y$. -/
theorem lemma_suffcond {S : Type*} {P : Set (S → S → ℝ)}
    (hP : ∀ Δ ∈ P, IsPseudometric Δ)
    (hP_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P, Δ x y ≠ 0)
    {uY : UniformSpace S} (hle : inducedUniformSpace P hP ≤ uY)
    (hspike : ∀ Δ ∈ P, ∀ z : S, @UniformContinuous S ℝ uY inferInstance (spikeFun Δ z))
    (m : @UniformMeasure S (inducedUniformSpace P hP))
    (f : @BoundedUniformContinuousFunction S (inducedUniformSpace P hP))
    (hf : 0 ≤ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : @BoundedUniformContinuousFunction S uY,
      0 ≤ g ∧
      @BoundedUniformContinuousFunction.precomp S (inducedUniformSpace P hP) S uY id
        (Filter.tendsto_id'.2 hle) g ≤ f ∧
      |m.1 f - m.1 (@BoundedUniformContinuousFunction.precomp S (inducedUniformSpace P hP) S uY
        id (Filter.tendsto_id'.2 hle) g)| < ε := by
  let fFn : S → ℝ := @BoundedUniformContinuousFunction.toFun S (inducedUniformSpace P hP) f
  by_cases hSub : Subsingleton S
  · by_cases hne : Nonempty S
    · obtain ⟨x₀⟩ := hne
      refine ⟨@BoundedUniformContinuousFunction.const S uY (fFn x₀),
        fun _ ↦ hf x₀, fun x ↦ ?_, ?_⟩
      · change fFn x₀ ≤ fFn x; rw [Subsingleton.elim x x₀]
      · have hfeq : precompId hle (@BoundedUniformContinuousFunction.const S uY (fFn x₀)) = f :=
          @BoundedUniformContinuousFunction.ext S (inducedUniformSpace P hP) _ _ fun x ↦ by
            change fFn x₀ = fFn x; rw [Subsingleton.elim x x₀]
        rw [hfeq, sub_self, abs_zero]; exact hε
    · rw [not_nonempty_iff] at hne; refine ⟨(0 : UbSpace S uY), le_rfl, hf, ?_⟩
      have hf0 : f = (0 : UbSpace S (inducedUniformSpace P hP)) :=
        @BoundedUniformContinuousFunction.ext S (inducedUniformSpace P hP) _ _ fun x ↦
          IsEmpty.elim hne x
      have hpre0 : precompId hle (0 : UbSpace S uY) =
          (0 : UbSpace S (inducedUniformSpace P hP)) := map_zero _
      rw [hf0, hpre0, sub_self, abs_zero]; exact hε
  · rw [not_subsingleton_iff_nontrivial] at hSub
    obtain ⟨x₁, x₂, hxne⟩ := exists_pair_ne S; obtain ⟨Δ₀, hΔ₀P, _⟩ := hP_sep x₁ x₂ hxne
    have hPne : P.Nonempty := ⟨Δ₀, hΔ₀P⟩
    let ε' : ℝ := ε / (‖m.1‖ + 1)
    have hε' : 0 < ε' := div_pos hε (by linarith [norm_nonneg m.1])
    have hf_uc : @UniformContinuous S ℝ (inducedUniformSpace P hP) inferInstance fFn :=
      @BoundedUniformContinuousFunction.uniformContinuous_toFun S (inducedUniformSpace P hP) f
    have hunif_f : {p : S × S | dist (fFn p.1) (fFn p.2) < ε'} ∈ 𝓤[inducedUniformSpace P hP] :=
      (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff.1 hf_uc ε' hε'
    obtain ⟨F, hFP, hFne, δ, hδ, hF_ent⟩ := mem_uniformity_inducedUniformSpace hPne hunif_f
    let Δ := finsetSupPseudometric F
    have hΔ_ps : IsPseudometric Δ := IsPseudometric.finsetSup fun d hd ↦ hP d (hFP hd)
    have hΔ_up : Δ ∈ @uniformPseudometrics S (inducedUniformSpace P hP) :=
      (mem_uniformPseudometrics_iff_le hΔ_ps).2
        (UniformSpace.le_def.2 fun E hE ↦ by
          obtain ⟨η, hη, hηE⟩ := hΔ_ps.mem_uniformity_toUniformSpace_iff.1 hE
          have hmem : (⋂ d ∈ F, {p : S × S | d p.1 p.2 < η}) ∈ 𝓤[inducedUniformSpace P hP] :=
            (Filter.biInter_finset_mem F).2 fun d hd ↦
              (subset_uniformPseudometrics_inducedUniformSpace (hFP hd)).2 η hη
          refine Filter.mem_of_superset hmem fun {p} hp ↦ hηE ?_
          change finsetSupPseudometric F p.1 p.2 < η
          rw [finsetSupPseudometric_eq_sup' hFne (fun d hd ↦ hP d (hFP hd)) p.1 p.2,
            Finset.sup'_lt_iff]
          exact fun d hd ↦ Set.mem_iInter₂.1 hp d hd)
    let M : ℝ := ‖f‖; have hM : 0 ≤ M := norm_nonneg f
    let r : ℝ := (2 * M + 1) / δ; have hr : 0 < r := div_pos (by positivity) hδ
    have hf_mod : ∀ x y : S, |fFn x - fFn y| < max ε' (r * Δ x y) := by
      intro x y; by_cases hlt : Δ x y < δ
      · have h1 : |fFn x - fFn y| < ε' := by
          have h2 := hF_ent (show (x, y) ∈ {p | finsetSupPseudometric F p.1 p.2 < δ} from hlt)
          simpa [Real.dist_eq] using h2
        exact h1.trans_le (le_max_left _ _)
      · push Not at hlt
        have habs : |fFn x - fFn y| ≤ 2 * M := by
          have hx : |fFn x| ≤ M := @BoundedUniformContinuousFunction.abs_apply_le_norm S
            (inducedUniformSpace P hP) f x
          have hy : |fFn y| ≤ M := @BoundedUniformContinuousFunction.abs_apply_le_norm S
            (inducedUniformSpace P hP) f y
          linarith [abs_sub (fFn x) (fFn y)]
        have hrΔ : 2 * M + 1 ≤ r * Δ x y := by
          calc 2 * M + 1 = ((2 * M + 1) / δ) * δ := by field_simp [hδ.ne']
            _ ≤ r * Δ x y := mul_le_mul_of_nonneg_left hlt hr.le
        exact (lt_of_le_of_lt habs (by linarith)).trans_le (le_max_right _ _)
    let sp : FiniteMaxApprox P uY :=
      { hP := hP, hspike := hspike, F := F, hF := hFne, hFP := hFP,
        f := fFn, M := M, hf_nonneg := hf,
        hf_bound := fun x ↦ @BoundedUniformContinuousFunction.apply_le_norm S
          (inducedUniformSpace P hP) f x,
        hM := hM, ε' := ε', r := r, hε' := hε', hr := hr, hf_mod := hf_mod }
    let gX : Finset S → UbSpace S (inducedUniformSpace P hP) :=
      fun K ↦ precompId hle (sp.approxFun K)
    let f₀ := sp.pointwiseSupFun (inducedUniformSpace P hP) hΔ_up
    let H' : Set (UbSpace S (inducedUniformSpace P hP)) := insert f₀ (Set.range gX)
    have hH' : @IsUEB S (inducedUniformSpace P hP) H' :=
      @IsUEB.union S (inducedUniformSpace P hP) _ _
        (@IsUEB.singleton S (inducedUniformSpace P hP) f₀) (sp.isUEB_range_precomp hle hΔ_up)
    have hm_cont := @continuousOn_isUEB_pointwise S (inducedUniformSpace P hP) m.1 m.2 H' hH'
    have htend := sp.tendsto_pointwiseUb hle hΔ_up
    have htend_m : Filter.Tendsto (fun K ↦ m.1 (gX K)) Filter.atTop (𝓝 (m.1 f₀)) := by
      let _ : TopologicalSpace (UbSpace S (inducedUniformSpace P hP)) :=
        @pointwiseUbTopology S (inducedUniformSpace P hP)
      have htend_within : Filter.Tendsto gX Filter.atTop (𝓝[H'] f₀) :=
        tendsto_nhdsWithin_iff.2 ⟨htend, Filter.Eventually.of_forall fun K ↦
          Set.mem_insert_of_mem _ ⟨K, rfl⟩⟩
      exact (hm_cont f₀ (Set.mem_insert f₀ _)).tendsto.comp htend_within
    obtain ⟨K, hK_lt⟩ := (Metric.tendsto_nhds.1 htend_m ε' hε').exists
    have hK_dist : |m.1 f₀ - m.1 (gX K)| < ε' := by rw [← Real.dist_eq, dist_comm]; exact hK_lt
    have hf₀_bounds : ∀ y : S, fFn y - ε' ≤ sSup (Set.range fun K' : Finset S ↦ sp.approxVal K' y) ∧
        sSup (Set.range fun K' : Finset S ↦ sp.approxVal K' y) ≤ fFn y := by
      intro y
      have hbdd : BddAbove (Set.range fun K' : Finset S ↦ sp.approxVal K' y) :=
        ⟨fFn y, by rintro _ ⟨K', rfl⟩; exact sp.approxVal_le K' y⟩
      refine ⟨(sp.sub_le_approxVal_singleton y).trans (le_csSup hbdd ⟨{y}, rfl⟩), ?_⟩
      exact csSup_le ⟨sp.approxVal ∅ y, Set.mem_range_self ∅⟩
        (by rintro _ ⟨K', rfl⟩; exact sp.approxVal_le K' y)
    have hdiff_norm : ‖f - f₀‖ ≤ ε' := by
      rw [@BoundedUniformContinuousFunction.norm_le S (inducedUniformSpace P hP) _ _ hε'.le]
      intro y; have hy := hf₀_bounds y
      change |fFn y - sSup (Set.range fun K' : Finset S ↦ sp.approxVal K' y)| ≤ ε'
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hm_ff₀ : |m.1 f - m.1 f₀| ≤ ‖m.1‖ * ε' := by
      have hsub : m.1 f - m.1 f₀ = m.1 (f - f₀) := (m.1.map_sub f f₀).symm
      have hnorm : |m.1 (f - f₀)| = ‖m.1 (f - f₀)‖ := rfl
      rw [hsub, hnorm]
      exact (m.1.le_opNorm (f - f₀)).trans
        (mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg m.1))
    refine ⟨sp.approxFun K, fun y ↦ sp.approxVal_nonneg K y, fun y ↦ sp.approxVal_le K y, ?_⟩
    have heps : ‖m.1‖ * ε' + ε' = ε := by
      dsimp [ε']; field_simp [show ‖m.1‖ + 1 ≠ 0 by linarith [norm_nonneg m.1]]
    calc |m.1 f - m.1 (gX K)|
        ≤ |m.1 f - m.1 f₀| + |m.1 f₀ - m.1 (gX K)| := abs_sub_le _ _ _
      _ < ‖m.1‖ * ε' + ε' := add_lt_add_of_le_of_lt hm_ff₀ hK_dist
      _ = ε := heps

end SuffCond

/-! ### Embedding preparation theorem (`th:prep`) -/

section PrepTheorem

private lemma exists_sandwich_ub_of_suffcond {S : Type*} {P : Set (S → S → ℝ)}
    (hP : ∀ Δ ∈ P, IsPseudometric Δ)
    (hP_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P, Δ x y ≠ 0)
    {uY : UniformSpace S} (hle : inducedUniformSpace P hP ≤ uY)
    (hspike : ∀ Δ ∈ P, ∀ z : S, @UniformContinuous S ℝ uY inferInstance (spikeFun Δ z))
    (m : UmSpace S (inducedUniformSpace P hP))
    (f : UbSpace S (inducedUniformSpace P hP))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g₀ g₁ : UbSpace S uY,
      precompId hle g₀ ≤ f ∧ f ≤ precompId hle g₁ ∧
        |m.1 f - m.1 (precompId hle g₀)| < ε ∧
        |m.1 (precompId hle g₁) - m.1 f| < ε := by
  let C : ℝ := ‖f‖
  let oneX := @BoundedUniformContinuousFunction.one S (inducedUniformSpace P hP)
  let oneY := @BoundedUniformContinuousFunction.one S uY
  let fLow : UbSpace S (inducedUniformSpace P hP) := f + C • oneX
  let fHigh : UbSpace S (inducedUniformSpace P hP) := C • oneX - f
  have hfLow0 : 0 ≤ fLow := fun x ↦ by
    have hx := @BoundedUniformContinuousFunction.neg_norm_le_apply S (inducedUniformSpace P hP) f x
    change 0 ≤ f x + C * 1
    dsimp [C]
    linarith
  have hfHigh0 : 0 ≤ fHigh := fun x ↦ by
    have hx := @BoundedUniformContinuousFunction.apply_le_norm S (inducedUniformSpace P hP) f x
    change 0 ≤ C * 1 - f x
    dsimp [C]
    linarith
  obtain ⟨h₀, -, hh₀_le, hh₀_approx⟩ := lemma_suffcond hP hP_sep hle hspike m fLow hfLow0 hε
  obtain ⟨h₁, -, hh₁_le, hh₁_approx⟩ := lemma_suffcond hP hP_sep hle hspike m fHigh hfHigh0 hε
  let g₀ : UbSpace S uY := h₀ - C • oneY
  let g₁ : UbSpace S uY := C • oneY - h₁
  have hpre1 : precompId hle oneY = oneX :=
    @BoundedUniformContinuousFunction.precomp_one S (inducedUniformSpace P hP) S uY id
      (Filter.tendsto_id'.2 hle)
  refine ⟨g₀, g₁, fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · have hx : h₀ x ≤ f x + C * 1 := hh₀_le x; change h₀ x - C * 1 ≤ f x; linarith
  · have hx : h₁ x ≤ C * 1 - f x := hh₁_le x; change f x ≤ C * 1 - h₁ x; linarith
  · have heq : m.1 f - m.1 (precompId hle g₀) = m.1 fLow - m.1 (precompId hle h₀) := by
      have h1 : precompId hle g₀ = precompId hle h₀ - C • oneX := by
        rw [(precompId hle).map_sub, (precompId hle).map_smul, hpre1]
      have h2 : m.1 fLow = m.1 f + C * m.1 oneX := by
        rw [m.1.map_add, m.1.map_smul, smul_eq_mul]
      rw [h1, m.1.map_sub, m.1.map_smul, smul_eq_mul, h2]; ring
    rw [heq]; exact hh₀_approx
  · have heq : m.1 (precompId hle g₁) - m.1 f = m.1 fHigh - m.1 (precompId hle h₁) := by
      have h1 : precompId hle g₁ = C • oneX - precompId hle h₁ := by
        rw [(precompId hle).map_sub, (precompId hle).map_smul, hpre1]
      have h2 : m.1 fHigh = C * m.1 oneX - m.1 f := by
        rw [m.1.map_sub, m.1.map_smul, smul_eq_mul]
      rw [h1, m.1.map_sub, m.1.map_smul, smul_eq_mul, h2]; ring
    rw [heq]; exact hh₁_approx

/-- Part 1 of Theorem 3.2 (`\ref{th:prep}`): $\mathfrak{M}_u(\iota) : \mathfrak{M}_u(X) \to
\mathfrak{M}_u(Y)$ is injective. -/
theorem theorem_prep_injective {S : Type*} {P : Set (S → S → ℝ)}
    (hP : ∀ Δ ∈ P, IsPseudometric Δ)
    (hP_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P, Δ x y ≠ 0)
    {uY : UniformSpace S} (hle : inducedUniformSpace P hP ≤ uY)
    (hspike : ∀ Δ ∈ P, ∀ z : S, @UniformContinuous S ℝ uY inferInstance (spikeFun Δ z)) :
    Function.Injective
      (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id (Filter.tendsto_id'.2 hle)) := by
  rw [injective_iff_map_eq_zero]; intro m hm
  have hm_sub : ∀ g : UbSpace S uY, m.1 (precompId hle g) = 0 := fun g ↦
    congr_arg (fun n : UmSpace S uY ↦ n.1 g) hm
  have hm_nonneg : ∀ f : UbSpace S (inducedUniformSpace P hP), 0 ≤ f → m.1 f = 0 := by
    intro f hf
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
    obtain ⟨g, -, -, hlt⟩ := lemma_suffcond hP hP_sep hle hspike m f hf hε
    rw [hm_sub g, sub_zero] at hlt; linarith
  apply Subtype.ext; apply ContinuousLinearMap.ext; intro f
  let fFn : S → ℝ := @BoundedUniformContinuousFunction.toFun S (inducedUniformSpace P hP) f
  have hdecomp : f = (f ⊔ 0) - ((-f) ⊔ 0) := by
    apply @BoundedUniformContinuousFunction.ext S (inducedUniformSpace P hP); intro x
    change fFn x = max (fFn x) 0 - max (-fFn x) 0
    rcases le_total 0 (fFn x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  rw [hdecomp, m.1.map_sub (f ⊔ 0) ((-f) ⊔ 0), hm_nonneg (f ⊔ 0) (fun _ ↦ le_max_right _ _),
    hm_nonneg ((-f) ⊔ 0) (fun _ ↦ le_max_right _ _), sub_zero]
  rfl

private lemma isInducing_positiveUniformMeasureMap_weakUb {S : Type*} {P : Set (S → S → ℝ)}
    (hP : ∀ Δ ∈ P, IsPseudometric Δ)
    (hP_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P, Δ x y ≠ 0)
    {uY : UniformSpace S} (hle : inducedUniformSpace P hP ≤ uY)
    (hspike : ∀ Δ ∈ P, ∀ z : S, @UniformContinuous S ℝ uY inferInstance (spikeFun Δ z)) :
    @IsInducing (PosUmSpace S (inducedUniformSpace P hP)) (PosUmSpace S uY)
      (weakPosTop S (inducedUniformSpace P hP)) (weakPosTop S uY) (posUmMapId hle) := by
  let τX := weakPosTop S (inducedUniformSpace P hP)
  let τY := weakPosTop S uY
  let Φ := posUmMapId hle
  rw [@isInducing_iff_nhds _ _ Φ τY τX]
  intro m₀
  have hcont_weak : @Continuous (PosUmSpace S (inducedUniformSpace P hP)) (PosUmSpace S uY)
      τX τY Φ :=
    @continuous_positiveUniformMeasureMap_weakUb S S (inducedUniformSpace P hP) uY id
      (Filter.tendsto_id'.2 hle)
  refine le_antisymm ((@continuous_iff_continuousAt _ _ τX τY Φ).1 hcont_weak m₀).le_comap
    (fun U hU ↦ ?_)
  have hτX_eq : τX = TopologicalSpace.induced
      (fun m : PosUmSpace S (inducedUniformSpace P hP) ↦
        (StrongDual.toWeakDual m.1.1 : WeakDual ℝ (UbSpace S (inducedUniformSpace P hP))))
      inferInstance := by
    dsimp [τX, weakPosTop, instTopologicalSpaceSubtype]
    rw [induced_compose, @weakUbTopologicalSpace_eq_induced S (inducedUniformSpace P hP),
      induced_compose]; rfl
  rw [hτX_eq, nhds_induced, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  have hV_ind : V ∈ @nhds (WeakDual ℝ (UbSpace S (inducedUniformSpace P hP)))
      (TopologicalSpace.induced DFunLike.coe Pi.topologicalSpace)
      (StrongDual.toWeakDual m₀.1.1) := hV
  rw [nhds_induced, Filter.mem_comap] at hV_ind
  obtain ⟨V', hV', hV'V⟩ := hV_ind
  rw [nhds_pi, Filter.mem_pi] at hV'
  obtain ⟨I, hIfin, W, hW, hWI⟩ := hV'
  let s : Finset (UbSpace S (inducedUniformSpace P hP)) := hIfin.toFinset
  have hball : ∀ f ∈ s, ∃ δ > 0, Metric.ball (m₀.1.1 f) δ ⊆ W f := fun f _ ↦
    Metric.mem_nhds_iff.1 (hW f)
  choose δ hδ_pos hδ_sub using hball
  have hsand : ∀ f : s,
      ∃ g₀ g₁ : UbSpace S uY,
        precompId hle g₀ ≤ f.1 ∧ f.1 ≤ precompId hle g₁ ∧
        |m₀.1.1 f.1 - m₀.1.1 (precompId hle g₀)| < δ f.1 f.2 / 2 ∧
        |m₀.1.1 (precompId hle g₁) - m₀.1.1 f.1| < δ f.1 f.2 / 2 := fun f ↦
    exists_sandwich_ub_of_suffcond hP hP_sep hle hspike m₀.1 f.1 (half_pos (hδ_pos f.1 f.2))
  choose g₀ g₁ hg₀_le hg₁_ge hg₀_lt hg₁_lt using hsand
  let hevY : UbSpace S uY → PosUmSpace S uY → ℝ := fun g n ↦ n.1.1 g
  have hcontY : ∀ g : UbSpace S uY,
      @Continuous (PosUmSpace S uY) ℝ τY inferInstance (hevY g) := by
    intro g
    let _ : TopologicalSpace (DualSpace S uY) := @weakUbTopologicalSpace S uY
    exact ((WeakDual.eval_continuous (𝕜 := ℝ) g).comp
      (@isEmbedding_toWeakDual S uY).continuous).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  let VY : Set (PosUmSpace S uY) :=
    ⋂ f : s,
      ({n | |hevY (g₀ f) n - hevY (g₀ f) (Φ m₀)| < δ f.1 f.2 / 2} ∩
       {n | |hevY (g₁ f) n - hevY (g₁ f) (Φ m₀)| < δ f.1 f.2 / 2})
  have hVY_open : @IsOpen _ τY VY := by
    let _ : TopologicalSpace (PosUmSpace S uY) := τY
    exact isOpen_iInter_of_finite fun f : s ↦
      (isOpen_lt ((hcontY (g₀ f)).sub continuous_const).abs continuous_const).inter
        (isOpen_lt ((hcontY (g₁ f)).sub continuous_const).abs continuous_const)
  have hm₀_VY : Φ m₀ ∈ VY := Set.mem_iInter.2 fun f ↦
    ⟨by simp [half_pos (hδ_pos f.1 f.2)], by simp [half_pos (hδ_pos f.1 f.2)]⟩
  refine Filter.mem_comap.2 ⟨VY, @IsOpen.mem_nhds _ τY (Φ m₀) VY hVY_open hm₀_VY,
    fun m hm ↦ hVU (hV'V (hWI fun f hfI ↦ ?_))⟩
  have hfs : f ∈ s := hIfin.mem_toFinset.2 hfI
  obtain ⟨hm₀_g₀, hm₀_g₁⟩ := Set.mem_iInter.1 hm ⟨f, hfs⟩
  change |hevY (g₀ ⟨f, hfs⟩) (Φ m) - hevY (g₀ ⟨f, hfs⟩) (Φ m₀)| < δ f hfs / 2 at hm₀_g₀
  change |hevY (g₁ ⟨f, hfs⟩) (Φ m) - hevY (g₁ ⟨f, hfs⟩) (Φ m₀)| < δ f hfs / 2 at hm₀_g₁
  apply hδ_sub f hfs; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have hlow : m.1.1 (precompId hle (g₀ ⟨f, hfs⟩)) ≤ m.1.1 f := by
    have := m.2 (f - precompId hle (g₀ ⟨f, hfs⟩)) (sub_nonneg.2 (hg₀_le ⟨f, hfs⟩))
    change (0 : ℝ) ≤ m.1.1 (f - _) at this; rw [m.1.1.map_sub, sub_nonneg] at this; exact this
  have hhigh : m.1.1 f ≤ m.1.1 (precompId hle (g₁ ⟨f, hfs⟩)) := by
    have := m.2 (precompId hle (g₁ ⟨f, hfs⟩) - f) (sub_nonneg.2 (hg₁_ge ⟨f, hfs⟩))
    change (0 : ℝ) ≤ m.1.1 (_ - f) at this; rw [m.1.1.map_sub, sub_nonneg] at this; exact this
  have hg₀_eq : hevY (g₀ ⟨f, hfs⟩) (Φ m) - hevY (g₀ ⟨f, hfs⟩) (Φ m₀) =
      m.1.1 (precompId hle (g₀ ⟨f, hfs⟩)) - m₀.1.1 (precompId hle (g₀ ⟨f, hfs⟩)) := rfl
  have hg₁_eq : hevY (g₁ ⟨f, hfs⟩) (Φ m) - hevY (g₁ ⟨f, hfs⟩) (Φ m₀) =
      m.1.1 (precompId hle (g₁ ⟨f, hfs⟩)) - m₀.1.1 (precompId hle (g₁ ⟨f, hfs⟩)) := rfl
  rw [hg₀_eq] at hm₀_g₀; rw [hg₁_eq] at hm₀_g₁
  change -δ f hfs < m.1.1 f - m₀.1.1 f ∧ m.1.1 f - m₀.1.1 f < δ f hfs
  exact ⟨by linarith [(abs_lt.1 (hg₀_lt ⟨f, hfs⟩)).2, (abs_lt.1 hm₀_g₀).1],
    by linarith [(abs_lt.1 (hg₁_lt ⟨f, hfs⟩)).2, (abs_lt.1 hm₀_g₁).2]⟩

/-- Part 2 of Theorem 3.2 (`\ref{th:prep}`): the restriction of $\mathfrak{M}_u(\iota)$ to the
positive cone $\mathfrak{M}_u(X)^+$ is a topological embedding into $\mathfrak{M}_u(Y)^+$ in the
$\mathsf{UEB}$ topologies. -/
theorem theorem_prep_isEmbedding_positive {S : Type*} {P : Set (S → S → ℝ)}
    (hP : ∀ Δ ∈ P, IsPseudometric Δ)
    (hP_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P, Δ x y ≠ 0)
    {uY : UniformSpace S} (hle : inducedUniformSpace P hP ≤ uY)
    (hspike : ∀ Δ ∈ P, ∀ z : S, @UniformContinuous S ℝ uY inferInstance (spikeFun Δ z)) :
    @IsEmbedding
      (@PositiveUniformMeasure S (inducedUniformSpace P hP))
      (@PositiveUniformMeasure S uY)
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P hP))))
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S uY)))
      (@positiveUniformMeasureMap S S (inducedUniformSpace P hP) uY id
        (Filter.tendsto_id'.2 hle)) := by
  obtain ⟨⟨hτX0⟩, -⟩ := @isEmbedding_positiveUniformMeasure_weak_to_ueb S (inducedUniformSpace P hP)
  obtain ⟨⟨hτY0⟩, -⟩ := @isEmbedding_positiveUniformMeasure_weak_to_ueb S uY
  have hτX : weakPosTop S (inducedUniformSpace P hP) = uebPosTop S (inducedUniformSpace P hP) :=
    hτX0.trans (@induced_id _ (uebPosTop S (inducedUniformSpace P hP)))
  have hτY : weakPosTop S uY = uebPosTop S uY :=
    hτY0.trans (@induced_id _ (uebPosTop S uY))
  have hind_weak := isInducing_positiveUniformMeasureMap_weakUb hP hP_sep hle hspike
  have hind_ueb : @IsInducing (PosUmSpace S (inducedUniformSpace P hP)) (PosUmSpace S uY)
      (uebPosTop S (inducedUniformSpace P hP)) (uebPosTop S uY) (posUmMapId hle) := by
    rwa [← hτX, ← hτY]
  have hinj : Function.Injective (posUmMapId hle) := fun m₁ m₂ hm ↦
    Subtype.ext (theorem_prep_injective hP hP_sep hle hspike (congr_arg Subtype.val hm))
  exact @IsEmbedding.mk _ _
    (uebPosTop S (inducedUniformSpace P hP)) (uebPosTop S uY) (posUmMapId hle) hind_ueb hinj

/-- Part 3 of Theorem 3.2 (`\ref{th:prep}`): $\mathfrak{M}_u(\iota)$ preserves the
Riesz–Kantorovich positive and negative parts $\mathfrak{m}^+$ and $\mathfrak{m}^-$. -/
theorem theorem_prep_posPart_negPart {S : Type*} {P : Set (S → S → ℝ)}
    (hP : ∀ Δ ∈ P, IsPseudometric Δ)
    (hP_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P, Δ x y ≠ 0)
    {uY : UniformSpace S} (hle : inducedUniformSpace P hP ≤ uY)
    (hspike : ∀ Δ ∈ P, ∀ z : S, @UniformContinuous S ℝ uY inferInstance (spikeFun Δ z))
    (m : @UniformMeasure S (inducedUniformSpace P hP)) :
    @UniformMeasure.map S S (inducedUniformSpace P hP) uY id (Filter.tendsto_id'.2 hle)
        ⟨@posPart S (inducedUniformSpace P hP) m.1,
          @posPart_mem_uniformMeasureSet S (inducedUniformSpace P hP) m.1 m.2⟩ =
      ⟨@posPart S uY
          (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id
            (Filter.tendsto_id'.2 hle) m).1,
        @posPart_mem_uniformMeasureSet S uY
          (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id
            (Filter.tendsto_id'.2 hle) m).1
          (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id
            (Filter.tendsto_id'.2 hle) m).2⟩ ∧
    @UniformMeasure.map S S (inducedUniformSpace P hP) uY id (Filter.tendsto_id'.2 hle)
        ⟨@negPart S (inducedUniformSpace P hP) m.1,
          @negPart_mem_uniformMeasureSet S (inducedUniformSpace P hP) m.1 m.2⟩ =
      ⟨@negPart S uY
          (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id
            (Filter.tendsto_id'.2 hle) m).1,
        @negPart_mem_uniformMeasureSet S uY
          (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id
            (Filter.tendsto_id'.2 hle) m).1
          (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id
            (Filter.tendsto_id'.2 hle) m).2⟩ := by
  let n : UmSpace S uY := umMapId hle m
  have hpos_dual : dualMapId hle (@posPart S (inducedUniformSpace P hP) m.1) =
      @posPart S uY n.1 := by
    apply le_antisymm <;> rw [ubDual_le_def] <;> intro h hh
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hX0 : 0 ≤ precompId hle h :=
        @BoundedUniformContinuousFunction.precomp_monotone S (inducedUniformSpace P hP) S uY id
          (Filter.tendsto_id'.2 hle) _ _ hh
      change (@posPart S (inducedUniformSpace P hP) m.1) (precompId hle h) ≤ _
      rw [@posPart_apply_nonneg S (inducedUniformSpace P hP) m.1 _ hX0]
      refine csSup_le (@posPartSet_nonempty S (inducedUniformSpace P hP) m.1 _ hX0) ?_
      rintro _ ⟨f, hf0, hfh, rfl⟩
      obtain ⟨g, hg0, hgf, hlt⟩ := lemma_suffcond hP hP_sep hle hspike m f hf0 hε
      have hgh : g ≤ h := fun y ↦ (hgf y).trans (hfh y)
      have hle_pos : n.1 g ≤ @posPart S uY n.1 h := by
        rw [@posPart_apply_nonneg S uY n.1 h hh]
        exact le_csSup (@posPartSet_bddAbove S uY n.1 h) ⟨g, hg0, hgh, rfl⟩
      have hng_eq : n.1 g = m.1 (precompId hle g) := rfl
      linarith [(abs_lt.1 hlt).2]
    · rw [@posPart_apply_nonneg S uY n.1 h hh]
      refine csSup_le (@posPartSet_nonempty S uY n.1 h hh) ?_
      rintro _ ⟨g, hg0, hgh, rfl⟩
      have hX0 : 0 ≤ precompId hle h :=
        @BoundedUniformContinuousFunction.precomp_monotone S (inducedUniformSpace P hP) S uY id
          (Filter.tendsto_id'.2 hle) _ _ hh
      change _ ≤ (@posPart S (inducedUniformSpace P hP) m.1) (precompId hle h)
      rw [@posPart_apply_nonneg S (inducedUniformSpace P hP) m.1 _ hX0]
      exact le_csSup (@posPartSet_bddAbove S (inducedUniformSpace P hP) m.1 _)
        ⟨precompId hle g,
          @BoundedUniformContinuousFunction.precomp_monotone S (inducedUniformSpace P hP) S uY id
            (Filter.tendsto_id'.2 hle) _ _ hg0,
          @BoundedUniformContinuousFunction.precomp_monotone S (inducedUniformSpace P hP) S uY id
            (Filter.tendsto_id'.2 hle) _ _ hgh, rfl⟩
  refine ⟨Subtype.ext hpos_dual, Subtype.ext ?_⟩
  change dualMapId hle (@negPart S (inducedUniformSpace P hP) m.1) = @negPart S uY n.1
  rw [@negPart_def S (inducedUniformSpace P hP) m.1, @negPart_def S uY n.1,
    (dualMapId hle).map_sub, hpos_dual]; rfl

/-- Theorem 3.2 (`\ref{th:prep}`): injectivity, positive-cone $\mathsf{UEB}$ embedding, and
preservation of Riesz–Kantorovich parts $\mathfrak{m}^+$ and $\mathfrak{m}^-$. -/
theorem theorem_prep {S : Type*} {P : Set (S → S → ℝ)}
    (hP : ∀ Δ ∈ P, IsPseudometric Δ)
    (hP_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P, Δ x y ≠ 0)
    {uY : UniformSpace S} (hle : inducedUniformSpace P hP ≤ uY)
    (hspike : ∀ Δ ∈ P, ∀ z : S, @UniformContinuous S ℝ uY inferInstance (spikeFun Δ z)) :
    Function.Injective (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id
        (Filter.tendsto_id'.2 hle)) ∧
      @IsEmbedding (@PositiveUniformMeasure S (inducedUniformSpace P hP))
        (@PositiveUniformMeasure S uY)
        (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P hP))))
        (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S uY)))
        (@positiveUniformMeasureMap S S (inducedUniformSpace P hP) uY id
          (Filter.tendsto_id'.2 hle)) ∧
      ∀ m : @UniformMeasure S (inducedUniformSpace P hP),
        @UniformMeasure.map S S (inducedUniformSpace P hP) uY id (Filter.tendsto_id'.2 hle)
            ⟨@posPart S (inducedUniformSpace P hP) m.1,
              @posPart_mem_uniformMeasureSet S (inducedUniformSpace P hP) m.1 m.2⟩ =
          ⟨@posPart S uY (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id
              (Filter.tendsto_id'.2 hle) m).1,
            @posPart_mem_uniformMeasureSet S uY
              (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id
                (Filter.tendsto_id'.2 hle) m).1
              (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id
                (Filter.tendsto_id'.2 hle) m).2⟩ ∧
        @UniformMeasure.map S S (inducedUniformSpace P hP) uY id (Filter.tendsto_id'.2 hle)
            ⟨@negPart S (inducedUniformSpace P hP) m.1,
              @negPart_mem_uniformMeasureSet S (inducedUniformSpace P hP) m.1 m.2⟩ =
          ⟨@negPart S uY (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id
              (Filter.tendsto_id'.2 hle) m).1,
            @negPart_mem_uniformMeasureSet S uY
              (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id
                (Filter.tendsto_id'.2 hle) m).1
              (@UniformMeasure.map S S (inducedUniformSpace P hP) uY id
                (Filter.tendsto_id'.2 hle) m).2⟩ :=
  ⟨theorem_prep_injective hP hP_sep hle hspike,
    theorem_prep_isEmbedding_positive hP hP_sep hle hspike,
    theorem_prep_posPart_negPart hP hP_sep hle hspike⟩

end PrepTheorem

/-! ### General embedding theorem (`th:embedgen`, `eq:coinspec`) -/

section GeneralEmbeddingTheorem

private lemma umMapId_comp {S : Type*} {u₁ u₂ u₃ : UniformSpace S}
    (h₁₂ : u₁ ≤ u₂) (h₂₃ : u₂ ≤ u₃) (m : UmSpace S u₁) :
    umMapId h₂₃ (umMapId h₁₂ m) = umMapId (h₁₂.trans h₂₃) m :=
  Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl)

private lemma posUmMapId_comp {S : Type*} {u₁ u₂ u₃ : UniformSpace S}
    (h₁₂ : u₁ ≤ u₂) (h₂₃ : u₂ ≤ u₃) (m : PosUmSpace S u₁) :
    posUmMapId h₂₃ (posUmMapId h₁₂ m) = posUmMapId (h₁₂.trans h₂₃) m :=
  Subtype.ext (umMapId_comp h₁₂ h₂₃ m.1)

private lemma umMapId_injective_of_eq {S : Type*} {uX uX' uY : UniformSpace S}
    (heq : uX = uX') (hle : uX ≤ uY) (hle' : uX' ≤ uY)
    (hinj : Function.Injective (umMapId hle)) :
    Function.Injective (umMapId hle') := by
  subst heq
  exact hinj

private lemma posUmMapId_isEmbedding_of_eq {S : Type*} {uX uX' uY : UniformSpace S}
    (heq : uX = uX') (hle : uX ≤ uY) (hle' : uX' ≤ uY)
    (hemb : @IsEmbedding (PosUmSpace S uX) (PosUmSpace S uY)
      (uebPosTop S uX) (uebPosTop S uY) (posUmMapId hle)) :
    @IsEmbedding (PosUmSpace S uX') (PosUmSpace S uY)
      (uebPosTop S uX') (uebPosTop S uY) (posUmMapId hle') := by
  subst heq
  exact hemb

/-- Injectivity of all five natural pushforward mappings in Theorem 3.3 (`\ref{th:embedgen}`). -/
theorem theorem_embedgen_injective {S : Type*} {P₀ P₁ : Set (S → S → ℝ)}
    (hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ) (hP₁ : ∀ Δ ∈ P₁, IsPseudometric Δ)
    (hP₀_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₀, Δ x y ≠ 0)
    (hP₁_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₁, Δ x y ≠ 0)
    (hspike₀ : ∀ Δ ∈ P₀, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ z))
    (hspike₁ : ∀ Δ ∈ P₁, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₀ hP₀) inferInstance (spikeFun Δ z)) :
    Function.Injective (@UniformMeasure.map S S
        (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
        (inducedUniformSpace P₀ hP₀) id (Filter.tendsto_id'.2 inf_le_left)) ∧
      Function.Injective (@UniformMeasure.map S S
        (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
        (inducedUniformSpace P₁ hP₁) id (Filter.tendsto_id'.2 inf_le_right)) ∧
      Function.Injective (@UniformMeasure.map S S (inducedUniformSpace P₀ hP₀)
        (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
        (Filter.tendsto_id'.2 (le_sup_left :
          inducedUniformSpace P₀ hP₀ ≤
            inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∧
      Function.Injective (@UniformMeasure.map S S (inducedUniformSpace P₁ hP₁)
        (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
        (Filter.tendsto_id'.2 (le_sup_right :
          inducedUniformSpace P₁ hP₁ ≤
            inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∧
      Function.Injective (@UniformMeasure.map S S
        (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
        (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
        (Filter.tendsto_id'.2 (inf_le_sup :
          inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
            inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) := by
  have hP_union : ∀ Δ ∈ P₀ ∪ P₁, IsPseudometric Δ := fun Δ h ↦ h.elim (hP₀ Δ) (hP₁ Δ)
  have hP_union_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₀ ∪ P₁, Δ x y ≠ 0 := fun x y hne ↦ by
    obtain ⟨Δ, hΔ, hΔne⟩ := hP₀_sep x y hne
    exact ⟨Δ, Or.inl hΔ, hΔne⟩
  have hunion_eq : inducedUniformSpace (P₀ ∪ P₁) hP_union =
      inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ := inducedUniformSpace_union
  have h_vee_0 : Function.Injective (umMapId (inf_le_left :
      inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤ inducedUniformSpace P₀ hP₀)) :=
    umMapId_injective_of_eq hunion_eq (hunion_eq.trans_le inf_le_left) inf_le_left
      (theorem_prep_injective hP_union hP_union_sep (hunion_eq.trans_le inf_le_left)
        fun Δ hΔ z ↦ hΔ.elim
          (fun h0 ↦
            uniformContinuous_spikeFun (subset_uniformPseudometrics_inducedUniformSpace h0) z)
          (fun h1 ↦ hspike₁ Δ h1 z))
  have h_vee_1 : Function.Injective (umMapId (inf_le_right :
      inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤ inducedUniformSpace P₁ hP₁)) :=
    umMapId_injective_of_eq hunion_eq (hunion_eq.trans_le inf_le_right) inf_le_right
      (theorem_prep_injective hP_union hP_union_sep (hunion_eq.trans_le inf_le_right)
        fun Δ hΔ z ↦ hΔ.elim
          (fun h0 ↦ hspike₀ Δ h0 z)
          (fun h1 ↦
            uniformContinuous_spikeFun (subset_uniformPseudometrics_inducedUniformSpace h1) z))
  have h_0_wedge : Function.Injective (umMapId (le_sup_left :
      inducedUniformSpace P₀ hP₀ ≤ inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)) :=
    theorem_prep_injective hP₀ hP₀_sep le_sup_left fun Δ hΔ z ↦
      uniformContinuous_sup_dom.2
        ⟨uniformContinuous_spikeFun (subset_uniformPseudometrics_inducedUniformSpace hΔ) z,
          hspike₀ Δ hΔ z⟩
  have h_1_wedge : Function.Injective (umMapId (le_sup_right :
      inducedUniformSpace P₁ hP₁ ≤ inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)) :=
    theorem_prep_injective hP₁ hP₁_sep le_sup_right fun Δ hΔ z ↦
      uniformContinuous_sup_dom.2
        ⟨hspike₁ Δ hΔ z,
          uniformContinuous_spikeFun (subset_uniformPseudometrics_inducedUniformSpace hΔ) z⟩
  have h_vee_wedge : Function.Injective (umMapId (inf_le_sup :
      inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
        inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)) := by
    have hcomp : (umMapId (inf_le_sup :
        inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
          inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) : _ → _) =
        (umMapId (le_sup_left : inducedUniformSpace P₀ hP₀ ≤
          inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)) ∘
        (umMapId (inf_le_left : inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
          inducedUniformSpace P₀ hP₀)) :=
      funext fun m ↦ (umMapId_comp inf_le_left le_sup_left m).symm
    rw [hcomp]
    exact h_0_wedge.comp h_vee_0
  exact ⟨h_vee_0, h_vee_1, h_0_wedge, h_1_wedge, h_vee_wedge⟩

/-- Positive-cone $\mathsf{UEB}$ topological embeddings for all five natural pushforward mappings in
Theorem 3.3 (`\ref{th:embedgen}`). -/
theorem theorem_embedgen_isEmbedding_positive {S : Type*} {P₀ P₁ : Set (S → S → ℝ)}
    (hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ) (hP₁ : ∀ Δ ∈ P₁, IsPseudometric Δ)
    (hP₀_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₀, Δ x y ≠ 0)
    (hP₁_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₁, Δ x y ≠ 0)
    (hspike₀ : ∀ Δ ∈ P₀, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ z))
    (hspike₁ : ∀ Δ ∈ P₁, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₀ hP₀) inferInstance (spikeFun Δ z)) :
    @IsEmbedding
      (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
      (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀))))
      (@positiveUniformMeasureMap S S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
        (inducedUniformSpace P₀ hP₀) id (Filter.tendsto_id'.2 inf_le_left)) ∧
    @IsEmbedding
      (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
      (@PositiveUniformMeasure S (inducedUniformSpace P₁ hP₁))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace S (inducedUniformSpace P₁ hP₁))))
      (@positiveUniformMeasureMap S S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
        (inducedUniformSpace P₁ hP₁) id (Filter.tendsto_id'.2 inf_le_right)) ∧
    @IsEmbedding (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀))
      (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀))))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))))
      (@positiveUniformMeasureMap S S (inducedUniformSpace P₀ hP₀)
        (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
        (Filter.tendsto_id'.2 (le_sup_left : inducedUniformSpace P₀ hP₀ ≤
          inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∧
    @IsEmbedding (@PositiveUniformMeasure S (inducedUniformSpace P₁ hP₁))
      (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace S (inducedUniformSpace P₁ hP₁))))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))))
      (@positiveUniformMeasureMap S S (inducedUniformSpace P₁ hP₁)
        (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
        (Filter.tendsto_id'.2 (le_sup_right : inducedUniformSpace P₁ hP₁ ≤
          inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∧
    @IsEmbedding
      (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
      (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))))
      (@positiveUniformMeasureMap S S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
        (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
        (Filter.tendsto_id'.2 (inf_le_sup :
          inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
            inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) := by
  have hP_union : ∀ Δ ∈ P₀ ∪ P₁, IsPseudometric Δ := fun Δ h ↦ h.elim (hP₀ Δ) (hP₁ Δ)
  have hP_union_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₀ ∪ P₁, Δ x y ≠ 0 := fun x y hne ↦ by
    obtain ⟨Δ, hΔ, hΔne⟩ := hP₀_sep x y hne
    exact ⟨Δ, Or.inl hΔ, hΔne⟩
  have hunion_eq : inducedUniformSpace (P₀ ∪ P₁) hP_union =
      inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ := inducedUniformSpace_union
  have h_vee_0 :=
    posUmMapId_isEmbedding_of_eq hunion_eq (hunion_eq.trans_le inf_le_left) inf_le_left
      (theorem_prep_isEmbedding_positive hP_union hP_union_sep (hunion_eq.trans_le inf_le_left)
        fun Δ hΔ z ↦ hΔ.elim
          (fun h0 ↦
            uniformContinuous_spikeFun (subset_uniformPseudometrics_inducedUniformSpace h0) z)
          (fun h1 ↦ hspike₁ Δ h1 z))
  have h_vee_1 :=
    posUmMapId_isEmbedding_of_eq hunion_eq (hunion_eq.trans_le inf_le_right) inf_le_right
      (theorem_prep_isEmbedding_positive hP_union hP_union_sep (hunion_eq.trans_le inf_le_right)
        fun Δ hΔ z ↦ hΔ.elim
          (fun h0 ↦ hspike₀ Δ h0 z)
          (fun h1 ↦
            uniformContinuous_spikeFun (subset_uniformPseudometrics_inducedUniformSpace h1) z))
  have h_0_wedge :=
    theorem_prep_isEmbedding_positive hP₀ hP₀_sep le_sup_left fun Δ hΔ z ↦
      uniformContinuous_sup_dom.2
        ⟨uniformContinuous_spikeFun (subset_uniformPseudometrics_inducedUniformSpace hΔ) z,
          hspike₀ Δ hΔ z⟩
  have h_1_wedge :=
    theorem_prep_isEmbedding_positive hP₁ hP₁_sep le_sup_right fun Δ hΔ z ↦
      uniformContinuous_sup_dom.2
        ⟨hspike₁ Δ hΔ z,
          uniformContinuous_spikeFun (subset_uniformPseudometrics_inducedUniformSpace hΔ) z⟩
  have h_vee_wedge :
      @IsEmbedding
        (PosUmSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
        (PosUmSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
        (uebPosTop S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
        (uebPosTop S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
        (posUmMapId (inf_le_sup : inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
          inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)) := by
    have hcomp : (posUmMapId (inf_le_sup :
        inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
          inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) : _ → _) =
        (posUmMapId (le_sup_left : inducedUniformSpace P₀ hP₀ ≤
          inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)) ∘
        (posUmMapId (inf_le_left : inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
          inducedUniformSpace P₀ hP₀)) :=
      funext fun m ↦ (posUmMapId_comp inf_le_left le_sup_left m).symm
    rw [hcomp]
    let _ : TopologicalSpace
        (PosUmSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)) :=
      uebPosTop S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
    let _ : TopologicalSpace (PosUmSpace S (inducedUniformSpace P₀ hP₀)) :=
      uebPosTop S (inducedUniformSpace P₀ hP₀)
    let _ : TopologicalSpace
        (PosUmSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)) :=
      uebPosTop S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)
    exact h_0_wedge.comp h_vee_0
  exact ⟨h_vee_0, h_vee_1, h_0_wedge, h_1_wedge, h_vee_wedge⟩

private lemma clusterPt_dualMap_eq_of_tendsto_ueb {S : Type*} {uV uA : UniformSpace S}
    (hle : uV ≤ uA) {ι : Type*} {ℱ : Filter ι} {ν : ι → PosUmSpace S uV}
    {n : DualSpace S uV} (hn_cl : @ClusterPt (DualSpace S uV) (@weakUbTopologicalSpace S uV)
      n (Filter.map (fun i ↦ (ν i).1.1) ℱ))
    {mA : PosUmSpace S uA}
    (htend : Filter.Tendsto (fun i ↦ posUmMapId hle (ν i)) ℱ
      (@nhds (PosUmSpace S uA) (uebPosTop S uA) mA)) :
    dualMapId hle n = mA.1.1 := by
  have hcl : @ClusterPt (DualSpace S uA) (@weakUbTopologicalSpace S uA)
      (dualMapId hle n) (Filter.map (fun i ↦ dualMapId hle (ν i).1.1) ℱ) := by
    let _ : TopologicalSpace (DualSpace S uV) := @weakUbTopologicalSpace S uV
    let _ : TopologicalSpace (DualSpace S uA) := @weakUbTopologicalSpace S uA
    have hcont : Continuous (dualMapId hle) :=
      @continuous_ubDualMap_weakUb S S uV uA id (Filter.tendsto_id'.2 hle)
    have hcl0 := hn_cl.map hcont.continuousAt tendsto_map
    rwa [Filter.map_map] at hcl0
  have hlim : Filter.Tendsto (fun i ↦ dualMapId hle (ν i).1.1) ℱ
      (@nhds (DualSpace S uA) (@weakUbTopologicalSpace S uA) mA.1.1) := by
    let _ : TopologicalSpace (DualSpace S uA) := @uebTopologicalSpace S uA
    have hsub_ueb : Filter.Tendsto (fun i ↦ dualMapId hle (ν i).1.1) ℱ (𝓝 mA.1.1) :=
      ((continuous_subtype_val.comp continuous_subtype_val).tendsto mA).comp htend
    exact hsub_ueb.mono_right (nhds_mono (@uebTopologicalSpace_le_weakUbTopologicalSpace S uA))
  let _ : TopologicalSpace (DualSpace S uA) := @weakUbTopologicalSpace S uA
  have _ : T2Space (DualSpace S uA) := (@isEmbedding_toWeakDual S uA).t2Space
  exact @eq_of_nhds_neBot _ _ _ _ _ (hcl.mono hlim)

private structure UebBasisIdx (S : Type*) [UniformSpace S] where
  H : Set (BoundedUniformContinuousFunction S)
  ε : ℝ
  hH : IsUEB S H
  hε : 0 < ε

private instance instPreorderUebBasisIdx (S : Type*) [UniformSpace S] :
    Preorder (UebBasisIdx S) where
  le a b := a.H ⊆ b.H ∧ b.ε ≤ a.ε
  le_refl _ := ⟨Set.Subset.rfl, le_rfl⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

private instance instNonemptyUebBasisIdx (S : Type*) [UniformSpace S] :
    Nonempty (UebBasisIdx S) :=
  ⟨⟨{BoundedUniformContinuousFunction.one S}, 1, IsUEB.singleton_one, zero_lt_one⟩⟩

private instance instIsDirectedUebBasisIdx (S : Type*) [UniformSpace S] :
    IsDirected (UebBasisIdx S) (· ≤ ·) :=
  ⟨fun a b ↦ ⟨⟨a.H ∪ b.H, min a.ε b.ε, a.hH.union b.hH, lt_min a.hε b.hε⟩,
    ⟨Set.subset_union_left, min_le_left _ _⟩,
    ⟨Set.subset_union_right, min_le_right _ _⟩⟩⟩

private lemma tendsto_posUmMapId_of_isEmbedding {S : Type*} {uV uA uW : UniformSpace S}
    (hVA : uV ≤ uA) (hAW : uA ≤ uW) {ι : Type*} {ℱ : Filter ι} {ν : ι → PosUmSpace S uV}
    {mA : PosUmSpace S uA} {mW : PosUmSpace S uW}
    (hmA : posUmMapId hAW mA = mW)
    (hemb : @IsEmbedding (PosUmSpace S uA) (PosUmSpace S uW)
      (uebPosTop S uA) (uebPosTop S uW) (posUmMapId hAW))
    (htend : @Filter.Tendsto ι (PosUmSpace S uW) (fun i ↦ posUmMapId (hVA.trans hAW) (ν i))
      ℱ (@nhds _ (uebPosTop S uW) mW)) :
    @Filter.Tendsto ι (PosUmSpace S uA) (fun i ↦ posUmMapId hVA (ν i))
      ℱ (@nhds _ (uebPosTop S uA) mA) := by
  obtain ⟨⟨h_ind⟩, -⟩ := hemb
  rw [h_ind, @nhds_induced _ _ (uebPosTop S uW) (posUmMapId hAW), tendsto_comap_iff,
    Function.comp_def]
  have hcomp : (fun i ↦ posUmMapId hAW (posUmMapId hVA (ν i))) =
      fun i ↦ posUmMapId (hVA.trans hAW) (ν i) := funext fun i ↦ posUmMapId_comp hVA hAW (ν i)
  rw [hcomp, hmA]; exact htend

private lemma tendsto_posUmSpace_ueb_of_dist_lt {S : Type*} (uW : UniformSpace S)
    (mPos : PosUmSpace S uW) (μ : UebBasisIdx S → PosUmSpace S uW)
    (hμ : ∀ i : UebBasisIdx S, ∀ f ∈ i.H, dist ((μ i).1.1 f) (mPos.1.1 f) < i.ε) :
    @Filter.Tendsto (UebBasisIdx S) (PosUmSpace S uW) μ
      Filter.atTop (@nhds _ (uebPosTop S uW) mPos) := by
  obtain ⟨⟨h_coe_ind⟩, -⟩ :=
    UniformConvergenceCLM.isEmbedding_coeFn (RingHom.id ℝ) ℝ {H | @IsUEB S uW H}
  have hτ' : uebPosTop S uW = TopologicalSpace.induced
      (fun p : PosUmSpace S uW ↦
        UniformConvergenceCLM.ofFun (RingHom.id ℝ) ℝ {H | @IsUEB S uW H} p.1.1)
      inferInstance := by
    dsimp [uebPosTop, instTopologicalSpaceSubtype]
    rw [induced_compose, @uebTopologicalSpace_eq_induced S uW, induced_compose]; rfl
  rw [hτ', nhds_induced, tendsto_comap_iff, Function.comp_def, h_coe_ind, nhds_induced,
    tendsto_comap_iff, Function.comp_def, UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  intro H hH; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; rw [Filter.eventually_atTop]
  refine ⟨⟨H, ε, hH, hε⟩, fun i hi f hf ↦ ?_⟩
  change dist (mPos.1.1 f) ((μ i).1.1 f) < ε
  rw [dist_comm]
  exact (hμ i f (hi.1 hf)).trans_le hi.2

private lemma exists_inf_um_of_nonneg_compatible {S : Type*} (uV u₀ u₁ uW : UniformSpace S)
    (hV0 : uV ≤ u₀) (hV1 : uV ≤ u₁) (h0W : u₀ ≤ uW) (h1W : u₁ ≤ uW)
    {m : UmSpace S uW} (hm_nonneg : 0 ≤ m.1)
    {m₀ : UmSpace S u₀} (hm₀_nonneg : 0 ≤ m₀.1)
    {m₁ : UmSpace S u₁} (hm₁_nonneg : 0 ≤ m₁.1)
    (hm₀ : umMapId h0W m₀ = m) (hm₁ : umMapId h1W m₁ = m)
    (hemb_0w : @IsEmbedding (PosUmSpace S u₀) (PosUmSpace S uW)
      (uebPosTop S u₀) (uebPosTop S uW) (posUmMapId h0W))
    (hemb_1w : @IsEmbedding (PosUmSpace S u₁) (PosUmSpace S uW)
      (uebPosTop S u₁) (uebPosTop S uW) (posUmMapId h1W))
    (h_inf : ∀ {n : DualSpace S uV}, 0 ≤ n →
      dualMapId hV0 n ∈ @uniformMeasureSet S u₀ →
      dualMapId hV1 n ∈ @uniformMeasureSet S u₁ → n ∈ @uniformMeasureSet S uV) :
    m ∈ Set.range (umMapId (hV0.trans h0W)) := by
  let mPos : PosUmSpace S uW := ⟨m, hm_nonneg⟩
  let m₀Pos : PosUmSpace S u₀ := ⟨m₀, hm₀_nonneg⟩
  let m₁Pos : PosUmSpace S u₁ := ⟨m₁, hm₁_nonneg⟩
  let oneW := @BoundedUniformContinuousFunction.one S uW
  have happrox : ∀ i : UebBasisIdx S, ∃ (s : Finset S) (w : S → ℝ), (∀ x ∈ s, 0 ≤ w x) ∧
      ∀ f ∈ i.H ∪ {oneW},
        dist ((∑ x ∈ s, w x • @pointMass S uW x) f) (m.1 f) < min i.ε 1 := by
    intro i
    obtain ⟨μ, ⟨s, w, hw, rfl⟩, hμ⟩ :=
      dense_positiveMolecularSet mPos (i.hH.union (@IsUEB.singleton_one S uW))
        (lt_min i.hε zero_lt_one)
    exact ⟨s, w, hw, hμ⟩
  choose s w hw hμ using happrox
  have hmol_le_um : @molecularSubmodule S uV ≤ @uniformMeasureSubmodule S uV := by
    let _ : TopologicalSpace (DualSpace S uV) := @uebTopologicalSpace S uV
    have _ := @continuousAdd_ueb S uV
    have _ : ContinuousConstSMul ℝ (DualSpace S uV) :=
      ⟨fun c ↦ (@continuousSMul_ueb S uV).continuous_smul.comp
        (continuous_const.prodMk continuous_id)⟩
    exact Submodule.le_topologicalClosure _
  let ν : UebBasisIdx S → PosUmSpace S uV := fun i ↦
    ⟨⟨∑ x ∈ s i, w i x • @pointMass S uV x,
      hmol_le_um (@positiveMolecularSet_subset_molecularSubmodule S uV _ ⟨s i, w i, hw i, rfl⟩)⟩,
      @positiveMolecularSet_nonneg S uV _ ⟨s i, w i, hw i, rfl⟩⟩
  have hν_map : ∀ i : UebBasisIdx S,
      (posUmMapId (hV0.trans h0W) (ν i)).1.1 = ∑ x ∈ s i, w i x • @pointMass S uW x := by
    intro i
    change dualMapId (hV0.trans h0W) (∑ x ∈ s i, w i x • @pointMass S uV x) = _
    rw [map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [map_smul]
    exact congr_arg (w i x • ·)
      (@ubDualMap_pointMass S S uV uW id (Filter.tendsto_id'.2 (hV0.trans h0W)) x)
  have htend_wedge := tendsto_posUmSpace_ueb_of_dist_lt uW mPos
    (fun i ↦ posUmMapId (hV0.trans h0W) (ν i)) fun i f hf ↦ by
    rw [hν_map i]; exact (hμ i f (Or.inl hf)).trans_le (min_le_left _ _)
  have htend_0 := tendsto_posUmMapId_of_isEmbedding hV0 h0W
    (Subtype.ext hm₀ : posUmMapId h0W m₀Pos = mPos) hemb_0w htend_wedge
  have htend_1 := tendsto_posUmMapId_of_isEmbedding hV1 h1W
    (Subtype.ext hm₁ : posUmMapId h1W m₁Pos = mPos) hemb_1w
    (by convert htend_wedge)
  let r : ℝ := m.1 oneW + 1
  let B : Set (DualSpace S uV) := {n | 0 ≤ n ∧ ‖n‖ ≤ r}
  have hν_mem_B : ∀ i : UebBasisIdx S, (ν i).1.1 ∈ B := by
    intro i; refine ⟨(ν i).2, ?_⟩; rw [@norm_eq_apply_one_of_nonneg S uV _ (ν i).2]
    have h1_eq : (ν i).1.1 (@BoundedUniformContinuousFunction.one S uV) =
        (posUmMapId (hV0.trans h0W) (ν i)).1.1 oneW := by
      have hpre1 : precompId (hV0.trans h0W) oneW =
          @BoundedUniformContinuousFunction.one S uV :=
        @BoundedUniformContinuousFunction.precomp_one S uV S uW id
          (Filter.tendsto_id'.2 (hV0.trans h0W))
      rw [← hpre1]; rfl
    rw [h1_eq, hν_map i]
    have h1_dist := hμ i oneW (Or.inr rfl); rw [Real.dist_eq, abs_lt] at h1_dist
    linarith [min_le_right i.ε (1 : ℝ)]
  let ℱ : Filter (DualSpace S uV) := Filter.map (fun i : UebBasisIdx S ↦ (ν i).1.1) Filter.atTop
  have hB_mem : B ∈ ℱ := Filter.mem_map.2 (Filter.Eventually.of_forall hν_mem_B)
  obtain ⟨n, hnB, hn_cl⟩ := by
    let _ : TopologicalSpace (DualSpace S uV) := @weakUbTopologicalSpace S uV
    have _ : ℱ.NeBot := Filter.map_neBot
    exact (@isCompact_nonneg_norm_le_weakUb S uV r).exists_clusterPt
      (Filter.le_principal_iff.2 hB_mem)
  have h_img0 := clusterPt_dualMap_eq_of_tendsto_ueb hV0 hn_cl htend_0
  have h_img1 := clusterPt_dualMap_eq_of_tendsto_ueb hV1 hn_cl htend_1
  have hn_um : n ∈ @uniformMeasureSet S uV := h_inf hnB.1 (h_img0 ▸ m₀.2) (h_img1 ▸ m₁.2)
  refine ⟨⟨n, hn_um⟩, ?_⟩
  rw [← umMapId_comp hV0 h0W ⟨n, hn_um⟩]
  have hmap0 : umMapId hV0 ⟨n, hn_um⟩ = m₀ := Subtype.ext h_img0; rw [hmap0, hm₀]

private lemma posPart_eq_self_of_nonneg {S : Type*} (u : UniformSpace S)
    {m : DualSpace S u} (hm : 0 ≤ m) : @posPart S u m = m := by
  apply le_antisymm <;> rw [ubDual_le_def] <;> intro f hf
  · rw [@posPart_apply_nonneg S u m f hf]
    refine csSup_le (@posPartSet_nonempty S u m f hf) ?_
    rintro _ ⟨g, -, hgf, rfl⟩
    have := hm (f - g) (sub_nonneg.2 hgf)
    change (0 : ℝ) ≤ m (f - g) at this; rw [m.map_sub, sub_nonneg] at this; exact this
  · rw [@posPart_apply_nonneg S u m f hf]
    exact le_csSup (@posPartSet_bddAbove S u m f) ⟨f, hf, le_rfl, rfl⟩

private lemma nonneg_of_umMapId_posPart_eq {S : Type*} {uA uW : UniformSpace S}
    (hAW : uA ≤ uW) (hinj : Function.Injective (umMapId hAW))
    {mA : UmSpace S uA} {m : UmSpace S uW}
    (hmA : umMapId hAW mA = m) (hpos_m : @posPart S uW m.1 = m.1)
    (hposA : umMapId hAW ⟨@posPart S uA mA.1, @posPart_mem_uniformMeasureSet S uA mA.1 mA.2⟩ =
      ⟨@posPart S uW (umMapId hAW mA).1,
        @posPart_mem_uniformMeasureSet S uW (umMapId hAW mA).1 (umMapId hAW mA).2⟩) :
    0 ≤ mA.1 := by
  have hmA_eq : ⟨@posPart S uA mA.1, @posPart_mem_uniformMeasureSet S uA mA.1 mA.2⟩ = mA := by
    apply hinj; rw [hposA]; ext f; rw [hmA]; exact DFunLike.congr_fun hpos_m f
  rw [← hmA_eq]; exact @posPart_nonneg S uA mA.1

private lemma range_inf_to_sup_of_nonneg {S : Type*} {P₀ P₁ : Set (S → S → ℝ)}
    (hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ) (hP₁ : ∀ Δ ∈ P₁, IsPseudometric Δ)
    (hP₀_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₀, Δ x y ≠ 0)
    (hP₁_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₁, Δ x y ≠ 0)
    (hspike₀ : ∀ Δ ∈ P₀, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ z))
    (hspike₁ : ∀ Δ ∈ P₁, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₀ hP₀) inferInstance (spikeFun Δ z))
    {m : UmSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)}
    (hm_nonneg : 0 ≤ m.1)
    {m₀ : UmSpace S (inducedUniformSpace P₀ hP₀)}
    {m₁ : UmSpace S (inducedUniformSpace P₁ hP₁)}
    (hm₀ : umMapId (le_sup_left : inducedUniformSpace P₀ hP₀ ≤
      inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) m₀ = m)
    (hm₁ : umMapId (le_sup_right : inducedUniformSpace P₁ hP₁ ≤
      inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) m₁ = m) :
    m ∈ Set.range (umMapId (inf_le_sup :
      inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
        inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)) := by
  have hsp0 : ∀ Δ ∈ P₀, ∀ z : S, @UniformContinuous S ℝ
      (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ z) :=
    fun Δ hΔ z ↦ uniformContinuous_sup_dom.2
      ⟨uniformContinuous_spikeFun (subset_uniformPseudometrics_inducedUniformSpace hΔ) z,
        hspike₀ Δ hΔ z⟩
  have hsp1 : ∀ Δ ∈ P₁, ∀ z : S, @UniformContinuous S ℝ
      (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ z) :=
    fun Δ hΔ z ↦ uniformContinuous_sup_dom.2
      ⟨hspike₁ Δ hΔ z,
        uniformContinuous_spikeFun (subset_uniformPseudometrics_inducedUniformSpace hΔ) z⟩
  have hpos_m :=
    posPart_eq_self_of_nonneg (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) hm_nonneg
  have hm₀_nonneg := nonneg_of_umMapId_posPart_eq le_sup_left
    (theorem_prep_injective hP₀ hP₀_sep le_sup_left hsp0) hm₀ hpos_m
    (theorem_prep_posPart_negPart hP₀ hP₀_sep le_sup_left hsp0 m₀).1
  have hm₁_nonneg := nonneg_of_umMapId_posPart_eq le_sup_right
    (theorem_prep_injective hP₁ hP₁_sep le_sup_right hsp1) hm₁ hpos_m
    (theorem_prep_posPart_negPart hP₁ hP₁_sep le_sup_right hsp1 m₁).1
  exact exists_inf_um_of_nonneg_compatible
    (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
    (inducedUniformSpace P₀ hP₀) (inducedUniformSpace P₁ hP₁)
    (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) inf_le_left inf_le_right
    le_sup_left le_sup_right hm_nonneg hm₀_nonneg hm₁_nonneg hm₀ hm₁
    (theorem_prep_isEmbedding_positive hP₀ hP₀_sep le_sup_left hsp0)
    (theorem_prep_isEmbedding_positive hP₁ hP₁_sep le_sup_right hsp1)
    (fun hn0 h0 h1 ↦ mem_uniformMeasureSet_inf_of_restrictions hn0 h0 h1)

/-- Intersection identity (`\ref{eq:coinspec}`) of Theorem 3.3 (`\ref{th:embedgen}`):
$\overline{\iota_{\vee\wedge}}(\mathfrak{M}_u(X_\vee)) =
 \overline{\iota_{0\wedge}}(\mathfrak{M}_u(X_0)) \cap
 \overline{\iota_{1\wedge}}(\mathfrak{M}_u(X_1))$. -/
theorem theorem_embedgen_range_inter {S : Type*} {P₀ P₁ : Set (S → S → ℝ)}
    (hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ) (hP₁ : ∀ Δ ∈ P₁, IsPseudometric Δ)
    (hP₀_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₀, Δ x y ≠ 0)
    (hP₁_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₁, Δ x y ≠ 0)
    (hspike₀ : ∀ Δ ∈ P₀, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ z))
    (hspike₁ : ∀ Δ ∈ P₁, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₀ hP₀) inferInstance (spikeFun Δ z)) :
    Set.range (@UniformMeasure.map S S
        (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
        (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
        (Filter.tendsto_id'.2 (inf_le_sup :
          inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
            inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) =
      Set.range (@UniformMeasure.map S S (inducedUniformSpace P₀ hP₀)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (le_sup_left :
            inducedUniformSpace P₀ hP₀ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∩
        Set.range (@UniformMeasure.map S S (inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (le_sup_right :
            inducedUniformSpace P₁ hP₁ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) := by
  ext m; refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨umMapId inf_le_left n, umMapId_comp inf_le_left le_sup_left n⟩,
      ⟨umMapId inf_le_right n, umMapId_comp inf_le_right le_sup_right n⟩⟩
  · rintro ⟨⟨m₀, hm₀⟩, ⟨m₁, hm₁⟩⟩
    let u₀ := inducedUniformSpace P₀ hP₀; let u₁ := inducedUniformSpace P₁ hP₁; let uW := u₀ ⊔ u₁
    have hprep0 := theorem_prep_posPart_negPart hP₀ hP₀_sep (le_sup_left : u₀ ≤ uW)
      (fun Δ hΔ z ↦ (@uniformContinuous_sup_dom S ℝ u₀ u₁ inferInstance (spikeFun Δ z)).2
        ⟨uniformContinuous_spikeFun (subset_uniformPseudometrics_inducedUniformSpace hΔ) z,
          hspike₀ Δ hΔ z⟩) m₀
    have hprep1 := theorem_prep_posPart_negPart hP₁ hP₁_sep (le_sup_right : u₁ ≤ uW)
      (fun Δ hΔ z ↦ (@uniformContinuous_sup_dom S ℝ u₀ u₁ inferInstance (spikeFun Δ z)).2
        ⟨hspike₁ Δ hΔ z,
          uniformContinuous_spikeFun (subset_uniformPseudometrics_inducedUniformSpace hΔ) z⟩) m₁
    let mPos : UmSpace S uW := ⟨@posPart S uW m.1, @posPart_mem_uniformMeasureSet S uW m.1 m.2⟩
    let mNeg : UmSpace S uW := ⟨@negPart S uW m.1, @negPart_mem_uniformMeasureSet S uW m.1 m.2⟩
    have hm₀_pos : umMapId (le_sup_left : u₀ ≤ uW)
        ⟨@posPart S u₀ m₀.1, @posPart_mem_uniformMeasureSet S u₀ m₀.1 m₀.2⟩ = mPos := by
      rw [hprep0.1]; exact Subtype.ext (by rw [hm₀])
    have hm₁_pos : umMapId (le_sup_right : u₁ ≤ uW)
        ⟨@posPart S u₁ m₁.1, @posPart_mem_uniformMeasureSet S u₁ m₁.1 m₁.2⟩ = mPos := by
      rw [hprep1.1]; exact Subtype.ext (by rw [hm₁])
    have hm₀_neg : umMapId (le_sup_left : u₀ ≤ uW)
        ⟨@negPart S u₀ m₀.1, @negPart_mem_uniformMeasureSet S u₀ m₀.1 m₀.2⟩ = mNeg := by
      rw [hprep0.2]; exact Subtype.ext (by rw [hm₀])
    have hm₁_neg : umMapId (le_sup_right : u₁ ≤ uW)
        ⟨@negPart S u₁ m₁.1, @negPart_mem_uniformMeasureSet S u₁ m₁.1 m₁.2⟩ = mNeg := by
      rw [hprep1.2]; exact Subtype.ext (by rw [hm₁])
    obtain ⟨n₀, hn₀⟩ := range_inf_to_sup_of_nonneg hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁
      (@posPart_nonneg S uW m.1) hm₀_pos hm₁_pos
    obtain ⟨n₁, hn₁⟩ := range_inf_to_sup_of_nonneg hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁
      (@negPart_nonneg S uW m.1) hm₀_neg hm₁_neg
    refine ⟨n₀ - n₁, ?_⟩; rw [map_sub, hn₀, hn₁]; exact Subtype.ext (@posPart_sub_negPart S uW m.1)

/-- Theorem 3.3 (`\ref{th:embedgen}`): general embedding theorem for uniform measures on
$X_\vee = X_0 \vee X_1$, $X_0$, $X_1$, and $X_\wedge = X_0 \wedge X_1$. -/
theorem theorem_embedgen {S : Type*} {P₀ P₁ : Set (S → S → ℝ)}
    (hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ) (hP₁ : ∀ Δ ∈ P₁, IsPseudometric Δ)
    (hP₀_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₀, Δ x y ≠ 0)
    (hP₁_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₁, Δ x y ≠ 0)
    (hspike₀ : ∀ Δ ∈ P₀, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ z))
    (hspike₁ : ∀ Δ ∈ P₁, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₀ hP₀) inferInstance (spikeFun Δ z)) :
    (Function.Injective (@UniformMeasure.map S S
          (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₀ hP₀) id (Filter.tendsto_id'.2 inf_le_left)) ∧
        Function.Injective (@UniformMeasure.map S S
          (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₁ hP₁) id (Filter.tendsto_id'.2 inf_le_right)) ∧
        Function.Injective (@UniformMeasure.map S S (inducedUniformSpace P₀ hP₀)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (le_sup_left : inducedUniformSpace P₀ hP₀ ≤
            inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∧
        Function.Injective (@UniformMeasure.map S S (inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (le_sup_right : inducedUniformSpace P₁ hP₁ ≤
            inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∧
        Function.Injective (@UniformMeasure.map S S
          (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (inf_le_sup :
            inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)))) ∧
      (@IsEmbedding
          (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
          (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀))))
          (@positiveUniformMeasureMap S S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
            (inducedUniformSpace P₀ hP₀) id (Filter.tendsto_id'.2 inf_le_left)) ∧
        @IsEmbedding
          (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
          (@PositiveUniformMeasure S (inducedUniformSpace P₁ hP₁))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace S (inducedUniformSpace P₁ hP₁))))
          (@positiveUniformMeasureMap S S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
            (inducedUniformSpace P₁ hP₁) id (Filter.tendsto_id'.2 inf_le_right)) ∧
        @IsEmbedding (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀))
          (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀))))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))))
          (@positiveUniformMeasureMap S S (inducedUniformSpace P₀ hP₀)
            (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
            (Filter.tendsto_id'.2 (le_sup_left : inducedUniformSpace P₀ hP₀ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∧
        @IsEmbedding (@PositiveUniformMeasure S (inducedUniformSpace P₁ hP₁))
          (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace S (inducedUniformSpace P₁ hP₁))))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))))
          (@positiveUniformMeasureMap S S (inducedUniformSpace P₁ hP₁)
            (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
            (Filter.tendsto_id'.2 (le_sup_right : inducedUniformSpace P₁ hP₁ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∧
        @IsEmbedding
          (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
          (@PositiveUniformMeasure S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))))
          (@positiveUniformMeasureMap S S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
            (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
            (Filter.tendsto_id'.2 (inf_le_sup :
              inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
                inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)))) ∧
      Set.range (@UniformMeasure.map S S
          (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (inf_le_sup :
            inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) =
        Set.range (@UniformMeasure.map S S (inducedUniformSpace P₀ hP₀)
            (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
            (Filter.tendsto_id'.2 (le_sup_left : inducedUniformSpace P₀ hP₀ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∩
          Set.range (@UniformMeasure.map S S (inducedUniformSpace P₁ hP₁)
            (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
            (Filter.tendsto_id'.2 (le_sup_right : inducedUniformSpace P₁ hP₁ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) :=
  ⟨theorem_embedgen_injective hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁,
    theorem_embedgen_isEmbedding_positive hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁,
    theorem_embedgen_range_inter hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁⟩

end GeneralEmbeddingTheorem

end Papers.arxiv_2207_01956

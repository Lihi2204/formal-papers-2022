module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Aguyar Brix, Pete Gautam, "On strong
   shift equivalence for row-finite graphs and C*-algebras", arXiv:2212.05481,
   https://arxiv.org/abs/2212.05481, DOI: https://doi.org/10.2140/involve.2024.17.293. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05481.SSEMorita

/-!
# Weight-Preserving Bijections and Weighted Gauge Actions under Strong Shift Equivalence

Formalizes the second half of Section 3 (`\label{sec:sse}`, lines 335–406) of
`main.tex` (`arXiv:2212.05481`):

1. **Weight-preserving bijections (`IsWeightPreservingLeft`, `IsWeightPreservingRight`,
   `IsWeightPreserving`)** (Definition 3.4): compatibility of
   edge functions $f : E_1^1 \to \mathbb{Z}$, $g : E_2^1 \to \mathbb{Z}$, and
   $h : E_3^1 \to \mathbb{Z}$ with the length-2 path bijections $\theta_1$ and $\theta_2$.
2. **Characterization via weighted gauge action intertwining** (Lemma 3.5): $(\theta_1,
\theta_2)$ are weight-preserving
   if and only if $\pi_1 \circ \gamma_z^{E_1, f} = \gamma_z^{E_3, h} \circ \pi_1$ and
   $\pi_2 \circ \gamma_z^{E_2, g} = \gamma_z^{E_3, h} \circ \pi_2$ for all $z \in \mathbb{T}$,
   inducing Morita equivalence of the weighted triples
   $(C^*(E_1), \gamma^{E_1, f}, \mathcal{D}(E_1))$ and
   $(C^*(E_2), \gamma^{E_2, g}, \mathcal{D}(E_2))$.
3. **One-sided weight construction** (Remark 3.6): defining
   $g(\overline{e}) = h(\theta_2(\overline{e}))$ automatically makes $\theta_2$ weight-preserving.
4. **Constructing $g$ and $h$ from bijections onto $E_{12}^1$ or $E_{21}^1$** (Propositions 3.7 and
   3.8, `\label{prp:weight-preserving-with-bijection-E21}` and
   `\label{prp:weight-preserving-with-bijection-E12}`).

## Main declarations

- `IsWeightPreservingLeft`, `isWeightPreservingLeft_def`, `IsWeightPreservingRight`,
  `isWeightPreservingRight_def`, `IsWeightPreserving`, `isWeightPreserving_def`: Definition 3.4.
- `sseRightEquiv`, `coe_sseRightEquiv_p`, `coe_sseRightEquiv_s`, `sseRightEquiv_diagonal`:
  canonical right-hand SSE corner equivalence $\pi_2 : C^*(E_2) \simeq_{\star} P_2 C^*(E_3) P_2$.
- `isWeightPreserving_iff_gaugeAction`, `IsWeightPreserving.areTripleMoritaEquivalent`:
  Lemma 3.5 and triple Morita equivalence for weighted gauge actions.
- `isWeightPreservingRight_of_comp`: Remark 3.6.
- `exists_weightPreserving_of_bijection_second`,
  `areTripleMoritaEquivalent_weighted_of_bijection_second`: Proposition 3.7.
- `exists_weightPreserving_of_bijection_first`,
  `areTripleMoritaEquivalent_weighted_of_bijection_first`: Proposition 3.8.

## Source correspondence

- `main.tex` (`arXiv:2212.05481`):
  - Definition 3.4 (`\label{def:weight-preserving}`, lines 337–340): `IsWeightPreservingLeft`,
    `IsWeightPreservingRight`, `IsWeightPreserving`.
  - Lemma 3.5 (`\label{prp:weight-preserving-iff-gauge-action}`, lines 342–361):
    `isWeightPreserving_iff_gaugeAction`, `IsWeightPreserving.areTripleMoritaEquivalent`.
  - Remark 3.6 (`\label{rmk:only-E3-weight}`, lines 363–365): `isWeightPreservingRight_of_comp`.
  - Proposition 3.7 (`\label{prp:weight-preserving-with-bijection-E21}`, lines 370–391):
    `exists_weightPreserving_of_bijection_second`,
    `areTripleMoritaEquivalent_weighted_of_bijection_second`.
  - Proposition 3.8 (`\label{prp:weight-preserving-with-bijection-E12}`, lines 393–406):
    `exists_weightPreserving_of_bijection_first`,
    `areTripleMoritaEquivalent_weighted_of_bijection_first`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_05481

open DirectedGraph CStarAlgebra
open scoped CStarAlgebra ComplexOrder ComplexStarModule MultiplierAlgebra

universe u

/-! ### 1. Definition 3.4: Weight-Preserving Bijections -/

section WeightPreservingDefs

variable {E₁ E₂ E₃ : DirectedGraph.{u}} {vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex}

/-- Left bijection $\theta_1 : E_1^1 \simeq E_3^2(E_1^0, E_1^0)$ is *weight-preserving* with
respect to edge functions $f : E_1^1 \to \mathbb{Z}$ and $h : E_3^1 \to \mathbb{Z}$ if
$h(\theta_1(e)) = f(e)$ for all $e \in E_1^1$. -/
def IsWeightPreservingLeft
    (θ₁ : E₁.Edge ≃
      LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inl)) (Set.range (vEquiv ∘ Sum.inl)))
    (f : E₁.Edge → ℤ) (h : E₃.Edge → ℤ) : Prop :=
  ∀ e : E₁.Edge, (θ₁ e).1.weight h = f e

/-- Definitional unfolding of `IsWeightPreservingLeft`. -/
theorem isWeightPreservingLeft_def
    (θ₁ : E₁.Edge ≃
      LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inl)) (Set.range (vEquiv ∘ Sum.inl)))
    (f : E₁.Edge → ℤ) (h : E₃.Edge → ℤ) :
    IsWeightPreservingLeft θ₁ f h ↔ ∀ e : E₁.Edge, (θ₁ e).1.weight h = f e :=
  Iff.rfl

/-- Right bijection $\theta_2 : E_2^1 \simeq E_3^2(E_2^0, E_2^0)$ is *weight-preserving* with
respect to edge functions $g : E_2^1 \to \mathbb{Z}$ and $h : E_3^1 \to \mathbb{Z}$ if
$h(\theta_2(\overline{e})) = g(\overline{e})$ for all $\overline{e} \in E_2^1$. -/
def IsWeightPreservingRight
    (θ₂ : E₂.Edge ≃
      LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inr)) (Set.range (vEquiv ∘ Sum.inr)))
    (g : E₂.Edge → ℤ) (h : E₃.Edge → ℤ) : Prop :=
  ∀ e : E₂.Edge, (θ₂ e).1.weight h = g e

/-- Definitional unfolding of `IsWeightPreservingRight`. -/
theorem isWeightPreservingRight_def
    (θ₂ : E₂.Edge ≃
      LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inr)) (Set.range (vEquiv ∘ Sum.inr)))
    (g : E₂.Edge → ℤ) (h : E₃.Edge → ℤ) :
    IsWeightPreservingRight θ₂ g h ↔ ∀ e : E₂.Edge, (θ₂ e).1.weight h = g e :=
  Iff.rfl

/-- Both $\theta_1$ and $\theta_2$ are *weight-preserving* with respect to $f, g, h$. -/
def IsWeightPreserving
    (θ₁ : E₁.Edge ≃
      LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inl)) (Set.range (vEquiv ∘ Sum.inl)))
    (θ₂ : E₂.Edge ≃
      LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inr)) (Set.range (vEquiv ∘ Sum.inr)))
    (f : E₁.Edge → ℤ) (g : E₂.Edge → ℤ) (h : E₃.Edge → ℤ) : Prop :=
  IsWeightPreservingLeft θ₁ f h ∧ IsWeightPreservingRight θ₂ g h

/-- Definitional unfolding of `IsWeightPreserving`. -/
theorem isWeightPreserving_def
    (θ₁ : E₁.Edge ≃
      LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inl)) (Set.range (vEquiv ∘ Sum.inl)))
    (θ₂ : E₂.Edge ≃
      LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inr)) (Set.range (vEquiv ∘ Sum.inr)))
    (f : E₁.Edge → ℤ) (g : E₂.Edge → ℤ) (h : E₃.Edge → ℤ) :
    IsWeightPreserving θ₁ θ₂ f g h ↔
      IsWeightPreservingLeft θ₁ f h ∧ IsWeightPreservingRight θ₂ g h :=
  Iff.rfl

end WeightPreservingDefs

/-! ### 2. Canonical Right-Hand SSE Corner Equivalence $\pi_2$ -/

section RightCornerEquiv

variable {E₁ E₂ E₃ : DirectedGraph.{u}}
  (hE₂ : E₂.IsRowFinite) (hE₃ : E₃.IsRowFinite)
  (vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex)
  (hbip : ∀ e : E₃.Edge,
    (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
      E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
    (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
      E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
  (θ₂ : E₂.Edge ≃
    LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inr)) (Set.range (vEquiv ∘ Sum.inr)))
  (hθ₂ : ∀ e : E₂.Edge,
    (θ₂ e).1.source = vEquiv (.inr (E₂.source e)) ∧
    (θ₂ e).1.range = vEquiv (.inr (E₂.range e)))
  (hsrc : ∀ v : E₃.Vertex, E₃.IsSource v →
    ∃ η : E₃.Edge, E₃.outEdges v = {η} ∧ E₃.inEdges (E₃.range η) = {η})

/-- Swap the two sides of a bipartite vertex equivalence $E_1^0 \oplus E_2^0 \simeq E_3^0$
to obtain $E_2^0 \oplus E_1^0 \simeq E_3^0$. -/
def sseSwapEquiv (vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex) :
    E₂.Vertex ⊕ E₁.Vertex ≃ E₃.Vertex :=
  (Equiv.sumComm E₂.Vertex E₁.Vertex).trans vEquiv

lemma range_sseSwapEquiv_inl (vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex) :
    Set.range (sseSwapEquiv vEquiv ∘ Sum.inl) = Set.range (vEquiv ∘ Sum.inr) := by
  ext x; simp [sseSwapEquiv]

lemma range_sseSwapEquiv_inr (vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex) :
    Set.range (sseSwapEquiv vEquiv ∘ Sum.inr) = Set.range (vEquiv ∘ Sum.inl) := by
  ext x; simp [sseSwapEquiv]

lemma sseSwap_bip
    (vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex)
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    (e : E₃.Edge) :
    (E₃.source e ∈ Set.range (sseSwapEquiv vEquiv ∘ Sum.inl) ∧
      E₃.range e ∈ Set.range (sseSwapEquiv vEquiv ∘ Sum.inr)) ∨
    (E₃.source e ∈ Set.range (sseSwapEquiv vEquiv ∘ Sum.inr) ∧
      E₃.range e ∈ Set.range (sseSwapEquiv vEquiv ∘ Sum.inl)) := by
  rw [range_sseSwapEquiv_inl, range_sseSwapEquiv_inr]
  exact (hbip e).symm

/-- Reindex a length-2 path bijection $\theta_2$ along `sseSwapEquiv vEquiv`. -/
def sseSwapTheta
    (vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex)
    (θ₂ : E₂.Edge ≃
      LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inr)) (Set.range (vEquiv ∘ Sum.inr))) :
    E₂.Edge ≃
      LengthTwoPath E₃ (Set.range (sseSwapEquiv vEquiv ∘ Sum.inl))
        (Set.range (sseSwapEquiv vEquiv ∘ Sum.inl)) :=
  θ₂.trans
    { toFun := fun p ↦ ⟨p.1, p.2.1,
        by rw [range_sseSwapEquiv_inl]; exact p.2.2.1,
        by rw [range_sseSwapEquiv_inl]; exact p.2.2.2⟩
      invFun := fun p ↦ ⟨p.1, p.2.1,
        by rw [← range_sseSwapEquiv_inl]; exact p.2.2.1,
        by rw [← range_sseSwapEquiv_inl]; exact p.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Canonical $*$-isomorphism $\pi_2 : C^*(E_2) \simeq_{\star} P_2 C^*(E_3) P_2$ induced by
$\overline{s}_{\overline{e}} \mapsto u_{\theta_2(\overline{e})}$ and
$\overline{p}_v \mapsto r_v$. -/
noncomputable def sseRightEquiv :
    E₂.CStarAlgebra ≃⋆ₐ[ℂ]
      (E₃.isStarProjection_vertexProj hE₃ (Set.range (vEquiv ∘ Sum.inr))).multiplierCorner :=
  let π₂₀ := sseLeftEquiv hE₂ hE₃ (sseSwapEquiv vEquiv) (sseSwap_bip vEquiv hbip)
    (sseSwapTheta vEquiv θ₂) (fun e ↦ hθ₂ e) hsrc
  { toFun := fun a ↦ ⟨(π₂₀ a).1, by rw [← range_sseSwapEquiv_inl vEquiv]; exact (π₂₀ a).2⟩
    invFun := fun b ↦ π₂₀.symm ⟨b.1, by rw [range_sseSwapEquiv_inl vEquiv]; exact b.2⟩
    left_inv := fun a ↦ π₂₀.symm_apply_apply a
    right_inv := fun b ↦ Subtype.ext (congrArg Subtype.val (π₂₀.apply_symm_apply _))
    map_mul' := fun a b ↦ Subtype.ext (congrArg Subtype.val (map_mul π₂₀ a b))
    map_add' := fun a b ↦ Subtype.ext (congrArg Subtype.val (map_add π₂₀ a b))
    map_star' := fun a ↦ Subtype.ext (congrArg Subtype.val (map_star π₂₀ a))
    map_smul' := fun c a ↦ Subtype.ext (congrArg Subtype.val (map_smul π₂₀ c a)) }

@[simp, grind =]
theorem coe_sseRightEquiv_p (v : E₂.Vertex) :
    ((sseRightEquiv hE₂ hE₃ vEquiv hbip θ₂ hθ₂ hsrc (E₂.p v) :
      (E₃.isStarProjection_vertexProj hE₃ (Set.range (vEquiv ∘ Sum.inr))).multiplierCorner) :
      E₃.CStarAlgebra) = E₃.p (vEquiv (.inr v)) :=
  coe_sseLeftEquiv_p hE₂ hE₃ (sseSwapEquiv vEquiv) (sseSwap_bip vEquiv hbip)
    (sseSwapTheta vEquiv θ₂) (fun e ↦ hθ₂ e) hsrc v

@[simp, grind =]
theorem coe_sseRightEquiv_s (e : E₂.Edge) :
    ((sseRightEquiv hE₂ hE₃ vEquiv hbip θ₂ hθ₂ hsrc (E₂.s e) :
      (E₃.isStarProjection_vertexProj hE₃ (Set.range (vEquiv ∘ Sum.inr))).multiplierCorner) :
      E₃.CStarAlgebra) = E₃.pathElem (θ₂ e).1 :=
  coe_sseLeftEquiv_s hE₂ hE₃ (sseSwapEquiv vEquiv) (sseSwap_bip vEquiv hbip)
    (sseSwapTheta vEquiv θ₂) (fun e ↦ hθ₂ e) hsrc e

/-- Diagonal image equality $\pi_2(\mathcal{D}(E_2)) = P_2 \mathcal{D}(E_3)$ for
`sseRightEquiv`. -/
theorem sseRightEquiv_diagonal :
    Subtype.val '' ((sseRightEquiv hE₂ hE₃ vEquiv hbip θ₂ hθ₂ hsrc) ''
      (E₂.diagonal : Set E₂.CStarAlgebra)) =
      (E₃.vertexProj (Set.range (vEquiv ∘ Sum.inr))).fst ''
        (E₃.diagonal : Set E₃.CStarAlgebra) := by
  have hd := sseLeftEquiv_diagonal hE₂ hE₃ (sseSwapEquiv vEquiv) (sseSwap_bip vEquiv hbip)
    (sseSwapTheta vEquiv θ₂) (fun e ↦ hθ₂ e) hsrc
  have hval : Subtype.val '' ((sseRightEquiv hE₂ hE₃ vEquiv hbip θ₂ hθ₂ hsrc) ''
      (E₂.diagonal : Set E₂.CStarAlgebra)) =
      Subtype.val '' ((sseLeftEquiv hE₂ hE₃ (sseSwapEquiv vEquiv) (sseSwap_bip vEquiv hbip)
        (sseSwapTheta vEquiv θ₂) (fun e ↦ hθ₂ e) hsrc) ''
        (E₂.diagonal : Set E₂.CStarAlgebra)) := rfl
  rw [hval, hd, range_sseSwapEquiv_inl]

end RightCornerEquiv

/-! ### 3. Lemma 3.5, Remark 3.6, and Propositions 3.7–3.8 -/

section WeightedGaugeResults

private lemma inl_ne_inr_of_bip
    {E₁ E₂ E₃ : DirectedGraph.{u}} (vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex)
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    {e : E₃.Edge} {v : E₁.Vertex} (hr : E₃.range e = vEquiv (.inl v)) :
    E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) := by
  rcases hbip e with ⟨_, ⟨w, hw⟩⟩ | ⟨hs, _⟩
  · cases vEquiv.injective (hw.trans hr)
  · exact hs

private lemma inr_ne_inl_of_bip
    {E₁ E₂ E₃ : DirectedGraph.{u}} (vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex)
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    {e : E₃.Edge} {w : E₂.Vertex}
    (hr : E₃.range e = vEquiv (.inr w)) :
    E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) := by
  rcases hbip e with ⟨hs, _⟩ | ⟨_, ⟨v, hv⟩⟩
  · exact hs
  · rw [hr] at hv; cases vEquiv.injective hv

private lemma isFullProjection_sseLeft
    {E₁ E₂ E₃ : DirectedGraph.{u}} (hE₃ : E₃.IsRowFinite)
    (vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex)
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    (hsrc : ∀ v : E₃.Vertex, E₃.IsSource v →
      ∃ η : E₃.Edge, E₃.outEdges v = {η} ∧ E₃.inEdges (E₃.range η) = {η}) :
    (E₃.vertexProj (Set.range (vEquiv ∘ Sum.inl))).IsFullProjection := by
  classical
  let V₁ := Set.range (vEquiv ∘ Sum.inl)
  refine E₃.isFullProjection_vertexProj_of_forall_p_mem hE₃ fun w ↦ ?_
  obtain ⟨u | v, rfl⟩ := vEquiv.surjective w
  · exact E₃.p_mem_idealGen_vertexProj_of_mem hE₃ ⟨u, rfl⟩
  · by_cases hs : E₃.IsSource (vEquiv (.inr v))
    · obtain ⟨η, hout, _⟩ := hsrc _ hs
      have hη_src : E₃.source η = vEquiv (.inr v) := by
        have hmem : η ∈ E₃.outEdges (vEquiv (.inr v)) := by rw [hout]; exact rfl
        exact hmem
      have hη_rng : E₃.range η ∈ V₁ := by
        rcases hbip η with ⟨hs', _⟩ | ⟨_, hr⟩
        · rw [hη_src] at hs'; rcases hs' with ⟨u, hu⟩; cases vEquiv.injective hu
        · exact hr
      have hr_mem : E₃.p (E₃.range η) ∈ (E₃.vertexProj V₁).idealGen :=
        E₃.p_mem_idealGen_vertexProj_of_mem hE₃ hη_rng
      have hrew : E₃.p (vEquiv (.inr v)) =
          star (E₃.s η) * (E₃.p (E₃.range η) * E₃.s η) := by
        rw [← hη_src, (E₃.isCuntzKriegerFamily_p_s hE₃).p_range_mul_s hE₃ η,
          (E₃.isCuntzKriegerFamily_p_s hE₃).star_s_mul_s η]
      rw [hrew]
      exact (E₃.vertexProj V₁).idealGen.mul_mem_left _ _
        ((E₃.vertexProj V₁).idealGen.mul_mem_right _ _ hr_mem)
    · rw [(E₃.isCuntzKriegerFamily_p_s hE₃).p_eq_sum_inFinset hE₃ hs]
      refine (E₃.vertexProj V₁).idealGen.toSubmodule.sum_mem fun η hη ↦ ?_
      have hη_rng : E₃.range η = vEquiv (.inr v) := mem_inFinset_iff.mp hη
      have hη_src : E₃.source η ∈ V₁ := inr_ne_inl_of_bip vEquiv hbip hη_rng
      have hs_mem : E₃.p (E₃.source η) ∈ (E₃.vertexProj V₁).idealGen :=
        E₃.p_mem_idealGen_vertexProj_of_mem hE₃ hη_src
      have hrew : E₃.s η * star (E₃.s η) =
          E₃.s η * (E₃.p (E₃.source η) * star (E₃.s η)) := by
        rw [← mul_assoc, (E₃.isCuntzKriegerFamily_p_s hE₃).s_mul_p_source]
      rw [hrew]
      exact (E₃.vertexProj V₁).idealGen.mul_mem_left _ _
        ((E₃.vertexProj V₁).idealGen.mul_mem_right _ _ hs_mem)

private def gaussianPow34 : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 =>
    let p := gaussianPow34 k
    (3 * p.1 - 4 * p.2, 4 * p.1 + 3 * p.2)

private lemma gaussianPow34_spec (k : ℕ) :
    (((3 : ℂ) + 4 * Complex.I) ^ k).re = (gaussianPow34 k).1 ∧
      (((3 : ℂ) + 4 * Complex.I) ^ k).im = (gaussianPow34 k).2 := by
  induction k with
  | zero => simp [gaussianPow34]
  | succ k ih =>
    rcases ih with ⟨hre, him⟩
    rw [pow_succ, Complex.mul_re, Complex.mul_im, hre, him]
    simp only [gaussianPow34, Complex.add_re, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, Int.cast_sub, Int.cast_mul,
      Int.cast_add, Int.cast_ofNat]
    constructor <;> ring

private lemma gaussianPow34_mod_five {k : ℕ} (hk : 1 ≤ k) :
    ((gaussianPow34 k).1 : ZMod 5) = 3 ∧ ((gaussianPow34 k).2 : ZMod 5) = 4 := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ k _ ih =>
    rcases ih with ⟨h1, h2⟩
    simp only [gaussianPow34, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, h1, h2]
    exact ⟨rfl, rfl⟩

private lemma int_eq_of_forall_circle_zpow_eq {a b : ℤ} (h : ∀ z : Circle, z ^ a = z ^ b) :
    a = b := by
  by_contra hab
  let w : ℂ := (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [w]
      norm_num
    nlinarith [norm_nonneg w]
  let z₀ : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
  have hsub : z₀ ^ (a - b) = 1 := by
    rw [zpow_sub, h z₀, mul_inv_cancel]
  let m : ℕ := (a - b).natAbs
  have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (Int.natAbs_pos.mpr (sub_ne_zero.mpr hab))
  have hzm : z₀ ^ m = 1 := by
    rcases Int.natAbs_eq (a - b) with hpos | hneg
    · rw [hpos, zpow_natCast] at hsub; exact hsub
    · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at hsub; exact hsub
  have hwm : w ^ m = 1 := by
    have h1 : ((z₀ ^ m : Circle) : ℂ) = 1 := congrArg Subtype.val hzm
    rwa [Circle.coe_pow] at h1
  have h5w : ((5 : ℂ) * w) = (3 : ℂ) + 4 * Complex.I := by
    simp only [w]; ring
  have hpow : (((3 : ℂ) + 4 * Complex.I) ^ m).re = ((5 : ℂ) ^ m).re := by
    rw [← h5w, mul_pow, hwm, mul_one]
  rw [(gaussianPow34_spec m).1] at hpow
  have h5re : ((5 : ℂ) ^ m).re = ((5 ^ m : ℕ) : ℝ) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_pow, Complex.natCast_re]
  rw [h5re] at hpow
  have hint : (gaussianPow34 m).1 = ((5 ^ m : ℕ) : ℤ) := by
    exact_mod_cast hpow
  have hmod := congrArg (Int.cast : ℤ → ZMod 5) hint
  rw [(gaussianPow34_mod_five hm_pos).1, Int.cast_natCast, Nat.cast_pow,
    ZMod.natCast_self, zero_pow (by omega)] at hmod
  exact absurd hmod (by decide)

private lemma int_eq_of_forall_circle_zpow_smul_pathElem {E : DirectedGraph.{u}}
    (hE : E.IsRowFinite) (p : E.Path) {a b : ℤ}
    (h : ∀ z : Circle, (z ^ a) • E.pathElem p = (z ^ b) • E.pathElem p) :
    a = b := by
  refine int_eq_of_forall_circle_zpow_eq fun z ↦ ?_
  have hsub : ((z ^ a : Circle) : ℂ) • E.pathElem p - ((z ^ b : Circle) : ℂ) • E.pathElem p = 0 :=
    sub_eq_zero.mpr (h z)
  rw [← sub_smul] at hsub
  rcases smul_eq_zero.mp hsub with hcoef | hp0
  · exact Subtype.ext (sub_eq_zero.mp hcoef)
  · exact absurd hp0 (E.pathElem_ne_zero hE p)

variable {E₁ E₂ E₃ : DirectedGraph.{u}}
  (hE₁ : E₁.IsRowFinite) (hE₂ : E₂.IsRowFinite) (hE₃ : E₃.IsRowFinite)
  (vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex)
  (hbip : ∀ e : E₃.Edge,
    (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
      E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
    (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
      E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
  (θ₁ : E₁.Edge ≃
    LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inl)) (Set.range (vEquiv ∘ Sum.inl)))
  (hθ₁ : ∀ e : E₁.Edge,
    (θ₁ e).1.source = vEquiv (.inl (E₁.source e)) ∧
    (θ₁ e).1.range = vEquiv (.inl (E₁.range e)))
  (θ₂ : E₂.Edge ≃
    LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inr)) (Set.range (vEquiv ∘ Sum.inr)))
  (hθ₂ : ∀ e : E₂.Edge,
    (θ₂ e).1.source = vEquiv (.inr (E₂.source e)) ∧
    (θ₂ e).1.range = vEquiv (.inr (E₂.range e)))
  (hsrc : ∀ v : E₃.Vertex, E₃.IsSource v →
    ∃ η : E₃.Edge, E₃.outEdges v = {η} ∧ E₃.inEdges (E₃.range η) = {η})

private lemma isWeightPreservingLeft_iff_gaugeAction
    (f : E₁.Edge → ℤ) (h : E₃.Edge → ℤ) :
    IsWeightPreservingLeft θ₁ f h ↔
      ∀ (z : Circle) (a₁ : E₁.CStarAlgebra),
        (sseLeftEquiv hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.weightedGaugeAction f z a₁) :
          E₃.CStarAlgebra) =
          E₃.weightedGaugeAction h z
            (sseLeftEquiv hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc a₁ : E₃.CStarAlgebra) := by
  let π₁ := sseLeftEquiv hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc
  let B₁ := (E₃.isStarProjection_vertexProj hE₃ (Set.range (vEquiv ∘ Sum.inl))).multiplierCorner
  let ι : B₁ →⋆ₙₐ[ℂ] E₃.CStarAlgebra := NonUnitalStarSubalgebraClass.subtype B₁
  refine ⟨fun hw z ↦ ?_, fun heq e ↦ ?_⟩
  · have hhom : (ι.comp π₁.toNonUnitalStarAlgHom).comp
        (E₁.weightedGaugeAction f z).toNonUnitalStarAlgHom =
        (E₃.weightedGaugeAction h z).toNonUnitalStarAlgHom.comp
          (ι.comp π₁.toNonUnitalStarAlgHom) := by
      apply E₁.cstarAlgebra_hom_ext
      · intro v
        change (π₁ (E₁.weightedGaugeAction f z (E₁.p v)) : E₃.CStarAlgebra) =
          E₃.weightedGaugeAction h z (π₁ (E₁.p v) : E₃.CStarAlgebra)
        rw [E₁.weightedGaugeAction_p, coe_sseLeftEquiv_p, E₃.weightedGaugeAction_p]
      · intro e
        change (π₁ (E₁.weightedGaugeAction f z (E₁.s e)) : E₃.CStarAlgebra) =
          E₃.weightedGaugeAction h z (π₁ (E₁.s e) : E₃.CStarAlgebra)
        rw [E₁.weightedGaugeAction_s, Circle.smul_def, map_smul, B₁.coe_smul, coe_sseLeftEquiv_s,
          E₃.weightedGaugeAction_pathElem, hw e]
        rfl
    intro a₁
    exact DFunLike.congr_fun hhom a₁
  · refine int_eq_of_forall_circle_zpow_smul_pathElem hE₃ (θ₁ e).1 fun z ↦ ?_
    have hz := heq z (E₁.s e)
    change (π₁ (E₁.weightedGaugeAction f z (E₁.s e)) : E₃.CStarAlgebra) =
      E₃.weightedGaugeAction h z (π₁ (E₁.s e) : E₃.CStarAlgebra) at hz
    rw [E₁.weightedGaugeAction_s, Circle.smul_def, map_smul, B₁.coe_smul, coe_sseLeftEquiv_s,
      E₃.weightedGaugeAction_pathElem] at hz
    exact hz.symm

private lemma isWeightPreservingRight_iff_gaugeAction
    (g : E₂.Edge → ℤ) (h : E₃.Edge → ℤ) :
    IsWeightPreservingRight θ₂ g h ↔
      ∀ (z : Circle) (a₂ : E₂.CStarAlgebra),
        (sseRightEquiv hE₂ hE₃ vEquiv hbip θ₂ hθ₂ hsrc (E₂.weightedGaugeAction g z a₂) :
          E₃.CStarAlgebra) =
          E₃.weightedGaugeAction h z
            (sseRightEquiv hE₂ hE₃ vEquiv hbip θ₂ hθ₂ hsrc a₂ : E₃.CStarAlgebra) := by
  let π₂ := sseRightEquiv hE₂ hE₃ vEquiv hbip θ₂ hθ₂ hsrc
  let B₂ := (E₃.isStarProjection_vertexProj hE₃ (Set.range (vEquiv ∘ Sum.inr))).multiplierCorner
  let ι : B₂ →⋆ₙₐ[ℂ] E₃.CStarAlgebra := NonUnitalStarSubalgebraClass.subtype B₂
  refine ⟨fun hw z ↦ ?_, fun heq e ↦ ?_⟩
  · have hhom : (ι.comp π₂.toNonUnitalStarAlgHom).comp
        (E₂.weightedGaugeAction g z).toNonUnitalStarAlgHom =
        (E₃.weightedGaugeAction h z).toNonUnitalStarAlgHom.comp
          (ι.comp π₂.toNonUnitalStarAlgHom) := by
      apply E₂.cstarAlgebra_hom_ext
      · intro v
        change (π₂ (E₂.weightedGaugeAction g z (E₂.p v)) : E₃.CStarAlgebra) =
          E₃.weightedGaugeAction h z (π₂ (E₂.p v) : E₃.CStarAlgebra)
        rw [E₂.weightedGaugeAction_p, coe_sseRightEquiv_p, E₃.weightedGaugeAction_p]
      · intro e
        change (π₂ (E₂.weightedGaugeAction g z (E₂.s e)) : E₃.CStarAlgebra) =
          E₃.weightedGaugeAction h z (π₂ (E₂.s e) : E₃.CStarAlgebra)
        rw [E₂.weightedGaugeAction_s, Circle.smul_def, map_smul, B₂.coe_smul, coe_sseRightEquiv_s,
          E₃.weightedGaugeAction_pathElem, hw e]
        rfl
    intro a₂
    exact DFunLike.congr_fun hhom a₂
  · refine int_eq_of_forall_circle_zpow_smul_pathElem hE₃ (θ₂ e).1 fun z ↦ ?_
    have hz := heq z (E₂.s e)
    change (π₂ (E₂.weightedGaugeAction g z (E₂.s e)) : E₃.CStarAlgebra) =
      E₃.weightedGaugeAction h z (π₂ (E₂.s e) : E₃.CStarAlgebra) at hz
    rw [E₂.weightedGaugeAction_s, Circle.smul_def, map_smul, B₂.coe_smul, coe_sseRightEquiv_s,
      E₃.weightedGaugeAction_pathElem] at hz
    exact hz.symm

/-- **Lemma 3.5**: $\theta_1$ and $\theta_2$
are weight-preserving with respect to $f, g, h$ if and only if
$\pi_1 \circ \gamma_z^{E_1, f} = \gamma_z^{E_3, h} \circ \pi_1$ and
$\pi_2 \circ \gamma_z^{E_2, g} = \gamma_z^{E_3, h} \circ \pi_2$ for all $z \in \mathbb{T}$. -/
theorem isWeightPreserving_iff_gaugeAction
    (f : E₁.Edge → ℤ) (g : E₂.Edge → ℤ) (h : E₃.Edge → ℤ) :
    IsWeightPreserving θ₁ θ₂ f g h ↔
      (∀ (z : Circle) (a₁ : E₁.CStarAlgebra),
        (sseLeftEquiv hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.weightedGaugeAction f z a₁) :
          E₃.CStarAlgebra) =
          E₃.weightedGaugeAction h z
            (sseLeftEquiv hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc a₁ : E₃.CStarAlgebra)) ∧
      (∀ (z : Circle) (a₂ : E₂.CStarAlgebra),
        (sseRightEquiv hE₂ hE₃ vEquiv hbip θ₂ hθ₂ hsrc (E₂.weightedGaugeAction g z a₂) :
          E₃.CStarAlgebra) =
          E₃.weightedGaugeAction h z
            (sseRightEquiv hE₂ hE₃ vEquiv hbip θ₂ hθ₂ hsrc a₂ : E₃.CStarAlgebra)) :=
  and_congr
    (isWeightPreservingLeft_iff_gaugeAction hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc f h)
    (isWeightPreservingRight_iff_gaugeAction hE₂ hE₃ vEquiv hbip θ₂ hθ₂ hsrc g h)

/-- When $\theta_1$ and $\theta_2$ are weight-preserving with respect to $f, g, h$, the weighted
triples $(C^*(E_1), \gamma^{E_1, f}, \mathcal{D}(E_1))$ and
$(C^*(E_2), \gamma^{E_2, g}, \mathcal{D}(E_2))$ are Morita equivalent. -/
theorem IsWeightPreserving.areTripleMoritaEquivalent
    (hE₁ : E₁.IsRowFinite) (hE₂ : E₂.IsRowFinite) (hE₃ : E₃.IsRowFinite)
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    (hθ₁ : ∀ e : E₁.Edge,
      (θ₁ e).1.source = vEquiv (.inl (E₁.source e)) ∧
      (θ₁ e).1.range = vEquiv (.inl (E₁.range e)))
    (hθ₂ : ∀ e : E₂.Edge,
      (θ₂ e).1.source = vEquiv (.inr (E₂.source e)) ∧
      (θ₂ e).1.range = vEquiv (.inr (E₂.range e)))
    (hsrc : ∀ v : E₃.Vertex, E₃.IsSource v →
      ∃ η : E₃.Edge, E₃.outEdges v = {η} ∧ E₃.inEdges (E₃.range η) = {η})
    {f : E₁.Edge → ℤ} {g : E₂.Edge → ℤ} {h : E₃.Edge → ℤ}
    (hw : IsWeightPreserving θ₁ θ₂ f g h) :
    AreTripleMoritaEquivalent (E₁.weightedGaugeAction f) E₁.diagonal
      (E₂.weightedGaugeAction g) E₂.diagonal := by
  let V₁ := Set.range (vEquiv ∘ Sum.inl)
  let V₂ := Set.range (vEquiv ∘ Sum.inr)
  have hdisj : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]; rintro _ ⟨v, rfl⟩ ⟨w, hw'⟩; cases vEquiv.injective hw'
  have huniv : V₁ ∪ V₂ = Set.univ := by
    ext x; simp only [V₁, V₂, Set.mem_union, Set.mem_range, Function.comp_apply, Set.mem_univ,
      iff_true]
    obtain ⟨v | w, rfl⟩ := vEquiv.surjective x
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨w, rfl⟩
  have hP₁ : (E₃.vertexProj V₁).IsFullProjection :=
    isFullProjection_sseLeft hE₃ vEquiv hbip hsrc
  have hP₂ : (E₃.vertexProj V₂).IsFullProjection := by
    have h1 := range_sseSwapEquiv_inl vEquiv
    simpa only [h1] using
      isFullProjection_sseLeft hE₃ (sseSwapEquiv vEquiv) (sseSwap_bip vEquiv hbip) hsrc
  obtain ⟨hα₁, hα₂⟩ :=
    (isWeightPreserving_iff_gaugeAction hE₁ hE₂ hE₃ vEquiv hbip θ₁ hθ₁ θ₂ hθ₂ hsrc f g h).mp hw
  refine AreTripleMoritaEquivalent.of_compressCLM E₃.CStarAlgebra
    (E₃.vertexProj V₁) (E₃.vertexProj V₂) hP₁ hP₂
    (E₃.areComplementaryProjections_vertexProj hE₃ hdisj huniv)
    (E₃.weightedGaugeAction h) E₃.diagonal
    (sseLeftEquiv hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc)
    (sseRightEquiv hE₂ hE₃ vEquiv hbip θ₂ hθ₂ hsrc)
    hα₁ hα₂
    (fun _ hd ↦ E₃.vertexProj_fst_eq_snd_of_mem_diagonal hE₃ _ hd)
    (fun _ hd ↦ E₃.vertexProj_fst_eq_snd_of_mem_diagonal hE₃ _ hd)
    ((sseLeftEquiv_diagonal hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc).trans
      (E₃.vertexProj_fst_image_diagonal_eq_compressCLM hE₃ V₁))
    ((sseRightEquiv_diagonal hE₂ hE₃ vEquiv hbip θ₂ hθ₂ hsrc).trans
      (E₃.vertexProj_fst_image_diagonal_eq_compressCLM hE₃ V₂))

/-- **Remark 3.6**: given $h : E_3^1 \to \mathbb{Z}$, defining
$g(\overline{e}) = h(\theta_2(\overline{e}))$ makes $\theta_2$ weight-preserving with respect
to $g$ and $h$. -/
theorem isWeightPreservingRight_of_comp
    (θ₂ : E₂.Edge ≃
      LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inr)) (Set.range (vEquiv ∘ Sum.inr)))
    (h : E₃.Edge → ℤ) :
    IsWeightPreservingRight θ₂ (fun e ↦ (θ₂ e).1.weight h) h :=
  fun _ ↦ rfl

/-- **Proposition 3.7**: if there is a
bijection $\phi : E_1^1 \simeq E_{12}^1$ such that $\theta_1(e) = \eta_2 \eta_1$ implies
$\phi(e) = \eta_2$, then for every edge function $f : E_1^1 \to \mathbb{Z}$, there exist edge
functions $g : E_2^1 \to \mathbb{Z}$ and $h : E_3^1 \to \mathbb{Z}$ such that $\theta_1$ and
$\theta_2$ are weight-preserving. -/
theorem exists_weightPreserving_of_bijection_second
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    (φ : E₁.Edge ≃
      {η : E₃.Edge // E₃.source η ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range η ∈ Set.range (vEquiv ∘ Sum.inl)})
    (hφ : ∀ (e : E₁.Edge) (η₂ η₁ : E₃.Edge) (hη : E₃.source η₂ = E₃.range η₁),
      (θ₁ e).1 = lengthTwoPathOfEdges η₂ η₁ hη → (φ e).1 = η₂)
    (f : E₁.Edge → ℤ) :
    ∃ (g : E₂.Edge → ℤ) (h : E₃.Edge → ℤ), IsWeightPreserving θ₁ θ₂ f g h := by
  classical
  let h : E₃.Edge → ℤ := fun η ↦
    if hmem : E₃.source η ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range η ∈ Set.range (vEquiv ∘ Sum.inl) then
      f (φ.symm ⟨η, hmem⟩)
    else 0
  let g : E₂.Edge → ℤ := fun e ↦ (θ₂ e).1.weight h
  refine ⟨g, h, fun e ↦ ?_, fun _ ↦ rfl⟩
  obtain ⟨η₂, η₁, hη, hp⟩ := exists_edges_of_length_eq_two (θ₁ e).2.1
  have hη₂_rng : E₃.range η₂ ∈ Set.range (vEquiv ∘ Sum.inl) := by
    have hr := (θ₁ e).2.2.2; rwa [hp, lengthTwoPathOfEdges_range] at hr
  have hη₂_src : E₃.source η₂ ∈ Set.range (vEquiv ∘ Sum.inr) :=
    inl_ne_inr_of_bip vEquiv hbip (Exists.choose_spec hη₂_rng).symm
  have hη₁_src : E₃.source η₁ ∈ Set.range (vEquiv ∘ Sum.inl) := by
    have hs := (θ₁ e).2.2.1; rwa [hp, lengthTwoPathOfEdges_source] at hs
  have hη₁_rng : E₃.range η₁ ∈ Set.range (vEquiv ∘ Sum.inr) :=
    hη ▸ hη₂_src
  have hh₂ : h η₂ = f e := by
    dsimp only [h]
    split_ifs with hmem
    · have hφe : (⟨η₂, hmem⟩ :
          {η : E₃.Edge // E₃.source η ∈ Set.range (vEquiv ∘ Sum.inr) ∧
            E₃.range η ∈ Set.range (vEquiv ∘ Sum.inl)}) = φ e :=
        Subtype.ext (hφ e η₂ η₁ hη hp).symm
      rw [hφe, Equiv.symm_apply_apply]
    · exact absurd ⟨hη₂_src, hη₂_rng⟩ hmem
  have hh₁ : h η₁ = 0 := by
    dsimp only [h]
    split_ifs with hmem
    · rcases hη₁_src with ⟨v₁, hv₁⟩; rcases hmem.1 with ⟨v₂, hv₂⟩
      cases vEquiv.injective (hv₁.trans hv₂.symm)
    · rfl
  rw [hp, weight_lengthTwoPathOfEdges, hh₂, hh₁, add_zero]

/-- Corollary of Proposition 3.7: under a bijection $\phi : E_1^1 \simeq E_{12}^1$ matching the
first-evaluated edge $\eta_2$ of $\theta_1(e) = \eta_2 \eta_1$, every edge function
$f : E_1^1 \to \mathbb{Z}$ admits $g : E_2^1 \to \mathbb{Z}$ such that
$(C^*(E_1), \gamma^{E_1, f}, \mathcal{D}(E_1))$ and
$(C^*(E_2), \gamma^{E_2, g}, \mathcal{D}(E_2))$ are Morita equivalent. -/
theorem areTripleMoritaEquivalent_weighted_of_bijection_second
    (hE₁ : E₁.IsRowFinite) (hE₂ : E₂.IsRowFinite) (hE₃ : E₃.IsRowFinite)
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    (hθ₁ : ∀ e : E₁.Edge,
      (θ₁ e).1.source = vEquiv (.inl (E₁.source e)) ∧
      (θ₁ e).1.range = vEquiv (.inl (E₁.range e)))
    (θ₂ : E₂.Edge ≃
      LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inr)) (Set.range (vEquiv ∘ Sum.inr)))
    (hθ₂ : ∀ e : E₂.Edge,
      (θ₂ e).1.source = vEquiv (.inr (E₂.source e)) ∧
      (θ₂ e).1.range = vEquiv (.inr (E₂.range e)))
    (hsrc : ∀ v : E₃.Vertex, E₃.IsSource v →
      ∃ η : E₃.Edge, E₃.outEdges v = {η} ∧ E₃.inEdges (E₃.range η) = {η})
    (φ : E₁.Edge ≃
      {η : E₃.Edge // E₃.source η ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range η ∈ Set.range (vEquiv ∘ Sum.inl)})
    (hφ : ∀ (e : E₁.Edge) (η₂ η₁ : E₃.Edge) (hη : E₃.source η₂ = E₃.range η₁),
      (θ₁ e).1 = lengthTwoPathOfEdges η₂ η₁ hη → (φ e).1 = η₂)
    (f : E₁.Edge → ℤ) :
    ∃ g : E₂.Edge → ℤ,
      AreTripleMoritaEquivalent (E₁.weightedGaugeAction f) E₁.diagonal
        (E₂.weightedGaugeAction g) E₂.diagonal := by
  obtain ⟨g, h, hw⟩ :=
    exists_weightPreserving_of_bijection_second vEquiv θ₁ θ₂ hbip φ hφ f
  exact ⟨g, hw.areTripleMoritaEquivalent vEquiv θ₁ θ₂ hE₁ hE₂ hE₃ hbip hθ₁ hθ₂ hsrc⟩

/-- **Proposition 3.8**: if there is a
bijection $\phi : E_1^1 \simeq E_{21}^1$ such that $\theta_1(e) = \eta_2 \eta_1$ implies
$\phi(e) = \eta_1$, then for every edge function $f : E_1^1 \to \mathbb{Z}$, there exist edge
functions $g : E_2^1 \to \mathbb{Z}$ and $h : E_3^1 \to \mathbb{Z}$ such that $\theta_1$ and
$\theta_2$ are weight-preserving. -/
theorem exists_weightPreserving_of_bijection_first
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    (φ : E₁.Edge ≃
      {η : E₃.Edge // E₃.source η ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range η ∈ Set.range (vEquiv ∘ Sum.inr)})
    (hφ : ∀ (e : E₁.Edge) (η₂ η₁ : E₃.Edge) (hη : E₃.source η₂ = E₃.range η₁),
      (θ₁ e).1 = lengthTwoPathOfEdges η₂ η₁ hη → (φ e).1 = η₁)
    (f : E₁.Edge → ℤ) :
    ∃ (g : E₂.Edge → ℤ) (h : E₃.Edge → ℤ), IsWeightPreserving θ₁ θ₂ f g h := by
  classical
  let h : E₃.Edge → ℤ := fun η ↦
    if hmem : E₃.source η ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range η ∈ Set.range (vEquiv ∘ Sum.inr) then
      f (φ.symm ⟨η, hmem⟩)
    else 0
  let g : E₂.Edge → ℤ := fun e ↦ (θ₂ e).1.weight h
  refine ⟨g, h, fun e ↦ ?_, fun _ ↦ rfl⟩
  obtain ⟨η₂, η₁, hη, hp⟩ := exists_edges_of_length_eq_two (θ₁ e).2.1
  have hη₂_rng : E₃.range η₂ ∈ Set.range (vEquiv ∘ Sum.inl) := by
    have hr := (θ₁ e).2.2.2; rwa [hp, lengthTwoPathOfEdges_range] at hr
  have hη₂_src : E₃.source η₂ ∈ Set.range (vEquiv ∘ Sum.inr) :=
    inl_ne_inr_of_bip vEquiv hbip (Exists.choose_spec hη₂_rng).symm
  have hη₁_src : E₃.source η₁ ∈ Set.range (vEquiv ∘ Sum.inl) := by
    have hs := (θ₁ e).2.2.1; rwa [hp, lengthTwoPathOfEdges_source] at hs
  have hη₁_rng : E₃.range η₁ ∈ Set.range (vEquiv ∘ Sum.inr) :=
    hη ▸ hη₂_src
  have hh₂ : h η₂ = 0 := by
    dsimp only [h]
    split_ifs with hmem
    · rcases hη₂_src with ⟨v₂, hv₂⟩; rcases hmem.1 with ⟨v₁, hv₁⟩
      cases vEquiv.injective (hv₁.trans hv₂.symm)
    · rfl
  have hh₁ : h η₁ = f e := by
    dsimp only [h]
    split_ifs with hmem
    · have hφe : (⟨η₁, hmem⟩ :
          {η : E₃.Edge // E₃.source η ∈ Set.range (vEquiv ∘ Sum.inl) ∧
            E₃.range η ∈ Set.range (vEquiv ∘ Sum.inr)}) = φ e :=
        Subtype.ext (hφ e η₂ η₁ hη hp).symm
      rw [hφe, Equiv.symm_apply_apply]
    · exact absurd ⟨hη₁_src, hη₁_rng⟩ hmem
  rw [hp, weight_lengthTwoPathOfEdges, hh₂, hh₁, zero_add]

/-- Corollary of Proposition 3.8: under a bijection $\phi : E_1^1 \simeq E_{21}^1$ matching the
first-traversed edge $\eta_1$ of $\theta_1(e) = \eta_2 \eta_1$, every edge function
$f : E_1^1 \to \mathbb{Z}$ admits $g : E_2^1 \to \mathbb{Z}$ such that
$(C^*(E_1), \gamma^{E_1, f}, \mathcal{D}(E_1))$ and
$(C^*(E_2), \gamma^{E_2, g}, \mathcal{D}(E_2))$ are Morita equivalent. -/
theorem areTripleMoritaEquivalent_weighted_of_bijection_first
    (hE₁ : E₁.IsRowFinite) (hE₂ : E₂.IsRowFinite) (hE₃ : E₃.IsRowFinite)
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    (hθ₁ : ∀ e : E₁.Edge,
      (θ₁ e).1.source = vEquiv (.inl (E₁.source e)) ∧
      (θ₁ e).1.range = vEquiv (.inl (E₁.range e)))
    (θ₂ : E₂.Edge ≃
      LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inr)) (Set.range (vEquiv ∘ Sum.inr)))
    (hθ₂ : ∀ e : E₂.Edge,
      (θ₂ e).1.source = vEquiv (.inr (E₂.source e)) ∧
      (θ₂ e).1.range = vEquiv (.inr (E₂.range e)))
    (hsrc : ∀ v : E₃.Vertex, E₃.IsSource v →
      ∃ η : E₃.Edge, E₃.outEdges v = {η} ∧ E₃.inEdges (E₃.range η) = {η})
    (φ : E₁.Edge ≃
      {η : E₃.Edge // E₃.source η ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range η ∈ Set.range (vEquiv ∘ Sum.inr)})
    (hφ : ∀ (e : E₁.Edge) (η₂ η₁ : E₃.Edge) (hη : E₃.source η₂ = E₃.range η₁),
      (θ₁ e).1 = lengthTwoPathOfEdges η₂ η₁ hη → (φ e).1 = η₁)
    (f : E₁.Edge → ℤ) :
    ∃ g : E₂.Edge → ℤ,
      AreTripleMoritaEquivalent (E₁.weightedGaugeAction f) E₁.diagonal
        (E₂.weightedGaugeAction g) E₂.diagonal := by
  obtain ⟨g, h, hw⟩ :=
    exists_weightPreserving_of_bijection_first vEquiv θ₁ θ₂ hbip φ hφ f
  exact ⟨g, hw.areTripleMoritaEquivalent vEquiv θ₁ θ₂ hE₁ hE₂ hE₃ hbip hθ₁ hθ₂ hsrc⟩

end WeightedGaugeResults

end Papers.arxiv_2212_05481

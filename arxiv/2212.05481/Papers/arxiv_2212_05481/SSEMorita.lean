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

public import PaperLib.Analysis.GraphCStarAlgebra.GaugeUniqueness
public import PaperLib.Analysis.GraphCStarAlgebra.VertexProjection
public import Papers.arxiv_2212_05481.StrongShiftEquivalence
public import Papers.arxiv_2212_05481.TripleMorita

/-!
# Triple Morita Equivalence Under Strong Shift Equivalence

Formalizes Theorem 3.3 (`\label{thm:morita-equivalence-sse}`, lines 258–333) of
`main.tex` (`arXiv:2212.05481`):

If row-finite graphs $E_1$ and $E_2$ are elementary strong shift equivalent via $E_3$, then the
vertex-subset projections $P_1 = \sum_{v \in E_1^0} r_v$ and $P_2 = \sum_{v \in E_2^0} r_v$ in
$M(C^*(E_3))$ are complementary full projections, $C^*(E_3)$ admits a continuous circle action
$\alpha$ (given by weight $1$ on $E_{12}^1$ and $0$ on $E_{21}^1$), and there exist
$*$-isomorphisms $\pi_1 : C^*(E_1) \simeq_{\star} P_1 C^*(E_3) P_1$ and
$\pi_2 : C^*(E_2) \simeq_{\star} P_2 C^*(E_3) P_2$ intertwining $\gamma^{E_1}, \gamma^{E_2}$
with $\alpha$ and preserving diagonal subalgebras; in particular,
$(C^*(E_1), \gamma^{E_1}, \mathcal{D}(E_1))$ and $(C^*(E_2), \gamma^{E_2}, \mathcal{D}(E_2))$
are Morita equivalent.

## Main declarations

- `sseFamilyP`, `sseFamilyS`, `isCuntzKriegerFamily_sse`: Cuntz–Krieger family in $C^*(E_3)$
  associated to length-2 paths.
- `sseHomLeft`, `sseHomLeft_injective`, `sseHomLeft_mem_multiplierCorner`, `sseLeftEquiv`,
  `coe_sseLeftEquiv_p`, `coe_sseLeftEquiv_s`, `sseLeftEquiv_diagonal`: canonical
  diagonal-preserving corner isomorphism $\pi_1 : C^*(E_1) \simeq_{\star} P_1 C^*(E_3) P_1$.
- `morita_equivalence_sse`, `IsElementarySSEVia.areTripleMoritaEquivalent`: Theorem 3.3.

## Source correspondence

- `main.tex` (`arXiv:2212.05481`):
  - Theorem 3.3 (`\label{thm:morita-equivalence-sse}`, lines 258–333): `morita_equivalence_sse`,
    `IsElementarySSEVia.areTripleMoritaEquivalent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_05481

open DirectedGraph CStarAlgebra Filter Topology
open scoped CStarAlgebra ComplexOrder ComplexStarModule MultiplierAlgebra

universe u

section MoritaEquivalenceSSE

private lemma toList_append_path {E : DirectedGraph.{u}} (μ ν : E.Path) (h : μ.source = ν.range) :
    (μ.append ν h).toList = μ.toList ++ ν.toList := by
  induction μ using Path.inductionOn with
  | vertex v => rw [Path.vertex_append, Path.toList_vertex, List.nil_append]
  | cons e μ' h₁ ih =>
    rw [Path.cons_append, Path.toList_cons, Path.toList_cons, ih, List.cons_append]

private lemma cons_snoc {E : DirectedGraph.{u}} (e : E.Edge) (ν : E.Path) (η : E.Edge)
    (h₁ : E.source e = ν.range) (h₂ : ν.source = E.range η) :
    Path.cons e (ν.snoc η h₂) (h₁.trans (Path.range_snoc ν η h₂).symm) =
      (Path.cons e ν h₁).snoc η ((Path.source_cons e ν h₁).trans h₂) := by
  apply Path.eq_iff_range_eq_and_toList_eq.mpr
  refine ⟨rfl, ?_⟩
  simp [Path.snoc_def, toList_append_path]

private lemma exists_snoc_of_length_pos {E : DirectedGraph.{u}} {μ : E.Path}
    (hlen : 0 < μ.length) :
    ∃ (μ' : E.Path) (η : E.Edge) (h : μ'.source = E.range η), μ = μ'.snoc η h := by
  induction μ using Path.inductionOn with
  | vertex _ => simp at hlen
  | cons e μ' h ih =>
    induction μ' using Path.inductionOn with
    | vertex v =>
      have hv : E.source e = v := h
      subst hv
      refine ⟨Path.vertex (E.range e), e, rfl, ?_⟩
      exact Path.eq_iff_range_eq_and_toList_eq.mpr ⟨rfl, rfl⟩
    | cons f μ₀ hf _ =>
      obtain ⟨ν', η, hη, heq⟩ := ih (by simp)
      have hrange : (Path.cons f μ₀ hf).range = ν'.range :=
        (congrArg Path.range heq).trans (Path.range_snoc _ _ _)
      refine ⟨Path.cons e ν' (h.trans hrange), η, (Path.source_cons _ _ _).trans hη, ?_⟩
      have hcongr : Path.cons e (Path.cons f μ₀ hf) h =
          Path.cons e (ν'.snoc η hη) ((h.trans hrange).trans (Path.range_snoc ν' η hη).symm) :=
        Path.eq_iff_range_eq_and_toList_eq.mpr ⟨rfl, by simp [heq]⟩
      exact hcongr.trans (cons_snoc e ν' η (h.trans hrange) hη)

private lemma p_range_mul_pathElem {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (μ : E.Path) :
    E.p μ.range * E.pathElem μ = E.pathElem μ := by
  induction μ using Path.inductionOn with
  | vertex v =>
    rw [Path.range_vertex, E.pathElem_vertex, (E.isStarProjection_p v).isIdempotentElem.eq]
  | cons e μ' h _ =>
    rw [Path.range_cons, E.pathElem_cons, ← mul_assoc,
      (E.isCuntzKriegerFamily_p_s hE).p_range_mul_s hE e]

private lemma pathElem_mul_p_source {E : DirectedGraph.{u}} (μ : E.Path) :
    E.pathElem μ * E.p μ.source = E.pathElem μ := by
  induction μ using Path.inductionOn with
  | vertex v =>
    rw [Path.source_vertex, E.pathElem_vertex, (E.isStarProjection_p v).isIdempotentElem.eq]
  | cons e μ' h ih =>
    rw [Path.source_cons, E.pathElem_cons, mul_assoc, ih]

private lemma star_pathElem_mul_pathElem {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (μ : E.Path) :
    star (E.pathElem μ) * E.pathElem μ = E.p μ.source := by
  induction μ using Path.inductionOn with
  | vertex v =>
    rw [Path.source_vertex, E.pathElem_vertex, (E.isStarProjection_p v).isSelfAdjoint.star_eq,
      (E.isStarProjection_p v).isIdempotentElem.eq]
  | cons e μ' h ih =>
    rw [Path.source_cons, E.pathElem_cons, star_mul, mul_assoc, ← mul_assoc (star (E.s e)),
      (E.isCuntzKriegerFamily_p_s hE).star_s_mul_s e, h, p_range_mul_pathElem hE μ', ih]

private lemma pathElem_append {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {μ ν : E.Path} (h : μ.source = ν.range) :
    E.pathElem (μ.append ν h) = E.pathElem μ * E.pathElem ν := by
  induction μ using Path.inductionOn with
  | vertex v =>
    have h' : v = ν.range := h
    subst h'
    rw [Path.vertex_append, E.pathElem_vertex]
    induction ν using Path.inductionOn with
    | vertex w =>
      rw [Path.range_vertex, E.pathElem_vertex, (E.isStarProjection_p w).isIdempotentElem.eq]
    | cons e ν' he _ =>
      rw [Path.range_cons, E.pathElem_cons, ← mul_assoc,
        (E.isCuntzKriegerFamily_p_s hE).p_range_mul_s hE e]
  | cons e μ' he ih =>
    rw [Path.cons_append, E.pathElem_cons, E.pathElem_cons, ih, mul_assoc]

private lemma p_range_eq_s_mul_star_s_of_inEdges_singleton {E : DirectedGraph.{u}}
    (hE : E.IsRowFinite) (η : E.Edge) (hin : E.inEdges (E.range η) = {η}) :
    E.p (E.range η) = E.s η * star (E.s η) := by
  have hnot_src : ¬ E.IsSource (E.range η) := not_isSource_iff.mpr ⟨η, rfl⟩
  rw [(E.isCuntzKriegerFamily_p_s hE).p_eq_sum_inFinset hE hnot_src]
  have hfin : E.inFinset hE (E.range η) = {η} := by
    ext e
    rw [Finset.mem_singleton, mem_inFinset_iff]
    exact (Set.ext_iff.mp hin e).trans Set.mem_singleton_iff
  rw [hfin, Finset.sum_singleton]

section OneSidedCorner

variable {E₁ E₂ E₃ : DirectedGraph.{u}}
  (hE₁ : E₁.IsRowFinite) (hE₃ : E₃.IsRowFinite)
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
  (hsrc : ∀ v : E₃.Vertex, E₃.IsSource v →
    ∃ η : E₃.Edge, E₃.outEdges v = {η} ∧ E₃.inEdges (E₃.range η) = {η})

private lemma inl_ne_inr_of_bip
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    {e : E₃.Edge} {v : E₁.Vertex}
    (hr : E₃.range e = vEquiv (.inl v)) :
    E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) := by
  rcases hbip e with ⟨_, ⟨w, hw⟩⟩ | ⟨hs, _⟩
  · rw [hr] at hw; cases vEquiv.injective hw
  · exact hs

private lemma inr_ne_inl_of_bip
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

private lemma isFullProjection_sseLeft (hE₃ : E₃.IsRowFinite)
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

/-- Vertex projections $r_v \in C^*(E_3)$ ($v \in E_1^0$) for the SSE Cuntz–Krieger family. -/
noncomputable def sseFamilyP (v : E₁.Vertex) : E₃.CStarAlgebra :=
  E₃.p (vEquiv (.inl v))

/-- Partial isometries $u_{\theta_1(e)} \in C^*(E_3)$ ($e \in E_1^1$) for the SSE Cuntz–Krieger
family. -/
noncomputable def sseFamilyS (e : E₁.Edge) : E₃.CStarAlgebra :=
  E₃.pathElem (θ₁ e).1

lemma isCuntzKriegerFamily_sse
    (hE₁ : E₁.IsRowFinite) (hE₃ : E₃.IsRowFinite)
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    (hθ₁ : ∀ e : E₁.Edge,
      (θ₁ e).1.source = vEquiv (.inl (E₁.source e)) ∧
      (θ₁ e).1.range = vEquiv (.inl (E₁.range e)))
    (hsrc : ∀ v : E₃.Vertex, E₃.IsSource v →
      ∃ η : E₃.Edge, E₃.outEdges v = {η} ∧ E₃.inEdges (E₃.range η) = {η}) :
    E₁.IsCuntzKriegerFamily (sseFamilyP vEquiv) (sseFamilyS vEquiv θ₁) := by
  classical
  rw [isCuntzKriegerFamily_iff_inFinset hE₁]
  refine ⟨fun v ↦ E₃.isStarProjection_p _, fun v w hvw ↦ ?_, fun e ↦ ?_, fun v hv ↦ ?_⟩
  · exact E₃.p_mul_p_of_ne (fun h ↦ hvw (Sum.inl.inj (vEquiv.injective h)))
  · dsimp only [sseFamilyS, sseFamilyP]
    rw [← (hθ₁ e).1]
    exact star_pathElem_mul_pathElem hE₃ (θ₁ e).1
  · obtain ⟨e₀, he₀⟩ := not_isSource_iff.mp hv
    obtain ⟨a₂, a₁, ha, hp₀⟩ := exists_edges_of_length_eq_two (θ₁ e₀).2.1
    have ha₂_rng : E₃.range a₂ = vEquiv (.inl v) := by
      have hr := (hθ₁ e₀).2
      rw [hp₀, lengthTwoPathOfEdges_range] at hr
      exact hr.trans (congrArg (vEquiv ∘ Sum.inl) he₀)
    have hnot_src_v : ¬ E₃.IsSource (vEquiv (.inl v)) :=
      not_isSource_iff.mpr ⟨a₂, ha₂_rng⟩
    have hpv := (E₃.isCuntzKriegerFamily_p_s hE₃).p_eq_sum_inFinset hE₃ hnot_src_v
    have hinner (η₂ : E₃.inFinset hE₃ (vEquiv (.inl v))) :
        E₃.s η₂.1 * star (E₃.s η₂.1) =
          ∑ η₁ ∈ E₃.inFinset hE₃ (E₃.source η₂.1),
            (E₃.s η₂.1 * E₃.s η₁) * star (E₃.s η₂.1 * E₃.s η₁) := by
      have hη₂_rng : E₃.range η₂.1 = vEquiv (.inl v) := mem_inFinset_iff.mp η₂.2
      have hnot_src_s : ¬ E₃.IsSource (E₃.source η₂.1) := by
        intro hsrc_s
        obtain ⟨η, hout, hin⟩ := hsrc _ hsrc_s
        have hη₂_eq : η₂.1 = η := Set.mem_singleton_iff.mp (hout ▸ rfl)
        have ha₂_in : a₂ ∈ E₃.inEdges (vEquiv (.inl v)) := ha₂_rng
        rw [← hη₂_rng, hη₂_eq, hin, Set.mem_singleton_iff] at ha₂_in
        rw [ha₂_in] at ha
        rw [hη₂_eq] at hsrc_s
        exact (isSource_iff.mp hsrc_s) a₁ ha.symm
      have hps := (E₃.isCuntzKriegerFamily_p_s hE₃).p_eq_sum_inFinset hE₃ hnot_src_s
      calc E₃.s η₂.1 * star (E₃.s η₂.1)
          = (E₃.s η₂.1 * E₃.p (E₃.source η₂.1)) * star (E₃.s η₂.1) := by
              rw [(E₃.isCuntzKriegerFamily_p_s hE₃).s_mul_p_source]
        _ = E₃.s η₂.1 * (∑ η₁ ∈ E₃.inFinset hE₃ (E₃.source η₂.1),
              E₃.s η₁ * star (E₃.s η₁)) * star (E₃.s η₂.1) := by rw [hps]
        _ = ∑ η₁ ∈ E₃.inFinset hE₃ (E₃.source η₂.1),
              (E₃.s η₂.1 * E₃.s η₁) * star (E₃.s η₂.1 * E₃.s η₁) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun η₁ _ ↦ ?_
              rw [star_mul]; noncomm_ring
    dsimp only [sseFamilyP]
    rw [hpv, ← Finset.sum_attach (E₃.inFinset hE₃ (vEquiv (.inl v)))]
    simp_rw [hinner]
    have hsigma :
        (∑ x ∈ (E₃.inFinset hE₃ (vEquiv (.inl v))).attach,
          ∑ η₁ ∈ E₃.inFinset hE₃ (E₃.source x.1),
            (E₃.s x.1 * E₃.s η₁) * star (E₃.s x.1 * E₃.s η₁)) =
        ∑ x ∈ (E₃.inFinset hE₃ (vEquiv (.inl v))).attach.sigma
          (fun x ↦ (E₃.inFinset hE₃ (E₃.source x.1)).attach),
          (E₃.s x.1.1 * E₃.s x.2.1) * star (E₃.s x.1.1 * E₃.s x.2.1) := by
      simp_rw [← Finset.sum_attach (E₃.inFinset hE₃ (E₃.source _))]
      exact Finset.sum_sigma' (E₃.inFinset hE₃ (vEquiv (.inl v))).attach
        (fun x ↦ (E₃.inFinset hE₃ (E₃.source x.1)).attach)
        (fun x η₁ ↦ (E₃.s x.1 * E₃.s η₁.1) * star (E₃.s x.1 * E₃.s η₁.1))
    rw [hsigma]
    let f (x : Σ η₂ : E₃.inFinset hE₃ (vEquiv (.inl v)),
        E₃.inFinset hE₃ (E₃.source η₂.1)) : E₁.Edge :=
      θ₁.symm ⟨lengthTwoPathOfEdges x.1.1 x.2.1 (mem_inFinset_iff.mp x.2.2).symm,
        lengthTwoPathOfEdges_length _ _ _,
        inr_ne_inl_of_bip vEquiv hbip
          ((mem_inFinset_iff.mp x.2.2).trans
            (Exists.choose_spec (inl_ne_inr_of_bip vEquiv hbip
              (mem_inFinset_iff.mp x.1.2))).symm),
        ⟨v, (mem_inFinset_iff.mp x.1.2).symm⟩⟩
    have hf (x) : (θ₁ (f x)).1 =
        lengthTwoPathOfEdges x.1.1 x.2.1 (mem_inFinset_iff.mp x.2.2).symm :=
      congrArg Subtype.val (θ₁.apply_symm_apply _)
    refine Finset.sum_bij (fun x _ ↦ f x) ?_ ?_ ?_ ?_
    · intro x _
      rw [mem_inFinset_iff]
      apply Sum.inl.inj; apply vEquiv.injective
      calc vEquiv (.inl (E₁.range (f x)))
          = (θ₁ (f x)).1.range := (hθ₁ (f x)).2.symm
        _ = E₃.range x.1.1 := by rw [hf x]; rfl
        _ = vEquiv (.inl v) := mem_inFinset_iff.mp x.1.2
    · intro x _ y _ heq
      have hpath : (θ₁ (f x)).1 = (θ₁ (f y)).1 := congrArg (fun e ↦ (θ₁ e).1) heq
      rw [hf x, hf y] at hpath
      obtain ⟨h2, h1⟩ := lengthTwoPathOfEdges_injective hpath
      rcases x with ⟨x1, x2⟩
      rcases y with ⟨y1, y2⟩
      have hx1 : x1 = y1 := Subtype.ext h2
      subst hx1
      have hx2 : x2 = y2 := Subtype.ext h1
      subst hx2
      rfl
    · intro e he
      obtain ⟨η₂, η₁, hη, hp⟩ := exists_edges_of_length_eq_two (θ₁ e).2.1
      have hη₂_rng : E₃.range η₂ = vEquiv (.inl v) := by
        have hr := (hθ₁ e).2
        rw [hp, lengthTwoPathOfEdges_range] at hr
        exact hr.trans (congrArg (vEquiv ∘ Sum.inl) (mem_inFinset_iff.mp he))
      let x : Σ η₂ : E₃.inFinset hE₃ (vEquiv (.inl v)),
          E₃.inFinset hE₃ (E₃.source η₂.1) :=
        ⟨⟨η₂, mem_inFinset_iff.mpr hη₂_rng⟩, ⟨η₁, mem_inFinset_iff.mpr hη.symm⟩⟩
      refine ⟨x, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, ?_⟩
      apply θ₁.injective; apply Subtype.ext
      rw [hf x]
      exact hp.symm
    · intro x _
      dsimp only [sseFamilyS]
      rw [hf x, pathElem_lengthTwoPathOfEdges]

/-- The canonical $*$-homomorphism $C^*(E_1) \to C^*(E_3)$ induced by the SSE Cuntz–Krieger
family `sseFamilyP`, `sseFamilyS`. -/
noncomputable def sseHomLeft : E₁.CStarAlgebra →⋆ₙₐ[ℂ] E₃.CStarAlgebra :=
  E₁.liftCK hE₁ (isCuntzKriegerFamily_sse vEquiv θ₁ hE₁ hE₃ hbip hθ₁ hsrc)

private noncomputable def sseWeight : E₃.Edge → ℤ := by
  classical
  exact fun η ↦ if E₃.range η ∈ Set.range (vEquiv ∘ Sum.inl) then 1 else 0

private noncomputable def sseAction : TauCeti.CStarAction Circle E₃.CStarAlgebra :=
  E₃.weightedGaugeAction (sseWeight vEquiv)

private lemma sseWeight_eq_one_of_range_inl {η : E₃.Edge}
    (h : E₃.range η ∈ Set.range (vEquiv ∘ Sum.inl)) :
    sseWeight vEquiv η = 1 := by
  classical
  change (if E₃.range η ∈ Set.range (vEquiv ∘ Sum.inl) then (1 : ℤ) else 0) = 1
  exact ite_eq_left h

private lemma sseWeight_eq_zero_of_range_inr {η : E₃.Edge}
    (h : E₃.range η ∈ Set.range (vEquiv ∘ Sum.inr)) :
    sseWeight vEquiv η = 0 := by
  classical
  change (if E₃.range η ∈ Set.range (vEquiv ∘ Sum.inl) then (1 : ℤ) else 0) = 0
  refine ite_eq_right fun h' ↦ ?_
  rcases h with ⟨w, hw⟩; rcases h' with ⟨v, hv⟩
  cases vEquiv.injective (hw.trans hv.symm)

private lemma sseWeight_path_eq_one
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    (e : E₁.Edge) :
    (θ₁ e).1.weight (sseWeight vEquiv) = 1 := by
  obtain ⟨η₂, η₁, hη, hp⟩ := exists_edges_of_length_eq_two (θ₁ e).2.1
  rw [hp, weight_lengthTwoPathOfEdges]
  have h₂ : E₃.range η₂ ∈ Set.range (vEquiv ∘ Sum.inl) := by
    have hr := (θ₁ e).2.2.2; rwa [hp, lengthTwoPathOfEdges_range] at hr
  have h₁ : E₃.range η₁ ∈ Set.range (vEquiv ∘ Sum.inr) := by
    rw [← hη]
    exact inl_ne_inr_of_bip vEquiv hbip (Exists.choose_spec h₂).symm
  rw [sseWeight_eq_one_of_range_inl vEquiv h₂, sseWeight_eq_zero_of_range_inr vEquiv h₁]
  rfl

private lemma sseHomLeft_equivariant_of_weight (w : E₃.Edge → ℤ)
    (hw : ∀ e : E₁.Edge, (θ₁ e).1.weight w = 1) :
    TauCeti.CStarAction.IsEquivariant E₁.gaugeAction (E₃.weightedGaugeAction w)
      (sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc) := by
  rw [TauCeti.CStarAction.isEquivariant_iff]
  intro z
  suffices h : (sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc).comp
      (E₁.gaugeAction z).toNonUnitalStarAlgHom =
      (E₃.weightedGaugeAction w z).toNonUnitalStarAlgHom.comp
        (sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc) from
    fun a ↦ DFunLike.congr_fun h a
  apply E₁.cstarAlgebra_hom_ext
  · intro v
    change sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.gaugeAction z (E₁.p v)) =
      E₃.weightedGaugeAction w z (sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.p v))
    rw [E₁.gaugeAction_p]
    simp only [sseHomLeft, liftCK_p, sseFamilyP, weightedGaugeAction_p]
  · intro e
    change sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.gaugeAction z (E₁.s e)) =
      E₃.weightedGaugeAction w z (sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.s e))
    rw [E₁.gaugeAction_s, Circle.smul_def, map_smul]
    simp only [sseHomLeft, liftCK_s, sseFamilyS, weightedGaugeAction_pathElem]
    rw [hw e, zpow_one]
    rfl

lemma sseHomLeft_injective :
    Function.Injective (sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc) :=
  E₁.injective_of_gauge_equivariant hE₁ (sseAction vEquiv)
    (sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc)
    (sseHomLeft_equivariant_of_weight hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (sseWeight vEquiv)
      (sseWeight_path_eq_one vEquiv θ₁ hbip))
    fun v ↦ by
      simp only [sseHomLeft, liftCK_p, sseFamilyP]
      exact E₃.p_ne_zero hE₃ _

private def sseLiftRawLeft :
    ∀ {r s : E₁.Vertex}, E₁.RawPath r s → {p : E₃.Path // p.range = vEquiv (.inl r)}
  | _, _, .vertex v => ⟨Path.vertex (vEquiv (.inl v)), rfl⟩
  | _, _, .cons e raw' =>
    let ih := sseLiftRawLeft raw'
    ⟨(θ₁ e).1.append ih.1 ((hθ₁ e).1.trans ih.2.symm),
      by rw [Path.range_append]; exact (hθ₁ e).2⟩

private def sseLiftPathLeft (μ : E₁.Path) : E₃.Path :=
  (sseLiftRawLeft vEquiv θ₁ hθ₁ μ.raw).1

private lemma sseLiftPathLeft_range (μ : E₁.Path) :
    (sseLiftPathLeft vEquiv θ₁ hθ₁ μ).range = vEquiv (.inl μ.range) :=
  (sseLiftRawLeft vEquiv θ₁ hθ₁ μ.raw).2

private lemma sseLiftPathLeft_cons (e : E₁.Edge) (α : E₁.Path) (h : E₁.source e = α.range) :
    sseLiftPathLeft vEquiv θ₁ hθ₁ (Path.cons e α h) =
      (θ₁ e).1.append (sseLiftPathLeft vEquiv θ₁ hθ₁ α)
        ((hθ₁ e).1.trans ((congrArg (vEquiv ∘ Sum.inl) h).trans
          (sseLiftPathLeft_range vEquiv θ₁ hθ₁ α).symm)) := by
  rcases α with ⟨_, _, _⟩; cases h; rfl

private lemma sseLiftPathLeft_source (μ : E₁.Path) :
    (sseLiftPathLeft vEquiv θ₁ hθ₁ μ).source = vEquiv (.inl μ.source) := by
  rcases μ with ⟨r, s, raw⟩
  induction raw with
  | vertex v => rfl
  | cons e raw' ih =>
    change ((θ₁ e).1.append (sseLiftRawLeft vEquiv θ₁ hθ₁ raw').1
      ((hθ₁ e).1.trans (sseLiftRawLeft vEquiv θ₁ hθ₁ raw').2.symm)).source = _
    simp only [Path.source_append]
    exact ih

private lemma sseHomLeft_pathElem (μ : E₁.Path) :
    sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.pathElem μ) =
      E₃.pathElem (sseLiftPathLeft vEquiv θ₁ hθ₁ μ) := by
  rcases μ with ⟨r, s, raw⟩
  induction raw with
  | vertex v =>
    change sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.pathElem (Path.vertex v)) =
      E₃.pathElem (Path.vertex (vEquiv (.inl v)))
    rw [E₁.pathElem_vertex, E₃.pathElem_vertex]
    simp [sseHomLeft, sseFamilyP]
  | cons e raw' ih =>
    have hcons : (⟨E₁.range e, _, .cons e raw'⟩ : E₁.Path) =
        Path.cons e ⟨E₁.source e, _, raw'⟩ rfl := rfl
    rw [hcons, E₁.pathElem_cons, map_mul,
      show sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.s e) = sseFamilyS vEquiv θ₁ e from
        E₁.liftCK_s _ _ e, ih, sseLiftPathLeft_cons]
    exact (pathElem_append hE₃ _).symm

lemma sseHomLeft_mem_multiplierCorner (x : E₁.CStarAlgebra) :
    sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc x ∈
      (E₃.isStarProjection_vertexProj hE₃ (Set.range (vEquiv ∘ Sum.inl))).multiplierCorner := by
  classical
  let V₁ := Set.range (vEquiv ∘ Sum.inl)
  let B₁ := (E₃.isStarProjection_vertexProj hE₃ V₁).multiplierCorner
  have hadj : NonUnitalStarAlgebra.adjoin ℂ (Set.range E₁.p ∪ Set.range E₁.s) ≤
      B₁.comap (sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc) := by
    rw [NonUnitalStarAlgebra.adjoin_le_iff]
    rintro _ (⟨v, rfl⟩ | ⟨e, rfl⟩)
    · rw [SetLike.mem_coe, NonUnitalStarSubalgebra.mem_comap]
      simp only [sseHomLeft, liftCK_p, sseFamilyP]
      rw [IsStarProjection.mem_multiplierCorner_iff, E₃.vertexProj_fst_p hE₃ V₁,
        E₃.vertexProj_snd_p hE₃ V₁, ite_eq_left ⟨v, rfl⟩]
      exact ⟨rfl, rfl⟩
    · rw [SetLike.mem_coe, NonUnitalStarSubalgebra.mem_comap]
      simp only [sseHomLeft, liftCK_s, sseFamilyS]
      rw [IsStarProjection.mem_multiplierCorner_iff, E₃.vertexProj_fst_pathElem hE₃ V₁,
        E₃.vertexProj_snd_pathElem hE₃ V₁, ite_eq_left (θ₁ e).2.2.2, ite_eq_left (θ₁ e).2.2.1]
      exact ⟨rfl, rfl⟩
  have hcl : IsClosed
      (B₁.comap (sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc) : Set E₁.CStarAlgebra) :=
    (E₃.isStarProjection_vertexProj hE₃ V₁).isClosed_multiplierCorner.preimage
      (map_continuous (sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc))
  have htop : (NonUnitalStarAlgebra.adjoin ℂ (Set.range E₁.p ∪ Set.range E₁.s)).topologicalClosure ≤
      B₁.comap (sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc) :=
    fun _ hx ↦ hcl.closure_subset_iff.mpr hadj hx
  rw [E₁.topologicalClosure_adjoin_p_s] at htop
  exact htop trivial

private lemma exists_sseLiftPathLeft_of_even
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    {β : E₃.Path}
    (hrng : β.range ∈ Set.range (vEquiv ∘ Sum.inl)) (heven : Even β.length) :
    ∃ α : E₁.Path, sseLiftPathLeft vEquiv θ₁ hθ₁ α = β := by
  obtain ⟨n, hn⟩ := heven
  have hlen : β.length = 2 * n := by omega
  clear hn
  induction n generalizing β with
  | zero =>
    cases β using Path.inductionOn with
    | vertex w =>
      rcases hrng with ⟨v, rfl⟩
      exact ⟨Path.vertex v, rfl⟩
    | cons _ _ _ => simp at hlen
  | succ n ih =>
    cases β using Path.inductionOn with
    | vertex _ => simp at hlen
    | cons η₂ β' h₂ =>
      cases β' using Path.inductionOn with
      | vertex _ => simp at hlen; omega
      | cons η₁ β₀ h₁ =>
        have hlen₀ : β₀.length = 2 * n := by simp at hlen; omega
        have hη₂_rng : E₃.range η₂ ∈ Set.range (vEquiv ∘ Sum.inl) := hrng
        have hη₁_rng : E₃.range η₁ ∈ Set.range (vEquiv ∘ Sum.inr) := by
          have hsrc₂ := inl_ne_inr_of_bip vEquiv hbip (Exists.choose_spec hη₂_rng).symm
          rwa [h₂] at hsrc₂
        have hη₁_src : E₃.source η₁ ∈ Set.range (vEquiv ∘ Sum.inl) :=
          inr_ne_inl_of_bip vEquiv hbip (Exists.choose_spec hη₁_rng).symm
        have hβ₀_rng : β₀.range ∈ Set.range (vEquiv ∘ Sum.inl) := by rwa [← h₁]
        obtain ⟨α₀, hα₀⟩ := ih hβ₀_rng hlen₀
        let p₂ : LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inl)) (Set.range (vEquiv ∘ Sum.inl)) :=
          ⟨lengthTwoPathOfEdges η₂ η₁ h₂, lengthTwoPathOfEdges_length η₂ η₁ h₂, hη₁_src, hη₂_rng⟩
        let e := θ₁.symm p₂
        have he_eq : (θ₁ e).1 = lengthTwoPathOfEdges η₂ η₁ h₂ :=
          congrArg Subtype.val (θ₁.apply_symm_apply p₂)
        have hsrc_eq : E₁.source e = α₀.range := by
          apply Sum.inl.inj; apply vEquiv.injective
          calc vEquiv (.inl (E₁.source e)) = (θ₁ e).1.source := (hθ₁ e).1.symm
            _ = E₃.source η₁ := by rw [he_eq]; rfl
            _ = β₀.range := h₁
            _ = (sseLiftPathLeft vEquiv θ₁ hθ₁ α₀).range := congrArg Path.range hα₀.symm
            _ = vEquiv (.inl α₀.range) := sseLiftPathLeft_range vEquiv θ₁ hθ₁ α₀
        refine ⟨Path.cons e α₀ hsrc_eq, ?_⟩
        apply Path.eq_iff_range_eq_and_toList_eq.mpr
        refine ⟨?_, ?_⟩
        · rw [sseLiftPathLeft_range vEquiv θ₁ hθ₁, Path.range_cons]
          have hr := (hθ₁ e).2
          rw [he_eq] at hr
          exact hr.symm
        · rw [sseLiftPathLeft_cons, toList_append_path, he_eq, hα₀,
            toList_lengthTwoPathOfEdges η₂ η₁ (h₂.trans (Path.range_cons η₁ β₀ h₁)),
            Path.toList_cons, Path.toList_cons]
          rfl

private lemma bipartite_parity_of_range_inl
    (hbip : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl)))
    {β : E₃.Path}
    (hrng : β.range ∈ Set.range (vEquiv ∘ Sum.inl)) :
    (Even β.length ↔ β.source ∈ Set.range (vEquiv ∘ Sum.inl)) ∧
      (Odd β.length ↔ β.source ∈ Set.range (vEquiv ∘ Sum.inr)) := by
  have hdisj : Disjoint (Set.range (vEquiv ∘ Sum.inl)) (Set.range (vEquiv ∘ Sum.inr)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    cases vEquiv.injective hw
  have hmain : ∀ (n : ℕ) (γ : E₃.Path), γ.length = n →
      γ.range ∈ Set.range (vEquiv ∘ Sum.inl) →
      (Even γ.length ∧ γ.source ∈ Set.range (vEquiv ∘ Sum.inl)) ∨
      (Odd γ.length ∧ γ.source ∈ Set.range (vEquiv ∘ Sum.inr)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro γ hlen hr
      rcases n with _ | _ | n
      · cases γ using Path.inductionOn with
        | vertex v => exact Or.inl ⟨Even.zero, hr⟩
        | cons _ _ _ => simp at hlen
      · cases γ using Path.inductionOn with
        | vertex _ => simp at hlen
        | cons e γ' h =>
          cases γ' using Path.inductionOn with
          | vertex w =>
            have hs_inr : E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) :=
              inl_ne_inr_of_bip vEquiv hbip (Exists.choose_spec hr).symm
            refine Or.inr ⟨⟨0, by simp⟩, ?_⟩
            simpa [h] using hs_inr
          | cons _ _ _ => simp at hlen
      · cases γ using Path.inductionOn with
        | vertex _ => simp at hlen
        | cons e γ' h =>
          cases γ' using Path.inductionOn with
          | vertex _ => simp at hlen
          | cons f γ₀ hf =>
            have hlen₀ : γ₀.length = n := by simp at hlen; omega
            have hs_inr : E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) :=
              inl_ne_inr_of_bip vEquiv hbip (Exists.choose_spec hr).symm
            have hf_rng : E₃.range f ∈ Set.range (vEquiv ∘ Sum.inr) := by
              rw [h] at hs_inr; exact hs_inr
            have hf_inl : E₃.source f ∈ Set.range (vEquiv ∘ Sum.inl) :=
              inr_ne_inl_of_bip vEquiv hbip (Exists.choose_spec hf_rng).symm
            have hγ₀_rng : γ₀.range ∈ Set.range (vEquiv ∘ Sum.inl) := by rwa [← hf]
            rcases ih n (by omega) γ₀ hlen₀ hγ₀_rng with ⟨hev, hs⟩ | ⟨hod, hs⟩
            · obtain ⟨k, hk⟩ := hev
              exact Or.inl ⟨⟨k + 1, by simp only [Path.length_cons]; omega⟩, hs⟩
            · obtain ⟨k, hk⟩ := hod
              exact Or.inr ⟨⟨k + 1, by simp only [Path.length_cons]; omega⟩, hs⟩
  rcases hmain β.length β rfl hrng with ⟨hev, hs⟩ | ⟨hod, hs⟩
  · refine ⟨⟨fun _ ↦ hs, fun _ ↦ hev⟩, ⟨fun hod ↦ absurd hod (Nat.not_odd_iff_even.mpr hev),
      fun hs' ↦ absurd hs' (Set.disjoint_left.mp hdisj hs)⟩⟩
  · refine ⟨⟨fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hod),
      fun hs' ↦ absurd hs (Set.disjoint_left.mp hdisj hs')⟩, ⟨fun _ ↦ hs, fun _ ↦ hod⟩⟩

lemma pathElem_mul_star_mem_range_sseHomLeft {μ ν : E₃.Path}
    (hsrc_eq : μ.source = ν.source)
    (hμ_rng : μ.range ∈ Set.range (vEquiv ∘ Sum.inl))
    (hν_rng : ν.range ∈ Set.range (vEquiv ∘ Sum.inl)) :
    E₃.pathElem μ * star (E₃.pathElem ν) ∈
      (sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc).range := by
  let φ := sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc
  rcases Nat.even_or_odd μ.length with hev | hod
  · have hν_ev : Even ν.length :=
      ((bipartite_parity_of_range_inl vEquiv hbip hν_rng).1).mpr
        (hsrc_eq ▸
          ((bipartite_parity_of_range_inl vEquiv hbip hμ_rng).1).mp hev)
    obtain ⟨α₁, rfl⟩ :=
      exists_sseLiftPathLeft_of_even vEquiv θ₁ hθ₁ hbip hμ_rng hev
    obtain ⟨α₂, rfl⟩ :=
      exists_sseLiftPathLeft_of_even vEquiv θ₁ hθ₁ hbip hν_rng hν_ev
    have hα_src : α₁.source = α₂.source := by
      apply Sum.inl.inj; apply vEquiv.injective
      rw [← sseLiftPathLeft_source vEquiv θ₁ hθ₁ α₁,
        ← sseLiftPathLeft_source vEquiv θ₁ hθ₁ α₂]
      exact hsrc_eq
    refine ⟨E₁.pathElem α₁ * star (E₁.pathElem α₂), ?_⟩
    change sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.pathElem α₁ * star (E₁.pathElem α₂)) = _
    rw [map_mul, map_star, sseHomLeft_pathElem, sseHomLeft_pathElem]
  · have hν_od : Odd ν.length :=
      ((bipartite_parity_of_range_inl vEquiv hbip hν_rng).2).mpr
        (hsrc_eq ▸
          ((bipartite_parity_of_range_inl vEquiv hbip hμ_rng).2).mp hod)
    by_cases hs_src : E₃.IsSource μ.source
    · obtain ⟨η, hout, hin⟩ := hsrc _ hs_src
      obtain ⟨μ', e₁, h₁, rfl⟩ := exists_snoc_of_length_pos (Odd.pos hod)
      obtain ⟨ν', e₂, h₂, rfl⟩ := exists_snoc_of_length_pos (Odd.pos hν_od)
      have he₁_src : E₃.source e₁ = (μ'.snoc e₁ h₁).source := rfl
      have he₂_src : E₃.source e₂ = (μ'.snoc e₁ h₁).source := hsrc_eq.symm
      have he₁_eq : e₁ = η := Set.mem_singleton_iff.mp (hout ▸ he₁_src)
      have he₂_eq : e₂ = η := Set.mem_singleton_iff.mp (hout ▸ he₂_src)
      subst e₁; subst e₂
      have hμ'_ev : Even μ'.length := by
        rw [Path.length_snoc] at hod
        obtain ⟨k, hk⟩ := hod
        exact ⟨k, by omega⟩
      have hν'_ev : Even ν'.length := by
        rw [Path.length_snoc] at hν_od
        obtain ⟨k, hk⟩ := hν_od
        exact ⟨k, by omega⟩
      have hμ'_rng : μ'.range ∈ Set.range (vEquiv ∘ Sum.inl) := by
        simpa [Path.snoc_def] using hμ_rng
      have hν'_rng : ν'.range ∈ Set.range (vEquiv ∘ Sum.inl) := by
        simpa [Path.snoc_def] using hν_rng
      obtain ⟨α₁, hα₁⟩ :=
        exists_sseLiftPathLeft_of_even vEquiv θ₁ hθ₁ hbip hμ'_rng hμ'_ev
      obtain ⟨α₂, hα₂⟩ :=
        exists_sseLiftPathLeft_of_even vEquiv θ₁ hθ₁ hbip hν'_rng hν'_ev
      have hα_src : α₁.source = α₂.source := by
        apply Sum.inl.inj; apply vEquiv.injective
        rw [← sseLiftPathLeft_source vEquiv θ₁ hθ₁ α₁,
          ← sseLiftPathLeft_source vEquiv θ₁ hθ₁ α₂,
          hα₁, hα₂]
        exact h₁.trans h₂.symm
      have hprod : E₃.pathElem (μ'.snoc η h₁) * star (E₃.pathElem (ν'.snoc η h₂)) =
          E₃.pathElem μ' * star (E₃.pathElem ν') := by
        rw [Path.snoc_def, Path.snoc_def, pathElem_append hE₃, pathElem_append hE₃,
          pathElem_single, star_mul, ← mul_assoc, mul_assoc (E₃.pathElem μ'),
          ← p_range_eq_s_mul_star_s_of_inEdges_singleton hE₃ η hin,
          ← h₁, pathElem_mul_p_source]
      rw [hprod, ← hα₁, ← hα₂]
      refine ⟨E₁.pathElem α₁ * star (E₁.pathElem α₂), ?_⟩
      change sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.pathElem α₁ * star (E₁.pathElem α₂)) = _
      rw [map_mul, map_star, sseHomLeft_pathElem, sseHomLeft_pathElem]
    · have hps := (E₃.isCuntzKriegerFamily_p_s hE₃).p_eq_sum_inFinset hE₃ hs_src
      have hsum : E₃.pathElem μ * star (E₃.pathElem ν) =
          ∑ η ∈ (E₃.inFinset hE₃ μ.source).attach,
            E₃.pathElem (μ.snoc η.1 (mem_inFinset_iff.mp η.2).symm) *
              star (E₃.pathElem (ν.snoc η.1
                (hsrc_eq.symm.trans (mem_inFinset_iff.mp η.2).symm))) := by
        calc E₃.pathElem μ * star (E₃.pathElem ν)
            = (E₃.pathElem μ * E₃.p μ.source) * star (E₃.pathElem ν) := by
                rw [pathElem_mul_p_source]
          _ = E₃.pathElem μ * (∑ η ∈ E₃.inFinset hE₃ μ.source,
                E₃.s η * star (E₃.s η)) * star (E₃.pathElem ν) := by rw [hps]
          _ = ∑ η ∈ (E₃.inFinset hE₃ μ.source).attach,
                E₃.pathElem (μ.snoc η.1 (mem_inFinset_iff.mp η.2).symm) *
                  star (E₃.pathElem (ν.snoc η.1
                    (hsrc_eq.symm.trans (mem_inFinset_iff.mp η.2).symm))) := by
                rw [← Finset.sum_attach (E₃.inFinset hE₃ μ.source), Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun η _ ↦ ?_
                rw [Path.snoc_def, Path.snoc_def, pathElem_append hE₃, pathElem_append hE₃,
                  pathElem_single, star_mul]
                noncomm_ring
      rw [hsum]
      refine φ.range.toSubmodule.sum_mem fun η _ ↦ ?_
      have hμ_ev : Even (μ.snoc η.1 (mem_inFinset_iff.mp η.2).symm).length := by
        rw [Path.length_snoc]; obtain ⟨k, hk⟩ := hod; exact ⟨k + 1, by omega⟩
      have hν_ev :
          Even (ν.snoc η.1 (hsrc_eq.symm.trans (mem_inFinset_iff.mp η.2).symm)).length := by
        rw [Path.length_snoc]; obtain ⟨k, hk⟩ := hν_od; exact ⟨k + 1, by omega⟩
      have hμ'_rng : (μ.snoc η.1 (mem_inFinset_iff.mp η.2).symm).range ∈
          Set.range (vEquiv ∘ Sum.inl) := by simpa [Path.snoc_def] using hμ_rng
      have hν'_rng : (ν.snoc η.1 (hsrc_eq.symm.trans (mem_inFinset_iff.mp η.2).symm)).range ∈
          Set.range (vEquiv ∘ Sum.inl) := by simpa [Path.snoc_def] using hν_rng
      obtain ⟨α₁, hα₁⟩ :=
        exists_sseLiftPathLeft_of_even vEquiv θ₁ hθ₁ hbip hμ'_rng hμ_ev
      obtain ⟨α₂, hα₂⟩ :=
        exists_sseLiftPathLeft_of_even vEquiv θ₁ hθ₁ hbip hν'_rng hν_ev
      have hα_src : α₁.source = α₂.source := by
        apply Sum.inl.inj; apply vEquiv.injective
        rw [← sseLiftPathLeft_source vEquiv θ₁ hθ₁ α₁,
          ← sseLiftPathLeft_source vEquiv θ₁ hθ₁ α₂,
          hα₁, hα₂]
        rfl
      rw [← hα₁, ← hα₂]
      refine ⟨E₁.pathElem α₁ * star (E₁.pathElem α₂), ?_⟩
      change sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.pathElem α₁ * star (E₁.pathElem α₂)) = _
      rw [map_mul, map_star, sseHomLeft_pathElem, sseHomLeft_pathElem]

/-- Canonical $*$-isomorphism $\pi_1 : C^*(E_1) \simeq_{\star} P_1 C^*(E_3) P_1$ induced by
$s_e \mapsto u_{\theta_1(e)}$ and $p_v \mapsto r_v$. -/
noncomputable def sseLeftEquiv :
    E₁.CStarAlgebra ≃⋆ₐ[ℂ]
      (E₃.isStarProjection_vertexProj hE₃ (Set.range (vEquiv ∘ Sum.inl))).multiplierCorner := by
  classical
  let V₁ := Set.range (vEquiv ∘ Sum.inl)
  let hp₁ := E₃.isStarProjection_vertexProj hE₃ V₁
  let B₁ := hp₁.multiplierCorner
  let φ := sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc
  let ψ : E₁.CStarAlgebra →⋆ₙₐ[ℂ] B₁ :=
    { toFun := fun x ↦ ⟨φ x, sseHomLeft_mem_multiplierCorner hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc x⟩
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y ↦ Subtype.ext (map_add φ x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul φ c x)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x y)
      map_star' := fun x ↦ Subtype.ext (map_star φ x) }
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦
    sseHomLeft_injective hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (congrArg Subtype.val hxy)
  have hψ_isom : Isometry ψ :=
    AddMonoidHomClass.isometry_of_norm ψ (NonUnitalStarAlgHom.norm_map ψ hψ_inj)
  have hψ_closed : IsClosed (Set.range ψ) := hψ_isom.isClosedEmbedding.isClosed_range
  have hψ_surj : Function.Surjective ψ := by
    intro b
    have hK_cont : Continuous (fun z : E₃.CStarAlgebra ↦
        (⟨hp₁.compressCLM z, hp₁.compressCLM_mem_multiplierCorner z⟩ : B₁)) :=
      continuous_induced_rng.mpr hp₁.compressCLM.continuous
    have hmem : (⟨hp₁.compressCLM b.1, hp₁.compressCLM_mem_multiplierCorner b.1⟩ : B₁) ∈
        closure ((fun z : E₃.CStarAlgebra ↦
          (⟨hp₁.compressCLM z, hp₁.compressCLM_mem_multiplierCorner z⟩ : B₁)) ''
            (E₃.coreSpan : Set E₃.CStarAlgebra)) :=
      image_closure_subset_closure_image hK_cont ⟨b.1, E₃.dense_coreSpan hE₃ b.1, rfl⟩
    have hfix : (⟨hp₁.compressCLM b.1, hp₁.compressCLM_mem_multiplierCorner b.1⟩ : B₁) = b :=
      Subtype.ext (hp₁.compressCLM_eq_self_iff.mpr b.2)
    rw [hfix] at hmem
    refine closure_minimal ?_ hψ_closed hmem
    rintro _ ⟨z, hz, rfl⟩
    rw [E₃.coreSpan_def] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨μ, ν, hsrc_eq, rfl⟩
      have hcomp := E₃.compressCLM_vertexProj_pathElem_mul_star hE₃ V₁ μ ν
      by_cases hμν : μ.range ∈ V₁ ∧ ν.range ∈ V₁
      · rw [ite_eq_left hμν] at hcomp
        obtain ⟨a, ha⟩ := pathElem_mul_star_mem_range_sseHomLeft
          hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc hsrc_eq hμν.1 hμν.2
        exact ⟨a, Subtype.ext (ha.trans hcomp.symm)⟩
      · rw [ite_eq_right hμν] at hcomp
        exact ⟨0, Subtype.ext ((map_zero φ).trans hcomp.symm)⟩
    | zero => exact ⟨0, Subtype.ext (by simp)⟩
    | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, ha₁⟩; rcases ih₂ with ⟨a₂, ha₂⟩
      refine ⟨a₁ + a₂, Subtype.ext ?_⟩
      simp [map_add, congrArg Subtype.val ha₁, congrArg Subtype.val ha₂]
    | smul c _ _ ih =>
      rcases ih with ⟨a, ha⟩
      refine ⟨c • a, Subtype.ext ?_⟩
      simp [map_smul, congrArg Subtype.val ha]
  exact StarAlgEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩

@[simp, grind =]
theorem coe_sseLeftEquiv_p (v : E₁.Vertex) :
    ((sseLeftEquiv hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.p v) :
      (E₃.isStarProjection_vertexProj hE₃ (Set.range (vEquiv ∘ Sum.inl))).multiplierCorner) :
      E₃.CStarAlgebra) = E₃.p (vEquiv (.inl v)) := by
  change sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.p v) = _
  simp [sseHomLeft, sseFamilyP]

@[simp, grind =]
theorem coe_sseLeftEquiv_s (e : E₁.Edge) :
    ((sseLeftEquiv hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.s e) :
      (E₃.isStarProjection_vertexProj hE₃ (Set.range (vEquiv ∘ Sum.inl))).multiplierCorner) :
      E₃.CStarAlgebra) = E₃.pathElem (θ₁ e).1 := by
  change sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (E₁.s e) = _
  simp [sseHomLeft, sseFamilyS]

/-- Diagonal image equality $\pi_1(\mathcal{D}(E_1)) = P_1 \mathcal{D}(E_3)$ for `sseLeftEquiv`. -/
theorem sseLeftEquiv_diagonal :
    Subtype.val '' ((sseLeftEquiv hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc) ''
      (E₁.diagonal : Set E₁.CStarAlgebra)) =
      (E₃.vertexProj (Set.range (vEquiv ∘ Sum.inl))).fst ''
        (E₃.diagonal : Set E₃.CStarAlgebra) := by
  classical
  let V₁ := Set.range (vEquiv ∘ Sum.inl)
  let hp₁ := E₃.isStarProjection_vertexProj hE₃ V₁
  let π₁ := sseLeftEquiv hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc
  rw [E₃.vertexProj_fst_image_diagonal_eq_compressCLM hE₃ V₁]
  have hval : (fun a : E₁.CStarAlgebra ↦ ((π₁ a : hp₁.multiplierCorner) : E₃.CStarAlgebra)) =
      sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc := rfl
  rw [Set.image_image, hval]
  let φ := sseHomLeft hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc
  have hφ_inj := sseHomLeft_injective hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc
  have hφ_isom : Isometry φ :=
    AddMonoidHomClass.isometry_of_norm φ (NonUnitalStarAlgHom.norm_map φ hφ_inj)
  have hφ_diag_closed : IsClosed (φ '' (E₁.diagonal : Set E₁.CStarAlgebra)) :=
    hφ_isom.isClosedEmbedding.isClosedMap _ E₁.isClosed_diagonal
  have hcomp_diag_closed : IsClosed (hp₁.compressCLM '' (E₃.diagonal : Set E₃.CStarAlgebra)) := by
    have h1 : hp₁.compressCLM '' (E₃.diagonal : Set E₃.CStarAlgebra) =
        (E₃.diagonal : Set E₃.CStarAlgebra) ∩ (hp₁.multiplierCorner : Set E₃.CStarAlgebra) :=
      compressCLM_image_eq_inter_multiplierCorner hp₁ fun d hd ↦ by
        rw [E₃.compressCLM_vertexProj_eq_fst_of_mem_diagonal hE₃ V₁ hd]
        exact E₃.vertexProj_fst_mem_diagonal hE₃ V₁ hd
    rw [h1]
    exact E₃.isClosed_diagonal.inter hp₁.isClosed_multiplierCorner
  apply Set.Subset.antisymm
  · rw [E₁.coe_diagonal_eq_closure_span hE₁]
    refine (image_closure_subset_closure_image (map_continuous φ)).trans
      (closure_minimal ?_ hcomp_diag_closed)
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨α, rfl⟩
      rw [map_mul, map_star, sseHomLeft_pathElem]
      let β := sseLiftPathLeft vEquiv θ₁ hθ₁ α
      refine ⟨E₃.pathElem β * star (E₃.pathElem β), E₃.pathElem_mul_star_mem_diagonal β, ?_⟩
      have hcomp := E₃.compressCLM_vertexProj_pathElem_mul_star hE₃ V₁ β β
      have hβ : β.range ∈ V₁ :=
        ⟨α.range, (sseLiftPathLeft_range vEquiv θ₁ hθ₁ α).symm⟩
      rwa [ite_eq_left ⟨hβ, hβ⟩] at hcomp
    | zero => exact ⟨0, E₃.diagonal.zero_mem, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁, hd₁, h1⟩; rcases ih₂ with ⟨d₂, hd₂, h2⟩
      exact ⟨d₁ + d₂, E₃.diagonal.add_mem hd₁ hd₂, by rw [map_add, map_add, h1, h2]⟩
    | smul c _ _ ih =>
      rcases ih with ⟨d, hd, h1⟩
      exact ⟨c • d, E₃.diagonal.smul_mem c hd, by rw [map_smul, map_smul, h1]⟩
  · rw [E₃.coe_diagonal_eq_closure_span hE₃]
    refine (image_closure_subset_closure_image hp₁.compressCLM.continuous).trans
      (closure_minimal ?_ hφ_diag_closed)
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨β, rfl⟩
      rw [E₃.compressCLM_vertexProj_pathElem_mul_star hE₃ V₁ β β]
      by_cases hβ : β.range ∈ V₁
      · rw [ite_eq_left ⟨hβ, hβ⟩]
        rcases Nat.even_or_odd β.length with hev | hod
        · obtain ⟨α, rfl⟩ :=
            exists_sseLiftPathLeft_of_even vEquiv θ₁ hθ₁ hbip hβ hev
          refine ⟨E₁.pathElem α * star (E₁.pathElem α), E₁.pathElem_mul_star_mem_diagonal α, ?_⟩
          rw [map_mul, map_star, sseHomLeft_pathElem]
        · by_cases hs_src : E₃.IsSource β.source
          · obtain ⟨η, hout, hin⟩ := hsrc _ hs_src
            obtain ⟨β', e, h₁, rfl⟩ := exists_snoc_of_length_pos (Odd.pos hod)
            have he_eq : e = η := Set.mem_singleton_iff.mp (hout ▸ rfl)
            subst e
            have hβ'_ev : Even β'.length := by
              rw [Path.length_snoc] at hod; obtain ⟨k, hk⟩ := hod; exact ⟨k, by omega⟩
            have hβ'_rng : β'.range ∈ V₁ := by simpa [Path.snoc_def] using hβ
            obtain ⟨α, hα⟩ :=
              exists_sseLiftPathLeft_of_even vEquiv θ₁ hθ₁ hbip hβ'_rng hβ'_ev
            have hprod : E₃.pathElem (β'.snoc η h₁) * star (E₃.pathElem (β'.snoc η h₁)) =
                E₃.pathElem β' * star (E₃.pathElem β') := by
              rw [Path.snoc_def, pathElem_append hE₃, pathElem_single, star_mul, ← mul_assoc,
                mul_assoc (E₃.pathElem β'),
                ← p_range_eq_s_mul_star_s_of_inEdges_singleton hE₃ η hin,
                ← h₁, pathElem_mul_p_source]
            rw [hprod, ← hα]
            refine ⟨E₁.pathElem α * star (E₁.pathElem α), E₁.pathElem_mul_star_mem_diagonal α, ?_⟩
            rw [map_mul, map_star, sseHomLeft_pathElem]
          · have hps := (E₃.isCuntzKriegerFamily_p_s hE₃).p_eq_sum_inFinset hE₃ hs_src
            have hsum : E₃.pathElem β * star (E₃.pathElem β) =
                ∑ η ∈ (E₃.inFinset hE₃ β.source).attach,
                  E₃.pathElem (β.snoc η.1 (mem_inFinset_iff.mp η.2).symm) *
                    star (E₃.pathElem (β.snoc η.1 (mem_inFinset_iff.mp η.2).symm)) := by
              calc E₃.pathElem β * star (E₃.pathElem β)
                  = (E₃.pathElem β * E₃.p β.source) * star (E₃.pathElem β) := by
                      rw [pathElem_mul_p_source]
                _ = E₃.pathElem β * (∑ η ∈ E₃.inFinset hE₃ β.source,
                      E₃.s η * star (E₃.s η)) * star (E₃.pathElem β) := by rw [hps]
                _ = ∑ η ∈ (E₃.inFinset hE₃ β.source).attach,
                      E₃.pathElem (β.snoc η.1 (mem_inFinset_iff.mp η.2).symm) *
                        star (E₃.pathElem (β.snoc η.1 (mem_inFinset_iff.mp η.2).symm)) := by
                      rw [← Finset.sum_attach (E₃.inFinset hE₃ β.source), Finset.mul_sum,
                        Finset.sum_mul]
                      refine Finset.sum_congr rfl fun η _ ↦ ?_
                      rw [Path.snoc_def, pathElem_append hE₃, pathElem_single, star_mul]
                      noncomm_ring
            rw [hsum]
            have hterm (η : E₃.inFinset hE₃ β.source) :
                E₃.pathElem (β.snoc η.1 (mem_inFinset_iff.mp η.2).symm) *
                  star (E₃.pathElem (β.snoc η.1 (mem_inFinset_iff.mp η.2).symm)) ∈
                  φ '' (E₁.diagonal : Set E₁.CStarAlgebra) := by
              have hev' : Even (β.snoc η.1 (mem_inFinset_iff.mp η.2).symm).length := by
                rw [Path.length_snoc]; obtain ⟨k, hk⟩ := hod; exact ⟨k + 1, by omega⟩
              have hrng' : (β.snoc η.1 (mem_inFinset_iff.mp η.2).symm).range ∈ V₁ := by
                simpa [Path.snoc_def] using hβ
              obtain ⟨α, hα⟩ :=
                exists_sseLiftPathLeft_of_even vEquiv θ₁ hθ₁ hbip hrng' hev'
              rw [← hα]
              refine ⟨E₁.pathElem α * star (E₁.pathElem α), E₁.pathElem_mul_star_mem_diagonal α, ?_⟩
              rw [map_mul, map_star, sseHomLeft_pathElem]
            let φLin : E₁.CStarAlgebra →ₗ[ℂ] E₃.CStarAlgebra :=
              { toFun := φ, map_add' := map_add φ, map_smul' := map_smul φ }
            let M : Submodule ℂ E₃.CStarAlgebra := E₁.diagonal.toSubmodule.map φLin
            have hM : (M : Set E₃.CStarAlgebra) = φ '' (E₁.diagonal : Set E₁.CStarAlgebra) := rfl
            rw [← hM]
            exact M.sum_mem fun η _ ↦ hterm η
      · rw [ite_eq_right (fun h : β.range ∈ V₁ ∧ β.range ∈ V₁ ↦ hβ h.1)]
        exact ⟨0, E₁.diagonal.zero_mem, map_zero φ⟩
    | zero => exact ⟨0, E₁.diagonal.zero_mem, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁, hd₁, h1⟩; rcases ih₂ with ⟨d₂, hd₂, h2⟩
      exact ⟨d₁ + d₂, E₁.diagonal.add_mem hd₁ hd₂, by rw [map_add, map_add, h1, h2]⟩
    | smul c _ _ ih =>
      rcases ih with ⟨d, hd, h1⟩
      exact ⟨c • d, E₁.diagonal.smul_mem c hd, by rw [map_smul, map_smul, h1]⟩

end OneSidedCorner

/-- **Theorem 3.3**: if row-finite directed graphs $E_1$
and $E_2$ are elementary strong shift equivalent via $E_3$, then the vertex-subset multiplier
projections $P_1 = \sum_{v \in E_1^0} r_v$ and $P_2 = \sum_{v \in E_2^0} r_v$ in $M(C^*(E_3))$ are
complementary full $*$-projections, $C^*(E_3)$ carries a continuous circle action $\alpha$, and
there exist $*$-isomorphisms $\pi_1 : C^*(E_1) \simeq_{\star} P_1 C^*(E_3) P_1$ and
$\pi_2 : C^*(E_2) \simeq_{\star} P_2 C^*(E_3) P_2$ intertwining $\gamma^{E_1}$ and $\gamma^{E_2}$
with $\alpha$ and mapping $\mathcal{D}(E_1), \mathcal{D}(E_2)$ onto
$P_1 \mathcal{D}(E_3) P_1, P_2 \mathcal{D}(E_3) P_2$. -/
theorem morita_equivalence_sse {E₁ E₂ E₃ : DirectedGraph.{u}}
    (h : IsElementarySSEVia E₁ E₂ E₃) :
    ∃ (vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex),
      let V₁ := Set.range (vEquiv ∘ Sum.inl)
      let V₂ := Set.range (vEquiv ∘ Sum.inr)
      let P₁ := E₃.vertexProj V₁
      let P₂ := E₃.vertexProj V₂
      ∃ (hP₁ : P₁.IsFullProjection) (hP₂ : P₂.IsFullProjection),
        DoubleCentralizer.AreComplementaryProjections P₁ P₂ ∧
          ∃ (α : TauCeti.CStarAction Circle E₃.CStarAlgebra)
            (π₁ : E₁.CStarAlgebra ≃⋆ₐ[ℂ] hP₁.isStarProjection.multiplierCorner)
            (π₂ : E₂.CStarAlgebra ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner),
            (∀ (z : Circle) (a₁ : E₁.CStarAlgebra),
              (π₁ (E₁.gaugeAction z a₁) : E₃.CStarAlgebra) = α z (π₁ a₁ : E₃.CStarAlgebra)) ∧
            (∀ (z : Circle) (a₂ : E₂.CStarAlgebra),
              (π₂ (E₂.gaugeAction z a₂) : E₃.CStarAlgebra) = α z (π₂ a₂ : E₃.CStarAlgebra)) ∧
            Subtype.val '' (π₁ '' (E₁.diagonal : Set E₁.CStarAlgebra)) =
              hP₁.isStarProjection.compressCLM '' (E₃.diagonal : Set E₃.CStarAlgebra) ∧
            Subtype.val '' (π₂ '' (E₂.diagonal : Set E₂.CStarAlgebra)) =
              hP₂.isStarProjection.compressCLM '' (E₃.diagonal : Set E₃.CStarAlgebra) := by
  classical
  rcases h with ⟨hE₁, hE₂, hE₃, vEquiv, hbip, ⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩, hsrc⟩
  let V₁ := Set.range (vEquiv ∘ Sum.inl)
  let V₂ := Set.range (vEquiv ∘ Sum.inr)
  have hdisj : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]; rintro _ ⟨v, rfl⟩ ⟨w, hw⟩; cases vEquiv.injective hw
  have huniv : V₁ ∪ V₂ = Set.univ := by
    ext x; simp only [V₁, V₂, Set.mem_union, Set.mem_range, Function.comp_apply, Set.mem_univ,
      iff_true]
    obtain ⟨v | w, rfl⟩ := vEquiv.surjective x
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨w, rfl⟩
  have hP₁ : (E₃.vertexProj V₁).IsFullProjection :=
    isFullProjection_sseLeft vEquiv hE₃ hbip hsrc
  let vEquiv' : E₂.Vertex ⊕ E₁.Vertex ≃ E₃.Vertex :=
    (Equiv.sumComm E₂.Vertex E₁.Vertex).trans vEquiv
  have hr₁ : Set.range (vEquiv' ∘ Sum.inl) = V₂ := by ext x; simp [vEquiv', V₂]
  have hr₂ : Set.range (vEquiv' ∘ Sum.inr) = V₁ := by ext x; simp [vEquiv', V₁]
  have hbip' : ∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv' ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv' ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv' ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv' ∘ Sum.inl)) := by
    intro e; rw [hr₁, hr₂]; exact (hbip e).symm
  let cast₂ : LengthTwoPath E₃ V₂ V₂ ≃
      LengthTwoPath E₃ (Set.range (vEquiv' ∘ Sum.inl)) (Set.range (vEquiv' ∘ Sum.inl)) :=
    { toFun := fun p ↦ ⟨p.1, p.2.1, by rw [hr₁]; exact p.2.2.1, by rw [hr₁]; exact p.2.2.2⟩
      invFun := fun p ↦ ⟨p.1, p.2.1, by rw [← hr₁]; exact p.2.2.1, by rw [← hr₁]; exact p.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let θ₂' := θ₂.trans cast₂
  have hθ₂' : ∀ e : E₂.Edge,
      (θ₂' e).1.source = vEquiv' (.inl (E₂.source e)) ∧
      (θ₂' e).1.range = vEquiv' (.inl (E₂.range e)) := fun e ↦ hθ₂ e
  have hP₂ : (E₃.vertexProj V₂).IsFullProjection := by
    simpa only [hr₁] using isFullProjection_sseLeft vEquiv' hE₃ hbip' hsrc
  let π₁ := sseLeftEquiv hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc
  let π₂₀ := sseLeftEquiv hE₂ hE₃ vEquiv' hbip' θ₂' hθ₂' hsrc
  let π₂ : E₂.CStarAlgebra ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner :=
    { toFun := fun a ↦ ⟨(π₂₀ a).1, by simpa only [hr₁] using (π₂₀ a).2⟩
      invFun := fun b ↦ π₂₀.symm ⟨b.1, by simpa only [hr₁] using b.2⟩
      left_inv := fun a ↦ π₂₀.symm_apply_apply a
      right_inv := fun b ↦ Subtype.ext (congrArg Subtype.val (π₂₀.apply_symm_apply _))
      map_mul' := fun a b ↦ Subtype.ext (congrArg Subtype.val (map_mul π₂₀ a b))
      map_add' := fun a b ↦ Subtype.ext (congrArg Subtype.val (map_add π₂₀ a b))
      map_star' := fun a ↦ Subtype.ext (congrArg Subtype.val (map_star π₂₀ a))
      map_smul' := fun c a ↦ Subtype.ext (congrArg Subtype.val (map_smul π₂₀ c a)) }
  let α := sseAction vEquiv
  refine ⟨vEquiv, hP₁, hP₂, E₃.areComplementaryProjections_vertexProj hE₃ hdisj huniv,
    α, π₁, π₂, ?_, ?_, ?_, ?_⟩
  · exact (sseHomLeft_equivariant_of_weight hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc (sseWeight vEquiv)
      (sseWeight_path_eq_one vEquiv θ₁ hbip)).apply
  · refine (sseHomLeft_equivariant_of_weight hE₂ hE₃ vEquiv' hbip' θ₂' hθ₂' hsrc
      (sseWeight vEquiv) fun e ↦ ?_).apply
    obtain ⟨η₂, η₁, hη, hp⟩ := exists_edges_of_length_eq_two (θ₂' e).2.1
    rw [hp, weight_lengthTwoPathOfEdges]
    have h₂ : E₃.range η₂ ∈ V₂ := by
      have hr : (θ₂' e).1.range ∈ V₂ := (θ₂ e).2.2.2
      rwa [hp, lengthTwoPathOfEdges_range] at hr
    have h₁ : E₃.range η₁ ∈ V₁ := by
      rw [← hη]
      exact inr_ne_inl_of_bip vEquiv hbip (Exists.choose_spec h₂).symm
    rw [sseWeight_eq_zero_of_range_inr vEquiv h₂,
      sseWeight_eq_one_of_range_inl vEquiv h₁]
    rfl
  · rw [sseLeftEquiv_diagonal hE₁ hE₃ vEquiv hbip θ₁ hθ₁ hsrc,
      E₃.vertexProj_fst_image_diagonal_eq_compressCLM hE₃ V₁]
  · have hdiag₂ := sseLeftEquiv_diagonal hE₂ hE₃ vEquiv' hbip' θ₂' hθ₂' hsrc
    have hval₂ : Subtype.val '' (π₂ '' (E₂.diagonal : Set E₂.CStarAlgebra)) =
        Subtype.val '' (π₂₀ '' (E₂.diagonal : Set E₂.CStarAlgebra)) := rfl
    rw [hval₂, hdiag₂, E₃.vertexProj_fst_image_diagonal_eq_compressCLM hE₃]
    simp only [hr₁]

/-- Corollary of Theorem 3.3: elementary strong shift equivalent row-finite graphs have Morita
equivalent triples $(C^*(E_1), \gamma^{E_1}, \mathcal{D}(E_1))$ and
$(C^*(E_2), \gamma^{E_2}, \mathcal{D}(E_2))$. -/
theorem IsElementarySSEVia.areTripleMoritaEquivalent {E₁ E₂ E₃ : DirectedGraph.{u}}
    (h : IsElementarySSEVia E₁ E₂ E₃) :
    AreTripleMoritaEquivalent E₁.gaugeAction E₁.diagonal E₂.gaugeAction E₂.diagonal := by
  have hE₃ : E₃.IsRowFinite := h.2.2.1
  obtain ⟨vEquiv, hP₁, hP₂, hComp, α, π₁, π₂, hα₁, hα₂, hD₁, hD₂⟩ :=
    morita_equivalence_sse h
  exact AreTripleMoritaEquivalent.of_compressCLM E₃.CStarAlgebra
    (E₃.vertexProj (Set.range (vEquiv ∘ Sum.inl)))
    (E₃.vertexProj (Set.range (vEquiv ∘ Sum.inr)))
    hP₁ hP₂ hComp α E₃.diagonal π₁ π₂ hα₁ hα₂
    (fun _ hd ↦ E₃.vertexProj_fst_eq_snd_of_mem_diagonal hE₃ _ hd)
    (fun _ hd ↦ E₃.vertexProj_fst_eq_snd_of_mem_diagonal hE₃ _ hd)
    hD₁ hD₂

end MoritaEquivalenceSSE

end Papers.arxiv_2212_05481

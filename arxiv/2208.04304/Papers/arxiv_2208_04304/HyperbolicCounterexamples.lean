module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Dai, "A Remark on the Rigidity of
   Delaunay Triangulated Plane", arXiv:2208.04304 (v1), https://arxiv.org/abs/2208.04304. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04304.HyperbolicMaxPrinciples
public import Papers.arxiv_2208_04304.EuclideanMaxPrinciples

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact

/-!
# Sharpness Counterexamples for Hyperbolic Maximum Principles

This module formalizes in Lean with standard axioms two explicit sharpness counterexamples for the
compact-surface hyperbolic minimum principle (Section 3, Lemma 3.4 of Song Dai's paper *A Remark on
the Rigidity of Delaunay Triangulated Plane*, `arXiv:2208.04304v1`):

1. On the $6$-wheel triangulation `hyperbolicWheelComplex` (`Fin 7`, unique interior vertex `0`),
   two Delaunay hyperbolic geodesic embeddings are hyperbolically discretely conformal with a
   strictly positive conformal factor `u_h > 0` attaining its minimum at `0`, demonstrating that
   the truncation $\min\{u^h_j, 0\}$ cannot be omitted and that
   $\min_{j \in V^o}\{u^h_j, 0\} = \min_{j \in V}\{u^h_j, 0\} = 0$ does not imply $u^h \equiv 0$.
2. On the dividing-chord triangulation `chordComplex` (`Fin 5`, unique interior vertex `3`), two
   Delaunay hyperbolic geodesic embeddings are hyperbolically discretely conformal with
   `u_h 3 = 0 ≤ min (u_h v) 0` for all `v : Fin 5` yet `u_h 4 > 0`, demonstrating sharpness of the
   no-chordal-flap / interior-reachability hypothesis in `hyperbolic_compact_zero_of_interior_min`.

## Main declarations

- `hyperbolicWheelComplex`, `mem_hyperbolicWheelComplex_iff`,
  `hyperbolicWheelComplex_vertexLink_zero_isLinkCycle`,
  `hyperbolicWheelComplex_isLocallyFiniteSurface`, `hyperbolicWheelComplex_innerVertices_eq`.
- `hyperbolic_wheel_positive_counterexample`, `hyperbolic_compact_chord_counterexample`
  (all in namespace `Papers.«arxiv-2208.04304»`).

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 3, Lemma 3.4 (lines 226–230): sharpness counterexamples
  `hyperbolic_wheel_positive_counterexample` and `hyperbolic_compact_chord_counterexample`.
-/

public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti TauCeti.Green
open scoped ComplexConjugate Real

/-! ### 1. Shared Möbius, Barycentric, and Angle Helpers -/

section SharedHelpers

private lemma arccos_add_le_pi_of_nonneg {x y : ℝ} (h : 0 ≤ x + y) :
    Real.arccos x + Real.arccos y ≤ Real.pi := by
  have h1 : Real.arccos x ≤ Real.arccos (-y) := Real.arccos_le_arccos (by linarith)
  rw [Real.arccos_neg] at h1
  linarith

private lemma mobiusCenteredMetric_eq_norm_sub {V : Type*} {T : AbstractSimplicialComplex V}
    {φ_h : T.Realization → PoincareDisc} {z : V → ℂ}
    (hv : ∀ v : V, (PoincareDisc.toUnitDisc (φ_h (T.vertex v)) : ℂ) = z v) (i a b : V) :
    mobiusCenteredMetric T φ_h i a b =
      ‖(z a - z i) / (1 - starRingEnd ℂ (z i) * z a) -
        (z b - z i) / (1 - starRingEnd ℂ (z i) * z b)‖ := by
  simp only [mobiusCenteredMetric_apply, PoincareDisc.unitDiscMoebiusIsometryEquiv_apply,
    PoincareDisc.toUnitDisc_toPoincare, coe_unitDiscMoebius, hv]

private lemma mobius_sub_zero_eq {p w : ℂ} (hd : 1 - starRingEnd ℂ p * w ≠ 0) :
    (w - p) / (1 - starRingEnd ℂ p * w) - (-p) =
      ((1 - ‖p‖ ^ 2 : ℝ) : ℂ) * w / (1 - starRingEnd ℂ p * w) := by
  have hp : ((1 - ‖p‖ ^ 2 : ℝ) : ℂ) = 1 - p * starRingEnd ℂ p := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [hp, sub_neg_eq_add, div_add' _ _ _ hd]
  congr 1; ring

private lemma norm_sq_one_sub_conj_mul_of_eq_norm {p w : ℂ} {r : ℝ} (hp : ‖p‖ = r) (hw : ‖w‖ = r) :
    ‖(1 : ℂ) - starRingEnd ℂ p * w‖ ^ 2 = (1 - r ^ 2) ^ 2 + ‖w - p‖ ^ 2 := by
  have hp2 : p.re ^ 2 + p.im ^ 2 = r ^ 2 := by
    have h := Complex.normSq_eq_norm_sq p
    rw [hp, Complex.normSq_apply] at h; linarith
  have hw2 : w.re ^ 2 + w.im ^ 2 = r ^ 2 := by
    have h := Complex.normSq_eq_norm_sq w
    rw [hw, Complex.normSq_apply] at h; linarith
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  linear_combination (w.re ^ 2 + w.im ^ 2 - 1) * hp2 + (r ^ 2 - 1) * hw2

private lemma triCosAngle_mobius_of_eq_norm_center_zero {V : Type*}
    {T : AbstractSimplicialComplex V} {φ_h : T.Realization → PoincareDisc} {z : V → ℂ}
    (hv : ∀ v : V, (PoincareDisc.toUnitDisc (φ_h (T.vertex v)) : ℂ) = z v)
    {c a k : V} {r : ℝ} (hc : z c = 0) (ha : ‖z a‖ = r) (hk : ‖z k‖ = r) :
    0 ≤ triCosAngle (mobiusCenteredMetric T φ_h c) k c a := by
  have hm (p q : V) : mobiusCenteredMetric T φ_h c p q = ‖z p - z q‖ := by
    rw [mobiusCenteredMetric_eq_norm_sub hv, hc]; simp
  have hr : 0 ≤ r := ha ▸ norm_nonneg _
  rw [triCosAngle_def, hm k c, hm k a, hm c a, hc, sub_zero, zero_sub, norm_neg, ha, hk]
  refine div_nonneg (by nlinarith [sq_nonneg ‖z k - z a‖]) (by positivity)

private lemma triCosAngle_mobius_of_eq_norm_rim_zero {V : Type*}
    {T : AbstractSimplicialComplex V} {φ_h : T.Realization → PoincareDisc} {z : V → ℂ}
    (hv : ∀ v : V, (PoincareDisc.toUnitDisc (φ_h (T.vertex v)) : ℂ) = z v)
    {c a k : V} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc : z c = 0) (ha : ‖z a‖ = r) (hk : ‖z k‖ = r) :
    0 ≤ triCosAngle (mobiusCenteredMetric T φ_h a) k a c := by
  set p : ℂ := z a
  set w : ℂ := z k
  set d : ℂ := 1 - starRingEnd ℂ p * w
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hd_sq : ‖d‖ ^ 2 = (1 - r ^ 2) ^ 2 + ‖w - p‖ ^ 2 :=
    norm_sq_one_sub_conj_mul_of_eq_norm ha hk
  have hd_pos : 0 < ‖d‖ := by nlinarith [norm_nonneg d, sq_nonneg ‖w - p‖]
  have hd_ne : d ≠ 0 := norm_ne_zero_iff.mp hd_pos.ne'
  have hm_ka : mobiusCenteredMetric T φ_h a k a = ‖w - p‖ / ‖d‖ := by
    rw [mobiusCenteredMetric_eq_norm_sub hv]
    simp only [p, w, d, sub_self, zero_div, sub_zero, norm_div]
  have hm_kc : mobiusCenteredMetric T φ_h a k c = (1 - r ^ 2) * r / ‖d‖ := by
    rw [mobiusCenteredMetric_eq_norm_sub hv, hc]
    change ‖(w - p) / d - (0 - p) / (1 - starRingEnd ℂ p * 0)‖ = _
    rw [zero_sub, mul_zero, sub_zero, div_one, mobius_sub_zero_eq hd_ne, norm_div, norm_mul,
      ha, Complex.norm_real, Real.norm_of_nonneg h1r.le, hk]
  have hm_ac : mobiusCenteredMetric T φ_h a a c = r := by
    rw [mobiusCenteredMetric_eq_norm_sub hv, hc]
    change ‖(p - p) / (1 - starRingEnd ℂ p * p) - (0 - p) / (1 - starRingEnd ℂ p * 0)‖ = _
    rw [sub_self, zero_div, zero_sub, mul_zero, sub_zero, div_one, zero_sub, neg_neg, ha]
  rw [triCosAngle_def, hm_ka, hm_kc, hm_ac]
  refine div_nonneg ?_ (by positivity)
  have hnum : (‖w - p‖ / ‖d‖) ^ 2 + ((1 - r ^ 2) * r / ‖d‖) ^ 2 - r ^ 2 =
      (1 - r ^ 2) * ‖w - p‖ ^ 2 / ‖d‖ ^ 2 := by
    rw [div_pow, div_pow]
    field_simp [hd_pos.ne']
    rw [hd_sq]; ring
  rw [hnum]
  exact div_nonneg (mul_nonneg h1r.le (sq_nonneg _)) (sq_nonneg _)

private lemma finBaryEmbed_vertex {n : ℕ} {T : AbstractSimplicialComplex (Fin n)}
    (vtx : Fin n → ℂ) (v : Fin n) :
    (∑ w : Fin n, (T.vertex v).1 w • vtx w) = vtx v := by
  simp only [vertex_val]
  rw [Finset.sum_eq_single v (fun w _ hwv ↦ by simp [Finsupp.single_eq_of_ne hwv])
    (fun hv ↦ (hv (Finset.mem_univ v)).elim)]
  simp

private lemma finBaryEmbed_norm_lt_one {n : ℕ} {T : AbstractSimplicialComplex (Fin n)}
    {vtx : Fin n → ℂ} {M : ℝ} (hM : M < 1) (hv : ∀ v : Fin n, ‖vtx v‖ ≤ M) (x : T.Realization) :
    ‖∑ v : Fin n, x.1 v • vtx v‖ < 1 := by
  have hsum := Realization.sum_eq_one T x
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsum
  calc ‖∑ v : Fin n, x.1 v • vtx v‖
      ≤ ∑ v : Fin n, ‖x.1 v • vtx v‖ := norm_sum_le _ _
    _ ≤ ∑ v : Fin n, x.1 v * M := Finset.sum_le_sum fun v _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Realization.nonneg _ x v)]
        exact mul_le_mul_of_nonneg_left (hv v) (Realization.nonneg _ x v)
    _ = (∑ v : Fin n, x.1 v) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hsum, one_mul]
    _ < 1 := hM

private lemma finBaryEmbed_isGeodesicEmbedding {n : ℕ} {T : AbstractSimplicialComplex (Fin n)}
    (vtx : Fin n → ℂ)
    (hinj : Function.Injective fun x : T.Realization ↦ ∑ v : Fin n, x.1 v • vtx v) :
    IsGeodesicEmbedding T (fun x ↦ ∑ v : Fin n, x.1 v • vtx v) := by
  have hcont : Continuous (fun x : T.Realization ↦ ∑ v : Fin n, x.1 v • vtx v) :=
    continuous_finsetSum _ fun v _ ↦
      ((continuous_apply v).comp (continuous_realization_coe T)).smul continuous_const
  have _ : CompactSpace T.Realization := (compactSpace_realization_iff_finite T).mpr inferInstance
  refine ⟨(hcont.isClosedEmbedding hinj).isEmbedding, fun i j σ hij hσ hσ_eq ↦ ?_⟩
  have hσ_fin : σ = {i, j} := Finset.coe_inj.mp (by simpa using hσ_eq); subst hσ_fin
  dsimp only
  rw [finBaryEmbed_vertex, finBaryEmbed_vertex]
  ext z; constructor
  · rintro ⟨x, hx, rfl⟩
    have hsum_ij : x.1 i + x.1 j = 1 := by
      have hs1 := Realization.sum_eq_one T x
      rwa [Finsupp.sum, Finset.sum_subset hx (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        Finset.sum_pair hij] at hs1
    refine ⟨x.1 i, x.1 j, Realization.nonneg _ x i, Realization.nonneg _ x j, hsum_ij, ?_⟩
    dsimp only
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))
      (fun _ _ hv ↦ by simp [Finsupp.notMem_support_iff.mp fun h ↦ hv (hx h)]),
      Finset.sum_pair hij]
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    let f : Fin n →₀ ℝ := a • Finsupp.single i 1 + b • Finsupp.single j 1
    have hfa (v : Fin n) : f v = (if i = v then a else 0) + (if j = v then b else 0) := by
      simp [f, Finsupp.single_apply]
    have hf_supp : f.support ⊆ {i, j} := fun v hv ↦ by
      by_contra hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact Finsupp.mem_support_iff.mp hv (by simp [hfa, Ne.symm hn.1, Ne.symm hn.2])
    let x : T.Realization := T.faceInclusion ⟨{i, j}, hσ⟩ ⟨f, by
      simp only [Finset.coe_image, mem_standardSimplex_iff]
      refine ⟨fun v ↦ by rw [hfa]; split_ifs <;> linarith, ?_, hf_supp⟩
      rw [Finsupp.sum, Finset.sum_subset hf_supp (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        Finset.sum_pair hij]; simp [hfa, hij, hij.symm, hab]⟩
    have hx_val : x.1 = f := faceInclusion_val _ _ _
    refine ⟨x, by rw [mem_closedSimplex_iff, hx_val]; exact hf_supp, ?_⟩
    dsimp only
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))
      (fun _ _ hv ↦ by simp [Finsupp.notMem_support_iff.mp fun h ↦ hv (hf_supp (hx_val ▸ h))]),
      Finset.sum_pair hij]; simp [hx_val, hfa, hij, hij.symm]

end SharedHelpers

/-! ### 2. Six-Triangle Wheel Complex and Positive Conformal-Factor Counterexample -/

section WheelCounterexample

private def wheelTri : Fin 6 → Finset (Fin 7)
  | 0 => {0, 1, 2} | 1 => {0, 2, 3} | 2 => {0, 3, 4}
  | 3 => {0, 4, 5} | 4 => {0, 5, 6} | 5 => {0, 6, 1}

private def wheelTris : Finset (Finset (Fin 7)) := Finset.univ.image wheelTri

private lemma wheelCover (v : Fin 7) : ∃ t ∈ wheelTris, v ∈ t := by fin_cases v <;> decide

/-- Six-triangle wheel triangulation on `Fin 7` centered at `0` with cyclic boundary `1–2–3–4–5–6`.
-/
def hyperbolicWheelComplex : AbstractSimplicialComplex (Fin 7) :=
  AbstractSimplicialComplex.ofTriangles wheelTris wheelCover

/-- Face membership in `hyperbolicWheelComplex`: nonempty subsets of one of the six wheel
triangles `{0, 1, 2}`, `{0, 2, 3}`, `{0, 3, 4}`, `{0, 4, 5}`, `{0, 5, 6}`, `{0, 6, 1}`. -/
@[simp, grind =]
lemma mem_hyperbolicWheelComplex_iff {σ : Finset (Fin 7)} :
    σ ∈ hyperbolicWheelComplex ↔
      σ.Nonempty ∧
        (σ ⊆ {0, 1, 2} ∨ σ ⊆ {0, 2, 3} ∨ σ ⊆ {0, 3, 4} ∨
          σ ⊆ {0, 4, 5} ∨ σ ⊆ {0, 5, 6} ∨ σ ⊆ {0, 6, 1}) := by
  dsimp only [hyperbolicWheelComplex]
  rw [AbstractSimplicialComplex.mem_ofTriangles_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [wheelTris, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    Fin.isValue, Fin.exists_fin_zero, or_false]
  constructor
  · rintro ⟨t, rfl | rfl | rfl | rfl | rfl | rfl, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rintro (h | h | h | h | h | h)
    · exact ⟨{0, 1, 2}, Or.inl rfl, h⟩
    · exact ⟨{0, 2, 3}, Or.inr (Or.inl rfl), h⟩
    · exact ⟨{0, 3, 4}, Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact ⟨{0, 4, 5}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h⟩
    · exact ⟨{0, 5, 6}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h⟩
    · exact ⟨{0, 6, 1}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h⟩

private lemma wheelTri_card_three (t : Finset (Fin 7)) (ht : t ∈ wheelTris) : t.card = 3 := by
  simp only [wheelTris, Finset.mem_image, Finset.mem_univ, true_and] at ht
  obtain ⟨r, rfl⟩ := ht
  fin_cases r <;> decide

private def wheelHasTri (v u w : Fin 7) : Bool :=
  u != w && v != u && v != w &&
    (List.finRange 6).any fun r ↦ decide (v ∈ wheelTri r ∧ u ∈ wheelTri r ∧ w ∈ wheelTri r)

private def wheelHasEdge (v u : Fin 7) : Bool :=
  v != u && (List.finRange 6).any fun r ↦ decide (v ∈ wheelTri r ∧ u ∈ wheelTri r)

private lemma wheelComplex_link_adj_iff (v u w : Fin 7) :
    (hyperbolicWheelComplex.vertexLink v).oneSkeleton.Adj u w ↔ wheelHasTri v u w = true := by
  dsimp only [hyperbolicWheelComplex]
  rw [ofTriangles_vertexLink_adj]
  simp [wheelTris, wheelHasTri, and_assoc]

private lemma wheelComplex_link_vert_iff (v u : Fin 7) :
    u ∈ (hyperbolicWheelComplex.vertexLink v).vertices ↔ wheelHasEdge v u = true := by
  dsimp only [hyperbolicWheelComplex]
  rw [ofTriangles_vertexLink_mem_vertices]
  simp [wheelTris, wheelHasEdge, ne_comm]

private def wheelCycle : Fin 6 → Fin 7
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6

/-- The center vertex `0` of `hyperbolicWheelComplex` has a $6$-cycle vertex link. -/
theorem hyperbolicWheelComplex_vertexLink_zero_isLinkCycle :
    (hyperbolicWheelComplex.vertexLink 0).IsLinkCycle := by
  refine isLinkCycle_of_cyclic_enum (by omega : 3 ≤ 6)
    (ofTriangles_vertexLink_isPure_one wheelCover wheelTri_card_three 0)
    wheelCycle (by decide) ?_ ?_
  · have hverts : (hyperbolicWheelComplex.vertexLink 0).vertices =
        ↑(({1, 2, 3, 4, 5, 6} : Finset (Fin 7))) := by
      ext v; rw [wheelComplex_link_vert_iff]; fin_cases v <;> decide
    rw [hverts]
    ext v
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_range,
      Fin.exists_fin_succ, Fin.isValue, Fin.exists_fin_zero, or_false]
    simp [wheelCycle, eq_comm]
  · intro i j
    rw [wheelComplex_link_adj_iff, cycAdj_iff]
    fin_cases i <;> fin_cases j <;> decide

private def wheelLinkPath : Fin 7 → List (Fin 7)
  | 0 => [] | 1 => [6, 0, 2] | 2 => [1, 0, 3] | 3 => [2, 0, 4]
  | 4 => [3, 0, 5] | 5 => [4, 0, 6] | 6 => [5, 0, 1]

private def wheelChainP : List (Fin 7) → List (Fin 7 × Fin 7)
  | [] | [_] => []
  | a :: b :: r => (a, b) :: wheelChainP (b :: r)

private lemma wheel_reachable_of_chainP {G : SimpleGraph (Fin 7)} :
    ∀ {xs : List (Fin 7)}, (∀ p ∈ wheelChainP xs, G.Adj p.1 p.2) →
      ∀ u ∈ xs, ∀ v ∈ xs, G.Reachable u v
  | [], _, _, hu, _, _ => (List.not_mem_nil hu).elim
  | [_], _, _, hu, _, hv => by rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv]
  | a :: b :: r, hch, u, hu, v, hv => by
    have hab : G.Reachable a b := (hch (a, b) (by simp [wheelChainP])).reachable
    have ih := wheel_reachable_of_chainP (xs := b :: r)
      (fun p hp ↦ hch p (by simp [wheelChainP, hp]))
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · exact SimpleGraph.Reachable.refl _
    · exact hab.trans (ih b (by simp) v hv')
    · exact (ih u hu' b (by simp)).trans hab.symm
    · exact ih u hu' v hv'

private lemma wheelComplex_vertexLink_isLinkPath_of_ne_zero {v : Fin 7} (hv : v ≠ 0) :
    (hyperbolicWheelComplex.vertexLink v).IsLinkPath := by
  have hpure : (hyperbolicWheelComplex.vertexLink v).IsPure 1 :=
    ofTriangles_vertexLink_isPure_one wheelCover wheelTri_card_three v
  have hdeg_eq (u : Fin 7) :
      ({w : Fin 7 | (hyperbolicWheelComplex.vertexLink v).oneSkeleton.Adj u w}).ncard =
        ((List.finRange 7).filter (wheelHasTri v u)).length := by
    have hset : {w : Fin 7 | (hyperbolicWheelComplex.vertexLink v).oneSkeleton.Adj u w} =
        ↑(((List.finRange 7).filter (wheelHasTri v u)).toFinset) := by
      ext w
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
        List.mem_finRange, true_and, wheelComplex_link_adj_iff]
    rw [hset, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
  have hchk : (List.finRange 7).any (wheelHasEdge v) && (List.finRange 7).all (fun u ↦
      !wheelHasEdge v u || (decide (u ∈ wheelLinkPath v) &&
        (((List.finRange 7).filter (wheelHasTri v u)).length == 1 ||
         ((List.finRange 7).filter (wheelHasTri v u)).length == 2))) &&
      (wheelChainP (wheelLinkPath v)).all (fun p ↦ wheelHasTri v p.1 p.2) &&
      (((List.finRange 7).filter fun u ↦ wheelHasEdge v u &&
        (((List.finRange 7).filter (wheelHasTri v u)).length == 1)).length == 2) = true := by
    fin_cases v <;> first | exact absurd rfl hv | decide
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨u₀, -, hu₀⟩, hvu⟩, hch⟩, hdeg1⟩ := hchk
  have hinfo (u : Fin 7) (hu : u ∈ (hyperbolicWheelComplex.vertexLink v).vertices) :
      u ∈ wheelLinkPath v ∧ (((List.finRange 7).filter (wheelHasTri v u)).length = 1 ∨
        ((List.finRange 7).filter (wheelHasTri v u)).length = 2) :=
    (hvu u (List.mem_finRange u)).elim
      (fun h0 ↦ absurd ((wheelComplex_link_vert_iff v u).mp hu) (by rw [h0]; decide)) id
  refine PreAbstractSimplicialComplex.isLinkPath_iff.mpr
    ⟨PreAbstractSimplicialComplex.isFinite_of_finite _, hpure,
     PreAbstractSimplicialComplex.vertices_nonempty_iff.mp
       ⟨u₀, (wheelComplex_link_vert_iff v u₀).mpr hu₀⟩,
     fun u hu w hw ↦ wheel_reachable_of_chainP
       (fun p hp ↦ (wheelComplex_link_adj_iff v p.1 p.2).mpr (hch p hp))
       u (hinfo u hu).1 w (hinfo w hw).1,
     fun u hu ↦ by rw [hdeg_eq u]; exact (hinfo u hu).2, ?_⟩
  have hset : {u ∈ (hyperbolicWheelComplex.vertexLink v).vertices |
        ({w : Fin 7 | (hyperbolicWheelComplex.vertexLink v).oneSkeleton.Adj u w}).ncard = 1} =
      ↑(((List.finRange 7).filter fun u ↦ wheelHasEdge v u &&
        (((List.finRange 7).filter (wheelHasTri v u)).length == 1)).toFinset) := by
    ext u
    simp only [Set.mem_sep_iff, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
    rw [wheelComplex_link_vert_iff, hdeg_eq u]
  rw [hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _), hdeg1]

/-- `hyperbolicWheelComplex` is a locally finite triangulated surface (`IsPure 2`, `0` has a
$6$-cycle link, and `1..6` have path links). -/
theorem hyperbolicWheelComplex_isLocallyFiniteSurface :
    IsLocallyFiniteSurface hyperbolicWheelComplex := by
  refine ⟨PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_, fun v ↦ ?_⟩
  · have hσ' : σ ∈ hyperbolicWheelComplex := mem_toPreAbstractSimplicialComplex.mp hσ
    dsimp only [hyperbolicWheelComplex] at hσ'
    obtain ⟨hne, t, ht, hsub⟩ := AbstractSimplicialComplex.mem_ofTriangles_iff.mp hσ'
    refine ⟨t, mem_toPreAbstractSimplicialComplex.mpr ?_, hsub, wheelTri_card_three t ht⟩
    dsimp only [hyperbolicWheelComplex]
    exact AbstractSimplicialComplex.mem_ofTriangles_iff.mpr ⟨hne.mono hsub, t, ht, le_rfl⟩
  · by_cases hv : v = 0
    · exact Or.inl (hv ▸ hyperbolicWheelComplex_vertexLink_zero_isLinkCycle)
    · exact Or.inr (wheelComplex_vertexLink_isLinkPath_of_ne_zero hv)

/-- The set of interior vertices of `hyperbolicWheelComplex` is the singleton `{0}`. -/
theorem hyperbolicWheelComplex_innerVertices_eq :
    innerVertices hyperbolicWheelComplex Set.univ = {0} := by
  ext v
  rw [mem_innerVertices_iff, isInnerVertex_univ_iff, Set.mem_singleton_iff]
  refine ⟨fun hcyc ↦ ?_, fun hv ↦ hv ▸ hyperbolicWheelComplex_vertexLink_zero_isLinkCycle⟩
  by_contra hv
  have hpath := wheelComplex_vertexLink_isLinkPath_of_ne_zero hv
  obtain ⟨a, b, _, hend⟩ := Set.ncard_eq_two.mp (isLinkPath_iff.mp hpath).2.2.2.2.2
  have ha : a ∈ (hyperbolicWheelComplex.vertexLink v).vertices ∧
      ({w : Fin 7 | (hyperbolicWheelComplex.vertexLink v).oneSkeleton.Adj a w}).ncard = 1 :=
    (Set.ext_iff.mp hend a).mpr (by simp)
  have ha2 := (isLinkCycle_iff.mp hcyc).2.2.2.2 a ha.1
  omega

private noncomputable def wheelUnitVert : Fin 7 → ℂ
  | 0 => 0
  | 1 => 1
  | 2 => 1 / 2 + Complex.I * (Real.sqrt 3 / 2)
  | 3 => -1 / 2 + Complex.I * (Real.sqrt 3 / 2)
  | 4 => -1
  | 5 => -1 / 2 - Complex.I * (Real.sqrt 3 / 2)
  | 6 => 1 / 2 - Complex.I * (Real.sqrt 3 / 2)

private lemma wheelUnitVert_re : ∀ v : Fin 7,
    (wheelUnitVert v).re = match v with
      | 0 => 0 | 1 => 1 | 2 => 1 / 2 | 3 => -1 / 2 | 4 => -1 | 5 => -1 / 2 | 6 => 1 / 2
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by simp [wheelUnitVert]

private lemma wheelUnitVert_im : ∀ v : Fin 7,
    (wheelUnitVert v).im = match v with
      | 0 => 0 | 1 => 0 | 2 => Real.sqrt 3 / 2 | 3 => Real.sqrt 3 / 2
      | 4 => 0 | 5 => -(Real.sqrt 3 / 2) | 6 => -(Real.sqrt 3 / 2)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by simp [wheelUnitVert]

private lemma wheelUnitVert_norm_one {v : Fin 7} (hv : v ≠ 0) : ‖wheelUnitVert v‖ = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow]
  fin_cases v
  · exact absurd rfl hv
  all_goals simp only [wheelUnitVert_re, wheelUnitVert_im]; nlinarith [hsq3]

private lemma wheelUnitVert_norm_le_one (v : Fin 7) : ‖wheelUnitVert v‖ ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; simp [wheelUnitVert]
  · exact (wheelUnitVert_norm_one hv).le

private lemma wheelKleinEmbed_injective {s : ℝ} (hs : 0 < s) :
    Function.Injective fun x : hyperbolicWheelComplex.Realization ↦
      ∑ v : Fin 7, x.1 v • ((s : ℂ) * wheelUnitVert v) := by
  intro x y hxy
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let f (z : hyperbolicWheelComplex.Realization) : ℂ :=
    ∑ v : Fin 7, z.1 v • ((s : ℂ) * wheelUnitVert v)
  let A (z : hyperbolicWheelComplex.Realization) : ℝ :=
    (f z).re / s - (f z).im / (s * Real.sqrt 3)
  let B (z : hyperbolicWheelComplex.Realization) : ℝ :=
    2 * (f z).im / (s * Real.sqrt 3)
  have hAB (z : hyperbolicWheelComplex.Realization) :
      A z = z.1 1 - z.1 3 - z.1 4 + z.1 6 ∧ B z = z.1 2 + z.1 3 - z.1 5 - z.1 6 := by
    have hre : (f z).re =
        s * (z.1 1 + z.1 2 / 2 - z.1 3 / 2 - z.1 4 - z.1 5 / 2 + z.1 6 / 2) := by
      have h : (f z).re = ∑ v : Fin 7, z.1 v * (s * (wheelUnitVert v).re) := by simp [f]
      rw [h, Fin.sum_univ_seven]; simp only [Fin.isValue, wheelUnitVert_re]; ring
    have him : (f z).im =
        s * Real.sqrt 3 * (z.1 2 / 2 + z.1 3 / 2 - z.1 5 / 2 - z.1 6 / 2) := by
      have h : (f z).im = ∑ v : Fin 7, z.1 v * (s * (wheelUnitVert v).im) := by simp [f]
      rw [h, Fin.sum_univ_seven]; simp only [Fin.isValue, wheelUnitVert_im]; ring
    have hs_ne : s ≠ 0 := hs.ne'
    have hsr_ne : s * Real.sqrt 3 ≠ 0 := (mul_pos hs hsqrt3_pos).ne'
    dsimp only [A, B]; rw [hre, him]
    exact ⟨by field_simp [hs_ne, hsr_ne]; ring, by field_simp [hsr_ne]⟩
  have hrec (z : hyperbolicWheelComplex.Realization) :
      z.1 1 = max 0 (min (A z) (A z + B z)) ∧ z.1 2 = max 0 (min (B z) (A z + B z)) ∧
      z.1 3 = max 0 (min (-A z) (B z)) ∧ z.1 4 = max 0 (min (-A z) (-(A z + B z))) ∧
      z.1 5 = max 0 (min (-B z) (-(A z + B z))) ∧ z.1 6 = max 0 (min (A z) (-B z)) := by
    obtain ⟨hA, hB⟩ := hAB z
    have hnn (v : Fin 7) : 0 ≤ z.1 v := Realization.nonneg hyperbolicWheelComplex z v
    obtain ⟨_, hcases⟩ := mem_hyperbolicWheelComplex_iff.mp (support_mem hyperbolicWheelComplex z)
    have hz (v : Fin 7) {σ : Finset (Fin 7)} (hsub : z.1.support ⊆ σ) (hv : v ∉ σ) : z.1 v = 0 :=
      Finsupp.notMem_support_iff.mp fun h ↦ hv (hsub h)
    have h0L {a b : ℝ} (ha : a ≤ 0) : max 0 (min a b) = 0 :=
      max_eq_left ((min_le_left _ _).trans ha)
    have h0R {a b : ℝ} (hb : b ≤ 0) : max 0 (min a b) = 0 :=
      max_eq_left ((min_le_right _ _).trans hb)
    have h1L {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a = max 0 (min a b) := by
      rw [min_eq_left hab, max_eq_right ha]
    have h1R {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) : b = max 0 (min a b) := by
      rw [min_eq_right hba, max_eq_right hb]
    rcases hcases with h | h | h | h | h | h
    · have h3 := hz 3 h (by decide); have h4 := hz 4 h (by decide)
      have h5 := hz 5 h (by decide); have h6 := hz 6 h (by decide)
      have h10 := hnn 1; have h20 := hnn 2
      rw [hA, hB, h3, h4, h5, h6]
      exact ⟨(by rw [show z.1 1 - 0 - 0 + 0 = z.1 1 by ring]; exact h1L h10 (by linarith)),
        (by rw [show z.1 2 + 0 - 0 - 0 = z.1 2 by ring]; exact h1L h20 (by linarith)),
        (h0L (by linarith)).symm, (h0L (by linarith)).symm,
        (h0L (by linarith)).symm, (h0R (by linarith)).symm⟩
    · have h1 := hz 1 h (by decide); have h4 := hz 4 h (by decide)
      have h5 := hz 5 h (by decide); have h6 := hz 6 h (by decide)
      have h20 := hnn 2; have h30 := hnn 3
      rw [hA, hB, h1, h4, h5, h6]
      exact ⟨(h0L (by linarith)).symm,
        (by rw [show 0 - z.1 3 - 0 + 0 + (z.1 2 + z.1 3 - 0 - 0) = z.1 2 by ring]
            exact h1R h20 (by linarith)),
        (by rw [show -(0 - z.1 3 - 0 + 0) = z.1 3 by ring]
            exact h1L h30 (by linarith)),
        (h0R (by linarith)).symm, (h0L (by linarith)).symm, (h0L (by linarith)).symm⟩
    · have h1 := hz 1 h (by decide); have h2 := hz 2 h (by decide)
      have h5 := hz 5 h (by decide); have h6 := hz 6 h (by decide)
      have h30 := hnn 3; have h40 := hnn 4
      rw [hA, hB, h1, h2, h5, h6]
      exact ⟨(h0L (by linarith)).symm, (h0R (by linarith)).symm,
        (by rw [show 0 + z.1 3 - 0 - 0 = z.1 3 by ring]
            exact h1R h30 (by linarith)),
        (by rw [show -(0 - z.1 3 - z.1 4 + 0 + (0 + z.1 3 - 0 - 0)) = z.1 4 by ring]
            exact h1R h40 (by linarith)),
        (h0L (by linarith)).symm, (h0L (by linarith)).symm⟩
    · have h1 := hz 1 h (by decide); have h2 := hz 2 h (by decide)
      have h3 := hz 3 h (by decide); have h6 := hz 6 h (by decide)
      have h40 := hnn 4; have h50 := hnn 5
      rw [hA, hB, h1, h2, h3, h6]
      exact ⟨(h0L (by linarith)).symm, (h0L (by linarith)).symm, (h0R (by linarith)).symm,
        (by rw [show -(0 - 0 - z.1 4 + 0) = z.1 4 by ring]
            exact h1L h40 (by linarith)),
        (by rw [show -(0 + 0 - z.1 5 - 0) = z.1 5 by ring]
            exact h1L h50 (by linarith)),
        (h0L (by linarith)).symm⟩
    · have h1 := hz 1 h (by decide); have h2 := hz 2 h (by decide)
      have h3 := hz 3 h (by decide); have h4 := hz 4 h (by decide)
      have h50 := hnn 5; have h60 := hnn 6
      rw [hA, hB, h1, h2, h3, h4]
      exact ⟨(h0R (by linarith)).symm, (h0L (by linarith)).symm, (h0L (by linarith)).symm,
        (h0L (by linarith)).symm,
        (by rw [show -(0 - 0 - 0 + z.1 6 + (0 + 0 - z.1 5 - z.1 6)) = z.1 5 by ring]
            exact h1R h50 (by linarith)),
        (by rw [show 0 - 0 - 0 + z.1 6 = z.1 6 by ring]
            exact h1L h60 (by linarith))⟩
    · have h2 := hz 2 h (by decide); have h3 := hz 3 h (by decide)
      have h4 := hz 4 h (by decide); have h5 := hz 5 h (by decide)
      have h10 := hnn 1; have h60 := hnn 6
      rw [hA, hB, h2, h3, h4, h5]
      exact ⟨(by
          rw [show z.1 1 - 0 - 0 + z.1 6 + (0 + 0 - 0 - z.1 6) = z.1 1 by ring]
          exact h1R h10 (by linarith)),
        (h0L (by linarith)).symm, (h0L (by linarith)).symm, (h0L (by linarith)).symm,
        (h0R (by linarith)).symm,
        (by
          rw [show -(0 + 0 - 0 - z.1 6) = z.1 6 by ring]
          exact h1R h60 (by linarith))⟩
  have hAx : A x = A y := by simp only [A, f, hxy]
  have hBx : B x = B y := by simp only [B, f, hxy]
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hrec x
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := hrec y
  have h1 : x.1 1 = y.1 1 := by rw [hx1, hy1, hAx, hBx]
  have h2 : x.1 2 = y.1 2 := by rw [hx2, hy2, hAx, hBx]
  have h3 : x.1 3 = y.1 3 := by rw [hx3, hy3, hAx, hBx]
  have h4 : x.1 4 = y.1 4 := by rw [hx4, hy4, hAx, hBx]
  have h5 : x.1 5 = y.1 5 := by rw [hx5, hy5, hAx, hBx]
  have h6 : x.1 6 = y.1 6 := by rw [hx6, hy6, hAx, hBx]
  have hxsum := Realization.sum_eq_one hyperbolicWheelComplex x
  have hysum := Realization.sum_eq_one hyperbolicWheelComplex y
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_seven] at hxsum hysum
  have h0 : x.1 0 = y.1 0 := by linarith
  refine Subtype.ext (Finsupp.ext fun v ↦ ?_)
  fin_cases v <;> assumption

private lemma wheel_sharedEdge_cases {i j k₁ k₂ : Fin 7} (hkl : k₁ ≠ k₂)
    (hk₁ : IsTriangle hyperbolicWheelComplex i j k₁)
    (hk₂ : IsTriangle hyperbolicWheelComplex i j k₂) :
    (i = 0 ∧ j ≠ 0 ∧ k₁ ≠ 0 ∧ k₂ ≠ 0) ∨ (i ≠ 0 ∧ j = 0 ∧ k₁ ≠ 0 ∧ k₂ ≠ 0) := by
  have hb₁ : wheelHasTri k₁ i j = true :=
    (wheelComplex_link_adj_iff k₁ i j).mp (vertexLink_oneSkeleton_adj_iff_isTriangle.mpr hk₁.rot')
  have hb₂ : wheelHasTri k₂ i j = true :=
    (wheelComplex_link_adj_iff k₂ i j).mp (vertexLink_oneSkeleton_adj_iff_isTriangle.mpr hk₂.rot')
  clear hk₁ hk₂; revert i j k₁ k₂ hkl hb₁ hb₂; decide

private lemma wheel_poincare_embed_and_delaunay {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ φ_h : hyperbolicWheelComplex.Realization → PoincareDisc,
      IsHyperbolicGeodesicEmbedding hyperbolicWheelComplex φ_h ∧
      IsHyperbolicDelaunay hyperbolicWheelComplex φ_h ∧
      ∀ v : Fin 7, (PoincareDisc.toUnitDisc (φ_h (hyperbolicWheelComplex.vertex v)) : ℂ) =
        (r : ℂ) * wheelUnitVert v := by
  set s : ℝ := 2 * r / (1 + r ^ 2)
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    rw [div_lt_one (by positivity : 0 < 1 + r ^ 2)]; nlinarith [sq_nonneg (1 - r)]
  let vtx : Fin 7 → ℂ := fun v ↦ (s : ℂ) * wheelUnitVert v
  let ψ : hyperbolicWheelComplex.Realization → ℂ := fun x ↦ ∑ v : Fin 7, x.1 v • vtx v
  have hball : ∀ x : hyperbolicWheelComplex.Realization, ‖ψ x‖ < 1 :=
    finBaryEmbed_norm_lt_one hs1 fun v ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      nlinarith [wheelUnitVert_norm_le_one v]
  let φ_h : hyperbolicWheelComplex.Realization → PoincareDisc :=
    fun x ↦ poincareToKleinHomeomorph.symm (Complex.UnitDisc.mk (ψ x) (hball x))
  have hφ_emb : IsHyperbolicGeodesicEmbedding hyperbolicWheelComplex φ_h :=
    IsGeodesicEmbedding.kleinInv_isHyperbolicGeodesicEmbedding
      (finBaryEmbed_isGeodesicEmbedding vtx (wheelKleinEmbed_injective hs0)) hball
  have hvtx (v : Fin 7) :
      (PoincareDisc.toUnitDisc (φ_h (hyperbolicWheelComplex.vertex v)) : ℂ) =
        (r : ℂ) * wheelUnitVert v := by
    have hnorm : ‖(r : ℂ) * wheelUnitVert v‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      nlinarith [wheelUnitVert_norm_le_one v]
    let z : Complex.UnitDisc := Complex.UnitDisc.mk ((r : ℂ) * wheelUnitVert v) hnorm
    have hkm :
        Complex.UnitDisc.mk (ψ (hyperbolicWheelComplex.vertex v)) (hball _) = kleinMap z := by
      apply Complex.UnitDisc.coe_injective
      rw [Complex.UnitDisc.coe_mk, show ψ (hyperbolicWheelComplex.vertex v) = vtx v from
        finBaryEmbed_vertex vtx v, coe_kleinMap, Complex.UnitDisc.coe_mk]
      by_cases hv0 : v = 0
      · subst hv0; simp [vtx, wheelUnitVert]
      · have hn : ‖(r : ℂ) * wheelUnitVert v‖ = r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, wheelUnitVert_norm_one hv0,
            mul_one]
        rw [hn, Complex.real_smul]; dsimp only [vtx, s]; push_cast; ring
    simp only [φ_h, hkm, poincareToKleinHomeomorph_symm_apply, PoincareDisc.toUnitDisc_toPoincare,
      kleinInv_kleinMap, z, Complex.UnitDisc.coe_mk]
  have hnorm_rim {v : Fin 7} (hv : v ≠ 0) : ‖(r : ℂ) * wheelUnitVert v‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, wheelUnitVert_norm_one hv, mul_one]
  have h0 : (r : ℂ) * wheelUnitVert 0 = 0 := by simp [wheelUnitVert]
  have hdel : IsHyperbolicDelaunay hyperbolicWheelComplex φ_h := by
    intro i j k₁ k₂ hkl hk₁ hk₂
    rcases wheel_sharedEdge_cases hkl hk₁ hk₂ with
        ⟨rfl, hj, hk1, hk2⟩ | ⟨hi, rfl, hk1, hk2⟩
    · exact arccos_add_le_pi_of_nonneg (add_nonneg
        (triCosAngle_mobius_of_eq_norm_center_zero hvtx h0 (hnorm_rim hj) (hnorm_rim hk1))
        (triCosAngle_mobius_of_eq_norm_center_zero hvtx h0 (hnorm_rim hj) (hnorm_rim hk2)))
    · exact arccos_add_le_pi_of_nonneg (add_nonneg
        (triCosAngle_mobius_of_eq_norm_rim_zero hvtx hr0.le hr1 h0 (hnorm_rim hi) (hnorm_rim hk1))
        (triCosAngle_mobius_of_eq_norm_rim_zero hvtx hr0.le hr1 h0 (hnorm_rim hi) (hnorm_rim hk2)))
  exact ⟨φ_h, hφ_emb, hdel, hvtx⟩

/-- Sharpness counterexample on `hyperbolicWheelComplex` (`Fin 7`, unique interior vertex `0`):
there exist two Delaunay hyperbolic geodesic embeddings `φ_h, φ'_h` and a strictly positive
hyperbolic conformal factor `u_h : Fin 7 → ℝ` attaining its global minimum at `0`, so
`min_{v ∈ V^o} {u_h v, 0} = min_{v ∈ V} {u_h v, 0} = 0` while `∀ v, u_h v ≠ 0`. -/
theorem hyperbolic_wheel_positive_counterexample :
    ∃ (φ_h φ'_h : hyperbolicWheelComplex.Realization → PoincareDisc) (u_h : Fin 7 → ℝ),
      IsLocallyFiniteSurface hyperbolicWheelComplex ∧
        innerVertices hyperbolicWheelComplex Set.univ = {0} ∧
        IsHyperbolicGeodesicEmbedding hyperbolicWheelComplex φ_h ∧
        IsHyperbolicGeodesicEmbedding hyperbolicWheelComplex φ'_h ∧
        IsHyperbolicDelaunay hyperbolicWheelComplex φ_h ∧
        IsHyperbolicDelaunay hyperbolicWheelComplex φ'_h ∧
        (∀ a b : Fin 7, hyperbolicWheelComplex.oneSkeleton.Adj a b →
          inducedHyperbolicMetric hyperbolicWheelComplex φ'_h a b =
            hyperbolicConformalScale u_h
              (inducedHyperbolicMetric hyperbolicWheelComplex φ_h) a b) ∧
        (∀ v : Fin 7, 0 < u_h v) ∧
        (∀ v : Fin 7, u_h 0 ≤ u_h v) ∧
        (∀ v : Fin 7, min (u_h v) 0 = 0) ∧
        (∀ v : Fin 7, u_h v ≠ 0) := by
  obtain ⟨φ_h, hφ_emb, hφ_del, hvtx⟩ :=
    wheel_poincare_embed_and_delaunay (r := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨φ'_h, hφ'_emb, hφ'_del, hvtx'⟩ :=
    wheel_poincare_embed_and_delaunay (r := 1 / 4) (by norm_num) (by norm_num)
  let z : Fin 7 → ℂ := fun v ↦ ((1 / 8 : ℝ) : ℂ) * wheelUnitVert v
  let z' : Fin 7 → ℂ := fun v ↦ ((1 / 4 : ℝ) : ℂ) * wheelUnitVert v
  let u : Fin 7 → ℝ := fun _ ↦ Real.log 2
  let u_h : Fin 7 → ℝ := fun v ↦ u v + Real.log ((1 - ‖z v‖ ^ 2) / (1 - ‖z' v‖ ^ 2))
  have hz_lt (v : Fin 7) : ‖z v‖ < 1 := by
    dsimp only [z]; rw [← hvtx v]; exact (PoincareDisc.toUnitDisc _).norm_lt_one
  have hz'_lt (v : Fin 7) : ‖z' v‖ < 1 := by
    dsimp only [z']; rw [← hvtx' v]; exact (PoincareDisc.toUnitDisc _).norm_lt_one
  have hconf_euc : ∀ a b : Fin 7, hyperbolicWheelComplex.oneSkeleton.Adj a b →
      ‖z' a - z' b‖ = conformalScale u (fun p q ↦ ‖z p - z q‖) a b := fun a b _ ↦ by
    rw [conformalScale_apply]
    have hlog : Real.exp ((u a + u b) / 2) = 2 := by
      simp only [u, add_self_div_two, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hlog]
    have hsub : z' a - z' b = (2 : ℂ) * (z a - z b) := by simp only [z, z']; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_ofNat]
  have hconf : ∀ a b : Fin 7, hyperbolicWheelComplex.oneSkeleton.Adj a b →
      inducedHyperbolicMetric hyperbolicWheelComplex φ'_h a b =
        hyperbolicConformalScale u_h (inducedHyperbolicMetric hyperbolicWheelComplex φ_h) a b := by
    have h := (euclidean_iff_hyperbolic_discretelyConformal_vertices
      (T := hyperbolicWheelComplex) hz_lt hz'_lt u).mp hconf_euc
    intro a b hab
    rw [inducedHyperbolicMetric_apply, hvtx' a, hvtx' b, hyperbolicConformalScale_apply,
      inducedHyperbolicMetric_apply, hvtx a, hvtx b]
    simpa only [hyperbolicConformalScale_apply, z, z', u_h] using h a b hab
  have hu0 : u_h 0 = Real.log 2 := by simp [u_h, u, z, z', wheelUnitVert]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle_u0 (v : Fin 7) : u_h 0 ≤ u_h v := by
    by_cases hv0 : v = 0
    · subst hv0; exact le_rfl
    · rw [hu0]
      have hzv : ‖z v‖ = 1 / 8 := by simp [z, wheelUnitVert_norm_one hv0]
      have hz'v : ‖z' v‖ = 1 / 4 := by simp [z', wheelUnitVert_norm_one hv0]
      have hlog_pos : 0 < Real.log ((1 - ‖z v‖ ^ 2) / (1 - ‖z' v‖ ^ 2)) :=
        Real.log_pos (by rw [hzv, hz'v]; norm_num)
      dsimp only [u_h, u]; linarith
  have hpos (v : Fin 7) : 0 < u_h v := by linarith [hle_u0 v, hu0, hlog2_pos]
  exact ⟨φ_h, φ'_h, u_h, hyperbolicWheelComplex_isLocallyFiniteSurface,
    hyperbolicWheelComplex_innerVertices_eq, hφ_emb, hφ'_emb, hφ_del, hφ'_del, hconf,
    hpos, hle_u0, fun v ↦ min_eq_right (hpos v).le, fun v ↦ (hpos v).ne'⟩

end WheelCounterexample

/-! ### 3. Dividing-Chord Hyperbolic Counterexample on `chordComplex` -/

section HyperbolicChordCounterexample

private lemma mem_01_cases {a : Fin 5} (ha : a ∈ ({0, 1} : Finset (Fin 5))) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp_all

private lemma mem_012_cases {a : Fin 5} (ha : a ∈ ({0, 1, 2} : Finset (Fin 5))) :
    a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp_all

private lemma mem_0123_cases {a : Fin 5} (ha : a ∈ ({0, 1, 2, 3} : Finset (Fin 5))) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp_all

private noncomputable def hypChordParamVert (s t : ℝ) : Fin 5 → ℂ
  | 0 => (s : ℂ)
  | 1 => (s : ℂ) * (-1 / 2 + Complex.I * (Real.sqrt 3 / 2))
  | 2 => (s : ℂ) * (-1 / 2 - Complex.I * (Real.sqrt 3 / 2))
  | 3 => 0
  | 4 => (t : ℂ) * (1 / 2 + Complex.I * (Real.sqrt 3 / 2))

private lemma hypChordParamVert_re (s t : ℝ) : ∀ v : Fin 5,
    (hypChordParamVert s t v).re = match v with
      | 0 => s | 1 => s * (-1 / 2) | 2 => s * (-1 / 2) | 3 => 0 | 4 => t / 2
  | 0 | 1 | 2 | 3 | 4 => by simp [hypChordParamVert, div_eq_mul_inv]

private lemma hypChordParamVert_im (s t : ℝ) : ∀ v : Fin 5,
    (hypChordParamVert s t v).im = match v with
      | 0 => 0 | 1 => s * (Real.sqrt 3 / 2) | 2 => -(s * (Real.sqrt 3 / 2))
      | 3 => 0 | 4 => t * (Real.sqrt 3 / 2)
  | 0 | 1 | 2 | 3 | 4 => by simp [hypChordParamVert, mul_neg]

private lemma hypChordParamVert_norm {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : ∀ v : Fin 5,
    ‖hypChordParamVert s t v‖ = match v with
      | 0 => s | 1 => s | 2 => s | 3 => 0 | 4 => t := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro v
  fin_cases v
  · simp [hypChordParamVert, Real.norm_of_nonneg hs]
  · refine (sq_eq_sq₀ (norm_nonneg _) hs).mp ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hypChordParamVert_re,
      hypChordParamVert_im]
    dsimp only; linear_combination (s ^ 2 / 4) * hsq3
  · refine (sq_eq_sq₀ (norm_nonneg _) hs).mp ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hypChordParamVert_re,
      hypChordParamVert_im]
    dsimp only; linear_combination (s ^ 2 / 4) * hsq3
  · simp [hypChordParamVert]
  · refine (sq_eq_sq₀ (norm_nonneg _) ht).mp ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hypChordParamVert_re,
      hypChordParamVert_im]
    dsimp only; linear_combination (t ^ 2 / 4) * hsq3

private lemma hypChordRealization_support_props (x : chordComplex.Realization) :
    x.1 0 + x.1 1 + x.1 2 + x.1 3 + x.1 4 = 1 ∧
      (x.1 4 = 0 ∨ (x.1 2 = 0 ∧ x.1 3 = 0)) ∧
      (x.1 0 = 0 ∨ x.1 1 = 0 ∨ x.1 2 = 0) := by
  have hsum := Realization.sum_eq_one chordComplex x
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_five] at hsum
  obtain ⟨_, hcases⟩ := mem_chordComplex_iff.mp (support_mem chordComplex x)
  have hz {v : Fin 5} {σ : Finset (Fin 5)} (hsub : x.1.support ⊆ σ) (hv : v ∉ σ) : x.1 v = 0 :=
    Finsupp.notMem_support_iff.mp fun h ↦ hv (hsub h)
  rcases hcases with h0 | h1 | h2 | h3
  · exact ⟨hsum, Or.inl (hz h0 (by decide)), Or.inr (Or.inr (hz h0 (by decide)))⟩
  · exact ⟨hsum, Or.inl (hz h1 (by decide)), Or.inl (hz h1 (by decide))⟩
  · exact ⟨hsum, Or.inl (hz h2 (by decide)), Or.inr (Or.inl (hz h2 (by decide)))⟩
  · exact ⟨hsum, Or.inr ⟨hz h3 (by decide), hz h3 (by decide)⟩, Or.inr (Or.inr (hz h3 (by decide)))⟩

private lemma hypChordKleinEmbed_injective {s t : ℝ} (hs : 0 < s) (ht : s / 2 < t) :
    Function.Injective fun x : chordComplex.Realization ↦
      ∑ v : Fin 5, x.1 v • hypChordParamVert s t v := by
  intro x y hxy
  let f (z : chordComplex.Realization) : ℂ := ∑ v : Fin 5, z.1 v • hypChordParamVert s t v
  let ζ_bar : ℂ := 1 / 2 - Complex.I * (Real.sqrt 3 / 2)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hζ_re : ζ_bar.re = 1 / 2 := by simp [ζ_bar]
  have hζ_im : ζ_bar.im = -(Real.sqrt 3 / 2) := by simp [ζ_bar]
  have hre_im (z : chordComplex.Realization) :
      (f z).re = z.1 0 * s + z.1 1 * (s * (-1 / 2)) + z.1 2 * (s * (-1 / 2)) + z.1 4 * (t / 2) ∧
      (f z).im = z.1 1 * (s * (Real.sqrt 3 / 2)) - z.1 2 * (s * (Real.sqrt 3 / 2)) +
        z.1 4 * (t * (Real.sqrt 3 / 2)) := by
    have hre : (f z).re = ∑ v : Fin 5, z.1 v * (hypChordParamVert s t v).re := by simp [f]
    have him : (f z).im = ∑ v : Fin 5, z.1 v * (hypChordParamVert s t v).im := by simp [f]
    rw [hre, him, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [Fin.isValue, hypChordParamVert_re, hypChordParamVert_im]
    exact ⟨by ring, by ring⟩
  have hrot_re (z : chordComplex.Realization) :
      (ζ_bar * f z).re = (s / 2) * (z.1 0 + z.1 1) - s * z.1 2 + t * z.1 4 := by
    obtain ⟨hre, him⟩ := hre_im z
    rw [Complex.mul_re, hζ_re, hζ_im, hre, him]
    linear_combination ((z.1 1 - z.1 2) * s / 4 + z.1 4 * t / 4) * hsq3
  have hrot_im (z : chordComplex.Realization) :
      (ζ_bar * f z).im = (s * Real.sqrt 3 / 2) * (z.1 1 - z.1 0) := by
    obtain ⟨hre, him⟩ := hre_im z
    rw [Complex.mul_im, hζ_re, hζ_im, hre, him]; ring
  have hre_eq : (ζ_bar * f x).re = (ζ_bar * f y).re := congrArg (fun w ↦ (ζ_bar * w).re) hxy
  have him_eq : (ζ_bar * f x).im = (ζ_bar * f y).im := congrArg (fun w ↦ (ζ_bar * w).im) hxy
  rw [hrot_re x, hrot_re y] at hre_eq
  rw [hrot_im x, hrot_im y] at him_eq
  obtain ⟨hx_sum, hx_4, hx_012⟩ := hypChordRealization_support_props x
  obtain ⟨hy_sum, hy_4, hy_012⟩ := hypChordRealization_support_props y
  have hmax4 (z : chordComplex.Realization)
      (hsum : z.1 0 + z.1 1 + z.1 2 + z.1 3 + z.1 4 = 1)
      (h4 : z.1 4 = 0 ∨ (z.1 2 = 0 ∧ z.1 3 = 0)) :
      max (((s / 2) * (z.1 0 + z.1 1) - s * z.1 2 + t * z.1 4) - s / 2) 0 =
        (t - s / 2) * z.1 4 := by
    have hz2 := Realization.nonneg chordComplex z 2
    have hz3 := Realization.nonneg chordComplex z 3
    have hz4 := Realization.nonneg chordComplex z 4
    rcases h4 with hz40 | ⟨hz20, hz30⟩
    · rw [hz40, mul_zero, add_zero, mul_zero]
      refine max_eq_right ?_
      have hsum0 : z.1 0 + z.1 1 + z.1 2 + z.1 3 = 1 := by linarith
      have hlin : (s / 2) * (z.1 0 + z.1 1) - s * z.1 2 - s / 2 =
          -(3 / 2) * (s * z.1 2) - (1 / 2) * (s * z.1 3) := by linear_combination (s / 2) * hsum0
      rw [hlin]; linarith [mul_nonneg hs.le hz2, mul_nonneg hs.le hz3]
    · rw [hz20, mul_zero, sub_zero]
      have hsum0 : z.1 0 + z.1 1 + z.1 4 = 1 := by linarith
      have hlin : (s / 2) * (z.1 0 + z.1 1) + t * z.1 4 - s / 2 =
          (t - s / 2) * z.1 4 := by linear_combination (s / 2) * hsum0
      rw [hlin, max_eq_left (mul_nonneg (by linarith) hz4)]
  have hc4 : x.1 4 = y.1 4 := by
    have hm : max (((s / 2) * (x.1 0 + x.1 1) - s * x.1 2 + t * x.1 4) - s / 2) 0 =
        max (((s / 2) * (y.1 0 + y.1 1) - s * y.1 2 + t * y.1 4) - s / 2) 0 := by rw [hre_eq]
    rw [hmax4 x hx_sum hx_4, hmax4 y hy_sum hy_4] at hm
    exact mul_left_cancel₀ (by linarith : t - s / 2 ≠ 0) hm
  have hdiff10 : x.1 1 - x.1 0 = y.1 1 - y.1 0 :=
    mul_left_cancel₀ (by positivity : s * Real.sqrt 3 / 2 ≠ 0) him_eq
  have hx' : (s / 2) * (x.1 0 + x.1 1) - s * x.1 2 = (s / 2) * (y.1 0 + y.1 1) - s * y.1 2 := by
    have ht4 : t * x.1 4 = t * y.1 4 := by rw [hc4]
    linarith
  have hc02 : x.1 0 - x.1 2 = y.1 0 - y.1 2 :=
    mul_left_cancel₀ hs.ne' (by linear_combination hx' - (s / 2) * hdiff10)
  have hc12 : x.1 1 - x.1 2 = y.1 1 - y.1 2 := by linarith
  have hmin2 (z : chordComplex.Realization) (h012 : z.1 0 = 0 ∨ z.1 1 = 0 ∨ z.1 2 = 0) :
      min (min (z.1 0 - z.1 2) (z.1 1 - z.1 2)) 0 = -z.1 2 := by
    have hz0 := Realization.nonneg chordComplex z 0
    have hz1 := Realization.nonneg chordComplex z 1
    have hz2 := Realization.nonneg chordComplex z 2
    rcases h012 with h0 | h1 | h2
    · have hm1 : min (-z.1 2) (z.1 1 - z.1 2) = -z.1 2 := min_eq_left (by linarith)
      rw [h0, zero_sub, hm1, min_eq_left (by linarith)]
    · have hm1 : min (z.1 0 - z.1 2) (-z.1 2) = -z.1 2 := min_eq_right (by linarith)
      rw [h1, zero_sub, hm1, min_eq_left (by linarith)]
    · rw [h2, sub_zero, sub_zero, neg_zero, min_eq_right (le_min hz0 hz1)]
  have hc2 : x.1 2 = y.1 2 := by
    have hm : min (min (x.1 0 - x.1 2) (x.1 1 - x.1 2)) 0 =
        min (min (y.1 0 - y.1 2) (y.1 1 - y.1 2)) 0 := by rw [hc02, hc12]
    rw [hmin2 x hx_012, hmin2 y hy_012] at hm; linarith
  have hc0 : x.1 0 = y.1 0 := by linarith
  have hc1 : x.1 1 = y.1 1 := by linarith
  have hc3 : x.1 3 = y.1 3 := by linarith
  refine Subtype.ext (Finsupp.ext fun v ↦ ?_)
  fin_cases v <;> assumption

private lemma hypChord_sharedEdge_cases {i j k₁ k₂ : Fin 5} (hkl : k₁ ≠ k₂)
    (hk₁ : IsTriangle chordComplex i j k₁) (hk₂ : IsTriangle chordComplex i j k₂) :
    ((i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∧ (k₁ = 3 ∧ k₂ = 4 ∨ k₁ = 4 ∧ k₂ = 3)) ∨
      ((i = 3 ∧ j ∈ ({0, 1, 2} : Finset (Fin 5))) ∧
        k₁ ∈ ({0, 1, 2} : Finset (Fin 5)) ∧ k₂ ∈ ({0, 1, 2} : Finset (Fin 5))) ∨
      ((i ∈ ({0, 1, 2} : Finset (Fin 5)) ∧ j = 3) ∧
        k₁ ∈ ({0, 1, 2} : Finset (Fin 5)) ∧ k₂ ∈ ({0, 1, 2} : Finset (Fin 5))) := by
  have h1 := isTriangle_iff.mp hk₁
  have h2 := isTriangle_iff.mp hk₂
  rw [mem_chordComplex_iff] at h1 h2
  obtain ⟨h1a, h1b, h1c, -, h1d⟩ := h1
  obtain ⟨h2a, h2b, h2c, -, h2d⟩ := h2
  clear hk₁ hk₂
  revert i j k₁ k₂ hkl h1a h1b h1c h1d h2a h2b h2c h2d; decide

private lemma hypChord_chord01_delaunay {r t : ℝ} (hr : r = 1 / 100) (ht_lo : 1 / 2 ≤ t)
    (ht_hi : t < 1) {φ_h : chordComplex.Realization → PoincareDisc}
    (hvtx : ∀ v : Fin 5, (PoincareDisc.toUnitDisc (φ_h (chordComplex.vertex v)) : ℂ) =
      hypChordParamVert r t v)
    {a b : Fin 5} (ha : a ∈ ({0, 1} : Finset (Fin 5))) (hb : b ∈ ({0, 1} : Finset (Fin 5)))
    (hab : a ≠ b) :
    triAngle (mobiusCenteredMetric chordComplex φ_h a) 3 a b +
      triAngle (mobiusCenteredMetric chordComplex φ_h a) 4 a b ≤ Real.pi := by
  have hr0 : 0 < r := by rw [hr]; norm_num
  have hr1 : r < 1 := by rw [hr]; norm_num
  have ht0 : 0 < t := by linarith
  set p : ℂ := hypChordParamVert r t a
  set q : ℂ := hypChordParamVert r t b
  set w4 : ℂ := hypChordParamVert r t 4
  set d_q : ℂ := 1 - starRingEnd ℂ p * q
  have hp_norm : ‖p‖ = r := by
    dsimp only [p]; rw [hypChordParamVert_norm hr0.le ht0.le]
    rcases mem_01_cases ha with rfl | rfl <;> rfl
  have hq_norm : ‖q‖ = r := by
    dsimp only [q]; rw [hypChordParamVert_norm hr0.le ht0.le]
    rcases mem_01_cases hb with rfl | rfl <;> rfl
  have hw4_norm : ‖w4‖ = t := by dsimp only [w4]; rw [hypChordParamVert_norm hr0.le ht0.le]
  have hqp_sq : ‖q - p‖ ^ 2 = 3 * r ^ 2 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rcases mem_01_cases ha with rfl | rfl <;> rcases mem_01_cases hb with rfl | rfl
    · exact absurd rfl hab
    · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        hypChordParamVert_re, hypChordParamVert_re, hypChordParamVert_im, hypChordParamVert_im]
      dsimp only; linear_combination (r ^ 2 / 4) * hsq3
    · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        hypChordParamVert_re, hypChordParamVert_re, hypChordParamVert_im, hypChordParamVert_im]
      dsimp only; linear_combination (r ^ 2 / 4) * hsq3
    · exact absurd rfl hab
  have hdq_sq : ‖d_q‖ ^ 2 = 1 + r ^ 2 + r ^ 4 := by
    have h := norm_sq_one_sub_conj_mul_of_eq_norm hp_norm hq_norm
    change ‖d_q‖ ^ 2 = (1 - r ^ 2) ^ 2 + ‖q - p‖ ^ 2 at h
    rw [h, hqp_sq]; ring
  have hdq_ge1 : 1 ≤ ‖d_q‖ := (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
    (by rw [one_pow, hdq_sq]; nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)])
  have hdq_pos : 0 < ‖d_q‖ := by linarith
  have hdq_ne : d_q ≠ 0 := norm_ne_zero_iff.mp hdq_pos.ne'
  have hm_3a : mobiusCenteredMetric chordComplex φ_h a 3 a = r := by
    rw [mobiusCenteredMetric_eq_norm_sub hvtx]
    have h3 : hypChordParamVert r t 3 = 0 := rfl
    change ‖(hypChordParamVert r t 3 - p) / (1 - starRingEnd ℂ p * hypChordParamVert r t 3) -
      (p - p) / (1 - starRingEnd ℂ p * p)‖ = _
    rw [h3, zero_sub, mul_zero, sub_zero, div_one, sub_self, zero_div, sub_zero, norm_neg, hp_norm]
  have hm_3b : mobiusCenteredMetric chordComplex φ_h a 3 b = (1 - r ^ 2) * r / ‖d_q‖ := by
    rw [mobiusCenteredMetric_eq_norm_sub hvtx, norm_sub_rev]
    have h3 : hypChordParamVert r t 3 = 0 := rfl
    change ‖(q - p) / d_q -
      (hypChordParamVert r t 3 - p) / (1 - starRingEnd ℂ p * hypChordParamVert r t 3)‖ = _
    rw [h3, zero_sub, mul_zero, sub_zero, div_one, mobius_sub_zero_eq hdq_ne, norm_div, norm_mul,
      hp_norm, Complex.norm_real, Real.norm_of_nonneg (by nlinarith : 0 ≤ 1 - r ^ 2), hq_norm]
  have hm_ab : mobiusCenteredMetric chordComplex φ_h a a b = ‖q - p‖ / ‖d_q‖ := by
    rw [mobiusCenteredMetric_eq_norm_sub hvtx, norm_sub_rev]
    simp only [p, q, d_q, sub_self, zero_div, sub_zero, norm_div]
  have hcos3 : -(3 / 5 : ℝ) ≤ triCosAngle (mobiusCenteredMetric chordComplex φ_h a) 3 a b := by
    rw [triCosAngle_def, hm_3a, hm_3b, hm_ab]
    have hden_pos : 0 < 2 * r * ((1 - r ^ 2) * r / ‖d_q‖) := by
      have h1r : 0 < 1 - r ^ 2 := by nlinarith
      positivity
    rw [le_div_iff₀ hden_pos]
    have hLHS : -(3 / 5 : ℝ) * (2 * r * ((1 - r ^ 2) * r / ‖d_q‖)) ≤
        -(3 / 5 : ℝ) * (2 * r * ((1 - r ^ 2) * r / ‖d_q‖ ^ 2)) := by
      have hdiv_le : (1 - r ^ 2) * r / ‖d_q‖ ^ 2 ≤ (1 - r ^ 2) * r / ‖d_q‖ :=
        div_le_div_of_nonneg_left (by nlinarith) hdq_pos (by nlinarith)
      nlinarith
    have hdiff : r ^ 2 + ((1 - r ^ 2) * r / ‖d_q‖) ^ 2 - (‖q - p‖ / ‖d_q‖) ^ 2 -
        -(3 / 5 : ℝ) * (2 * r * ((1 - r ^ 2) * r / ‖d_q‖ ^ 2)) =
        r ^ 2 * (1 / 5 - 11 / 5 * r ^ 2 + 2 * r ^ 4) / ‖d_q‖ ^ 2 := by
      rw [div_pow, div_pow, hqp_sq]; field_simp [hdq_pos.ne']; rw [hdq_sq]; ring
    have hpos_num : 0 ≤ r ^ 2 * (1 / 5 - 11 / 5 * r ^ 2 + 2 * r ^ 4) / ‖d_q‖ ^ 2 := by
      refine div_nonneg ?_ (sq_nonneg _); rw [hr]; norm_num
    linarith
  have hcos4 : (3 / 5 : ℝ) ≤ triCosAngle (mobiusCenteredMetric chordComplex φ_h a) 4 a b := by
    set A := mobiusCenteredMetric chordComplex φ_h a 4 a
    set B := mobiusCenteredMetric chordComplex φ_h a 4 b
    set C := mobiusCenteredMetric chordComplex φ_h a a b
    have hC_le : C ≤ 1 / 50 := by
      rw [hm_ab]
      have hqp_le : ‖q - p‖ ≤ 2 * r :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [hqp_sq]; nlinarith)
      calc ‖q - p‖ / ‖d_q‖ ≤ ‖q - p‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hdq_ge1
        _ = ‖q - p‖ := div_one _
        _ ≤ 2 * r := hqp_le
        _ = 1 / 50 := by rw [hr]; norm_num
    have hA_ge : 2 / 5 ≤ A := by
      dsimp only [A]
      rw [mobiusCenteredMetric_eq_norm_sub hvtx]
      change 2 / 5 ≤ ‖(w4 - p) / (1 - starRingEnd ℂ p * w4) -
        (p - p) / (1 - starRingEnd ℂ p * p)‖
      rw [sub_self, zero_div, sub_zero, norm_div]
      have hnum_ge : 49 / 100 ≤ ‖w4 - p‖ := by
        have htri := norm_sub_norm_le w4 p
        rw [hw4_norm, hp_norm] at htri; linarith
      have hden_le : ‖(1 : ℂ) - starRingEnd ℂ p * w4‖ ≤ 101 / 100 := by
        calc ‖(1 : ℂ) - starRingEnd ℂ p * w4‖
            ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ p * w4‖ := norm_sub_le _ _
          _ = 1 + r * t := by rw [norm_one, norm_mul, Complex.norm_conj, hp_norm, hw4_norm]
          _ ≤ 101 / 100 := by rw [hr]; nlinarith
      have hden_pos : 0 < ‖(1 : ℂ) - starRingEnd ℂ p * w4‖ :=
        norm_pos_iff.mpr (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (by rw [hw4_norm]; exact ht_hi.le) (by rw [hp_norm]; exact hr1))
      rw [le_div_iff₀ hden_pos]; nlinarith
    have hB_ge : A - C ≤ B := by
      dsimp only [A, B, C]
      simp only [mobiusCenteredMetric_eq_norm_sub hvtx]
      have htri := norm_sub_le
        ((w4 - p) / (1 - starRingEnd ℂ p * w4) - (q - p) / d_q)
        ((p - p) / (1 - starRingEnd ℂ p * p) - (q - p) / d_q)
      have hsub : ((w4 - p) / (1 - starRingEnd ℂ p * w4) - (q - p) / d_q) -
          ((p - p) / (1 - starRingEnd ℂ p * p) - (q - p) / d_q) =
          (w4 - p) / (1 - starRingEnd ℂ p * w4) - (p - p) / (1 - starRingEnd ℂ p * p) := by abel
      rw [hsub] at htri; linarith
    have hB_pos : 0 < B := by linarith
    rw [triCosAngle_def]
    change 3 / 5 ≤ (A ^ 2 + B ^ 2 - C ^ 2) / (2 * A * B)
    rw [le_div_iff₀ (by positivity : 0 < 2 * A * B)]
    have hC_nn : 0 ≤ C := norm_nonneg _
    nlinarith [sq_nonneg (A - B)]
  exact arccos_add_le_pi_of_nonneg (by linarith)

private lemma hypChord_poincare_embed_and_delaunay {t : ℝ} (ht_lo : 1 / 2 ≤ t) (ht_hi : t < 1) :
    ∃ φ_h : chordComplex.Realization → PoincareDisc,
      IsHyperbolicGeodesicEmbedding chordComplex φ_h ∧
      IsHyperbolicDelaunay chordComplex φ_h ∧
      ∀ v : Fin 5, (PoincareDisc.toUnitDisc (φ_h (chordComplex.vertex v)) : ℂ) =
        hypChordParamVert (1 / 100) t v := by
  set r : ℝ := 1 / 100 with hr_eq
  have hr0 : 0 < r := by rw [hr_eq]; norm_num
  have hr1 : r < 1 := by rw [hr_eq]; norm_num
  have ht0 : 0 < t := by linarith
  set s_K : ℝ := 2 * r / (1 + r ^ 2)
  set t_K : ℝ := 2 * t / (1 + t ^ 2)
  have hsK0 : 0 < s_K := by positivity
  have hsK1 : s_K < 1 := by
    rw [div_lt_one (by positivity : 0 < 1 + r ^ 2)]; nlinarith [sq_nonneg (1 - r)]
  have htK0 : 0 < t_K := by positivity
  have htK1 : t_K < 1 := by
    rw [div_lt_one (by positivity : 0 < 1 + t ^ 2)]; nlinarith [sq_nonneg (1 - t)]
  have hsK_lt_tK : s_K / 2 < t_K := by
    have h1 : s_K < 1 / 10 := by dsimp only [s_K]; rw [hr_eq]; norm_num
    have h2 : 4 / 5 ≤ t_K := by rw [le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)]; nlinarith
    linarith
  let vtx : Fin 5 → ℂ := hypChordParamVert s_K t_K
  let ψ : chordComplex.Realization → ℂ := fun x ↦ ∑ v : Fin 5, x.1 v • vtx v
  have hball : ∀ x : chordComplex.Realization, ‖ψ x‖ < 1 :=
    finBaryEmbed_norm_lt_one (max_lt hsK1 htK1) fun v ↦ by
      dsimp only [vtx]; rw [hypChordParamVert_norm hsK0.le htK0.le]
      fin_cases v
      · exact le_max_left _ _
      · exact le_max_left _ _
      · exact le_max_left _ _
      · exact le_trans hsK0.le (le_max_left _ _)
      · exact le_max_right _ _
  let φ_h : chordComplex.Realization → PoincareDisc :=
    fun x ↦ poincareToKleinHomeomorph.symm (Complex.UnitDisc.mk (ψ x) (hball x))
  have hφ_emb : IsHyperbolicGeodesicEmbedding chordComplex φ_h :=
    IsGeodesicEmbedding.kleinInv_isHyperbolicGeodesicEmbedding
      (finBaryEmbed_isGeodesicEmbedding vtx (hypChordKleinEmbed_injective hsK0 hsK_lt_tK)) hball
  have hvtx (v : Fin 5) :
      (PoincareDisc.toUnitDisc (φ_h (chordComplex.vertex v)) : ℂ) = hypChordParamVert r t v := by
    have hnorm : ‖hypChordParamVert r t v‖ < 1 := by
      rw [hypChordParamVert_norm hr0.le ht0.le]
      fin_cases v <;> dsimp only <;> linarith
    let z : Complex.UnitDisc := Complex.UnitDisc.mk (hypChordParamVert r t v) hnorm
    have hkm : Complex.UnitDisc.mk (ψ (chordComplex.vertex v)) (hball _) = kleinMap z := by
      apply Complex.UnitDisc.coe_injective
      rw [Complex.UnitDisc.coe_mk, show ψ (chordComplex.vertex v) = vtx v from
        finBaryEmbed_vertex vtx v, coe_kleinMap, Complex.UnitDisc.coe_mk,
        hypChordParamVert_norm hr0.le ht0.le]
      fin_cases v <;>
        simp [vtx, hypChordParamVert, Complex.real_smul, s_K, t_K] <;> ring
    simp only [φ_h, hkm, poincareToKleinHomeomorph_symm_apply, PoincareDisc.toUnitDisc_toPoincare,
      kleinInv_kleinMap, z, Complex.UnitDisc.coe_mk]
  have hnorm_outer {v : Fin 5} (hv : v ∈ ({0, 1, 2} : Finset (Fin 5))) :
      ‖hypChordParamVert r t v‖ = r := by
    rw [hypChordParamVert_norm hr0.le ht0.le]
    rcases mem_012_cases hv with rfl | rfl | rfl <;> rfl
  have h3 : hypChordParamVert r t 3 = 0 := rfl
  have hdel : IsHyperbolicDelaunay chordComplex φ_h := by
    intro i j k₁ k₂ hkl hk₁ hk₂
    rcases hypChord_sharedEdge_cases hkl hk₁ hk₂ with
        ⟨hij, hk12⟩ | ⟨⟨rfl, hj⟩, hk₁_in, hk₂_in⟩ | ⟨⟨hi, rfl⟩, hk₁_in, hk₂_in⟩
    · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hypChord_chord01_delaunay hr_eq ht_lo ht_hi hvtx (by decide) (by decide) (by decide)
      · rw [add_comm]
        exact hypChord_chord01_delaunay hr_eq ht_lo ht_hi hvtx (by decide) (by decide) (by decide)
      · exact hypChord_chord01_delaunay hr_eq ht_lo ht_hi hvtx (by decide) (by decide) (by decide)
      · rw [add_comm]
        exact hypChord_chord01_delaunay hr_eq ht_lo ht_hi hvtx (by decide) (by decide) (by decide)
    · exact arccos_add_le_pi_of_nonneg (add_nonneg
        (triCosAngle_mobius_of_eq_norm_center_zero hvtx h3 (hnorm_outer hj) (hnorm_outer hk₁_in))
        (triCosAngle_mobius_of_eq_norm_center_zero hvtx h3 (hnorm_outer hj) (hnorm_outer hk₂_in)))
    · exact arccos_add_le_pi_of_nonneg (add_nonneg
        (triCosAngle_mobius_of_eq_norm_rim_zero hvtx hr0.le hr1 h3
          (hnorm_outer hi) (hnorm_outer hk₁_in))
        (triCosAngle_mobius_of_eq_norm_rim_zero hvtx hr0.le hr1 h3
          (hnorm_outer hi) (hnorm_outer hk₂_in)))
  exact ⟨φ_h, hφ_emb, hdel, hvtx⟩

/-- Sharpness counterexample on `chordComplex` (`Fin 5`, unique interior vertex `3`): there exist
two Delaunay hyperbolic geodesic embeddings `φ_h, φ'_h` of the connected compact triangulated disk
`chordComplex` that are hyperbolically discretely conformal with factor `u_h : Fin 5 → ℝ` satisfying
`u_h 3 = 0 ≤ min (u_h v) 0` for all `v : Fin 5`, yet `u_h 4 ≠ 0` across the dividing chord
`{0, 1}`. -/
theorem hyperbolic_compact_chord_counterexample :
    ∃ (φ_h φ'_h : chordComplex.Realization → PoincareDisc) (u_h : Fin 5 → ℝ),
      IsLocallyFiniteSurface chordComplex ∧
        chordComplex.oneSkeleton.Connected ∧
        IsHyperbolicGeodesicEmbedding chordComplex φ_h ∧
        IsHyperbolicGeodesicEmbedding chordComplex φ'_h ∧
        IsHyperbolicDelaunay chordComplex φ_h ∧
        IsHyperbolicDelaunay chordComplex φ'_h ∧
        (∀ a b : Fin 5, chordComplex.oneSkeleton.Adj a b →
          inducedHyperbolicMetric chordComplex φ'_h a b =
            hyperbolicConformalScale u_h (inducedHyperbolicMetric chordComplex φ_h) a b) ∧
        (3 : Fin 5) ∈ innerVertices chordComplex Set.univ ∧
        (∀ v : Fin 5, u_h 3 ≤ min (u_h v) 0) ∧
        u_h 3 = 0 ∧
        u_h 4 ≠ 0 := by
  obtain ⟨φ_h, hφ_emb, hφ_del, hvtx⟩ :=
    hypChord_poincare_embed_and_delaunay (t := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨φ'_h, hφ'_emb, hφ'_del, hvtx'⟩ :=
    hypChord_poincare_embed_and_delaunay (t := 3 / 4) (by norm_num) (by norm_num)
  set r : ℝ := 1 / 100
  set d : ℝ := inducedHyperbolicMetric chordComplex φ_h 0 4
  set d' : ℝ := inducedHyperbolicMetric chordComplex φ'_h 0 4
  have hd_pos : 0 < d := hφ_emb.inducedHyperbolicMetric_pos_of_ne (by decide)
  have hd'_pos : 0 < d' := hφ'_emb.inducedHyperbolicMetric_pos_of_ne (by decide)
  have hsd_pos : 0 < Real.sinh (d / 2) := Real.sinh_pos_iff.mpr (half_pos hd_pos)
  have hsd'_pos : 0 < Real.sinh (d' / 2) := Real.sinh_pos_iff.mpr (half_pos hd'_pos)
  let c₄ : ℝ := 2 * Real.log (Real.sinh (d' / 2) / Real.sinh (d / 2))
  let u_h : Fin 5 → ℝ := ![0, 0, 0, 0, c₄]
  have hfl_sq (t : ℝ) (a : Fin 5) (ha : a ∈ ({0, 1} : Finset (Fin 5))) :
      ‖hypChordParamVert r t a - hypChordParamVert r t 4‖ ^ 2 = t ^ 2 - r * t + r ^ 2 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rcases mem_01_cases ha with rfl | rfl <;>
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        hypChordParamVert_re, hypChordParamVert_re, hypChordParamVert_im, hypChordParamVert_im] <;>
      dsimp only <;>
      first | linear_combination (t ^ 2 / 4) * hsq3 | linear_combination ((r - t) ^ 2 / 4) * hsq3
  have hsinh_flap (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (ψ : chordComplex.Realization → PoincareDisc)
      (hψ : ∀ v : Fin 5, (PoincareDisc.toUnitDisc (ψ (chordComplex.vertex v)) : ℂ) =
        hypChordParamVert r t v)
      (a : Fin 5) (ha : a ∈ ({0, 1} : Finset (Fin 5))) :
      Real.sinh (inducedHyperbolicMetric chordComplex ψ a 4 / 2) ^ 2 =
        (t ^ 2 - r * t + r ^ 2) / ((1 - r ^ 2) * (1 - t ^ 2)) := by
    have hna : ‖hypChordParamVert r t a‖ = r := by
      rw [hypChordParamVert_norm (by norm_num [r]) ht0]
      rcases mem_01_cases ha with rfl | rfl <;> rfl
    have hn4 : ‖hypChordParamVert r t 4‖ = t := by
      rw [hypChordParamVert_norm (by norm_num [r]) ht0]
    rw [inducedHyperbolicMetric_apply, hψ a, hψ 4,
      sinh_half_poincareDist_eq (by rw [hna]; norm_num [r]) (by rw [hn4]; exact ht1),
      div_pow, hna, hn4, hfl_sq t a ha,
      Real.sq_sqrt (mul_nonneg (by norm_num [r]) (by nlinarith))]
  have hsd_lt_sd' : Real.sinh (d / 2) < Real.sinh (d' / 2) := by
    refine (sq_lt_sq₀ hsd_pos.le hsd'_pos.le).mp ?_
    rw [hsinh_flap (1 / 2) (by norm_num) (by norm_num) φ_h hvtx 0 (by decide),
      hsinh_flap (3 / 4) (by norm_num) (by norm_num) φ'_h hvtx' 0 (by decide)]
    norm_num [r]
  have hc4_pos : 0 < c₄ := by
    dsimp only [c₄]
    linarith [Real.log_pos ((one_lt_div hsd_pos).mpr hsd_lt_sd')]
  have hd_eq_14 : inducedHyperbolicMetric chordComplex φ_h 1 4 = d := by
    have hs1 : Real.sinh (inducedHyperbolicMetric chordComplex φ_h 1 4 / 2) ^ 2 =
        Real.sinh (d / 2) ^ 2 := by
      rw [hsinh_flap (1 / 2) (by norm_num) (by norm_num) φ_h hvtx 1 (by decide),
        hsinh_flap (1 / 2) (by norm_num) (by norm_num) φ_h hvtx 0 (by decide)]
    have hnn1 : 0 ≤ Real.sinh (inducedHyperbolicMetric chordComplex φ_h 1 4 / 2) :=
      Real.sinh_nonneg_iff.mpr (by linarith [inducedHyperbolicMetric_nonneg chordComplex φ_h 1 4])
    linarith [Real.sinh_injective ((sq_eq_sq₀ hnn1 hsd_pos.le).mp hs1)]
  have hd'_eq_14 : inducedHyperbolicMetric chordComplex φ'_h 1 4 = d' := by
    have hs1 : Real.sinh (inducedHyperbolicMetric chordComplex φ'_h 1 4 / 2) ^ 2 =
        Real.sinh (d' / 2) ^ 2 := by
      rw [hsinh_flap (3 / 4) (by norm_num) (by norm_num) φ'_h hvtx' 1 (by decide),
        hsinh_flap (3 / 4) (by norm_num) (by norm_num) φ'_h hvtx' 0 (by decide)]
    have hnn1 : 0 ≤ Real.sinh (inducedHyperbolicMetric chordComplex φ'_h 1 4 / 2) :=
      Real.sinh_nonneg_iff.mpr (by linarith [inducedHyperbolicMetric_nonneg chordComplex φ'_h 1 4])
    linarith [Real.sinh_injective ((sq_eq_sq₀ hnn1 hsd'_pos.le).mp hs1)]
  have hconf_04 : ∀ a : Fin 5, a ∈ ({0, 1} : Finset (Fin 5)) →
      inducedHyperbolicMetric chordComplex φ'_h a 4 =
        hyperbolicConformalScale u_h (inducedHyperbolicMetric chordComplex φ_h) a 4 := by
    intro a ha
    rw [eq_hyperbolicConformalScale_iff]
    have hua : u_h a = 0 := by rcases mem_01_cases ha with rfl | rfl <;> rfl
    have hda : inducedHyperbolicMetric chordComplex φ_h a 4 = d := by
      rcases mem_01_cases ha with rfl | rfl
      · rfl
      · exact hd_eq_14
    have hd'a : inducedHyperbolicMetric chordComplex φ'_h a 4 = d' := by
      rcases mem_01_cases ha with rfl | rfl
      · rfl
      · exact hd'_eq_14
    rw [hua, show u_h 4 = c₄ from rfl, hda, hd'a, zero_add]
    have hhalf : c₄ / 2 = Real.log (Real.sinh (d' / 2) / Real.sinh (d / 2)) := by
      dsimp only [c₄]; ring
    rw [hhalf, Real.exp_log (div_pos hsd'_pos hsd_pos), div_mul_cancel₀ _ hsd_pos.ne']
  have hconf : ∀ a b : Fin 5, chordComplex.oneSkeleton.Adj a b →
      inducedHyperbolicMetric chordComplex φ'_h a b =
        hyperbolicConformalScale u_h (inducedHyperbolicMetric chordComplex φ_h) a b := by
    intro a b hadj
    rw [AbstractSimplicialComplex.oneSkeleton_adj, mem_chordComplex_iff] at hadj
    have hcases : (a ∈ ({0, 1, 2, 3} : Finset (Fin 5)) ∧ b ∈ ({0, 1, 2, 3} : Finset (Fin 5))) ∨
        (a ∈ ({0, 1} : Finset (Fin 5)) ∧ b = 4) ∨
        (a = 4 ∧ b ∈ ({0, 1} : Finset (Fin 5))) := by
      obtain ⟨hne, -, hmem⟩ := hadj
      clear hφ_emb hφ'_emb hφ_del hφ'_del hvtx hvtx' hfl_sq hsinh_flap hsd_lt_sd' hc4_pos
        hd_eq_14 hd'_eq_14 hconf_04 hd_pos hd'_pos hsd_pos hsd'_pos
      revert a b hne hmem; decide
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, rfl⟩ | ⟨rfl, hb⟩
    · rw [eq_hyperbolicConformalScale_iff]
      have hua : u_h a = 0 := by rcases mem_0123_cases ha with rfl | rfl | rfl | rfl <;> rfl
      have hub : u_h b = 0 := by rcases mem_0123_cases hb with rfl | rfl | rfl | rfl <;> rfl
      have hva : hypChordParamVert r (3 / 4) a = hypChordParamVert r (1 / 2) a := by
        rcases mem_0123_cases ha with rfl | rfl | rfl | rfl <;> rfl
      have hvb : hypChordParamVert r (3 / 4) b = hypChordParamVert r (1 / 2) b := by
        rcases mem_0123_cases hb with rfl | rfl | rfl | rfl <;> rfl
      rw [hua, hub, add_zero, zero_div, Real.exp_zero, one_mul,
        inducedHyperbolicMetric_apply, inducedHyperbolicMetric_apply,
        hvtx' a, hvtx' b, hvtx a, hvtx b, hva, hvb]
    · exact hconf_04 a ha
    · rw [inducedHyperbolicMetric_symm,
        hyperbolicConformalScale_symm (inducedHyperbolicMetric_symm _ _)]
      exact hconf_04 b hb
  have h3_in : (3 : Fin 5) ∈ innerVertices chordComplex Set.univ := by
    rw [chordComplex_innerVertices_eq]; exact Set.mem_singleton 3
  have hmin : ∀ v : Fin 5, u_h 3 ≤ min (u_h v) 0 := fun v ↦ by
    fin_cases v <;> simp [u_h, hc4_pos.le]
  exact ⟨φ_h, φ'_h, u_h, chordComplex_isLocallyFiniteSurface, chordComplex_connected,
    hφ_emb, hφ'_emb, hφ_del, hφ'_del, hconf, h3_in, hmin, rfl, hc4_pos.ne'⟩

end HyperbolicChordCounterexample

end Papers.arxiv_2208_04304

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Cantarella, Tetsuo Deguchi, Clayton
   Shonkwiler, Erica Uehara, "Random graph embeddings with general edge potentials",
   arXiv:2205.09049 (v1), https://arxiv.org/abs/2205.09049. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09049.ChainMaps
public import Papers.arxiv_2205_09049.ProbabilityModels

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Edge Subdivisions and Phantom Network Scaling

Formalizes the first part of Section 7 (`\label{def:subdivision setup}`, and
`\label{cor:subdivisions in phantom network theory}`) of Cantarella, Deguchi, Shonkwiler, and
Uehara, *Random graph embeddings with general edge potentials* (`arXiv:2205.09049v1`), on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- `\label{def:subdivision setup}`: `subdivideGraph`, `subdivideF0`, `subdivideF1`,
  `isChainMap_subdivide`, `isConnected_subdivideGraph`, `cyclomaticNumber_subdivideGraph`
- `\label{prop:subdivisions and expectations}`: `subdivisions_and_expectations`
- `\label{cor:subdivisions in phantom network theory}`:
  `homPullbackEuclidean_subdivideF1_stdGaussian`,
  `homPullbackEuclidean_subdivideF1_stdGaussian_eq_jointEdgeMeasure`,
  `isTjurDecomposition_map_homeomorph`, `condDistZero_map_smul`, `subdivisions_phantom_network`

## Source correspondence

Source file: `general-potentials.tex` (`arXiv:2205.09049v1`),
Section 7 (`\label{def:subdivision setup}` through
`\label{cor:subdivisions in phantom network theory}`, L1666–1700).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09049

open Filter Function InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal RealInnerProductSpace Topology

/-! ### `n`-Part Edge Subdivision and Canonical Chain Maps -/

section SubdivisionSetup

/-- The `n`-part edge subdivision `G_n` (`n ≥ 1`) of a directed multigraph `G`, obtained by
subdividing every edge `e` into `n` oriented segments `(e, 0), ..., (e, n - 1)` passing through
`(n - 1)` internal subdivision vertices `(e, 0), ..., (e, n - 2)`. -/
def subdivideGraph {V E : Type*} (G : DirectedMultigraph V E) (n : ℕ) :
    DirectedMultigraph (V ⊕ (E × Fin (n - 1))) (E × Fin n) where
  src ek := if h : ek.2.1 = 0 then Sum.inl (G.src ek.1)
    else Sum.inr (ek.1, ⟨ek.2.1 - 1, by have := ek.2.isLt; omega⟩)
  tgt ek := if h : ek.2.1 + 1 = n then Sum.inl (G.tgt ek.1)
    else Sum.inr (ek.1, ⟨ek.2.1, by have := ek.2.isLt; omega⟩)

/-- Definitional expansion of `(subdivideGraph G n).src`. -/
@[simp] theorem subdivideGraph_src {V E : Type*} (G : DirectedMultigraph V E) (n : ℕ)
    (ek : E × Fin n) : (subdivideGraph G n).src ek = if h : ek.2.1 = 0 then Sum.inl (G.src ek.1)
      else Sum.inr (ek.1, ⟨ek.2.1 - 1, by have := ek.2.isLt; omega⟩) := by rfl

/-- Definitional expansion of `(subdivideGraph G n).tgt`. -/
@[simp] theorem subdivideGraph_tgt {V E : Type*} (G : DirectedMultigraph V E) (n : ℕ)
    (ek : E × Fin n) : (subdivideGraph G n).tgt ek = if h : ek.2.1 + 1 = n then Sum.inl (G.tgt ek.1)
      else Sum.inr (ek.1, ⟨ek.2.1, by have := ek.2.isLt; omega⟩) := by rfl

/-- Canonical vertex-chain inclusion `f₀ : VC V →ₗ[ℝ] VC (V ⊕ (E × Fin (n - 1)))` sending
original vertices to junction vertices and subdivision vertices to `0`. -/
noncomputable def subdivideF0 (V E : Type*) (n : ℕ) :
    VC V →ₗ[ℝ] VC (V ⊕ (E × Fin (n - 1))) where
  toFun x := WithLp.toLp 2 (Sum.elim x 0)
  map_add' _ _ := by ext u; cases u <;> simp
  map_smul' _ _ := by ext u; cases u <;> simp

/-- Definitional expansion of `subdivideF0`. -/
theorem subdivideF0_def (V E : Type*) (n : ℕ) (x : VC V) :
    subdivideF0 V E n x = WithLp.toLp 2 (Sum.elim x 0) := by rfl

/-- Coordinatewise evaluation of `subdivideF0`. -/
@[simp] theorem subdivideF0_apply (V E : Type*) (n : ℕ) (x : VC V) (u : V ⊕ (E × Fin (n - 1))) :
    subdivideF0 V E n x u = Sum.elim x 0 u := by rfl

/-- `subdivideF0` sends a basis vertex vector `single v 1` to `single (Sum.inl v) 1`. -/
@[simp] theorem subdivideF0_single (V E : Type*) [DecidableEq V] [DecidableEq E] (n : ℕ) (v : V) :
    subdivideF0 V E n (EuclideanSpace.single v 1) = EuclideanSpace.single (Sum.inl v) 1 := by
  ext u; cases u with
  | inl w => simp [EuclideanSpace.single, Pi.single_apply]
  | inr p => simp [EuclideanSpace.single]

/-- The canonical vertex-chain embedding `subdivideF0 V E n` is injective. -/
theorem injective_subdivideF0 (V E : Type*) (n : ℕ) : Function.Injective (subdivideF0 V E n) := by
  intro x y hxy; ext v
  simpa using congrArg (fun z : VC (V ⊕ (E × Fin (n - 1))) ↦ z (Sum.inl v)) hxy

/-- Summing `subdivideF0 V E n x` over all vertices of `G_n` equals `∑ v, x v`. -/
theorem sum_subdivideF0 {V E : Type*} [Fintype V] [Fintype E] (n : ℕ) (x : VC V) :
    ∑ u : V ⊕ (E × Fin (n - 1)), subdivideF0 V E n x u = ∑ v : V, x v := by
  rw [Fintype.sum_sum_type]; simp

/-- When `V` is nonempty, `subdivideF0 V E n` does not have zero-sum image. -/
theorem exists_sum_subdivideF0_ne_zero (V E : Type*) [Fintype V] [Fintype E] [Nonempty V] (n : ℕ) :
    ∃ x : VC V, ∑ u : V ⊕ (E × Fin (n - 1)), subdivideF0 V E n x u ≠ 0 := by
  refine ⟨onesVec V, ?_⟩; rw [sum_subdivideF0]; simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- Canonical edge-chain inclusion `f₁ : EC E →ₗ[ℝ] EC (E × Fin n)` replicating each edge
weight `w e` uniformly across its `n` subdivided segments `(e, k)`. -/
noncomputable def subdivideF1 (E : Type*) (n : ℕ) : EC E →ₗ[ℝ] EC (E × Fin n) where
  toFun w := WithLp.toLp 2 fun ek ↦ w ek.1
  map_add' _ _ := by ext ek; simp
  map_smul' _ _ := by ext ek; simp

/-- Definitional expansion of `subdivideF1`. -/
theorem subdivideF1_def (E : Type*) (n : ℕ) (w : EC E) :
    subdivideF1 E n w = WithLp.toLp 2 fun ek : E × Fin n ↦ w ek.1 := by rfl

/-- Coordinatewise evaluation of `subdivideF1`. -/
@[simp] theorem subdivideF1_apply (E : Type*) (n : ℕ) (w : EC E) (ek : E × Fin n) :
    subdivideF1 E n w ek = w ek.1 := by rfl

/-- `subdivideF1` sends `single e 1` to the sum `∑ k : Fin n, single (e, k) 1`. -/
@[simp] theorem subdivideF1_single (E : Type*) [DecidableEq E] (n : ℕ) (e : E) :
    subdivideF1 E n (EuclideanSpace.single e 1) =
      ∑ k : Fin n, EuclideanSpace.single (e, k) (1 : ℝ) := by
  ext ⟨e', k'⟩
  have hsum : ∀ s : Finset (Fin n),
      (∑ k ∈ s, EuclideanSpace.single (e, k) (1 : ℝ)) (e', k') =
        ∑ k ∈ s, (EuclideanSpace.single (e, k) (1 : ℝ)) (e', k') := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [subdivideF1_apply, hsum Finset.univ]; simp only [EuclideanSpace.single]
  by_cases he : e' = e <;> simp [he]

/-- For `n ≥ 1`, `subdivideF1 E n` is injective. -/
theorem injective_subdivideF1 (E : Type*) (n : ℕ) [NeZero n] :
    Function.Injective (subdivideF1 E n) := by
  intro w₁ w₂ hw; ext e; simpa using congrArg (fun z : EC (E × Fin n) ↦ z (e, 0)) hw

/-- `subdivideF1 E n` scales inner products by `n`:
`⟪subdivideF1 E n w₁, subdivideF1 E n w₂⟫_ℝ = n * ⟪w₁, w₂⟫_ℝ`. -/
theorem inner_subdivideF1 {E : Type*} [Fintype E] (n : ℕ) (w₁ w₂ : EC E) :
    ⟪subdivideF1 E n w₁, subdivideF1 E n w₂⟫_ℝ = (n : ℝ) * ⟪w₁, w₂⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, subdivideF1_apply,
    Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]

private lemma adjoint_comp_subdivideF1 (E : Type*) [Fintype E] (n : ℕ) :
    (subdivideF1 E n).adjoint ∘ₗ subdivideF1 E n = (n : ℝ) • LinearMap.id := by
  ext1 w₁; apply ext_inner_right ℝ; intro w₂
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_subdivideF1, LinearMap.smul_apply,
    LinearMap.id_apply, real_inner_smul_left]

/-- `(subdivideF0 V E n, subdivideF1 E n)` is a chain map from `G` to `subdivideGraph G n`. -/
theorem isChainMap_subdivide {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (n : ℕ) [NeZero n] :
    IsChainMap (subdivideGraph G n) G (subdivideF0 V E n) (subdivideF1 E n) := by
  classical
  rw [isChainMap_iff]; ext w u; have hn : 0 < n := NeZero.pos n
  simp only [LinearMap.comp_apply, bdy_apply, subdivideF1_apply, subdivideF0_apply]
  cases u with
  | inl v =>
    rw [Sum.elim_inl, bdy_apply]; simp only [DirectedMultigraph.inEdges_def,
      DirectedMultigraph.outEdges_def, Finset.sum_filter, Fintype.sum_prod_type]
    congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_
    · rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
      · simp [subdivideGraph_tgt, Nat.sub_add_cancel hn]
      · intro k _ hk; have hkn : k.1 + 1 ≠ n := fun h ↦ hk (Fin.ext (Nat.eq_sub_of_add_eq h))
        simp [subdivideGraph_tgt, hkn]
      · simp
    · rw [Finset.sum_eq_single (0 : Fin n)]
      · simp [subdivideGraph_src]
      · intro k _ hk; simp [subdivideGraph_src, show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]
      · simp
  | inr ej =>
    rcases ej with ⟨e₀, j⟩; have hj_lt : j.1 < n - 1 := j.isLt
    simp only [DirectedMultigraph.inEdges_def, DirectedMultigraph.outEdges_def, Finset.sum_filter]
    have htgt : (∑ ek : E × Fin n,
        if (subdivideGraph G n).tgt ek = Sum.inr (e₀, j) then w ek.1 else 0) = w e₀ := by
      rw [Finset.sum_eq_single (e₀, ⟨j.1, by omega⟩)]
      · simp [subdivideGraph_tgt, show j.1 + 1 ≠ n by omega]
      · rintro ⟨e, k⟩ _ hne; by_cases hk : k.1 + 1 = n
        · simp [subdivideGraph_tgt, hk]
        · have hneq : (e, (⟨k.1, by have := k.isLt; omega⟩ : Fin (n - 1))) ≠ (e₀, j) := fun h ↦
            hne (by rw [Prod.mk.injEq, Fin.ext_iff] at h; exact Prod.ext h.1 (Fin.ext h.2))
          simp [subdivideGraph_tgt, hk, hneq]
      · simp
    have hsrc : (∑ ek : E × Fin n,
        if (subdivideGraph G n).src ek = Sum.inr (e₀, j) then w ek.1 else 0) = w e₀ := by
      rw [Finset.sum_eq_single (e₀, ⟨j.1 + 1, by omega⟩)]
      · simp [subdivideGraph_src]
      · rintro ⟨e, k⟩ _ hne; by_cases hk : k.1 = 0
        · simp [subdivideGraph_src, hk]
        · have hneq : (e, (⟨k.1 - 1, by have := k.isLt; omega⟩ : Fin (n - 1))) ≠ (e₀, j) :=
            fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, hk2⟩
                       have h2 : k.1 - 1 = j.1 := congrArg Fin.val hk2
                       exact hne (Prod.ext rfl (Fin.ext (by change k.1 = j.1 + 1; omega)))
          simp [subdivideGraph_src, hk, hneq]
      · simp
    simp only [Sum.elim_inr, Pi.zero_apply, htgt, hsrc, sub_self]

private def subdivChainVertex {V E : Type*} (G : DirectedMultigraph V E) (n : ℕ)
    (e : E) (k : ℕ) (hk : k ≤ n) : V ⊕ (E × Fin (n - 1)) :=
  if h0 : k = 0 then Sum.inl (G.src e)
  else if hn : k = n then Sum.inl (G.tgt e) else Sum.inr (e, ⟨k - 1, by omega⟩)

private lemma reachable_subdivChainVertex {V E : Type*} (G : DirectedMultigraph V E) (n : ℕ)
    [NeZero n] (e : E) (k : ℕ) (hk : k ≤ n) :
    (subdivideGraph G n).toGraph.Reachable (Sum.inl (G.src e)) (subdivChainVertex G n e k hk) := by
  induction k with
  | zero => exact (show subdivChainVertex G n e 0 hk = Sum.inl (G.src e) by
      simp [subdivChainVertex]) ▸ Graph.Reachable.refl (Set.mem_univ _)
  | succ m ih =>
    have hm : m ≤ n := by omega
    refine (ih hm).trans (Graph.IsLink.reachable (e := (e, ⟨m, by omega⟩)) ?_)
    rw [DirectedMultigraph.toGraph_isLink]; left
    refine ⟨?_, ?_⟩
    · by_cases hm0 : m = 0 <;> simp [subdivChainVertex, hm0, show m ≠ n by omega]
    · have hn0 := NeZero.ne n; by_cases hmn : m + 1 = n <;> simp [subdivChainVertex, hmn, hn0]

/-- Subdividing each edge into `n ≥ 1` parts preserves connectedness. -/
theorem isConnected_subdivideGraph {V E : Type*} {G : DirectedMultigraph V E}
    (hconn : G.toGraph.Connected) (n : ℕ) [NeZero n] :
    (subdivideGraph G n).toGraph.Connected := by
  have hlift : ∀ {u v : V}, G.toGraph.Reachable u v →
      (subdivideGraph G n).toGraph.Reachable (Sum.inl u) (Sum.inl v) := fun {u v} huv ↦ by
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp huv
    induction p with
    | nil => exact Graph.Reachable.refl (Set.mem_univ _)
    | @cons a b c e h p ih =>
      have hst : (subdivideGraph G n).toGraph.Reachable (Sum.inl (G.src e)) (Sum.inl (G.tgt e)) :=
        by simpa [subdivChainVertex, NeZero.ne n] using reachable_subdivChainVertex G n e n le_rfl
      have hab : (subdivideGraph G n).toGraph.Reachable (Sum.inl a) (Sum.inl b) := by
        rcases (G.toGraph_isLink e a b).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hst, hst.symm]
      exact hab.trans (ih (Graph.Walk.reachable p trivial))
  have htoInl : ∀ x : V ⊕ (E × Fin (n - 1)),
      ∃ v : V, (subdivideGraph G n).toGraph.Reachable (Sum.inl v) x := fun x ↦ by
    cases x with
    | inl v => exact ⟨v, Graph.Reachable.refl (Set.mem_univ _)⟩
    | inr p =>
      rcases p with ⟨e, j⟩; have hnen : j.1 + 1 ≠ n := by have := j.2; omega
      exact ⟨G.src e, by simpa [subdivChainVertex, hnen] using
        reachable_subdivChainVertex G n e (j.1 + 1) (by have := j.2; omega)⟩
  obtain ⟨v₀, -⟩ := hconn.nonempty; rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨Sum.inl v₀, trivial⟩, fun x y _ _ ↦ ?_⟩
  obtain ⟨u, hux⟩ := htoInl x; obtain ⟨v, hvy⟩ := htoInl y
  exact (hux.symm.trans (hlift (hconn.reachable (x := u) (y := v) trivial trivial))).trans hvy

/-- On a connected multigraph `G`, `subdivideGraph G n` has the same cyclomatic number as `G`. -/
theorem cyclomaticNumber_subdivideGraph {V E : Type*} [Finite V] [Finite E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (n : ℕ) [NeZero n] :
    (subdivideGraph G n).toGraph.cyclomaticNumber = G.toGraph.cyclomaticNumber := by
  have _ := Fintype.ofFinite V; have _ := Fintype.ofFinite E
  refine cyclomaticNumber_eq_of_connected (isConnected_subdivideGraph hconn n) hconn ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n); zify [hn]; ring

end SubdivisionSetup

/-! ### Subdivisions and Expectations -/

section SubdivisionsAndExpectations

/-- **Subdivisions and expectations**. -/
theorem subdivisions_and_expectations {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected)
    {n : ℕ} [NeZero n] {d : ℕ} {μn : Measure (ED (E × Fin n) d)}
    (hcompat_n : IsGraphCompatible (subdivideGraph G n) d μn) :
    let Gn := subdivideGraph G n
    let μ := μn.map (homPullbackEuclidean (Fin d) (subdivideF1 E n))
    let νGn := (condDistZero Gn d μn).map (bdyStar Gn d).moorePenroseInverse
    let νG := (condDistZero G d μ).map (bdyStar G d).moorePenroseInverse
    IsGraphCompatible G d μ ∧
      νGn.map ((bdyStar G d).moorePenroseInverse ∘ₗ bdyStar G d ∘ₗ
        homPullbackEuclidean (Fin d) (subdivideF0 V E n)) = νG ∧
      ∀ {gn : VP (V ⊕ (E × Fin (n - 1))) d → ℝ} {g : VP V d → ℝ},
        gn = g ∘ homPullbackEuclidean (Fin d) (subdivideF0 V E n) → Measurable gn →
        (∀ (Q : Matrix.orthogonalGroup (Fin d) ℝ) (X : VP (V ⊕ (E × Fin (n - 1))) d),
          gn (orthAct (V ⊕ (E × Fin (n - 1))) Q X) = gn X) →
        (∀ Y ∈ LinearMap.ker (bdyStar Gn d),
          ∀ X : VP (V ⊕ (E × Fin (n - 1))) d, gn (X + Y) = gn X) →
        Measurable g ∧ (Integrable gn νGn ↔ Integrable g νG) ∧ ∫ X, gn X ∂νGn = ∫ X', g X' ∂νG := by
  intro Gn μ νGn νG
  have hchain := isChainMap_subdivide G n; have hconn_n := isConnected_subdivideGraph hconn n
  have hcyc := cyclomaticNumber_subdivideGraph hconn n
  have hf0 := injective_subdivideF0 V E n; have hf1 := injective_subdivideF1 E n
  have _ : Nonempty V := ⟨hconn.nonempty.some⟩
  refine ⟨(chainMap_pushforwards hchain hcyc hf0 hf1 hcompat_n).1,
    chainMaps_and_probability_map_eq hchain hcyc hf0 hf1 hcompat_n, fun hg hm ho ht ↦ ?_⟩
  obtain ⟨-, -, -, -, hgm, hint, heq⟩ := chainMaps_and_probability hconn_n hconn hchain hcyc
    hf0 hf1 (exists_sum_subdivideF0_ne_zero V E n) hcompat_n hg hm ho ht
  exact ⟨hgm, hint, heq⟩

end SubdivisionsAndExpectations

/-! ### Subdivisions in Phantom Network Theory -/

section PhantomNetworkScaling

private lemma homPullbackEuclidean_adjoint (ιW : Type*) [Fintype ιW]
    {ιU ιV : Type*} [Fintype ιU] [DecidableEq ιU] [Fintype ιV] [DecidableEq ιV]
    (F : EuclideanSpace ℝ ιU →ₗ[ℝ] EuclideanSpace ℝ ιV) :
    (homPullbackEuclidean ιW F).adjoint = homPullbackEuclidean ιW F.adjoint := by
  classical
  let M : Matrix ιV ιU ℝ := Matrix.toEuclideanLin.symm F
  have hF : F = M.toEuclideanLin := (Matrix.toEuclideanLin.apply_symm_apply F).symm
  have hFadj : (M.toEuclideanLin).adjoint = Mᵀ.toEuclideanLin := by
    rw [← transposeViaStar_eq_adjoint, transposeViaStar_toEuclideanLin]
  rw [hF, hFadj, homPullbackEuclidean_toEuclideanLin, homPullbackEuclidean_toEuclideanLin,
    ← transposeViaStar_eq_adjoint, transposeViaStar_toEuclideanLin,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma charFun_map_linearMap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (μ : Measure E₁) (L : E₁ →ₗ[ℝ] E₂) (t : E₂) :
    charFun (μ.map L) t = charFun μ (L.adjoint t) := by
  have hf_meas : AEStronglyMeasurable (fun y : E₂ ↦ Complex.exp (↑(inner ℝ y t) * Complex.I))
      (μ.map L) := (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul continuous_const)).aestronglyMeasurable
  rw [charFun_apply, charFun_apply,
    integral_map (LinearMap.continuous_of_finiteDimensional L).aemeasurable hf_meas]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [LinearMap.adjoint_inner_right])

/-- Under `homPullbackEuclidean (Fin d) (subdivideF1 E n)`, the standard Gaussian on
`ED (E × Fin n) d` pushes forward to the `√n`-rescaled standard Gaussian on `ED E d`. -/
theorem homPullbackEuclidean_subdivideF1_stdGaussian (E : Type*) [Fintype E] [DecidableEq E]
    (n d : ℕ) :
    (stdGaussian (ED (E × Fin n) d)).map (homPullbackEuclidean (Fin d) (subdivideF1 E n)) =
      (stdGaussian (ED E d)).map (fun Z ↦ Real.sqrt (n : ℝ) • Z) := by
  let T := homPullbackEuclidean (Fin d) (subdivideF1 E n)
  have _ := (Measure.isProbabilityMeasure_map_iff
    (LinearMap.continuous_of_finiteDimensional T).aemeasurable).mpr (inferInstance :
      IsProbabilityMeasure (stdGaussian (ED (E × Fin n) d)))
  have _ := (Measure.isProbabilityMeasure_map_iff
    (continuous_const_smul (Real.sqrt (n : ℝ))).aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure (stdGaussian (ED E d)))
  refine Measure.ext_of_charFun ?_; ext1 t
  rw [charFun_map_linearMap, charFun_stdGaussian, charFun_map_smul, charFun_stdGaussian]
  have hTTadj : T (T.adjoint t) = (n : ℝ) • t := by
    have hcomp : T ∘ₗ T.adjoint = (n : ℝ) • LinearMap.id := by
      dsimp only [T]; rw [homPullbackEuclidean_adjoint, ← homPullbackEuclidean_comp,
        adjoint_comp_subdivideF1]
      ext x ke; simp [homPullbackEuclidean_apply, EuclideanSpace.single]; ring
    exact LinearMap.congr_fun hcomp t
  have hnorm : ‖T.adjoint t‖ ^ 2 = (n : ℝ) * ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left, hTTadj,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hsqrt : ‖Real.sqrt (n : ℝ) • t‖ ^ 2 = (n : ℝ) * ‖t‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [← Complex.ofReal_pow]
  rw [show ‖(homPullbackEuclidean (Fin d) (subdivideF1 E n)).adjoint t‖ ^ 2 =
      ‖T.adjoint t‖ ^ 2 from rfl, hnorm, hsqrt]

/-- Under `homPullbackEuclidean (Fin d) (subdivideF1 E n)`, the standard Gaussian on
`ED (E × Fin n) d` pushes forward to independent `multivariateGaussian 0 (n • 1)` edge
displacements on `ED E d`. -/
theorem homPullbackEuclidean_subdivideF1_stdGaussian_eq_jointEdgeMeasure (E : Type*)
    [Fintype E] [DecidableEq E] (n d : ℕ) :
    (stdGaussian (ED (E × Fin n) d)).map (homPullbackEuclidean (Fin d) (subdivideF1 E n)) =
      jointEdgeMeasure (fun _ : E ↦
        multivariateGaussian 0 ((n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  rw [homPullbackEuclidean_subdivideF1_stdGaussian, stdGaussian_ed_eq_jointEdgeMeasure,
    jointEdgeMeasure_def]
  have hpi_cont : Continuous (fun (f : E → EuclideanSpace ℝ (Fin d)) e ↦ Real.sqrt (n : ℝ) • f e) :=
    continuous_pi fun e ↦ (continuous_const_smul (Real.sqrt (n : ℝ))).comp (continuous_apply e)
  have hcomm : (fun Z : ED E d ↦ Real.sqrt (n : ℝ) • Z) ∘ (edEquivPi E d).symm =
      (edEquivPi E d).symm ∘ (fun f e ↦ Real.sqrt (n : ℝ) • f e) := by ext f ⟨k, e⟩; simp
  rw [Measure.map_map (continuous_const_smul _).measurable
      (edEquivPi E d).symm.continuous.measurable,
    hcomm, ← Measure.map_map (edEquivPi E d).symm.continuous.measurable hpi_cont.measurable,
    Measure.pi_map_pi fun _ ↦ (continuous_const_smul _).aemeasurable, jointEdgeMeasure_def]
  congr 2; funext e; rw [← multivariateGaussian_zero_one]
  have haff := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    (Matrix.PosSemidef.one (R := ℝ) (n := Fin d)) (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (n : ℝ))
  simp only [zero_add, smul_zero] at haff
  convert haff using 2; rw [← Real.sq_sqrt (Nat.cast_nonneg n), sq]; ext i j; simp

private def pullCC {X X' : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace X']
    (φ : X ≃ₜ X') (f' : C_c(X', ℝ)) : C_c(X, ℝ) :=
  ⟨⟨fun x ↦ f' (φ x), (map_continuous f').comp φ.continuous⟩,
    HasCompactSupport.of_support_subset_isCompact (f'.hasCompactSupport.image φ.symm.continuous)
      fun x hx ↦ ⟨φ x, subset_tsupport f' hx, φ.symm_apply_apply x⟩⟩

/-- Pushforward covariance of a Tjur decomposition under commuting homeomorphisms. -/
theorem isTjurDecomposition_map_homeomorph {X Y X' Y' : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X']
    [TopologicalSpace Y'] [T2Space Y'] [MeasurableSpace Y'] [BorelSpace Y']
    {μ : Measure X} {t : X → Y} {t' : X' → Y'} (ht' : Measurable t')
    {U : Set Y} (hU : IsOpen U) {fam : Y → Measure X} {ν : Measure Y}
    (φ : X ≃ₜ X') (ψ : Y ≃ₜ Y') (hcomm : t' ∘ φ = ψ ∘ t) (h : IsTjurDecomposition μ t U fam ν) :
    IsTjurDecomposition (μ.map φ) t' (ψ '' U) (fun y' ↦ (fam (ψ.symm y')).map φ) (ν.map ψ) := by
  have ht_eq : ∀ x, t' (φ x) = ψ (t x) := congrFun hcomm
  have hmem : ∀ {y'}, y' ∈ ψ '' U ↔ ψ.symm y' ∈ U := fun {y'} ↦
    ⟨fun ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ (ψ.symm_apply_apply y).symm ▸ hy,
      fun hy ↦ ⟨ψ.symm y', hy, ψ.apply_symm_apply y'⟩⟩
  have hU'_open : IsOpen (ψ '' U) :=
    (show ψ '' U = ψ.symm ⁻¹' U from Set.ext fun _ ↦ hmem) ▸ hU.preimage ψ.symm.continuous
  have hcont : ∀ f' : C_c(X', ℝ),
      ContinuousOn (fun y' ↦ ∫ x', f' x' ∂((fam (ψ.symm y')).map φ)) (ψ '' U) := fun f' ↦ by
    have heq : (fun y' ↦ ∫ x', f' x' ∂((fam (ψ.symm y')).map φ)) =
        (fun y ↦ ∫ x, pullCC φ f' x ∂fam y) ∘ ψ.symm := funext fun y' ↦
      integral_map φ.continuous.aemeasurable (map_continuous f').aestronglyMeasurable
    exact heq ▸ (h.continuousOn_integral (pullCC φ f')).comp ψ.symm.continuous.continuousOn
      fun _ hy' ↦ hmem.mp hy'
  rw [isTjurDecomposition_iff]; refine ⟨fun y' hy' ↦ ?_, hcont, fun y' hy' ↦ ?_, fun f' ↦ ?_⟩
  · have _ := h.isProbabilityMeasure (hmem.mp hy')
    exact (Measure.isProbabilityMeasure_map_iff φ.continuous.aemeasurable).mpr inferInstance
  · have hpre : φ ⁻¹' (t' ⁻¹' {y'})ᶜ = (t ⁻¹' {ψ.symm y'})ᶜ := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, ht_eq]
      exact ⟨fun hne heq ↦ hne (heq ▸ ψ.apply_symm_apply y'),
        fun hne heq ↦ hne (by rw [← heq, ψ.symm_apply_apply])⟩
    rw [Measure.map_apply φ.continuous.measurable
      (MeasurableSet.compl ((measurableSet_singleton y').preimage ht')), hpre]
    exact h.measure_compl_fiber_eq_zero (hmem.mp hy')
  · let f := pullCC φ f'
    have hpreU : φ ⁻¹' (t' ⁻¹' (ψ '' U)) = t ⁻¹' U := by
      ext x; simp only [Set.mem_preimage, ht_eq, hmem, ψ.symm_apply_apply]
    have h_rest : (ν.map ψ).restrict (ψ '' U) = (ν.restrict U).map ψ := by
      rw [Measure.restrict_map ψ.continuous.measurable hU'_open.measurableSet,
        ψ.injective.preimage_image U]
    have hΦ_meas := h_rest ▸ (hcont f').aestronglyMeasurable hU'_open.measurableSet
    rw [Measure.restrict_map φ.continuous.measurable (hU'_open.measurableSet.preimage ht'), hpreU,
      integral_map φ.continuous.aemeasurable (map_continuous f').aestronglyMeasurable]
    change ∫ x in t ⁻¹' U, f x ∂μ = _
    rw [h.setIntegral_preimage_open_eq f, h_rest, integral_map ψ.continuous.aemeasurable hΦ_meas]
    refine setIntegral_congr_fun hU.measurableSet fun y _ ↦ ?_
    rw [ψ.symm_apply_apply,
      integral_map φ.continuous.aemeasurable (map_continuous f').aestronglyMeasurable]
    simp [f, pullCC]

private lemma mem_support_map_homeomorph {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure X} (φ : X ≃ₜ Y) {y : Y} (hy : φ.symm y ∈ ν.support) : y ∈ (ν.map φ).support := by
  rw [Measure.mem_support_iff_forall]; intro V hV
  obtain ⟨V₀, hV₀V, hV₀_open, hyV₀⟩ := mem_nhds_iff.mp hV
  refine lt_of_lt_of_le ?_ (measure_mono hV₀V)
  rw [Measure.map_apply φ.continuous.measurable hV₀_open.measurableSet]
  exact (Measure.mem_support_iff_forall (φ.symm y)).mp hy _
    ((hV₀_open.preimage φ.continuous).mem_nhds (by simpa using hyV₀))

/-- Positive rescaling covariance of graph compatibility and zero-fiber Tjur conditional
distributions (`c > 0`). -/
theorem condDistZero_map_smul {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {d : ℕ} {μ : Measure (ED E d)}
    (hcompat : IsGraphCompatible G d μ) {c : ℝ} (hc : 0 < c) :
    IsGraphCompatible G d (μ.map (fun Z ↦ c • Z)) ∧
      condDistZero G d (μ.map (fun Z ↦ c • Z)) = (condDistZero G d μ).map (fun Z ↦ c • Z) := by
  rw [isGraphCompatible_iff] at hcompat; obtain ⟨hadm, r, hr, hsupp, hcond⟩ := hcompat
  have _ : IsFiniteMeasure μ := hadm.isFiniteMeasure
  let φ : ED E d ≃ₜ ED E d := Homeomorph.smulOfNeZero c hc.ne'
  let ψ : ID G d ≃ₜ ID G d := Homeomorph.smulOfNeZero c hc.ne'
  have _ : IsFiniteMeasure (μ.map φ) := Measure.isFiniteMeasure_map μ φ
  have hcomm : (projIDSub G d : ED E d → ID G d) ∘ φ = ψ ∘ projIDSub G d :=
    funext fun Z ↦ map_smul (projIDSub G d) c Z
  have hid_map : idMeasure G d (μ.map φ) = (idMeasure G d μ).map ψ := by
    rw [idMeasure_def, idMeasure_def, Measure.map_map (projIDSub G d).continuous.measurable
      φ.continuous.measurable, hcomm, ← Measure.map_map ψ.continuous.measurable
      (projIDSub G d).continuous.measurable]
  have hadm' : IsAdmissibleMeasure E d (μ.map φ) := by
    rw [isAdmissibleMeasure_iff]
    refine ⟨inferInstance, by simp [Measure.map_apply φ.continuous.measurable .univ,
        hadm.measure_univ_pos], ?_, isOrthInvariantED_iff.mpr fun Q ↦ ?_⟩
    · rw [integrable_map_measure continuous_norm.aestronglyMeasurable φ.continuous.aemeasurable]
      exact (hadm.integrable_norm.const_mul c).mono' (continuous_norm.comp
        φ.continuous).aestronglyMeasurable (.of_forall fun Z ↦ by
        simp [φ, norm_smul, Real.norm_of_nonneg hc.le])
    · have hQc : (orthAct E Q : ED E d → ED E d) ∘ φ = φ ∘ orthAct E Q :=
        funext fun Z ↦ map_smul (orthAct E Q) c Z
      rw [Measure.map_map (orthAct E Q).continuous.measurable φ.continuous.measurable, hQc,
        ← Measure.map_map φ.continuous.measurable (orthAct E Q).continuous.measurable,
        isOrthInvariantED_iff.mp hadm.isOrthInvariantED Q]
  have hr'_pos : 0 < c * r := mul_pos hc hr
  have hball_pre : ∀ W : ID G d, W ∈ Metric.ball (0 : ID G d) (c * r) →
      ψ.symm W ∈ Metric.ball (0 : ID G d) r := fun W hW ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hW ⊢
    simpa [ψ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_lt_iff₀ hc] using hW
  have himg : ψ '' Metric.ball (0 : ID G d) r = Metric.ball (0 : ID G d) (c * r) := by
    ext W; simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    exact ⟨fun ⟨V, hV, hVW⟩ ↦ hVW ▸ by
        simpa [ψ, norm_smul, Real.norm_of_nonneg hc.le] using mul_lt_mul_of_pos_left hV hc,
      fun hW ↦ ⟨ψ.symm W, by
        have hmem := hball_pre W (by simpa [Metric.mem_ball, dist_zero_right] using hW)
        simpa [Metric.mem_ball, dist_zero_right] using hmem, ψ.apply_symm_apply W⟩⟩
  have hsupp' : Metric.ball (0 : ID G d) (c * r) ⊆ (idMeasure G d (μ.map φ)).support := fun W hW ↦
    hid_map ▸ mem_support_map_homeomorph ψ (hsupp (hball_pre W hW))
  have hdecomp' := isTjurDecomposition_map_homeomorph (projIDSub G d).continuous.measurable
    Metric.isOpen_ball φ ψ hcomm (isTjurDecomposition_condDist Metric.isOpen_ball hsupp hcond)
  rw [himg, ← hid_map, idMeasure_def] at hdecomp'
  have hcond' : ∀ W ∈ Metric.ball (0 : ID G d) (c * r),
      IsTjurCondProb (μ.map φ) (projIDSub G d) W ((condDist G d μ (ψ.symm W)).map φ) :=
    fun W hW ↦ hdecomp'.isTjurCondProb (projIDSub G d).continuous Metric.isOpen_ball hW
  have h0 : (0 : ID G d) ∈ Metric.ball (0 : ID G d) (c * r) := Metric.mem_ball_self hr'_pos
  refine ⟨isGraphCompatible_iff.mpr
      ⟨hadm', c * r, hr'_pos, hsupp', fun W hW ↦ ⟨_, hcond' W hW⟩⟩, ?_⟩
  rw [condDistZero_def, condDistZero_def]
  change condDist G d (μ.map φ) 0 = (condDist G d μ 0).map φ
  rw [condDist_eq_of_isTjurCondProb (hsupp' h0) (hcond' 0 h0),
    show ψ.symm 0 = 0 by dsimp [ψ]; exact smul_zero _]

private lemma continuous_vertexPos {V : Type*} [Finite V] (d : ℕ) (v : V) :
    Continuous (fun X : VP V d ↦ vertexPos X v) := by
  classical
  have _ := Fintype.ofFinite V
  exact LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun X ↦ vertexPos X v, map_add' := fun X Y ↦ by ext k; simp,
       map_smul' := fun c X ↦ by ext k; simp } : VP V d →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

/-- **Subdivisions in phantom network theory**.
In James--Guth phantom network theory, the joint distribution of squared distances between junction
vertices in `subdivideGraph G n` equals `n` times the corresponding distribution in `G`. -/
theorem subdivisions_phantom_network {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (n : ℕ) [NeZero n] (d : ℕ) :
    let Gn := subdivideGraph G n
    let μn := stdGaussian (ED (E × Fin n) d)
    let νGn := (condDistZero Gn d μn).map (bdyStar Gn d).moorePenroseInverse
    let μ := stdGaussian (ED E d)
    let νG := (condDistZero G d μ).map (bdyStar G d).moorePenroseInverse
    let juncSqDist : VP (V ⊕ (E × Fin (n - 1))) d → (V × V → ℝ) :=
      fun X p ↦ ‖vertexPos X (Sum.inl p.1) - vertexPos X (Sum.inl p.2)‖ ^ 2
    let origSqDist : VP V d → (V × V → ℝ) := fun X p ↦ ‖vertexPos X p.1 - vertexPos X p.2‖ ^ 2
    νGn.map juncSqDist = νG.map (fun X p ↦ (n : ℝ) * origSqDist X p) := by
  intro Gn μn νGn μ νG juncSqDist origSqDist
  have hcompat_n := (compatibility_stdGaussian_phantom (isConnected_subdivideGraph hconn n) d).2
  have hcompat := (compatibility_stdGaussian_phantom hconn d).2
  let T₀ := homPullbackEuclidean (Fin d) (subdivideF0 V E n)
  let Q : VP (V ⊕ (E × Fin (n - 1))) d →ₗ[ℝ] VP V d :=
    (bdyStar G d).moorePenroseInverse ∘ₗ bdyStar G d ∘ₗ T₀
  have hc_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  have hνGn_Q : νGn.map Q = νG.map (fun X ↦ Real.sqrt (n : ℝ) • X) := by
    dsimp only [Q, T₀]; rw [(subdivisions_and_expectations hconn hcompat_n).2.1,
      homPullbackEuclidean_subdivideF1_stdGaussian E n d, (condDistZero_map_smul hcompat hc_pos).2,
      Measure.map_map (LinearMap.continuous_of_finiteDimensional _).measurable
        (continuous_const_smul _).measurable,
      show (bdyStar G d).moorePenroseInverse ∘ (fun Z ↦ Real.sqrt (n : ℝ) • Z) =
          (fun X ↦ Real.sqrt (n : ℝ) • X) ∘ (bdyStar G d).moorePenroseInverse from
        funext fun Z ↦ map_smul _ _ Z,
      ← Measure.map_map (continuous_const_smul _).measurable
        (LinearMap.continuous_of_finiteDimensional _).measurable]
  have hjunc_eq : juncSqDist = origSqDist ∘ Q := by
    ext X p
    have hker : Q X - T₀ X ∈ LinearMap.ker (bdyStar G d) := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr
        ((bdyStar G d).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply (T₀ X))
    have hpos_eq := ((Set.ext_iff.mp (ker_bdyStar_eq hconn d) (Q X - T₀ X)).mp hker) p.1 p.2
    have hdiff : vertexPos (Q X) p.1 - vertexPos (Q X) p.2 =
        vertexPos (T₀ X) p.1 - vertexPos (T₀ X) p.2 := by
      ext k; have hk := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) hpos_eq
      simp only [vertexPos_apply, PiLp.sub_apply] at hk ⊢; linarith
    have hT₀_v : ∀ v : V, vertexPos (T₀ X) v = vertexPos X (Sum.inl v) := fun v ↦ by
      ext k; simp [T₀, homPullbackEuclidean_apply]
    simp only [Function.comp_apply, juncSqDist, origSqDist, hdiff, hT₀_v]
  have horig_smul : (fun X p ↦ (n : ℝ) * origSqDist X p) =
      origSqDist ∘ (fun X : VP V d ↦ Real.sqrt (n : ℝ) • X) := by
    ext X p; simp only [Function.comp_apply, origSqDist]
    have hsmul_v : ∀ v : V, vertexPos (Real.sqrt (n : ℝ) • X) v =
        Real.sqrt (n : ℝ) • vertexPos X v := fun v ↦ by ext k; simp
    rw [hsmul_v p.1, hsmul_v p.2, ← smul_sub, norm_smul, mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg n)]
  have horig_meas : Measurable origSqDist := measurable_pi_iff.mpr fun p ↦ Continuous.measurable <|
    (continuous_norm.comp ((continuous_vertexPos d p.1).sub (continuous_vertexPos d p.2))).pow 2
  rw [hjunc_eq, ← Measure.map_map horig_meas
      (LinearMap.continuous_of_finiteDimensional Q).measurable, hνGn_Q,
    Measure.map_map horig_meas (continuous_const_smul (Real.sqrt (n : ℝ))).measurable, horig_smul]

end PhantomNetworkScaling

end Papers.arxiv_2205_09049

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe,
   "Finding Hall Blockers by Matrix Scaling", arXiv:2204.07425 (v2),
   https://arxiv.org/abs/2204.07425, DOI: https://doi.org/10.1287/moor.2022.0198. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2204_07425.BipartiteGraph
public import Papers.arxiv_2204_07425.ExtremeHallBlocker
public import Papers.arxiv_2204_07425.GeometricScaling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a Hall Blocker from Scaling Vectors

Formalizes Section 4.1 (, `matrixscaling_rev.tex:1185-1246`,
`arXiv:2204.07425v2`) under standard Lean axioms: the `Sinkhorn & Sorting Scaling Vectors`
algorithm, the initial capacity bound `κ(1, C(1)) ≤ m A_max`, the `-4 / n^2` one-step
log-capacity decrement via Pinsker's inequality and the `ℓ₁` Hall-blocker bound, the
`(1 / 4) n^2 log(m A_max / A_min)` threshold bound `κ(x_ℓ, y_ℓ) ≤ A_min`, Theorem 4.1 for
general nonnegative `A` with `G(A) = G` and `biadjMatrix G`, and a
`Fin 3 ⊕ Fin 3` non-vacuity witness.
-/

public section

namespace Papers.arxiv_2204_07425

open Matrix

private lemma pos1 {α : Type*} : ∀ _ : α, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one

/-! ### Graph cardinality, support cardinality, and Step 2 sorting helpers -/

section Helpers

/-- A balanced bipartite graph without isolated nodes and without a perfect matching has at least
`2` vertices on each side. -/
theorem two_le_card_of_no_perfectMatching {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) : 2 ≤ Fintype.card U := by
  have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
  have hpos : 0 < Fintype.card U := Fintype.card_pos
  by_contra! hlt
  have h1 : Fintype.card U = 1 := by omega
  have hnotHall := mt (hall_perfectMatching_iff hbip hcard).mpr hno
  push Not at hnotHall
  obtain ⟨X, hX⟩ := hnotHall
  have hXU : X.card ≤ 1 := (Finset.card_le_univ X).trans_eq h1
  have hbi0 : (bipartiteBiUnion G X).card = 0 := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  obtain ⟨_, hy⟩ := hiso (Sum.inl u)
  obtain ⟨v, rfl⟩ := hbip.mem_of_mem_adj (Set.mem_range_self u) hy
  have hv : v ∈ bipartiteBiUnion G X := mem_bipartiteBiUnion_iff.mpr ⟨u, hu, hy⟩
  rw [Finset.card_eq_zero.mp hbi0] at hv
  exact Finset.notMem_empty v hv

/-- If `G(A) = G` is balanced, isolated-free, and has no perfect matching, then `2 ≤ supportCard A`.
-/
theorem two_le_supportCard_of_no_perfectMatching {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {A : Matrix U V ℝ}
    (hA : ∀ u v, 0 ≤ A u v) (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) :
    2 ≤ supportCard A :=
  two_le_supportCard_of_row_pos (row_pos_of_supportGraph hbip hiso hA hsupp)
    (two_le_card_of_no_perfectMatching hbip hiso hcard hno)

/-- For a bipartite graph on `U ⊕ V`, `supportCard (biadjMatrix G)` equals `G.edgeSet.ncard`. -/
theorem supportCard_biadjMatrix_eq_ncard_edgeSet {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    supportCard (biadjMatrix G) = G.edgeSet.ncard := by
  classical
  let φ : posSupport (biadjMatrix G) → G.edgeSet := fun p ↦
    ⟨s(Sum.inl p.1.1, Sum.inr p.1.2), biadjMatrix_pos_iff_adj.mp (mem_posSupport_iff.mp p.2)⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hs := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · exact absurd h1 Sum.inl_ne_inr
    · induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := he
        rcases hbip.mem_of_adj hxy with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ | ⟨⟨v, hv⟩, ⟨u, hu⟩⟩
        · have hadj : G.Adj (Sum.inl u) (Sum.inr v) := hu ▸ hv ▸ hxy
          refine ⟨⟨(u, v), mem_posSupport_iff.mpr (biadjMatrix_pos_iff_adj.mpr hadj)⟩,
            Subtype.ext ?_⟩
          apply Sym2.eq_iff.mpr; left; exact ⟨hu, hv⟩
        · have hadj : G.Adj (Sum.inl u) (Sum.inr v) := hu ▸ hv ▸ hxy.symm
          refine ⟨⟨(u, v), mem_posSupport_iff.mpr (biadjMatrix_pos_iff_adj.mpr hadj)⟩,
            Subtype.ext ?_⟩
          apply Sym2.eq_iff.mpr; right; exact ⟨hu, hv⟩
  rw [← card_posSupport_eq_supportCard, ← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_coe_set_eq]

/-- For a bipartite graph on `U ⊕ V`, `supportCard (biadjMatrix G)` equals `G.edgeFinset.card`. -/
theorem supportCard_biadjMatrix_eq_card_edgeFinset {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} [Fintype G.edgeSet]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    supportCard (biadjMatrix G) = G.edgeFinset.card := by
  rw [supportCard_biadjMatrix_eq_ncard_edgeSet hbip, ← Set.ncard_coe_finset]
  congr 1; ext e; simp

/-- Every real-valued function on a finite type admits an antitone ordering. -/
theorem exists_antitone_ordering {U : Type*} [Fintype U] (x : U → ℝ) :
    ∃ σ : Fin (Fintype.card U) ≃ U, Antitone (x ∘ σ) := by
  obtain ⟨σ, hσ⟩ := exists_monotone_ordering (fun u ↦ - x u)
  refine ⟨σ, fun i j hij ↦ ?_⟩
  have h := hσ hij
  dsimp only [Function.comp_apply] at h ⊢
  linarith

private lemma prod_le_pow_card {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfc : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, pow_succ']
    have hfa : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hfc_a : f a ≤ c := hfc a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hsc : ∀ i ∈ s, f i ≤ c := fun i hi ↦ hfc i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfc_a (ih hs0 hsc) (Finset.prod_nonneg hs0) (hfa.trans hfc_a)

/-- Pigeonhole product bound for Step 2: there exists an index `k` with
`(∏ u, x u) * (∏ v, y v) ≤ (x (σ k) * y (τ k)) ^ |U|`. -/
theorem exists_scalingVec_geomMean_index {U V : Type*} [Fintype U] [Fintype V] [Nonempty U]
    (hcard : Fintype.card U = Fintype.card V) {x : U → ℝ} (hx : ∀ u, 0 < x u) {y : V → ℝ}
    (hy : ∀ v, 0 < y v) (σ : Fin (Fintype.card U) ≃ U) (τ : Fin (Fintype.card V) ≃ V) :
    ∃ k : Fin (Fintype.card U), (∏ u, x u) * (∏ v, y v) ≤
      (x (σ k) * y (τ ⟨k.1, hcard ▸ k.2⟩)) ^ (Fintype.card U) := by
  let f : Fin (Fintype.card U) → ℝ := fun k ↦ x (σ k) * y (τ ⟨k.1, hcard ▸ k.2⟩)
  have hne : (Finset.univ : Finset (Fin (Fintype.card U))).Nonempty := Finset.univ_nonempty
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image f hne
  refine ⟨k, ?_⟩
  let e : Fin (Fintype.card U) ≃ Fin (Fintype.card V) :=
    { toFun := fun i ↦ ⟨i.1, hcard ▸ i.2⟩
      invFun := fun j ↦ ⟨j.1, hcard.symm ▸ j.2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Fin.ext rfl }
  have hprod : (∏ u, x u) * (∏ v, y v) = ∏ i : Fin (Fintype.card U), f i := by
    dsimp only [f]
    rw [Finset.prod_mul_distrib, Equiv.prod_comp σ x]
    congr 1
    exact (Equiv.prod_comp (e.trans τ) y).symm
  have hle : ∏ i : Fin (Fintype.card U), f i ≤ (f k) ^ (Fintype.card U) := by
    simpa only [Finset.card_fin] using
      prod_le_pow_card Finset.univ f (f k)
        (fun i _ ↦ mul_nonneg (hx (σ i)).le (hy _).le) fun i hi ↦ hk i hi
  exact hprod.trans_le hle

/-- Prefix `{σ(0), ..., σ(k)}` selected by Algorithm `Sinkhorn & Sorting Scaling Vectors`. -/
noncomputable def scalingVecPrefix {U : Type*} [Fintype U] (σ : Fin (Fintype.card U) ≃ U)
    (k : Fin (Fintype.card U)) : Finset U :=
  monotoneOrderingPrefix σ (k.1 + 1)

/-- Definitional equality for `scalingVecPrefix`. -/
theorem scalingVecPrefix_def {U : Type*} [Fintype U] (σ : Fin (Fintype.card U) ≃ U)
    (k : Fin (Fintype.card U)) :
    scalingVecPrefix σ k = monotoneOrderingPrefix σ (k.1 + 1) := by
  rfl

/-- Membership characterization for `scalingVecPrefix`. -/
@[simp, grind =] theorem mem_scalingVecPrefix_iff {U : Type*} [Fintype U]
    {σ : Fin (Fintype.card U) ≃ U} {k : Fin (Fintype.card U)} {u : U} :
    u ∈ scalingVecPrefix σ k ↔ (σ.symm u).1 ≤ k.1 := by
  rw [scalingVecPrefix_def, mem_monotoneOrderingPrefix_iff, Nat.lt_succ_iff]

/-- Cardinality of `scalingVecPrefix σ k` equals `k.1 + 1`. -/
theorem card_scalingVecPrefix {U : Type*} [Fintype U] (σ : Fin (Fintype.card U) ≃ U)
    (k : Fin (Fintype.card U)) : (scalingVecPrefix σ k).card = k.1 + 1 := by
  rw [scalingVecPrefix_def, card_monotoneOrderingPrefix σ k.2]

end Helpers

/-! ### Capacity decay analysis for `sinkhornScaleVecs` -/

section CapacityDecay

/-- Capacity of `A` with unit marginals and unit scaling vectors equals `∑ u, ∑ v, A u v`. -/
theorem capacity_ones_eq_sum_sum {U V : Type*} [Fintype U] [Fintype V] (A : Matrix U V ℝ) :
    capacity A (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) = ∑ u, ∑ v, A u v := by
  simp only [capacity_apply, Real.one_rpow, Finset.prod_const_one, mul_one, div_one]

/-- Initial capacity bound for Step 0 of `sinkhornScaleVecs`: `κ(1, C(1)) ≤ supportCard A * A_max`.
-/
theorem capacity_sinkhornScaleVecs_zero_le {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
    {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v) (hA_col : ∀ v, 0 < ∑ u, A u v) :
    capacity A (fun _ ↦ 1) (fun _ ↦ 1) (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) 0).1
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) 0).2 ≤
      (supportCard A : ℝ) * matrixMax A := by
  rw [sinkhornScaleVecs_zero]
  calc
    capacity A (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (colScaleVec A (fun _ ↦ 1) fun _ ↦ 1)
        ≤ capacity A (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) :=
      capacity_colScaleVec_le (fun _ ↦ 1) hA hA_col pos1 pos1 pos1
    _ = ∑ u, ∑ v, A u v := capacity_ones_eq_sum_sum A
    _ ≤ (supportCard A : ℝ) * matrixMax A := sum_sum_le_supportCard_mul_matrixMax hA

private lemma sinkhornScaleVecs_snd_eq_colScaleVec {U V : Type*} [Fintype U] [Fintype V]
    (A : Matrix U V ℝ) (r : U → ℝ) (c : V → ℝ) (k : ℕ) :
    (sinkhornScaleVecs A r c k).2 = colScaleVec A c (sinkhornScaleVecs A r c k).1 := by
  cases k with
  | zero => rw [sinkhornScaleVecs_zero]
  | succ m => rw [sinkhornScaleVecs_succ]

private lemma sum_mul_pos {α : Type*} [Fintype α] {f g : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hf_pos : 0 < ∑ a, f a) (hg : ∀ a, 0 < g a) : 0 < ∑ a, f a * g a := by
  obtain ⟨a₀, ha₀⟩ : ∃ a, 0 < f a := by
    by_contra! h
    exact hf_pos.not_ge (Finset.sum_nonpos fun a _ ↦ h a)
  exact lt_of_lt_of_le (mul_pos ha₀ (hg a₀))
    (Finset.single_le_sum (fun a _ ↦ mul_nonneg (hf a) (hg a).le) (Finset.mem_univ a₀))

/-- One-step log-capacity decrement under `hno`: each Sinkhorn iteration decreases
`log κ(x_k, y_k)` by at least `4 / |U|^2`. -/
theorem log_capacity_sinkhornScaleVecs_succ_sub_le {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) (k : ℕ) :
    Real.log (capacity A (fun _ ↦ 1) (fun _ ↦ 1)
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) (k + 1)).1
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) (k + 1)).2) -
      Real.log (capacity A (fun _ ↦ 1) (fun _ ↦ 1)
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) k).1
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) k).2) ≤
      - (4 : ℝ) / (Fintype.card U : ℝ) ^ 2 := by
  let r : U → ℝ := fun _ ↦ 1
  let c : V → ℝ := fun _ ↦ 1
  have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
  have : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
  have hrow := row_pos_of_supportGraph hbip hiso hA hsupp
  have hcol := col_pos_of_supportGraph hbip hiso hA hsupp
  have hRC : ∑ u : U, r u = ∑ v : V, c v := by simp [r, c, hcard]
  let x := (sinkhornScaleVecs A r c k).1
  have hx : ∀ u, 0 < x u := (sinkhornScaleVecs_pos hA hrow hcol pos1 pos1 k).1
  let y := colScaleVec A c x
  let x' := rowScaleVec A r y
  let y' := colScaleVec A c x'
  have hy_eq : (sinkhornScaleVecs A r c k).2 = y := sinkhornScaleVecs_snd_eq_colScaleVec A r c k
  have hsucc1 : (sinkhornScaleVecs A r c (k + 1)).1 = x' := by
    rw [sinkhornScaleVecs_succ, hy_eq]
  have hsucc2 : (sinkhornScaleVecs A r c (k + 1)).2 = y' := by
    rw [sinkhornScaleVecs_succ, hy_eq]
  rw [hy_eq, hsucc1, hsucc2]
  have hdec := log_capacity_decrement hA hrow hcol (pos1 (α := U)) (pos1 (α := V)) hRC hx
  dsimp only at hdec
  rw [hdec]
  let p : U → ℝ := fun u ↦ ∑ v : V, A u v * x u * y v
  let q : V → ℝ := fun v ↦ ∑ u : U, A u v * x' u * y v
  have hy : ∀ v, 0 < y v := colScaleVec_pos hA hcol pos1 hx
  have hx' : ∀ u, 0 < x' u := rowScaleVec_pos hA hrow pos1 hy
  let nR : ℝ := (Fintype.card U : ℝ)
  have hn_pos : 0 < nR := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_r : ∑ u : U, r u = nR := by simp [r, nR]
  have hsum_c : ∑ v : V, c v = nR := by simp [c, nR, hcard]
  have hp_pos : ∀ u, 0 < p u := fun u ↦ by
    have heq : p u = x u * ∑ v : V, A u v * y v := by
      dsimp only [p]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [heq]
    exact mul_pos (hx u) (sum_mul_pos (hA u) (hrow u) hy)
  have hq_pos : ∀ v, 0 < q v := fun v ↦ by
    have heq : q v = (∑ u : U, A u v * x' u) * y v := by
      dsimp only [q]; rw [Finset.sum_mul]
    rw [heq]
    exact mul_pos (sum_mul_pos (fun u ↦ hA u v) (hcol v) hx') (hy v)
  have hsum_p : ∑ u : U, r u = ∑ u : U, p u := by
    have hp_col : ∑ u : U, p u = ∑ v : V, c v := by
      dsimp only [p]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ sum_colScaleVec_mul c hA hcol hx v
    exact hRC.trans hp_col.symm
  have hsum_q : ∑ v : V, c v = ∑ v : V, q v := by
    have hq_row : ∑ v : V, q v = ∑ u : U, r u := by
      dsimp only [q]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ sum_rowScaleVec_mul r hA hrow hy u
    exact hRC.symm.trans hq_row.symm
  have hpins_r := pinsker_ineq (fun u ↦ (pos1 u).le) (fun u ↦ (hp_pos u).le) hsum_p
    (hsum_r.symm ▸ hn_pos) fun u h0 ↦ absurd h0 (hp_pos u).ne'
  have hpins_c := pinsker_ineq (fun v ↦ (pos1 v).le) (fun v ↦ (hq_pos v).le) hsum_q
    (hsum_c.symm ▸ hn_pos) fun v h0 ↦ absurd h0 (hq_pos v).ne'
  have hnotHall := mt (hall_perfectMatching_iff hbip hcard).mpr hno
  push Not at hnotHall
  obtain ⟨X, hX⟩ := hnotHall
  let Y := nonadjColFinset A X
  have hXY : IsSupportStable A X Y := isSupportStable_nonadjColFinset A X
  have hYcard : (Y.card : ℝ) = nR - ((bipartiteBiUnion G X).card : ℝ) := by
    have hc := card_nonadjColFinset_eq hA hsupp X
    have hle : (bipartiteBiUnion G X).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [hc, Nat.cast_sub hle, ← hcard]
  have h2_le : (2 : ℝ) ≤ 2 * ∑ u ∈ X, r u + 2 * ∑ v ∈ Y, c v - (∑ u, r u + ∑ v, c v) := by
    have hX1 : ((bipartiteBiUnion G X).card : ℝ) + 1 ≤ (X.card : ℝ) := by
      exact_mod_cast (by omega : (bipartiteBiUnion G X).card + 1 ≤ X.card)
    simp only [r, c, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    rw [hYcard, ← hcard]
    dsimp only [nR]
    linarith
  have hl1_B := l1_marginals_lower_bound (r := r) (c := c) (hx := fun u ↦ (hx u).le)
    (hy := fun v ↦ (hy v).le) hA (isDiagonalScaling_scaleMatrix A x y) hXY
  have hl1_B' := l1_marginals_lower_bound (r := r) (c := c) (hx := fun u ↦ (hx' u).le)
    (hy := fun v ↦ (hy v).le) hA (isDiagonalScaling_scaleMatrix A x' y) hXY
  have hcol_B : ∑ v : V, |∑ u : U, scaleMatrix A x y u v - c v| = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by
      have heq : ∑ u : U, scaleMatrix A x y u v = c v := by
        simpa only [scaleMatrix_apply] using sum_colScaleVec_mul c hA hcol hx v
      rw [heq, sub_self, abs_zero]
  have hrow_B' : ∑ u : U, |∑ v : V, scaleMatrix A x' y u v - r u| = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by
      have heq : ∑ v : V, scaleMatrix A x' y u v = r u := by
        simpa only [scaleMatrix_apply] using sum_rowScaleVec_mul r hA hrow hy u
      rw [heq, sub_self, abs_zero]
  have hr_l1 : 2 ≤ ∑ u : U, |r u - p u| := by
    have heq : ∑ u : U, |∑ v : V, scaleMatrix A x y u v - r u| = ∑ u : U, |r u - p u| :=
      Finset.sum_congr rfl fun u _ ↦ by
        simp only [scaleMatrix_apply, p]; rw [abs_sub_comm]
    linarith [h2_le, hl1_B, hcol_B, heq]
  have hc_l1 : 2 ≤ ∑ v : V, |c v - q v| := by
    have heq : ∑ v : V, |∑ u : U, scaleMatrix A x' y u v - c v| = ∑ v : V, |c v - q v| :=
      Finset.sum_congr rfl fun v _ ↦ by
        simp only [scaleMatrix_apply, q]; rw [abs_sub_comm]
    linarith [h2_le, hl1_B', hrow_B', heq]
  have hr_kl : 2 / nR ≤ InformationTheory.discreteKLDiv r p := by
    have h4 : (4 : ℝ) ≤ (∑ u : U, |r u - p u|) ^ 2 := by nlinarith
    have hdiv : 4 / (2 * nR) ≤ (∑ u : U, |r u - p u|) ^ 2 / (2 * ∑ u, r u) := by
      rw [hsum_r]; exact div_le_div_of_nonneg_right h4 (by positivity)
    calc
      2 / nR = 4 / (2 * nR) := by field_simp [hn_pos.ne']; norm_num
      _ ≤ (∑ u : U, |r u - p u|) ^ 2 / (2 * ∑ u, r u) := hdiv
      _ ≤ InformationTheory.discreteKLDiv r p := hpins_r
  have hc_kl : 2 / nR ≤ InformationTheory.discreteKLDiv c q := by
    have h4 : (4 : ℝ) ≤ (∑ v : V, |c v - q v|) ^ 2 := by nlinarith
    have hdiv : 4 / (2 * nR) ≤ (∑ v : V, |c v - q v|) ^ 2 / (2 * ∑ v, c v) := by
      rw [hsum_c]; exact div_le_div_of_nonneg_right h4 (by positivity)
    calc
      2 / nR = 4 / (2 * nR) := by field_simp [hn_pos.ne']; norm_num
      _ ≤ (∑ v : V, |c v - q v|) ^ 2 / (2 * ∑ v, c v) := hdiv
      _ ≤ InformationTheory.discreteKLDiv c q := hpins_c
  dsimp only [r, c, x', y, p, q] at hr_kl hc_kl
  have hsum1U : (∑ _ : U, (1 : ℝ)) = nR := by simp [nR]
  have hsum1V : (∑ _ : V, (1 : ℝ)) = nR := by simp [nR, hcard]
  rw [hsum1U, hsum1V, neg_div]
  have h1 : (2 / nR) / nR ≤ InformationTheory.discreteKLDiv (fun _ ↦ 1)
      (fun i ↦ ∑ j, A i j * x i * colScaleVec A (fun _ ↦ 1) x j) / nR :=
    div_le_div_of_nonneg_right hr_kl hn_pos.le
  have h2 : (2 / nR) / nR ≤ InformationTheory.discreteKLDiv (fun _ ↦ 1)
      (fun j ↦ ∑ i, A i j * rowScaleVec A (fun _ ↦ 1) (colScaleVec A (fun _ ↦ 1) x) i *
        colScaleVec A (fun _ ↦ 1) x j) / nR :=
    div_le_div_of_nonneg_right hc_kl hn_pos.le
  have hcalc : -((2 / nR) / nR) - (2 / nR) / nR = -4 / nR ^ 2 := by
    field_simp [hn_pos.ne']; ring
  have hlin : -(InformationTheory.discreteKLDiv (fun _ ↦ 1)
        (fun i ↦ ∑ j, A i j * x i * colScaleVec A (fun _ ↦ 1) x j) / nR) -
      InformationTheory.discreteKLDiv (fun _ ↦ 1)
        (fun j ↦ ∑ i, A i j * rowScaleVec A (fun _ ↦ 1) (colScaleVec A (fun _ ↦ 1) x) i *
          colScaleVec A (fun _ ↦ 1) x j) / nR ≤ -((2 / nR) / nR) - (2 / nR) / nR := by
    linarith
  exact hlin.trans_eq hcalc

/-- Upper bound on `log κ(x_ℓ, y_ℓ)` after `ℓ` iterations of `sinkhornScaleVecs`. -/
theorem log_capacity_sinkhornScaleVecs_le {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) (ℓ : ℕ) :
    Real.log (capacity A (fun _ ↦ 1) (fun _ ↦ 1)
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2) ≤
      Real.log ((supportCard A : ℝ) * matrixMax A) -
        (ℓ : ℝ) * (4 / (Fintype.card U : ℝ) ^ 2) := by
  have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
  have : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
  have hrow := row_pos_of_supportGraph hbip hiso hA hsupp
  have hcol := col_pos_of_supportGraph hbip hiso hA hsupp
  have h0_pos : 0 < capacity A (fun _ ↦ 1) (fun _ ↦ 1)
      (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) 0).1
      (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) 0).2 :=
    capacity_pos _ _ hA hrow
      (sinkhornScaleVecs_pos hA hrow hcol pos1 pos1 0).1
      (sinkhornScaleVecs_pos hA hrow hcol pos1 pos1 0).2
  have hlog0 : Real.log (capacity A (fun _ ↦ 1) (fun _ ↦ 1)
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) 0).1
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) 0).2) ≤
      Real.log ((supportCard A : ℝ) * matrixMax A) :=
    Real.log_le_log h0_pos (capacity_sinkhornScaleVecs_zero_le hA hcol)
  induction ℓ with
  | zero => simpa using hlog0
  | succ k ih =>
    have hstep := log_capacity_sinkhornScaleVecs_succ_sub_le hbip hiso hcard hno hA hsupp k
    push_cast
    rw [add_mul, one_mul]
    rw [neg_div] at hstep
    linarith

/-- After `ℓ ≥ (1 / 4) n^2 log(m A_max / A_min)` iterations, `κ(x_ℓ, y_ℓ) ≤ A_min`. -/
theorem capacity_sinkhornScaleVecs_le_matrixPosMin {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) {ℓ : ℕ}
    (hℓ : (1 / 4 : ℝ) * (Fintype.card U : ℝ) ^ 2 *
      Real.log ((supportCard A : ℝ) * matrixMax A / matrixPosMin A) ≤ (ℓ : ℝ)) :
    capacity A (fun _ ↦ 1) (fun _ ↦ 1)
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 ≤ matrixPosMin A := by
  have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
  have : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
  have hrow := row_pos_of_supportGraph hbip hiso hA hsupp
  have hcol := col_pos_of_supportGraph hbip hiso hA hsupp
  obtain ⟨u₀, v₀, h0⟩ := exists_pos_entry_of_supportGraph hbip hiso hsupp
  have hmin_pos : 0 < matrixPosMin A := matrixPosMin_pos ⟨u₀, v₀, h0⟩
  have hmax_pos : 0 < matrixMax A := matrixMax_pos ⟨u₀, v₀, h0⟩
  have hsupp_pos : (0 : ℝ) < (supportCard A : ℝ) := Nat.cast_pos.mpr (supportCard_pos hrow)
  have hcap_pos : 0 < capacity A (fun _ ↦ 1) (fun _ ↦ 1)
      (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1
      (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 :=
    capacity_pos _ _ hA hrow
      (sinkhornScaleVecs_pos hA hrow hcol pos1 pos1 ℓ).1
      (sinkhornScaleVecs_pos hA hrow hcol pos1 pos1 ℓ).2
  have hn_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_bound : Real.log ((supportCard A : ℝ) * matrixMax A / matrixPosMin A) ≤
      (ℓ : ℝ) * (4 / (Fintype.card U : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hℓ (by positivity : 0 ≤ 4 / (Fintype.card U : ℝ) ^ 2)
    have heq : (1 / 4 : ℝ) * (Fintype.card U : ℝ) ^ 2 *
          Real.log ((supportCard A : ℝ) * matrixMax A / matrixPosMin A) *
          (4 / (Fintype.card U : ℝ) ^ 2) =
        Real.log ((supportCard A : ℝ) * matrixMax A / matrixPosMin A) := by
      field_simp [hn_pos.ne']
    linarith
  have hlog_div : Real.log ((supportCard A : ℝ) * matrixMax A / matrixPosMin A) =
      Real.log ((supportCard A : ℝ) * matrixMax A) - Real.log (matrixPosMin A) :=
    Real.log_div (mul_pos hsupp_pos hmax_pos).ne' hmin_pos.ne'
  have hlog_le : Real.log (capacity A (fun _ ↦ 1) (fun _ ↦ 1)
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2) ≤ Real.log (matrixPosMin A) := by
    have h1 := log_capacity_sinkhornScaleVecs_le hbip hiso hcard hno hA hsupp ℓ
    linarith
  exact (Real.log_le_log_iff hcap_pos hmin_pos).mp hlog_le

end CapacityDecay

/-! ### Theorem 4.1 and `biadjMatrix G` specializations -/

section MainTheorem

/-- **Theorem 4.1 (, `matrixscaling_rev.tex:1203-1206`)**:
for balanced `G` without a perfect matching and `ℓ ≥ (1 / 4) n^2 log(m A_max / A_min)`,
Step 2 of `Sinkhorn & Sorting Scaling Vectors` outputs a Hall blocker `{i_1, ..., i_{k*}}`. -/
theorem sinkhorn_scalingVecs_finds_hallBlocker {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) {ℓ : ℕ}
    (hℓ : (1 / 4 : ℝ) * (Fintype.card U : ℝ) ^ 2 *
      Real.log ((supportCard A : ℝ) * matrixMax A / matrixPosMin A) ≤ (ℓ : ℝ))
    {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Antitone ((sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 ∘ σ))
    {τ : Fin (Fintype.card V) ≃ V}
    (hτ : Monotone ((sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 ∘ τ))
    {k : Fin (Fintype.card U)}
    (hk : (∏ u, (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 u) *
        (∏ v, (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 v) ≤
      ((sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 (σ k) *
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 (τ ⟨k.1, hcard ▸ k.2⟩)) ^
          (Fintype.card U)) :
    IsHallBlocker G (monotoneOrderingPrefix σ (k.1 + 1)) := by
  have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
  have : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
  have hrow := row_pos_of_supportGraph hbip hiso hA hsupp
  have hcol := col_pos_of_supportGraph hbip hiso hA hsupp
  let x := (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1
  let y := (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2
  have hx : ∀ u, 0 < x u := (sinkhornScaleVecs_pos hA hrow hcol pos1 pos1 ℓ).1
  have hy : ∀ v, 0 < y v := (sinkhornScaleVecs_pos hA hrow hcol pos1 pos1 ℓ).2
  have h2 : 2 ≤ supportCard A :=
    two_le_supportCard_of_no_perfectMatching hbip hiso hcard hno hA hsupp
  have hcap : capacity A (fun _ ↦ 1) (fun _ ↦ 1) x y ≤ matrixPosMin A :=
    capacity_sinkhornScaleVecs_le_matrixPosMin hbip hiso hcard hno hA hsupp hℓ
  have hcert := scaling_vec_lt_geomMean_of_capacity_le hA h2 hx hy hcap
  let n : ℕ := Fintype.card U
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_rhs : ((∏ u' : U, (x u') ^ ((1 : ℝ) / ∑ _ : U, (1 : ℝ))) *
      ∏ v' : V, (y v') ^ ((1 : ℝ) / ∑ _ : V, (1 : ℝ))) ^ n =
      (∏ u', x u') * ∏ v', y v' := by
    have hsumU : ∑ _ : U, (1 : ℝ) = (n : ℝ) := by simp [n]
    have hsumV : ∑ _ : V, (1 : ℝ) = (n : ℝ) := by simp [n, hcard]
    rw [hsumU, hsumV, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    congr 1
    · refine Finset.prod_congr rfl fun u' _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hx u').le, one_div_mul_cancel hn_pos.ne',
        Real.rpow_one]
    · refine Finset.prod_congr rfl fun v' _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hy v').le, one_div_mul_cancel hn_pos.ne',
        Real.rpow_one]
  have hlt_edge : ∀ u v, G.Adj (Sum.inl u) (Sum.inr v) →
      x u * y v < x (σ k) * y (τ ⟨k.1, hcard ▸ k.2⟩) := fun u v hadj ↦ by
    have hlt1 := hcert u v ((hsupp u v).mpr hadj)
    have hlt2 : (x u * y v) ^ n < (∏ u', x u') * ∏ v', y v' := by
      rw [← hpow_rhs]
      exact pow_lt_pow_left₀ hlt1 (mul_pos (hx u) (hy v)).le Fintype.card_ne_zero
    exact lt_of_pow_lt_pow_left₀ n (mul_pos (hx (σ k)) (hy _)).le (hlt2.trans_le hk)
  have hsub : bipartiteBiUnion G (monotoneOrderingPrefix σ (k.1 + 1)) ⊆
      monotoneOrderingPrefix τ k.1 := fun v hv ↦ by
    obtain ⟨u, hu, hadj⟩ := mem_bipartiteBiUnion_iff.mp hv
    rw [mem_monotoneOrderingPrefix_iff] at hu ⊢
    by_contra! hge
    have hle_u : x (σ k) ≤ x u := by
      have h1 := hσ (Fin.le_def.mpr (Nat.lt_succ_iff.mp hu))
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h1
    have hle_v : y (τ ⟨k.1, hcard ▸ k.2⟩) ≤ y v := by
      have h1 := hτ (Fin.le_def.mpr hge : ⟨k.1, hcard ▸ k.2⟩ ≤ τ.symm v)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h1
    have hprod_le : x (σ k) * y (τ ⟨k.1, hcard ▸ k.2⟩) ≤ x u * y v :=
      mul_le_mul hle_u hle_v (hy _).le (hx u).le
    exact (hlt_edge u v hadj).not_ge hprod_le
  have hc1 : (bipartiteBiUnion G (monotoneOrderingPrefix σ (k.1 + 1))).card ≤ k.1 :=
    (Finset.card_le_card hsub).trans_eq (card_monotoneOrderingPrefix τ (by omega))
  have hc2 : (monotoneOrderingPrefix σ (k.1 + 1)).card = k.1 + 1 :=
    card_monotoneOrderingPrefix σ k.2
  rw [isHallBlocker_iff, hc2]
  omega

/-- Corollary of Theorem 4.1 phrased directly in terms of `scalingVecPrefix`. -/
theorem isHallBlocker_scalingVecPrefix_of_sinkhornScaleVecs {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) {ℓ : ℕ}
    (hℓ : (1 / 4 : ℝ) * (Fintype.card U : ℝ) ^ 2 *
      Real.log ((supportCard A : ℝ) * matrixMax A / matrixPosMin A) ≤ (ℓ : ℝ))
    {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Antitone ((sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 ∘ σ))
    {τ : Fin (Fintype.card V) ≃ V}
    (hτ : Monotone ((sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 ∘ τ))
    {k : Fin (Fintype.card U)}
    (hk : (∏ u, (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 u) *
        (∏ v, (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 v) ≤
      ((sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 (σ k) *
        (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 (τ ⟨k.1, hcard ▸ k.2⟩)) ^
          (Fintype.card U)) :
    IsHallBlocker G (scalingVecPrefix σ k) := by
  rw [scalingVecPrefix_def]
  exact sinkhorn_scalingVecs_finds_hallBlocker hbip hiso hcard hno hA hsupp hℓ hσ hτ hk

/-- Existence of sortings `σ, τ` and threshold index `k` realizing a Hall blocker from `ℓ` steps
of `sinkhornScaleVecs`. -/
theorem exists_hallBlocker_of_sinkhornScaleVecs {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) {ℓ : ℕ}
    (hℓ : (1 / 4 : ℝ) * (Fintype.card U : ℝ) ^ 2 *
      Real.log ((supportCard A : ℝ) * matrixMax A / matrixPosMin A) ≤ (ℓ : ℝ)) :
    ∃ (σ : Fin (Fintype.card U) ≃ U) (τ : Fin (Fintype.card V) ≃ V) (k : Fin (Fintype.card U)),
      Antitone ((sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 ∘ σ) ∧
      Monotone ((sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 ∘ τ) ∧
      ((∏ u, (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 u) *
        (∏ v, (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 v) ≤
        ((sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 (σ k) *
          (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 (τ ⟨k.1, hcard ▸ k.2⟩)) ^
            (Fintype.card U)) ∧
      IsHallBlocker G (monotoneOrderingPrefix σ (k.1 + 1)) := by
  have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
  have hrow := row_pos_of_supportGraph hbip hiso hA hsupp
  have hcol := col_pos_of_supportGraph hbip hiso hA hsupp
  obtain ⟨σ, hσ⟩ := exists_antitone_ordering (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1
  obtain ⟨τ, hτ⟩ := exists_monotone_ordering (sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2
  obtain ⟨hx, hy⟩ := sinkhornScaleVecs_pos hA hrow hcol pos1 pos1 ℓ
  obtain ⟨k, hk⟩ := exists_scalingVec_geomMean_index hcard hx hy σ τ
  exact ⟨σ, τ, k, hσ, hτ, hk,
    sinkhorn_scalingVecs_finds_hallBlocker hbip hiso hcard hno hA hsupp hℓ hσ hτ hk⟩

/-- Specialization of Theorem 4.1 to `biadjMatrix G`. -/
theorem sinkhorn_scalingVecs_finds_hallBlocker_biadjMatrix {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {ℓ : ℕ}
    (hℓ : (1 / 4 : ℝ) * (Fintype.card U : ℝ) ^ 2 *
      Real.log (supportCard (biadjMatrix G) : ℝ) ≤ (ℓ : ℝ))
    {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Antitone ((sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 ∘ σ))
    {τ : Fin (Fintype.card V) ≃ V}
    (hτ : Monotone ((sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 ∘ τ))
    {k : Fin (Fintype.card U)}
    (hk : (∏ u, (sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 u) *
        (∏ v, (sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 v) ≤
      ((sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 (σ k) *
        (sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2
          (τ ⟨k.1, hcard ▸ k.2⟩)) ^ (Fintype.card U)) :
    IsHallBlocker G (monotoneOrderingPrefix σ (k.1 + 1)) := by
  have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
  have hℓ' : (1 / 4 : ℝ) * (Fintype.card U : ℝ) ^ 2 *
      Real.log ((supportCard (biadjMatrix G) : ℝ) * matrixMax (biadjMatrix G) /
        matrixPosMin (biadjMatrix G)) ≤ (ℓ : ℝ) := by
    simpa only [matrixMax_biadjMatrix_eq_one hbip hiso,
      matrixPosMin_biadjMatrix_eq_one hbip hiso, mul_one, div_one] using hℓ
  exact sinkhorn_scalingVecs_finds_hallBlocker hbip hiso hcard hno (biadjMatrix_nonneg G)
    (fun _ _ ↦ biadjMatrix_pos_iff_adj) hℓ' hσ hτ hk

/-- Existence specialization of Theorem 4.1 to `biadjMatrix G`. -/
theorem exists_hallBlocker_of_sinkhornScaleVecs_biadjMatrix {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {ℓ : ℕ}
    (hℓ : (1 / 4 : ℝ) * (Fintype.card U : ℝ) ^ 2 *
      Real.log (supportCard (biadjMatrix G) : ℝ) ≤ (ℓ : ℝ)) :
    ∃ (σ : Fin (Fintype.card U) ≃ U) (τ : Fin (Fintype.card V) ≃ V) (k : Fin (Fintype.card U)),
      Antitone ((sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 ∘ σ) ∧
      Monotone ((sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 ∘ τ) ∧
      ((∏ u, (sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 u) *
        (∏ v, (sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 v) ≤
        ((sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 (σ k) *
          (sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2
            (τ ⟨k.1, hcard ▸ k.2⟩)) ^ (Fintype.card U)) ∧
      IsHallBlocker G (monotoneOrderingPrefix σ (k.1 + 1)) := by
  have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
  have hℓ' : (1 / 4 : ℝ) * (Fintype.card U : ℝ) ^ 2 *
      Real.log ((supportCard (biadjMatrix G) : ℝ) * matrixMax (biadjMatrix G) /
        matrixPosMin (biadjMatrix G)) ≤ (ℓ : ℝ) := by
    simpa only [matrixMax_biadjMatrix_eq_one hbip hiso,
      matrixPosMin_biadjMatrix_eq_one hbip hiso, mul_one, div_one] using hℓ
  exact exists_hallBlocker_of_sinkhornScaleVecs hbip hiso hcard hno (biadjMatrix_nonneg G)
    (fun _ _ ↦ biadjMatrix_pos_iff_adj) hℓ'

/-- Specialization of Theorem 4.1 to `biadjMatrix G` with edge count
`G.edgeFinset.card`. -/
theorem sinkhorn_scalingVecs_finds_hallBlocker_biadjMatrix_edgeFinset {U V : Type*} [Fintype U]
    [Fintype V] {G : SimpleGraph (U ⊕ V)} [Fintype G.edgeSet]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {ℓ : ℕ}
    (hℓ : (1 / 4 : ℝ) * (Fintype.card U : ℝ) ^ 2 * Real.log (G.edgeFinset.card : ℝ) ≤ (ℓ : ℝ))
    {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Antitone ((sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 ∘ σ))
    {τ : Fin (Fintype.card V) ≃ V}
    (hτ : Monotone ((sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 ∘ τ))
    {k : Fin (Fintype.card U)}
    (hk : (∏ u, (sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 u) *
        (∏ v, (sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 v) ≤
      ((sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 (σ k) *
        (sinkhornScaleVecs (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2
          (τ ⟨k.1, hcard ▸ k.2⟩)) ^ (Fintype.card U)) :
    IsHallBlocker G (monotoneOrderingPrefix σ (k.1 + 1)) := by
  rw [← supportCard_biadjMatrix_eq_card_edgeFinset hbip] at hℓ
  exact sinkhorn_scalingVecs_finds_hallBlocker_biadjMatrix hbip hiso hcard hno hℓ hσ hτ hk

end MainTheorem

/-! ### Non-vacuity witness on `Fin 3 ⊕ Fin 3` -/

/-- Explicit isolated-free balanced bipartite graph on `Fin 3 ⊕ Fin 3` with no perfect matching
and non-constant weight matrix `A` (`matrixPosMin A = 1 < 3 = matrixMax A`), witnessing joint
satisfiability of all Theorem 4.1 hypotheses and an explicit step count `ℓ` yielding a Hall
blocker. -/
theorem nonvacuous_hallBlocker_scalingVecs :
    ∃ (G : SimpleGraph (Fin 3 ⊕ Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      (∀ x : Fin 3 ⊕ Fin 3, ∃ y, G.Adj x y) ∧ (¬ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      (∀ u v, 0 ≤ A u v) ∧ (∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) ∧
      matrixPosMin A = 1 ∧ matrixMax A = 3 ∧ matrixPosMin A < matrixMax A ∧
      ∃ ℓ : ℕ, (1 / 4 : ℝ) * (Fintype.card (Fin 3) : ℝ) ^ 2 *
        Real.log ((supportCard A : ℝ) * matrixMax A / matrixPosMin A) ≤ (ℓ : ℝ) ∧
      ∃ (σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3) (τ : Fin (Fintype.card (Fin 3)) ≃ Fin 3)
        (k : Fin (Fintype.card (Fin 3))),
        Antitone ((sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).1 ∘ σ) ∧
        Monotone ((sinkhornScaleVecs A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 ∘ τ) ∧
        IsHallBlocker G (monotoneOrderingPrefix σ (k.1 + 1)) := by
  classical
  let G : SimpleGraph (Fin 3 ⊕ Fin 3) :=
    { Adj := fun x y ↦ match x, y with
        | Sum.inl u, Sum.inr v => u = 2 ∨ v = 0 | Sum.inr v, Sum.inl u => u = 2 ∨ v = 0
        | _, _ => False
      symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
      loopless := ⟨by intro x h; cases x <;> exact h⟩ }
  have hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    { disjoint := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
      mem_of_adj := by intro x y h; cases x <;> cases y <;> simp_all [G] }
  have hiso : ∀ x : Fin 3 ⊕ Fin 3, ∃ y, G.Adj x y := fun x ↦ by
    cases x with | inl _ => exact ⟨Sum.inr 0, Or.inr rfl⟩ | inr _ => exact ⟨Sum.inl 2, Or.inl rfl⟩
  have hbi : bipartiteBiUnion G ({0, 1} : Finset (Fin 3)) = {0} := by
    ext v; simp only [mem_bipartiteBiUnion_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨u, hu, hadj⟩ ↦ ?_, fun hv ↦ ⟨0, Or.inl rfl, Or.inr hv⟩⟩
    dsimp [G] at hadj
    rcases hu with rfl | rfl <;> rcases hadj with h | h
    · exact absurd h (by decide)
    · exact h
    · exact absurd h (by decide)
    · exact h
  have hblk : IsHallBlocker G ({0, 1} : Finset (Fin 3)) := by rw [isHallBlocker_iff, hbi]; decide
  have hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching := by
    rw [hall_perfectMatching_iff hbip rfl]; push Not; exact ⟨{0, 1}, isHallBlocker_iff.mp hblk⟩
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun u v ↦
    if G.Adj (Sum.inl u) (Sum.inr v) then if u = 2 then if v = 0 then 2 else 3 else 1 else 0
  have hA : ∀ u v, 0 ≤ A u v := fun u v ↦ by dsimp only [A, of_apply]; split_ifs <;> norm_num
  have hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v) := fun u v ↦ by
    dsimp only [A, of_apply]; split_ifs with h1 <;> simp [h1]
  have h00 : G.Adj (Sum.inl 0) (Sum.inr 0) := Or.inr rfl
  have h21 : G.Adj (Sum.inl 2) (Sum.inr 1) := Or.inl rfl
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have hA00 : A 0 0 = 1 := by simp [A, h00, h02]
  have hA21 : A 2 1 = 3 := by simp [A, h21, h10]
  have hmin1 : matrixPosMin A = 1 := by
    obtain ⟨u, v, huv, heq⟩ := exists_eq_matrixPosMin ⟨0, 0, hA00 ▸ zero_lt_one⟩
    have hge : 1 ≤ A u v := by
      dsimp only [A, of_apply] at huv ⊢; split_ifs at huv ⊢ <;> linarith
    exact le_antisymm ((matrixPosMin_le (hA00 ▸ zero_lt_one)).trans_eq hA00) (heq ▸ hge)
  have hmax3 : matrixMax A = 3 := by
    obtain ⟨u, v, heq⟩ := exists_eq_matrixMax A
    have hle : A u v ≤ 3 := by dsimp only [A, of_apply]; split_ifs <;> norm_num
    exact le_antisymm (heq ▸ hle) (hA21.symm ▸ le_matrixMax A 2 1)
  obtain ⟨ℓ, hℓ⟩ := exists_nat_gt ((1 / 4 : ℝ) * (Fintype.card (Fin 3) : ℝ) ^ 2 *
    Real.log ((supportCard A : ℝ) * matrixMax A / matrixPosMin A))
  obtain ⟨σ, τ, k, hσ, hτ, _, hhall⟩ :=
    exists_hallBlocker_of_sinkhornScaleVecs hbip hiso rfl hno hA hsupp hℓ.le
  exact ⟨G, A, hbip, hiso, hno, hA, hsupp, hmin1, hmax3, by linarith, ℓ, hℓ.le, σ, τ, k, hσ, hτ,
    hhall⟩

end Papers.arxiv_2204_07425

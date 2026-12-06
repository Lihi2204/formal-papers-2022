module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shangyou Zhang, "The nodal basis of
   $C^m$-$P_{k}^{(3)}$ and $C^m$-$P_{k}^{(4)}$ finite elements on tetrahedral and 4D simplicial
   grids", arXiv:2202.05837, https://arxiv.org/abs/2202.05837. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_05837.SimplexJetKernel

/-!
# Corner-Truncated 2D Simplicial Lattice and 2D Hermite–Lagrange Unisolvency

Corner-truncated 2D simplicial lattice `TruncSet2D`, $S_3$-equivariant strictly interior
barycentric weights `truncWeights2D` transported from `t = 0` via `polyDetParam`, unisolvency on
`LinearMap.ker (simplexJetLM 2 _ d c 0)` (`2 * c ≤ d + 1`), and 2D Bramble–Ženíšek vertex+edge
peeling unisolvency (Section 1, Lemma 2.1, and 4D `(3.3)`) for
`main.tex`.

## Main declarations

* `Papers.arxiv_2202_05837.TruncSet2D`, `card_truncSet2D_add_jetIdx`: corner-truncated 2D
  barycentric index set and exact combinatorial partition count.
* `Papers.arxiv_2202_05837.barySupport`, `principalBaryWeights`,
  `eq_zero_of_principalBaryWeights_eq_zero`: support faces and `c = 0` principal-lattice vanishing.
* `Papers.arxiv_2202_05837.truncWeights2D`, `truncWeights2D_pos`, `sum_truncWeights2D`,
  `truncWeights2D_perm`, `isUnisolvent_ker2D_truncWeights2D`: strictly interior $S_3$-equivariant
  2D weights and unisolvency on `ker (simplexJetLM 2 _ d c 0)`.
* `Papers.arxiv_2202_05837.isUnisolvent_ker2D_edge`: 2D vertex+edge-peeled unisolvency covering
  Section 1 $C^r$-$P_k^{(2)}$, Lemma 2.1, and 4D `(3.3)`.

## Source correspondence

* `main.tex`: Section 1 (lines 88–106), Lemma 2.1 (lines 280–287),
  Section 2 `(2.3)`, and Section 3 `(3.3)`.

## Formalization Notes
See `README.md#formalization-notes` for the concrete strictly interior $S_3$-equivariant
contraction weights `truncWeights2D`.
-/

public section

namespace Papers.arxiv_2202_05837

open Filter Function Metric Set
open scoped ContDiff Topology

/-! ### 1. Corner-Truncated 2D Index Set and Combinatorial Partition -/

/-- Finset of corner-truncated 2D barycentric indices of degree `d` with corner order `c`. -/
@[nolint defsWithUnderscore]
def truncFinset2D (d c : ℕ) : Finset (Fin 3 → ℕ) :=
  (simplexBaryIndexFinset 2 d).filter fun b ↦
    ∀ v : Fin 3, c ≤ ∑ u ∈ Finset.univ.erase v, b u

theorem mem_truncFinset2D_iff {d c : ℕ} {b : Fin 3 → ℕ} :
    b ∈ truncFinset2D d c ↔
      ∑ u : Fin 3, b u = d ∧ ∀ v : Fin 3, c ≤ ∑ u ∈ Finset.univ.erase v, b u := by
  simp [truncFinset2D, mem_simplexBaryIndexFinset_iff]

/-- Carrier type of corner-truncated 2D barycentric indices. -/
@[nolint defsWithUnderscore]
abbrev TruncSet2D (d c : ℕ) : Type :=
  {b : Fin 3 → ℕ // ∑ u : Fin 3, b u = d ∧ ∀ v : Fin 3, c ≤ ∑ u ∈ Finset.univ.erase v, b u}

@[nolint defsWithUnderscore]
instance instFintypeTruncSet2D (d c : ℕ) : Fintype (TruncSet2D d c) :=
  Fintype.ofFinset
    (p := {b : Fin 3 → ℕ | ∑ u : Fin 3, b u = d ∧ ∀ v : Fin 3, c ≤ ∑ u ∈ Finset.univ.erase v, b u})
    (truncFinset2D d c) fun _ ↦ mem_truncFinset2D_iff

private lemma card_cornerBad2D {d c : ℕ} (hcd : c ≤ d + 1) (v : Fin 3) :
    ((simplexBaryIndexFinset 2 d).filter
      (fun b ↦ ∑ u ∈ Finset.univ.erase v, b u < c)).card = dimPoly 2 ((c : ℤ) - 1) := by
  rcases c with _ | c'
  · rw [dimPoly_of_neg (by decide : ((0 : ℕ) : ℤ) - 1 < 0)]; simp
  · rw [show ((c' + 1 : ℕ) : ℤ) - 1 = (c' : ℤ) by push_cast; ring, dimPoly_natCast,
      ← MvPolynomial.card_principalLattice 2 c']
    have herase : ∀ b : Fin 3 → ℕ,
        ∑ u ∈ Finset.univ.erase v, b u = ∑ i : Fin 2, b (v.succAbove i) := fun b ↦ by
      have h1 : b v + ∑ u ∈ Finset.univ.erase v, b u = ∑ i : Fin 3, b i :=
        Finset.add_sum_erase Finset.univ b (Finset.mem_univ v)
      have h2 : ∑ i : Fin 3, b i = b v + ∑ i : Fin 2, b (v.succAbove i) :=
        Fin.sum_univ_succAbove b v
      omega
    refine Finset.card_bij
      (fun b hb ↦ ⟨fun i ↦ b (v.succAbove i), by
        have hlt := (Finset.mem_filter.mp hb).2; rw [herase] at hlt
        change ∑ i : Fin 2, b (v.succAbove i) ≤ c'; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun b₁ hb₁ b₂ hb₂ h ↦ funext fun x ↦ by
        by_cases hx : x = v
        · have hs₁ := mem_simplexBaryIndexFinset_iff.mp (Finset.mem_filter.mp hb₁).1
          have hs₂ := mem_simplexBaryIndexFinset_iff.mp (Finset.mem_filter.mp hb₂).1
          rw [Fin.sum_univ_succAbove _ v] at hs₁ hs₂
          have hi : ∀ i, b₁ (v.succAbove i) = b₂ (v.succAbove i) :=
            fun i ↦ congrFun (congrArg Subtype.val h) i
          simp_rw [hi] at hs₁; subst hx; omega
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
          exact congrFun (congrArg Subtype.val h) i)
      (fun α _ ↦ ⟨Fin.insertNth v (d - ∑ i : Fin 2, α.1 i) α.1, Finset.mem_filter.mpr ⟨?_, ?_⟩,
        Subtype.ext (funext fun i ↦ by simp [Fin.insertNth_apply_succAbove])⟩)
    · rw [mem_simplexBaryIndexFinset_iff, Fin.sum_univ_succAbove _ v]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have := α.2; omega
    · rw [herase]; simp only [Fin.insertNth_apply_succAbove]; have := α.2; omega

/-- Exact combinatorial identity `|TruncSet2D d c| + |SimplexJetIdx 2 d c 0| = dimPoly 2 d`
whenever `2 * c ≤ d + 1`. -/
theorem card_truncSet2D_add_jetIdx {d c : ℕ} (hcd : 2 * c ≤ d + 1) :
    Fintype.card (TruncSet2D d c) + Fintype.card (SimplexJetIdx 2 d c 0) = dimPoly 2 d := by
  have hjet : Fintype.card (SimplexJetIdx 2 d c 0) = 3 * dimPoly 2 ((c : ℤ) - 1) := by
    rw [card_simplexJetIdx]; simp
  have hcard_trunc : Fintype.card (TruncSet2D d c) = (truncFinset2D d c).card :=
    Fintype.card_ofFinset (truncFinset2D d c) fun _ ↦ mem_truncFinset2D_iff
  rw [hjet, hcard_trunc]
  let U := simplexBaryIndexFinset 2 d
  let badV (v : Fin 3) := U.filter fun b ↦ ∑ u ∈ Finset.univ.erase v, b u < c
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin 3)) badV := by
    intro v₁ _ v₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro b h₁ h₂
    simp only [badV, U, Finset.mem_filter, mem_simplexBaryIndexFinset_iff] at h₁ h₂
    have hs₁ : b v₁ + ∑ u ∈ Finset.univ.erase v₁, b u = d :=
      (Finset.add_sum_erase Finset.univ b (Finset.mem_univ v₁)).trans h₁.1
    have hs₂ : b v₂ + ∑ u ∈ Finset.univ.erase v₂, b u = d :=
      (Finset.add_sum_erase Finset.univ b (Finset.mem_univ v₂)).trans h₁.1
    have hpair : b v₁ + b v₂ ≤ d := by
      rw [← h₁.1, ← Finset.sum_pair hne]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hlt₁ : ∑ u ∈ Finset.univ.erase v₁, b u < c := h₁.2
    have hlt₂ : ∑ u ∈ Finset.univ.erase v₂, b u < c := h₂.2
    omega
  let BSet := Finset.univ.disjiUnion badV
    (fun u _ v _ h ↦ hdisj (Set.mem_univ u) (Set.mem_univ v) h)
  have hpart : U = truncFinset2D d c ∪ BSet := by
    ext b; simp only [U, truncFinset2D, BSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hb
      by_cases h : ∀ v : Fin 3, c ≤ ∑ u ∈ Finset.univ.erase v, b u
      · exact Or.inl ⟨hb, h⟩
      · push Not at h; obtain ⟨v, hv⟩ := h
        exact Or.inr (Finset.mem_disjiUnion.mpr
          ⟨v, Finset.mem_univ v, Finset.mem_filter.mpr ⟨hb, hv⟩⟩)
    · rintro (⟨hb, _⟩ | hB)
      · exact hb
      · obtain ⟨v, _, hbv⟩ := Finset.mem_disjiUnion.mp hB
        exact (Finset.mem_filter.mp hbv).1
  have hdisj_gB : Disjoint (truncFinset2D d c) BSet := by
    rw [Finset.disjoint_left]; intro b hg hB
    obtain ⟨v, _, hbv⟩ := Finset.mem_disjiUnion.mp hB
    simp only [truncFinset2D, badV, Finset.mem_filter] at hg hbv
    exact absurd (hg.2 v) (not_le.mpr hbv.2)
  have hU_card : U.card = dimPoly 2 d := by
    rw [← card_simplexBaryIndex 2 d]; exact (Fintype.card_ofFinset _ _).symm
  have hcard := congrArg Finset.card hpart
  have hcdB := Finset.card_disjiUnion Finset.univ badV
    (fun u _ v _ h ↦ hdisj (Set.mem_univ u) (Set.mem_univ v) h)
  have hB_card : BSet.card = 3 * dimPoly 2 ((c : ℤ) - 1) := by
    rw [show BSet.card = ∑ v : Fin 3, (badV v).card from hcdB,
      Finset.sum_congr rfl fun v _ ↦ card_cornerBad2D (by omega) v,
      Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [hU_card, Finset.card_union_of_disjoint hdisj_gB, hB_card] at hcard
  omega

/-! ### 2. Support Faces, Submodule Pullback, and Principal-Lattice Vanishing (`c = 0`) -/

/-- Support face `{v | b v ≠ 0}` of a barycentric multi-index `b`. -/
@[nolint defsWithUnderscore]
def barySupport {n : ℕ} (b : Fin (n + 1) → ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun v ↦ b v ≠ 0

@[simp] theorem mem_barySupport_iff {n : ℕ} {b : Fin (n + 1) → ℕ} {v : Fin (n + 1)} :
    v ∈ barySupport b ↔ b v ≠ 0 := by
  simp [barySupport]

theorem barySupport_perm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (b : Fin (n + 1) → ℕ) :
    (barySupport (b ∘ σ)).map σ.toEmbedding = barySupport b := by
  ext v
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_barySupport_iff, Function.comp_apply]
  exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hv ↦ ⟨σ.symm v, by simpa using hv, by simp⟩⟩

/-- Transfer unisolvency between `K : Submodule ℝ P` (`P : Submodule ℝ V`) and
`K.map P.subtype : Submodule ℝ V`. -/
theorem isUnisolvent_map_subtype_iff {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Submodule ℝ V} [Module.Finite ℝ P] (K : Submodule ℝ P) [Fintype ι]
    (hdim : Module.finrank ℝ K = Fintype.card ι) (σ : ι → (V →ₗ[ℝ] ℝ)) :
    (K.map P.subtype).IsUnisolvent σ ↔
      K.IsUnisolvent (fun i ↦ σ i ∘ₗ P.subtype) := by
  have hinj : Function.Injective P.subtype := Subtype.val_injective
  have hrange : LinearMap.range (P.subtype.comp K.subtype) = K.map P.subtype := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_map]
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
  have hdim_map : Module.finrank ℝ (K.map P.subtype) = Fintype.card ι := by
    have heq : Module.finrank ℝ (LinearMap.range (P.subtype.comp K.subtype)) =
        Module.finrank ℝ K :=
      (LinearEquiv.ofInjective (P.subtype.comp K.subtype)
        (hinj.comp Subtype.val_injective)).finrank_eq.symm
    rw [← hrange, heq, hdim]
  have : Module.Finite ℝ (K.map P.subtype) := Module.Finite.map K P.subtype
  rw [Submodule.isUnisolvent_iff_forall_eq_zero _ hdim_map,
    Submodule.isUnisolvent_iff_forall_eq_zero _ hdim]
  constructor
  · intro h f hf hf0
    have hmap : (f : V) ∈ K.map P.subtype := ⟨f, hf, rfl⟩
    exact Subtype.ext (h (f : V) hmap fun i ↦ hf0 i)
  · rintro h _ ⟨f, hf, rfl⟩ hf0
    exact congrArg Subtype.val (h f hf fun i ↦ hf0 i)

/-- Standard `c = 0` principal-lattice barycentric weights on `Fin (n + 1) → ℝ`:
centroid `1 / (n + 1)` at `d = 0`, and `b i / d` at `d ≥ 1`. -/
@[nolint defsWithUnderscore]
noncomputable def principalBaryWeights (n d : ℕ) (b : Fin (n + 1) → ℕ) : Fin (n + 1) → ℝ :=
  if d = 0 then fun _ ↦ (1 : ℝ) / ((n : ℝ) + 1)
  else fun i ↦ (b i : ℝ) / (d : ℝ)

theorem principalBaryWeights_nonneg (n d : ℕ) (b : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    0 ≤ principalBaryWeights n d b i := by
  unfold principalBaryWeights; split_ifs <;> positivity

theorem sum_principalBaryWeights {n d : ℕ} {b : Fin (n + 1) → ℕ}
    (hb : ∑ i : Fin (n + 1), b i = d) :
    ∑ i : Fin (n + 1), principalBaryWeights n d b i = 1 := by
  unfold principalBaryWeights
  split_ifs with hd0
  · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_one_div_cancel (by positivity)]
  · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    rw [← Finset.sum_div, ← Nat.cast_sum, hb, div_self hd_ne]

theorem principalBaryWeights_perm (n d : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (b : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    principalBaryWeights n d (b ∘ σ) i = principalBaryWeights n d b (σ i) := by
  unfold principalBaryWeights; split_ifs <;> rfl

/-- Vanishing at all `baryPoint (stdSimplex n) (principalBaryWeights n d b)` (`∑ b = d`) implies
`f = 0` for any `f ∈ Module.polyFunSubmodule (Fin n → ℝ) d`. -/
theorem eq_zero_of_principalBaryWeights_eq_zero {n d : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : f ∈ Module.polyFunSubmodule (Fin n → ℝ) d)
    (hzero : ∀ b : Fin (n + 1) → ℕ, ∑ i : Fin (n + 1), b i = d →
      f (baryPoint (stdSimplex n) (principalBaryWeights n d b)) = 0) :
    f = 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨P, hP, hfP⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv
      (AffineEquiv.refl ℝ (Fin n → ℝ))).mp hf
    have htd : P.totalDegree = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP)
    have hPC : MvPolynomial.C (P.coeff 0) = P :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd |>.symm
    have h0 := hzero 0 (by simp)
    rw [hfP _, ← hPC, AffineEquiv.refl_apply, MvPolynomial.eval_C] at h0
    ext x; rw [hfP x, ← hPC, AffineEquiv.refl_apply, MvPolynomial.eval_C, h0]; rfl
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    refine (stdSimplex n).eq_zero_of_forall_apply_principalNode_eq_zero
      (Module.finrank_fin_fun ℝ) hf fun α ↦ ?_
    let b : Fin (n + 1) → ℕ := Fin.snoc α.1 (d - ∑ j : Fin n, α.1 j)
    have hb : ∑ i : Fin (n + 1), b i = d := by
      rw [Fin.sum_univ_castSucc]
      simp only [b, Fin.snoc_castSucc, Fin.snoc_last]
      have := α.2; omega
    have hpt : (stdSimplex n).principalNode α =
        baryPoint (stdSimplex n) (principalBaryWeights n d b) := by
      rw [← (stdSimplex n).refAffineEquiv_refSimplexNode (Module.finrank_fin_fun ℝ) hd_pos α,
        refAffineEquiv_stdSimplex_eq_refl, AffineEquiv.refl_apply,
        baryPoint_stdSimplex n _ (sum_principalBaryWeights hb)]
      ext j
      rw [MvPolynomial.refSimplexNode_apply_of_pos hd_pos]
      simp [principalBaryWeights, hd0, b]
    rw [hpt]
    exact hzero b hb

/-! ### 3. Recursive 2D Boundary+Interior Weights and Unisolvency -/

private abbrev Trunc2DRes (d c : ℕ) : Type :=
  {w : (Fin 3 → ℕ) → Fin 3 → ℝ //
    (∀ (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → ℕ) (i : Fin 3), w (b ∘ σ) i = w b (σ i)) ∧
    (2 * c ≤ d + 1 →
      (∀ b : TruncSet2D d c, (∀ i : Fin 3, 0 < w b.1 i) ∧ ∑ i : Fin 3, w b.1 i = 1) ∧
      (LinearMap.ker (simplexJetLM 2 (by decide) d c 0)).IsUnisolvent
        (fun b : TruncSet2D d c ↦
          (LinearMap.proj (baryPoint (stdSimplex 2) (w b.1))) ∘ₗ
            (Module.polyFunSubmodule (Fin 2 → ℝ) d).subtype))}

private noncomputable def trunc2DCore : (d : ℕ) → (c : ℕ) → Trunc2DRes d c :=
  WellFounded.fix Nat.lt_wfRel.wf fun d ih c ↦
    let prev : (Fin 3 → ℕ) → Fin 3 → ℝ :=
      if hd3 : 3 ≤ d then (ih (d - 3) (Nat.sub_lt (by omega) (by decide)) (c - 2)).1
      else fun _ _ ↦ (1 : ℝ) / 3
    let wZero : (Fin 3 → ℕ) → Fin 3 → ℝ := fun b ↦
      if c = 0 then principalBaryWeights 2 d b
      else if h2 : (barySupport b).card = 2 then
        liftFaceWeights (barySupport b) h2
          (fun a ↦ edgeWeights1D (d - 2 * c) (fun j ↦ a j - c)) b
      else if 3 ≤ d then prev (fun i ↦ b i - 1)
      else fun _ ↦ (1 : ℝ) / 3
    let wParam : ℝ → (Fin 3 → ℕ) → Fin 3 → ℝ := fun t b i ↦
      (1 - t) * wZero b i + t * ((1 : ℝ) / 3)
    have hwZero_perm : ∀ (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → ℕ) (i : Fin 3),
        wZero (b ∘ σ) i = wZero b (σ i) := fun σ b i ↦ by
      dsimp only [wZero]
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte]
        exact principalBaryWeights_perm 2 d σ b i
      · simp only [hc0, ↓reduceIte]
        have hmap := barySupport_perm σ b
        have hcard : (barySupport (b ∘ σ)).card = (barySupport b).card := by
          rw [← hmap, Finset.card_map]
        by_cases h2 : (barySupport b).card = 2
        · have h2' : (barySupport (b ∘ σ)).card = 2 := hcard.trans h2
          simp only [h2, h2', ↓reduceDIte]
          exact liftFaceWeights_perm h2 h2'
            (fun a ↦ edgeWeights1D (d - 2 * c) (fun j ↦ a j - c))
            (fun τ a j ↦ edgeWeights1D_perm (d - 2 * c) τ (fun t ↦ a t - c) j)
            σ hmap b i
        · have h2' : (barySupport (b ∘ σ)).card ≠ 2 := fun h ↦ h2 (hcard.symm.trans h)
          simp only [h2, h2', ↓reduceDIte]
          by_cases hd3 : 3 ≤ d
          · simp only [hd3, ↓reduceIte]
            have hprev_perm : ∀ (b' : Fin 3 → ℕ),
                prev (b' ∘ σ) i = prev b' (σ i) := fun b' ↦ by
              dsimp only [prev]; rw [dite_eq_left_of_eq_true (eq_true hd3)]
              exact (ih (d - 3) (Nat.sub_lt (by omega) (by decide)) (c - 2)).2.1 σ b' i
            have hcomp : (fun j ↦ (b ∘ σ) j - 1) = (fun j ↦ b j - 1) ∘ σ := rfl
            rw [hcomp, hprev_perm]
          · simp only [hd3, ↓reduceIte]
    have hwParam_perm : ∀ (t : ℝ) (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → ℕ) (i : Fin 3),
        wParam t (b ∘ σ) i = wParam t b (σ i) := fun t σ b i ↦ by
      dsimp only [wParam]; rw [hwZero_perm σ b i]
    if hcd : 2 * c ≤ d + 1 then
      let K := LinearMap.ker (simplexJetLM 2 (by decide) d c 0)
      let Psub : Submodule ℝ ((Fin 2 → ℝ) → ℝ) :=
        K.map (Module.polyFunSubmodule (Fin 2 → ℝ) d).subtype
      have hPsub_le : Psub ≤ Module.polyFunSubmodule (Fin 2 → ℝ) d := by
        rintro _ ⟨f, _, rfl⟩; exact f.2
      have hsupp_ge2 : c ≠ 0 → ∀ b : TruncSet2D d c, 2 ≤ (barySupport b.1).card :=
        fun hc0 b ↦ by
          by_contra hlt
          rcases Nat.eq_zero_or_pos (barySupport b.1).card with h0 | h1
          · have hall0 : ∀ u : Fin 3, b.1 u = 0 := fun u ↦ by
              by_contra hu
              have : u ∈ barySupport b.1 := mem_barySupport_iff.mpr hu
              rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty u this
            have hc_le := b.2.2 0
            simp only [hall0, Finset.sum_const_zero] at hc_le; omega
          · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : (barySupport b.1).card = 1)
            have herase : ∑ u ∈ Finset.univ.erase v, b.1 u = 0 :=
              Finset.sum_eq_zero fun u hu ↦ by
                by_contra hne
                have : u ∈ barySupport b.1 := mem_barySupport_iff.mpr hne
                rw [hv, Finset.mem_singleton] at this
                exact (Finset.mem_erase.mp hu).1 this
            have hc_le := b.2.2 v; rw [herase] at hc_le; omega
      have hsupp2_ge_c : ∀ b : TruncSet2D d c, (barySupport b.1).card = 2 →
          (∀ v ∈ barySupport b.1, c ≤ b.1 v) ∧ 2 * c ≤ d := fun b h2 ↦ by
        have hb0 : ∀ x ∉ barySupport b.1, b.1 x = 0 := fun x hx ↦
          not_not.mp (mt mem_barySupport_iff.mpr hx)
        obtain ⟨u, w, huw, heq⟩ := Finset.card_eq_two.mp h2
        have hsum_uw : b.1 u + b.1 w = d := by
          calc b.1 u + b.1 w = ∑ x ∈ barySupport b.1, b.1 x := by
                rw [heq, Finset.sum_pair huw]
            _ = ∑ x : Fin 3, b.1 x :=
                Finset.sum_subset (Finset.subset_univ (barySupport b.1)) fun x _ hx ↦ hb0 x hx
            _ = d := b.2.1
        have hcu : c ≤ b.1 u := by
          have hw_c : c ≤ ∑ x ∈ Finset.univ.erase w, b.1 x := b.2.2 w
          have hsub : ∑ x ∈ Finset.univ.erase w, b.1 x = b.1 u := by
            calc ∑ x ∈ Finset.univ.erase w, b.1 x
                = ∑ x ∈ ({u} : Finset (Fin 3)), b.1 x := by
                  symm; refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)
                  · rw [Finset.mem_singleton.mp hx]
                    exact Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u⟩
                  · have hne_w : x ≠ w := (Finset.mem_erase.mp hx).1
                    have hne_u : x ≠ u := Finset.mem_singleton.not.mp hnot
                    exact hb0 x (by simp [heq, hne_u, hne_w])
              _ = b.1 u := Finset.sum_singleton b.1 u
          rw [hsub] at hw_c; exact hw_c
        have hcw : c ≤ b.1 w := by
          have hu_c : c ≤ ∑ x ∈ Finset.univ.erase u, b.1 x := b.2.2 u
          have hsub : ∑ x ∈ Finset.univ.erase u, b.1 x = b.1 w := by
            calc ∑ x ∈ Finset.univ.erase u, b.1 x
                = ∑ x ∈ ({w} : Finset (Fin 3)), b.1 x := by
                  symm; refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)
                  · rw [Finset.mem_singleton.mp hx]
                    exact Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
                  · have hne_u : x ≠ u := (Finset.mem_erase.mp hx).1
                    have hne_w : x ≠ w := Finset.mem_singleton.not.mp hnot
                    exact hb0 x (by simp [heq, hne_u, hne_w])
              _ = b.1 w := Finset.sum_singleton b.1 w
          rw [hsub] at hu_c; exact hu_c
        refine ⟨fun v hv ↦ ?_, by omega⟩
        rw [heq] at hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hcu
        · rw [Finset.mem_singleton.mp hv']; exact hcw
      have hb_int : c ≠ 0 → ∀ b : TruncSet2D d c, (barySupport b.1).card ≠ 2 →
          3 ≤ d ∧ 2 * (c - 2) ≤ (d - 3) + 1 ∧
          (∑ u : Fin 3, (b.1 u - 1) = d - 3 ∧
            ∀ v : Fin 3, c - 2 ≤ ∑ u ∈ Finset.univ.erase v, (b.1 u - 1)) :=
        fun hc0 b hnot2 ↦ by
          have hge2 := hsupp_ge2 hc0 b
          have hle3 : (barySupport b.1).card ≤ 3 :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
          have hcard3 : (barySupport b.1).card = 3 := by omega
          have hall_pos : ∀ i : Fin 3, 1 ≤ b.1 i := fun i ↦ by
            have hmem : i ∈ barySupport b.1 := by
              have : barySupport b.1 = Finset.univ :=
                Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard3])
              rw [this]; exact Finset.mem_univ i
            exact Nat.pos_of_ne_zero (mem_barySupport_iff.mp hmem)
          have hd3 : 3 ≤ d := by
            have h0 := hall_pos 0; have h1 := hall_pos 1; have h2' := hall_pos 2
            have hs := b.2.1; rw [Fin.sum_univ_three] at hs; omega
          refine ⟨hd3, by omega, ?_, fun v ↦ ?_⟩
          · have h0 := hall_pos 0; have h1 := hall_pos 1; have h2' := hall_pos 2
            have hs := b.2.1; rw [Fin.sum_univ_three] at hs ⊢; omega
          · have hcv := b.2.2 v
            have hadd : (∑ u ∈ Finset.univ.erase v, (b.1 u - 1)) + 2 =
                ∑ u ∈ Finset.univ.erase v, b.1 u := by
              have hconst : ∑ _u ∈ Finset.univ.erase v, (1 : ℕ) = 2 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
                  Finset.card_univ, Fintype.card_fin]; decide
              rw [← hconst, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hall_pos u)
            omega
      have hwZero_props : ∀ b : TruncSet2D d c,
          (∀ i : Fin 3, 0 ≤ wZero b.1 i) ∧ ∑ i : Fin 3, wZero b.1 i = 1 := fun b ↦ by
        dsimp only [wZero]
        split_ifs with hc0 h2 hd3
        · exact ⟨principalBaryWeights_nonneg 2 d b.1, sum_principalBaryWeights b.2.1⟩
        · obtain ⟨hge_c, _⟩ := hsupp2_ge_c b h2
          have ha_sum : ∑ j : Fin 2, (b.1 ((barySupport b.1).orderEmbOfFin h2 j) - c) =
              d - 2 * c := by
            have h0 := hge_c _ (Finset.orderEmbOfFin_mem (barySupport b.1) h2 0)
            have h1 := hge_c _ (Finset.orderEmbOfFin_mem (barySupport b.1) h2 1)
            have hb0 : ∀ x ∉ barySupport b.1, b.1 x = 0 := fun x hx ↦
              not_not.mp (mt mem_barySupport_iff.mpr hx)
            have hs : ∑ j : Fin 2, b.1 ((barySupport b.1).orderEmbOfFin h2 j) = d := by
              calc ∑ j : Fin 2, b.1 ((barySupport b.1).orderEmbOfFin h2 j)
                  = ∑ v ∈ barySupport b.1, b.1 v :=
                    Finset.sum_bij (fun j _ ↦ (barySupport b.1).orderEmbOfFin h2 j)
                      (fun j _ ↦ Finset.orderEmbOfFin_mem _ h2 j)
                      (fun _ _ _ _ h ↦ ((barySupport b.1).orderEmbOfFin h2).injective h)
                      (fun v hv ↦ ⟨((barySupport b.1).orderIsoOfFin h2).symm ⟨v, hv⟩,
                        Finset.mem_univ _, congrArg Subtype.val
                          (((barySupport b.1).orderIsoOfFin h2).apply_symm_apply ⟨v, hv⟩)⟩)
                      (fun _ _ ↦ rfl)
                _ = ∑ v : Fin 3, b.1 v :=
                    Finset.sum_subset (Finset.subset_univ (barySupport b.1)) fun x _ hx ↦ hb0 x hx
                _ = d := b.2.1
            rw [Fin.sum_univ_two] at hs ⊢; omega
          exact ⟨liftFaceWeights_nonneg h2 _ _ (fun _ ↦ (edgeWeights1D_pos _ _ _).le),
            sum_liftFaceWeights_of_eq_one h2 _ _ (sum_edgeWeights1D ha_sum)⟩
        · obtain ⟨_, hcd', hb'⟩ := hb_int hc0 b h2
          let b' : TruncSet2D (d - 3) (c - 2) := ⟨fun i ↦ b.1 i - 1, hb'⟩
          dsimp only [prev]; rw [dite_eq_left_of_eq_true (eq_true hd3)]
          have hp := ((ih (d - 3) (Nat.sub_lt (by omega) (by decide)) (c - 2)).2.2 hcd').1 b'
          exact ⟨fun i ↦ (hp.1 i).le, hp.2⟩
        · exfalso; exact hd3 (hb_int hc0 b h2).1
      -- Injectivity at `t = 0`:
      have hinj0 : ∀ f : Module.polyFunSubmodule (Fin 2 → ℝ) d,
          f ∈ K → (∀ b : TruncSet2D d c,
            f.1 (baryPoint (stdSimplex 2) (wZero b.1)) = 0) → f = 0 := by
        intro f hf heval
        by_cases hc0 : c = 0
        · subst hc0
          ext x; change f.1 x = 0
          have h0 := eq_zero_of_principalBaryWeights_eq_zero f.2 fun b hb ↦ by
            let bT : TruncSet2D d 0 := ⟨b, hb, fun _ ↦ Nat.zero_le _⟩
            have hw0 : wZero bT.1 = principalBaryWeights 2 d b := by simp [wZero, bT]
            rw [← hw0]
            exact heval bT
          exact congrFun h0 x
        · have hker := (mem_ker_simplexJetLM_iff (by decide)).mp hf
          have hedge_van : ∀ i : Fin 3, ∀ x ∈ ((stdSimplex 2).faceOpposite i).closedInterior,
              f.1 x = 0 := by
            intro i
            let F : Finset (Fin 3) := {i}ᶜ
            have hF : F.card = 2 := by
              rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
            let u := F.orderEmbOfFin hF 0
            let v := F.orderEmbOfFin hF 1
            have huv : u ≠ v := fun h ↦ absurd ((F.orderEmbOfFin hF).injective h) (by decide)
            have hu_mem : u ∈ F := Finset.orderEmbOfFin_mem F hF 0
            have hv_mem : v ∈ F := Finset.orderEmbOfFin_mem F hF 1
            have hui : u ≠ i := by simpa [F] using hu_mem
            have hvi : v ≠ i := by simpa [F] using hv_mem
            have hF_eq : F = {u, v} := by
              symm; refine Finset.eq_of_subset_of_card_le
                (Finset.insert_subset_iff.mpr ⟨hu_mem, Finset.singleton_subset_iff.mpr hv_mem⟩) ?_
              rw [Finset.card_pair huv, hF]
            have hline0 : ∀ s : ℝ,
                f.1 ((1 - s) • stdSimplexPts 2 u + s • stdSimplexPts 2 v) = 0 := by
              by_cases h2c : 2 * c ≤ d
              · let M : ℕ := d - 2 * c + 1
                refine polyFunSubmodule_segment_eq_zero_of_interior f.2
                  (stdSimplexPts 2 u) (stdSimplexPts 2 v) c c M (by omega)
                  (fun j hj ↦ by
                    simpa [stdSimplex_points] using
                      (vanishesAtVertices_iff.mp hker.1) u (List.replicate j _) (by simp [hj]))
                  (fun j hj ↦ by
                    simpa [stdSimplex_points] using
                      (vanishesAtVertices_iff.mp hker.1) v (List.replicate j _) (by simp [hj]))
                  (fun r ↦ ?_)
                let b_fn : Fin 3 → ℕ := fun w ↦
                  if w = u then c + (d - 2 * c - r.1)
                  else if w = v then c + r.1
                  else 0
                have hr_le : r.1 ≤ d - 2 * c := by have := r.isLt; omega
                have hpart_univ : (Finset.univ : Finset (Fin 3)) = insert i {u, v} := by
                  rw [← hF_eq]; ext w; simp [F]
                have hb_sum : ∑ w : Fin 3, b_fn w = d := by
                  rw [hpart_univ, Finset.sum_insert (by simp [hui.symm, hvi.symm]),
                    Finset.sum_pair huv]
                  simp only [b_fn, hui.symm, hvi.symm, huv.symm, ↓reduceIte]; omega
                have hb_supp : barySupport b_fn = F := by
                  ext w; simp only [mem_barySupport_iff, hF_eq, Finset.mem_insert,
                    Finset.mem_singleton]
                  by_cases hwu : w = u
                  · subst hwu; simp [b_fn]; omega
                  · by_cases hwv : w = v
                    · subst hwv; simp [b_fn, hwu]; omega
                    · simp [b_fn, hwu, hwv]
                have hb_trunc : ∀ z : Fin 3, c ≤ ∑ w ∈ Finset.univ.erase z, b_fn w := fun z ↦ by
                  have hadd : b_fn z + ∑ w ∈ Finset.univ.erase z, b_fn w = d :=
                    (Finset.add_sum_erase Finset.univ b_fn (Finset.mem_univ z)).trans hb_sum
                  by_cases hzu : z = u
                  · subst hzu
                    have hval : b_fn u = c + (d - 2 * c - r.1) := by simp [b_fn]
                    omega
                  · by_cases hzv : z = v
                    · subst hzv
                      have hval : b_fn v = c + r.1 := by simp [b_fn, hzu]
                      omega
                    · have hval : b_fn z = 0 := by simp [b_fn, hzu, hzv]
                      omega
                let bT : TruncSet2D d c := ⟨b_fn, hb_sum, hb_trunc⟩
                have h2_bT : (barySupport bT.1).card = 2 := by rw [hb_supp]; exact hF
                have hemb_eq : (barySupport bT.1).orderEmbOfFin h2_bT = F.orderEmbOfFin hF :=
                  (Finset.orderEmbOfFin_unique' hF fun j ↦
                    hb_supp ▸ Finset.orderEmbOfFin_mem (barySupport bT.1) h2_bT j)
                have hw_eq : wZero bT.1 = fun w ↦
                    if w = u then 1 - ((r : ℝ) + 1) / ((M : ℝ) + 1)
                    else if w = v then ((r : ℝ) + 1) / ((M : ℝ) + 1)
                    else 0 := by
                  ext w
                  dsimp only [wZero]; simp only [hc0, h2_bT, ↓reduceDIte, ↓reduceIte]
                  rw [liftFaceWeights_def]
                  by_cases hwu : w = u
                  · subst hwu
                    have hmem : u ∈ barySupport bT.1 := hb_supp ▸ hu_mem
                    have hemb0 : (barySupport bT.1).orderEmbOfFin h2_bT 0 = u :=
                      DFunLike.congr_fun hemb_eq 0
                    have hiso0 : ((barySupport bT.1).orderIsoOfFin h2_bT).symm ⟨u, hmem⟩ = 0 := by
                      apply ((barySupport bT.1).orderIsoOfFin h2_bT).injective
                      rw [OrderIso.apply_symm_apply]; exact Subtype.ext hemb0.symm
                    simp only [hmem, ↓reduceDIte, hiso0, hemb0, edgeWeights1D_def]
                    simp only [bT, b_fn, ↓reduceIte]
                    have hnum : c + (d - 2 * c - r.1) - c = d - 2 * c - r.1 := by omega
                    rw [hnum]
                    have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
                    have hcast : ((d - 2 * c - r.1 : ℕ) : ℝ) + 1 =
                        ((M : ℝ) + 1) - ((r : ℝ) + 1) := by
                      dsimp only [M]
                      exact eq_sub_of_add_eq (by exact_mod_cast
                        (by omega : (d - 2 * c - r.1) + 1 + (r.1 + 1) = (d - 2 * c + 1) + 1))
                    have hden : ((d - 2 * c : ℕ) : ℝ) + 2 = (M : ℝ) + 1 := by
                      dsimp only [M]; push_cast; ring
                    rw [hcast, hden]; field_simp
                  · by_cases hwv : w = v
                    · subst hwv
                      have hmem : v ∈ barySupport bT.1 := hb_supp ▸ hv_mem
                      have hemb1 : (barySupport bT.1).orderEmbOfFin h2_bT 1 = v :=
                        DFunLike.congr_fun hemb_eq 1
                      have hiso1 : ((barySupport bT.1).orderIsoOfFin h2_bT).symm ⟨v, hmem⟩ = 1 := by
                        apply ((barySupport bT.1).orderIsoOfFin h2_bT).injective
                        rw [OrderIso.apply_symm_apply]; exact Subtype.ext hemb1.symm
                      simp only [hmem, ↓reduceDIte, hiso1, hemb1, edgeWeights1D_def, hwu,
                        ↓reduceIte]
                      simp only [bT, b_fn, huv.symm, ↓reduceIte]
                      have hnum : c + r.1 - c = r.1 := by omega
                      have hden : ((d - 2 * c : ℕ) : ℝ) + 2 = (M : ℝ) + 1 := by
                        dsimp only [M]; push_cast; ring
                      rw [hnum, hden]
                    · have hnot : w ∉ barySupport bT.1 := by
                        rw [hb_supp, hF_eq]; simp [hwu, hwv]
                      simp [hnot, hwu, hwv]
                have hpt_eq : baryPoint (stdSimplex 2) (wZero bT.1) =
                    (1 - ((r : ℝ) + 1) / ((M : ℝ) + 1)) • stdSimplexPts 2 u +
                      (((r : ℝ) + 1) / ((M : ℝ) + 1)) • stdSimplexPts 2 v := by
                  rw [baryPoint_eq_sum_smul _ _ (hwZero_props bT).2, hw_eq, hpart_univ,
                    Finset.sum_insert (by simp [hui.symm, hvi.symm]), Finset.sum_pair huv]
                  simp [stdSimplex_points, hui.symm, hvi.symm, huv.symm]
                rw [← hpt_eq]
                exact heval bT
              · exact polyFunSubmodule_segment_eq_zero_of_interior f.2
                  (stdSimplexPts 2 u) (stdSimplexPts 2 v) c c 0 (by omega)
                  (fun j hj ↦ by
                    simpa [stdSimplex_points] using
                      (vanishesAtVertices_iff.mp hker.1) u (List.replicate j _) (by simp [hj]))
                  (fun j hj ↦ by
                    simpa [stdSimplex_points] using
                      (vanishesAtVertices_iff.mp hker.1) v (List.replicate j _) (by simp [hj]))
                  (fun r ↦ Fin.elim0 r)
            intro x hx
            rw [← affineCombination_baryCoord_eq_self (stdSimplex 2) (Module.finrank_fin_fun ℝ) x]
            have hbi0 := baryCoord_eq_zero_of_mem_faceOpposite (stdSimplex 2)
              (Module.finrank_fin_fun ℝ) i hx
            have hsum := sum_baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) x
            have hpart_univ : (Finset.univ : Finset (Fin 3)) = insert i {u, v} := by
              rw [← hF_eq]; ext w; simp [F]
            rw [hpart_univ, Finset.sum_insert (by simp [hui.symm, hvi.symm]),
              Finset.sum_pair huv, hbi0, zero_add] at hsum
            rw [Finset.univ.affineCombination_eq_linear_combination _ _
              (sum_baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) x), hpart_univ,
              Finset.sum_insert (by simp [hui.symm, hvi.symm]), Finset.sum_pair huv,
              hbi0, zero_smul, zero_add]
            have hbu : baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) u x =
                1 - baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) v x := by linarith
            rw [hbu, stdSimplex_points]
            exact hline0 _
          have hv_trans : ∀ i : Fin 3,
              (baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) i).linear
                (stdSimplexPts 2 i - stdSimplexPts 2 (i + 1)) ≠ 0 := fun i ↦ by
            have h := (baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) i).linear_apply_vsub
              (stdSimplexPts 2 i) (stdSimplexPts 2 (i + 1))
            rw [vsub_eq_sub] at h; rw [h, ← stdSimplex_points 2]
            have hne : i ≠ i + 1 := by fin_cases i <;> decide
            simp [vsub_eq_sub, hne]
          obtain ⟨⟨g, hg_mem, hfg⟩, hlt3⟩ := exists_polyFunSubmodule_bubble_mul_of_faceOpposite
            (r := 1) (stdSimplex 2) (Module.finrank_fin_fun ℝ) f.2
            (fun i ↦ stdSimplexPts 2 i - stdSimplexPts 2 (i + 1)) hv_trans
            (fun i j hj x hx ↦ by
              obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
              simpa using hedge_van i x hx)
          by_cases hd3 : 3 ≤ d
          · have hcd' : 2 * (c - 2) ≤ (d - 3) + 1 := by omega
            have hg_ker : (⟨g, hg_mem⟩ : Module.polyFunSubmodule (Fin 2 → ℝ) (d - 3)) ∈
                LinearMap.ker (simplexJetLM 2 (by decide) (d - 3) (c - 2) 0) := by
              rw [mem_ker_simplexJetLM_iff (by decide)]
              exact ⟨vanishesAtVertices_of_bubble_mul (r := 1) (by simpa using hg_mem)
                (fun x ↦ by simpa using hfg x) hker.1, fun _ j' ↦ Fin.elim0 j'⟩
            have hlt_d : d - 3 < d := Nat.sub_lt (by omega) (by decide)
            have hprev_rec := (ih (d - 3) hlt_d (c - 2)).2.2 hcd'
            have hdim' : Module.finrank ℝ
                (LinearMap.ker (simplexJetLM 2 (by decide) (d - 3) (c - 2) 0)) =
                Fintype.card (TruncSet2D (d - 3) (c - 2)) := hprev_rec.2.finrank_eq
            have hg0 : (⟨g, hg_mem⟩ : Module.polyFunSubmodule (Fin 2 → ℝ) (d - 3)) = 0 := by
              refine (Submodule.isUnisolvent_iff_forall_eq_zero _ hdim').mp hprev_rec.2
                ⟨g, hg_mem⟩ hg_ker fun b' ↦ ?_
              let b_lift : Fin 3 → ℕ := fun i ↦ b'.1 i + 1
              have hb_sum : ∑ u : Fin 3, b_lift u = d := by
                have hs := b'.2.1; rw [Fin.sum_univ_three] at hs ⊢
                dsimp [b_lift]; omega
              have hb_trunc : ∀ v : Fin 3, c ≤ ∑ u ∈ Finset.univ.erase v, b_lift u := fun v ↦ by
                have hv' := b'.2.2 v
                have hadd : ∑ u ∈ Finset.univ.erase v, b_lift u =
                    (∑ u ∈ Finset.univ.erase v, b'.1 u) + 2 := by
                  have hconst : ∑ _u ∈ Finset.univ.erase v, (1 : ℕ) = 2 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
                      Finset.card_univ, Fintype.card_fin]; decide
                  calc ∑ u ∈ Finset.univ.erase v, (b'.1 u + 1)
                      = (∑ u ∈ Finset.univ.erase v, b'.1 u) + ∑ _u ∈ Finset.univ.erase v, 1 :=
                        Finset.sum_add_distrib
                    _ = _ := by rw [hconst]
                rw [hadd]; omega
              let bT : TruncSet2D d c := ⟨b_lift, hb_sum, hb_trunc⟩
              have hb_supp3 : (barySupport bT.1).card = 3 := by
                have h_univ : barySupport bT.1 = Finset.univ := by
                  ext u; simp [bT, b_lift]
                rw [h_univ, Finset.card_univ, Fintype.card_fin]
              have hnot2 : (barySupport bT.1).card ≠ 2 := by omega
              have hw_bT : wZero bT.1 = (ih (d - 3) hlt_d (c - 2)).1 b'.1 := by
                dsimp only [wZero, prev]
                simp only [hc0, hnot2, hd3, ↓reduceDIte, ↓reduceIte]
                congr 1
              have hf0 := heval bT
              rw [hw_bT, hfg] at hf0
              have hpos_b' := (hprev_rec.1 b').1
              have hsum_b' := (hprev_rec.1 b').2
              have hprod_ne : (∏ i : Fin 3,
                  (baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) i
                    (baryPoint (stdSimplex 2) ((ih (d - 3) hlt_d (c - 2)).1 b'.1))) ^ 1) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
                  rw [pow_one, baryCoord_baryPoint (stdSimplex 2) (Module.finrank_fin_fun ℝ)
                    hsum_b' i]
                  exact (hpos_b' i).ne'
              exact (mul_eq_zero.mp hf0).resolve_left hprod_ne
            have hg_fn0 : g = 0 := congrArg Subtype.val hg0
            ext x; change f.1 x = 0
            rw [hfg x, hg_fn0]; simp
          · exact Subtype.ext (hlt3 (by omega))
      -- Dimension equality and polynomial determinant transport:
      have hfin_ge : Fintype.card (TruncSet2D d c) ≤ Module.finrank ℝ K := by
        have hge := finrank_ker_simplexJetLM_ge 2 (by decide) d c 0
        have hcard := card_truncSet2D_add_jetIdx hcd
        dsimp only [K]; omega
      let eval0LM : K →ₗ[ℝ] (TruncSet2D d c → ℝ) :=
        LinearMap.pi fun b ↦
          (LinearMap.proj (baryPoint (stdSimplex 2) (wZero b.1))) ∘ₗ
            (Module.polyFunSubmodule (Fin 2 → ℝ) d).subtype ∘ₗ K.subtype
      have heval0_inj : Function.Injective eval0LM := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro f hf_ker
        have hf0 := hinj0 f.1 f.2 fun b ↦ congrFun hf_ker b
        exact Subtype.ext hf0
      have hfin_le : Module.finrank ℝ K ≤ Fintype.card (TruncSet2D d c) := by
        calc Module.finrank ℝ K
            ≤ Module.finrank ℝ (TruncSet2D d c → ℝ) :=
              LinearMap.finrank_le_finrank_of_injective heval0_inj
          _ = Fintype.card (TruncSet2D d c) := Module.finrank_pi ℝ
      have hdim_K : Module.finrank ℝ K = Fintype.card (TruncSet2D d c) :=
        le_antisymm hfin_le hfin_ge
      let σParam : ℝ → TruncSet2D d c → (((Fin 2 → ℝ) → ℝ) →ₗ[ℝ] ℝ) :=
        fun t b ↦ LinearMap.proj (baryPoint (stdSimplex 2) (wParam t b.1))
      have h0_K : K.IsUnisolvent
          (fun b ↦ σParam 0 b ∘ₗ (Module.polyFunSubmodule (Fin 2 → ℝ) d).subtype) := by
        rw [Submodule.isUnisolvent_iff_forall_eq_zero _ hdim_K]
        intro f hf hf0
        exact hinj0 f hf fun b ↦ by
          have hb0 := hf0 b
          have hw0 : wParam 0 b.1 = wZero b.1 := by ext i; simp [wParam]
          simpa [σParam, hw0] using hb0
      have h0_Psub : Psub.IsUnisolvent (σParam 0) :=
        (isUnisolvent_map_subtype_iff K hdim_K (σParam 0)).mpr h0_K
      have hdim_Psub : Module.finrank ℝ Psub = Fintype.card (TruncSet2D d c) := h0_Psub.finrank_eq
      have hσ_line : ∀ b : TruncSet2D d c, (∀ t : ℝ, σParam t b = σParam 0 b) ∨
          (∃ p₀ p₁ : Fin 2 → ℝ,
            ∀ (t : ℝ) (f : (Fin 2 → ℝ) → ℝ), σParam t b f = f ((1 - t) • p₀ + t • p₁)) := by
        intro b; right
        let c_w : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) / 3
        have hc_sum : ∑ i : Fin 3, c_w i = 1 := by
          rw [Finset.sum_const, Finset.card_fin]; norm_num [c_w]
        refine ⟨baryPoint (stdSimplex 2) (wZero b.1), baryPoint (stdSimplex 2) c_w,
          fun t f ↦ ?_⟩
        have hw_t_sum : ∑ i : Fin 3, wParam t b.1 i = 1 := by
          have hs0 := (hwZero_props b).2
          calc ∑ i : Fin 3, ((1 - t) * wZero b.1 i + t * ((1 : ℝ) / 3))
              = (1 - t) * (∑ i : Fin 3, wZero b.1 i) + ∑ _i : Fin 3, t * ((1 : ℝ) / 3) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = 1 := by rw [hs0, Finset.sum_const, Finset.card_fin]; ring
        have hpt : baryPoint (stdSimplex 2) (wParam t b.1) =
            (1 - t) • baryPoint (stdSimplex 2) (wZero b.1) +
              t • baryPoint (stdSimplex 2) c_w := by
          rw [baryPoint_stdSimplex 2 _ hw_t_sum, baryPoint_stdSimplex 2 _ (hwZero_props b).2,
            baryPoint_stdSimplex 2 _ hc_sum]
          ext j; simp [wParam, c_w]
        simp [σParam, hpt]
      have : Module.Finite ℝ Psub := Module.Finite.map K _
      let t_star : ℝ := polyDetParam hPsub_le hdim_Psub σParam hσ_line h0_Psub
      have ht_Ioo : t_star ∈ Set.Ioo (0 : ℝ) 1 :=
        polyDetParam_mem_Ioo hPsub_le hdim_Psub σParam hσ_line h0_Psub
      have ht_Psub : Psub.IsUnisolvent (σParam t_star) :=
        polyDetParam_isUnisolvent hPsub_le hdim_Psub σParam hσ_line h0_Psub
      have ht_K : K.IsUnisolvent
          (fun b ↦ σParam t_star b ∘ₗ (Module.polyFunSubmodule (Fin 2 → ℝ) d).subtype) :=
        (isUnisolvent_map_subtype_iff K hdim_K (σParam t_star)).mp ht_Psub
      ⟨wParam t_star, fun σ b i ↦ hwParam_perm t_star σ b i, fun _ ↦
        ⟨fun b ↦ ⟨fun i ↦ by
            dsimp only [wParam]
            have h0_nn := (hwZero_props b).1 i
            have ht0 := ht_Ioo.1; have ht1 := ht_Ioo.2
            nlinarith,
          by
            have hs0 := (hwZero_props b).2
            calc ∑ i : Fin 3, wParam t_star b.1 i
                = (1 - t_star) * (∑ i : Fin 3, wZero b.1 i) +
                    ∑ _i : Fin 3, t_star * ((1 : ℝ) / 3) := by
                  dsimp only [wParam]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              _ = 1 := by rw [hs0, Finset.sum_const, Finset.card_fin]; ring⟩,
        ht_K⟩⟩
    else
      ⟨wParam (1 / 2), fun σ b i ↦ hwParam_perm (1 / 2) σ b i, fun h ↦ absurd h hcd⟩

/-- Strictly interior $S_3$-equivariant barycentric weights for `TruncSet2D d c`. -/
@[nolint defsWithUnderscore]
noncomputable def truncWeights2D (d c : ℕ) (b : Fin 3 → ℕ) : Fin 3 → ℝ :=
  (trunc2DCore d c).1 b

theorem truncWeights2D_perm (d c : ℕ) (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → ℕ) (i : Fin 3) :
    truncWeights2D d c (b ∘ σ) i = truncWeights2D d c b (σ i) :=
  (trunc2DCore d c).2.1 σ b i

theorem truncWeights2D_pos {d c : ℕ} (hcd : 2 * c ≤ d + 1) (b : TruncSet2D d c) (i : Fin 3) :
    0 < truncWeights2D d c b.1 i :=
  (((trunc2DCore d c).2.2 hcd).1 b).1 i

theorem sum_truncWeights2D {d c : ℕ} (hcd : 2 * c ≤ d + 1) (b : TruncSet2D d c) :
    ∑ i : Fin 3, truncWeights2D d c b.1 i = 1 :=
  (((trunc2DCore d c).2.2 hcd).1 b).2

/-- Unisolvency of `truncWeights2D d c` on `LinearMap.ker (simplexJetLM 2 _ d c 0)` whenever
`2 * c ≤ d + 1`. -/
theorem isUnisolvent_ker2D_truncWeights2D {d c : ℕ} (hcd : 2 * c ≤ d + 1) :
    (LinearMap.ker (simplexJetLM 2 (by decide) d c 0)).IsUnisolvent
      (fun b : TruncSet2D d c ↦
        (LinearMap.proj (baryPoint (stdSimplex 2) (truncWeights2D d c b.1))) ∘ₗ
          (Module.polyFunSubmodule (Fin 2 → ℝ) d).subtype) :=
  ((trunc2DCore d c).2.2 hcd).2

/-! ### 4. 2D Vertex + Edge Peeling Unisolvency (Section 1, Lemma 2.1, and 4D `(3.3)`) -/

private lemma two_mul_sum_range_add (a : ℤ) (N : ℕ) :
    2 * ∑ j ∈ Finset.range N, (a + (j : ℤ)) = (N : ℤ) * (2 * a + (N : ℤ) - 1) := by
  induction N with
  | zero => simp
  | succ k ihk => rw [Finset.sum_range_succ, mul_add, ihk]; push_cast; ring

private lemma face_vanish_of_mem_ker2D {d c w : ℕ} (hwc : w ≤ c) (hcd : 2 * c ≤ d + 1)
    {f : Module.polyFunSubmodule (Fin 2 → ℝ) d}
    (hf : f ∈ LinearMap.ker (simplexJetLM 2 (by decide) d c w)) :
    (∀ i : Fin 3, (baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) i).linear
        (stdSimplexPts 2 i - stdSimplexPts 2 (i + 1)) ≠ 0) ∧
    (∀ (i : Fin 3) (j : ℕ), j < w →
      ∀ x ∈ ((stdSimplex 2).faceOpposite i).closedInterior,
        TauCeti.iteratedFDerivAlong ℝ
          (List.replicate j (stdSimplexPts 2 i - stdSimplexPts 2 (i + 1))) f.1 x = 0) := by
  refine ⟨fun i ↦ ?_, fun i j hj x hx ↦ ?_⟩
  · have h := (baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) i).linear_apply_vsub
      (stdSimplexPts 2 i) (stdSimplexPts 2 (i + 1))
    rw [vsub_eq_sub] at h; rw [h, ← stdSimplex_points 2]
    have hne : i ≠ i + 1 := by fin_cases i <;> decide
    simp [vsub_eq_sub, hne]
  · let e : SimplexEdge 2 := ⟨{i}ᶜ, by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]⟩
    let u := e.endpoints.1
    let v := e.endpoints.2
    have huv : u ≠ v := e.fst_ne_snd
    have hu_mem : u ∈ ({i}ᶜ : Finset (Fin 3)) := e.fst_mem
    have hv_mem : v ∈ ({i}ᶜ : Finset (Fin 3)) := e.snd_mem
    have hui : u ≠ i := by simpa using hu_mem
    have hvi : v ≠ i := by simpa using hv_mem
    have hpart_univ : (Finset.univ : Finset (Fin 3)) = insert i {u, v} := by
      rw [← e.eq_pair]; ext z; simp [e]
    have hx_line : x = (1 - baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) v x) •
        stdSimplexPts 2 u +
        baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) v x • stdSimplexPts 2 v := by
      conv_lhs =>
        rw [← affineCombination_baryCoord_eq_self (stdSimplex 2) (Module.finrank_fin_fun ℝ) x]
      have hbi0 := baryCoord_eq_zero_of_mem_faceOpposite (stdSimplex 2)
        (Module.finrank_fin_fun ℝ) i hx
      have hsum := sum_baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) x
      rw [hpart_univ, Finset.sum_insert (by simp [hui.symm, hvi.symm]),
        Finset.sum_pair huv, hbi0, zero_add] at hsum
      rw [Finset.univ.affineCombination_eq_linear_combination _ _
        (sum_baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) x), hpart_univ,
        Finset.sum_insert (by simp [hui.symm, hvi.symm]), Finset.sum_pair huv,
        hbi0, zero_smul, zero_add]
      have hbu : baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) u x =
          1 - baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) v x := by linarith
      rw [hbu, stdSimplex_points]
    rw [hx_line]
    exact polyFunSubmodule_edge_fullJet_vanish_of_mem_ker (by decide) ⟨hwc, hcd⟩ hf e
      _ (by simp [hj]) _

/-- When `d < 3 * w` (`w ≤ c`, `2 * c ≤ d + 1`), vertex and edge-normal jets alone force
`ker (simplexJetLM 2 _ d c w) = ⊥` (covering e.g. the Argyris $C^1$-$P_5^{(2)}$ case `d = 5,
c = 3, w = 2`). -/
theorem ker_simplexJetLM_two_eq_bot_of_lt {d c w : ℕ} (hwc : w ≤ c) (hcd : 2 * c ≤ d + 1)
    (hlt : d < 3 * w) :
    LinearMap.ker (simplexJetLM 2 (by decide) d c w) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  obtain ⟨hv_trans, hface_van⟩ := face_vanish_of_mem_ker2D hwc hcd hf
  obtain ⟨_, hzero⟩ := exists_polyFunSubmodule_bubble_mul_of_faceOpposite
    (r := w) (stdSimplex 2) (Module.finrank_fin_fun ℝ) f.2
    (fun i ↦ stdSimplexPts 2 i - stdSimplexPts 2 (i + 1)) hv_trans hface_van
  exact Subtype.ext (hzero hlt)

/-- Exact combinatorial identity when peeling `w` edge-normal derivative orders in 2D
(`2 * w ≤ c + 1`, `2 * c ≤ d + 1`, `3 * w ≤ d`). -/
theorem card_truncSet2D_add_jetIdx_edge {d c w : ℕ} (hcd : 2 * c ≤ d + 1)
    (hdw : 3 * w ≤ d) (hcw : 2 * w ≤ c + 1) :
    Fintype.card (TruncSet2D (d - 3 * w) (c - 2 * w)) + Fintype.card (SimplexJetIdx 2 d c w) =
      dimPoly 2 d := by
  have h2' : 2 * (c - 2 * w) ≤ (d - 3 * w) + 1 := by omega
  have hbase := card_truncSet2D_add_jetIdx h2'
  have hjet0 : Fintype.card (SimplexJetIdx 2 (d - 3 * w) (c - 2 * w) 0) =
      3 * dimPoly 2 (((c - 2 * w : ℕ) : ℤ) - 1) := by
    rw [card_simplexJetIdx]; simp
  rw [hjet0] at hbase
  rw [card_simplexJetIdx]
  have hbin : (3 : ℕ).choose 2 = 3 := by decide
  rw [hbin]
  have hsum_edge_z : (∑ j' ∈ Finset.range w,
        dimPoly 0 j' * Int.toNat ((d : ℤ) - 2 * c + 1 + j') : ℤ) =
      ∑ j' ∈ Finset.range w, ((d : ℤ) - 2 * c + 1 + j') := by
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [dimPoly_zero_nat, Nat.cast_one, one_mul, Int.toNat_of_nonneg (by omega)]
  have h2edge : 2 * (∑ j' ∈ Finset.range w,
        dimPoly 0 j' * Int.toNat ((d : ℤ) - 2 * c + 1 + j') : ℤ) =
      (w : ℤ) * (2 * ((d : ℤ) - 2 * c + 1) + (w : ℤ) - 1) := by
    rw [hsum_edge_z]; exact two_mul_sum_range_add ((d : ℤ) - 2 * c + 1) w
  have h1 : 2 * (dimPoly 2 (((c - 2 * w : ℕ) : ℤ) - 1) : ℤ) =
      ((c : ℤ) - 2 * w) * ((c : ℤ) - 2 * w + 1) := by
    by_cases hle : 2 * w ≤ c
    · have hcsub : ((c - 2 * w : ℕ) : ℤ) = (c : ℤ) - 2 * w := by omega
      rw [hcsub, two_mul_dimPoly_two (d := (c : ℤ) - 2 * w - 1) (by omega)]; ring
    · have heq : 2 * w = c + 1 := by omega
      have hsub0 : c - 2 * w = 0 := by omega
      rw [hsub0, Nat.cast_zero, zero_sub, dimPoly_of_neg (by omega), Nat.cast_zero, mul_zero]
      have hfac0 : (c : ℤ) - 2 * w + 1 = 0 := by omega
      rw [hfac0, mul_zero]
  have h2 := two_mul_dimPoly_two (d := (c : ℤ) - 1) (by omega)
  have h3 := two_mul_dimPoly_two (d := ((d - 3 * w : ℕ) : ℤ)) (by omega)
  have h4 := two_mul_dimPoly_two (d := (d : ℤ)) (by omega)
  have hbase_z : ((Fintype.card (TruncSet2D (d - 3 * w) (c - 2 * w)) : ℕ) : ℤ) +
      3 * (dimPoly 2 (((c - 2 * w : ℕ) : ℤ) - 1) : ℤ) =
      (dimPoly 2 ((d - 3 * w : ℕ) : ℤ) : ℤ) := by exact_mod_cast hbase
  have hdsub : ((d - 3 * w : ℕ) : ℤ) = (d : ℤ) - 3 * w := by omega
  rw [hdsub] at h3 hbase_z
  exact_mod_cast (by linarith :
    ((Fintype.card (TruncSet2D (d - 3 * w) (c - 2 * w)) : ℕ) : ℤ) +
      (3 * (dimPoly 2 ((c : ℤ) - 1) : ℤ) +
        3 * (∑ j' ∈ Finset.range w,
          dimPoly 0 j' * Int.toNat ((d : ℤ) - 2 * c + 1 + j') : ℤ)) =
      (dimPoly 2 (d : ℤ) : ℤ))

/-- **2D vertex + edge-normal peeling unisolvency** (covering Section 1 $C^r$-$P_k^{(2)}$ with
`d = k, c = 2 * r + 1, w = r + 1`, Lemma 2.1 with `d = k, c = 4 * m + 1, w = 2 * m + 1`, and 4D
face-triangles `(3.3)`). -/
theorem isUnisolvent_ker2D_edge {d c w : ℕ} (hwc : w ≤ c) (hcw : 2 * w ≤ c + 1)
    (hcd : 2 * c ≤ d + 1) (hdw : 3 * w ≤ d) :
    (LinearMap.ker (simplexJetLM 2 (by decide) d c w)).IsUnisolvent
      (fun b : TruncSet2D (d - 3 * w) (c - 2 * w) ↦
        (LinearMap.proj
          (baryPoint (stdSimplex 2) (truncWeights2D (d - 3 * w) (c - 2 * w) b.1))) ∘ₗ
          (Module.polyFunSubmodule (Fin 2 → ℝ) d).subtype) := by
  have h2' : 2 * (c - 2 * w) ≤ (d - 3 * w) + 1 := by omega
  have hrec := isUnisolvent_ker2D_truncWeights2D h2'
  have hdim_rec : Module.finrank ℝ
      (LinearMap.ker (simplexJetLM 2 (by decide) (d - 3 * w) (c - 2 * w) 0)) =
      Fintype.card (TruncSet2D (d - 3 * w) (c - 2 * w)) := hrec.finrank_eq
  have hinj : ∀ f : Module.polyFunSubmodule (Fin 2 → ℝ) d,
      f ∈ LinearMap.ker (simplexJetLM 2 (by decide) d c w) →
      (∀ b : TruncSet2D (d - 3 * w) (c - 2 * w),
        f.1 (baryPoint (stdSimplex 2) (truncWeights2D (d - 3 * w) (c - 2 * w) b.1)) = 0) →
      f = 0 := by
    intro f hf heval
    obtain ⟨hv_trans, hface_van⟩ := face_vanish_of_mem_ker2D hwc hcd hf
    obtain ⟨⟨g, hg_mem, hfg⟩, _⟩ := exists_polyFunSubmodule_bubble_mul_of_faceOpposite
      (r := w) (stdSimplex 2) (Module.finrank_fin_fun ℝ) f.2
      (fun i ↦ stdSimplexPts 2 i - stdSimplexPts 2 (i + 1)) hv_trans hface_van
    have hg_ker : (⟨g, hg_mem⟩ : Module.polyFunSubmodule (Fin 2 → ℝ) (d - 3 * w)) ∈
        LinearMap.ker (simplexJetLM 2 (by decide) (d - 3 * w) (c - 2 * w) 0) := by
      have hker := (mem_ker_simplexJetLM_iff (by decide)).mp hf
      rw [mem_ker_simplexJetLM_iff (by decide)]
      exact ⟨vanishesAtVertices_of_bubble_mul (r := w) hg_mem hfg hker.1, fun _ j' ↦ Fin.elim0 j'⟩
    have hg0 : (⟨g, hg_mem⟩ : Module.polyFunSubmodule (Fin 2 → ℝ) (d - 3 * w)) = 0 := by
      refine (Submodule.isUnisolvent_iff_forall_eq_zero _ hdim_rec).mp hrec ⟨g, hg_mem⟩ hg_ker
        fun b ↦ ?_
      have hf0 := heval b
      rw [hfg] at hf0
      have hsum_b := sum_truncWeights2D h2' b
      have hpos_b := truncWeights2D_pos h2' b
      have hprod_ne : (∏ i : Fin 3,
          (baryCoord (stdSimplex 2) (Module.finrank_fin_fun ℝ) i
            (baryPoint (stdSimplex 2) (truncWeights2D (d - 3 * w) (c - 2 * w) b.1))) ^ w) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦
          pow_ne_zero w (by rw [baryCoord_baryPoint _ _ hsum_b i]; exact (hpos_b i).ne')
      exact (mul_eq_zero.mp hf0).resolve_left hprod_ne
    have hg_fn0 : g = 0 := congrArg Subtype.val hg0
    ext x; change f.1 x = 0
    rw [hfg x, hg_fn0]; simp
  let K := LinearMap.ker (simplexJetLM 2 (by decide) d c w)
  have hfin_ge : Fintype.card (TruncSet2D (d - 3 * w) (c - 2 * w)) ≤ Module.finrank ℝ K := by
    have hge := finrank_ker_simplexJetLM_ge 2 (by decide) d c w
    have hcard := card_truncSet2D_add_jetIdx_edge hcd hdw hcw
    dsimp only [K]; omega
  let evalLM : K →ₗ[ℝ] (TruncSet2D (d - 3 * w) (c - 2 * w) → ℝ) :=
    LinearMap.pi fun b ↦
      (LinearMap.proj
        (baryPoint (stdSimplex 2) (truncWeights2D (d - 3 * w) (c - 2 * w) b.1))) ∘ₗ
        (Module.polyFunSubmodule (Fin 2 → ℝ) d).subtype ∘ₗ K.subtype
  have heval_inj : Function.Injective evalLM := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf_ker
    exact Subtype.ext (hinj f.1 f.2 fun b ↦ congrFun hf_ker b)
  have hfin_le : Module.finrank ℝ K ≤ Fintype.card (TruncSet2D (d - 3 * w) (c - 2 * w)) := by
    calc Module.finrank ℝ K
        ≤ Module.finrank ℝ (TruncSet2D (d - 3 * w) (c - 2 * w) → ℝ) :=
          LinearMap.finrank_le_finrank_of_injective heval_inj
      _ = Fintype.card (TruncSet2D (d - 3 * w) (c - 2 * w)) := Module.finrank_pi ℝ
  have hdim_K : Module.finrank ℝ K = Fintype.card (TruncSet2D (d - 3 * w) (c - 2 * w)) :=
    le_antisymm hfin_le hfin_ge
  rw [Submodule.isUnisolvent_iff_forall_eq_zero _ hdim_K]
  exact hinj

end Papers.arxiv_2202_05837

end

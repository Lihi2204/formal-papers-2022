module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Properties of symbolic powers of edge ideals of weighted oriented graphs", arXiv:2205.03765,
   https://arxiv.org/abs/2205.03765v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03765.MinimalGenerators

/-!
# Leaf-Edge Contraction and Orientation-Flip Invariance

General tools for reducing symbolic-ordinary power equality of weighted edge ideals:
1. `assocSymbolicPow_weightedEdgeIdeal_one` for `s = 1`.
2. `assocSymbolicPow_eq_pow_iff_of_iso` for digraph isomorphisms preserving weights.
3. `weightedEdgeIdeal_eq_of_edge_flip_trivial` and
   `assocSymbolicPow_eq_pow_iff_of_edge_flip_trivial` for reversing edges whose endpoints both
   have weight `1`.
4. `assocSymbolicPow_eq_pow_of_contract_source_leaf`: if `(x₀, x₁)` is a source leaf edge with
   `w x₁ = 1` and `inDegree x₁ = 1`, and both `D \ {x₀}` and `D \ {x₀, x₁}` have `I^{(k)} = I^k`
   for all `k ≤ s`, then `I(D)^{(s)} = I(D)^s`.

## Source correspondence

Supports Theorem 2.16 and the Section 5 common-sink path reductions of Mousumi
Mandal and Dipak Kumar Pradhan, *Properties of symbolic powers of edge ideals of weighted oriented
graphs*, `arXiv:2205.03765v1`.

## Source formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_03765
/-! ### 1. First symbolic power, isomorphism, and weight-1 edge-flip invariance -/

section InvarianceTools

/-- For any weighted oriented graph `(D, w)` on finite `V` over an integral domain `R`, the first
associated-prime symbolic power equals `MvPolynomial.weightedEdgeIdeal R D w`. -/
theorem assocSymbolicPow_weightedEdgeIdeal_one (R : Type*) [CommRing R] [IsDomain R]
    {V : Type*} [Finite V] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) 1 =
      MvPolynomial.weightedEdgeIdeal R D w := by
  rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD 1]
  simp only [pow_one]
  refine le_antisymm ?_
    (le_iInf₂ fun C _ ↦ weightedEdgeIdeal_le_coverSubIdeal R hD.one_le_weight C)
  rw [weightedEdgeIdeal_eq_iInf_coverIrreducibleIdeal_isStrongVertexCover R
    hD.isLoopless hD.one_le_weight]
  refine le_iInf₂ fun C' hC' ↦ ?_
  obtain ⟨C, hC'sub, hCmax⟩ := hC'.exists_subset_isMaximalStrongVertexCover
  exact (iInf₂_le C hCmax).trans
    (coverSubIdeal_def R D w C ▸ iInf₂_le_of_le C' hC' (iInf_le _ hC'sub))

private lemma isStrongVertexCover_preimage_iso' {V₁ V₂ : Type*} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} (φ : D₁.Iso D₂) {w₁ : V₁ → ℕ} {w₂ : V₂ → ℕ}
    (hw : ∀ u : V₁, w₁ u = w₂ (φ u)) {C : Set V₂} :
    IsStrongVertexCover D₁ w₁ (φ ⁻¹' C) ↔ IsStrongVertexCover D₂ w₂ C := by
  have hvc : IsVertexCover D₁ (φ ⁻¹' C) ↔ IsVertexCover D₂ C := by
    simp only [isVertexCover_iff]
    exact ⟨fun h u v huv ↦ by simpa using h (φ.symm.map_rel_iff.mpr huv),
      fun h u v huv ↦ h (φ.map_rel_iff.mpr huv)⟩
  have hL1 : ∀ u : V₁, u ∈ coverL1 D₁ (φ ⁻¹' C) ↔ φ u ∈ coverL1 D₂ C := fun u ↦ by
    simp only [mem_coverL1_iff, Set.mem_preimage]
    exact ⟨fun ⟨hu, y, huy, hy⟩ ↦ ⟨hu, φ y, φ.map_rel_iff.mpr huy, hy⟩,
      fun ⟨hu, y, huy, hy⟩ ↦
        ⟨hu, φ.symm y, φ.map_rel_iff.mp (by simpa using huy), by simpa using hy⟩⟩
  have hL3 : ∀ u : V₁, u ∈ coverL3 D₁ (φ ⁻¹' C) ↔ φ u ∈ coverL3 D₂ C := fun u ↦ by
    simp only [mem_coverL3_iff, Set.mem_preimage]
    refine and_congr_right fun _ ↦ ⟨fun ⟨h₁, h₂⟩ ↦
        ⟨fun y hy ↦ by simpa using h₁ (φ.symm y) (φ.map_rel_iff.mp (by simpa using hy)),
          fun y hy ↦ by simpa using h₂ (φ.symm y) (φ.map_rel_iff.mp (by simpa using hy))⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨fun y hy ↦ h₁ (φ y) (φ.map_rel_iff.mpr hy),
        fun y hy ↦ h₂ (φ y) (φ.map_rel_iff.mpr hy)⟩⟩
  have hsvc : ∀ u : V₁, IsSVCSupported D₁ w₁ (φ ⁻¹' C) u ↔ IsSVCSupported D₂ w₂ C (φ u) :=
    fun u ↦ by
      simp only [isSVCSupported_iff, coverL2_union_coverL3_eq, Set.mem_sdiff, Set.mem_preimage]
      refine ⟨fun ⟨y, hyu, ⟨hyC, hy1⟩, hwy⟩ ↦
          ⟨φ y, φ.map_rel_iff.mpr hyu, ⟨hyC, mt (hL1 y).mpr hy1⟩, hw y ▸ hwy⟩,
        fun ⟨y, hyu, ⟨hyC, hy1⟩, hwy⟩ ↦
          ⟨φ.symm y, φ.map_rel_iff.mp (by simpa using hyu),
            ⟨by simpa using hyC, fun h ↦ hy1 (by simpa using (hL1 (φ.symm y)).mp h)⟩,
            by rw [hw (φ.symm y)]; simpa using hwy⟩⟩
  simp only [isStrongVertexCover_iff, hvc]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h u hu ↦ (hsvc u).mpr (h ((hL3 u).mp hu))⟩
  simpa using (hsvc (φ.symm x)).mp (h ((hL3 (φ.symm x)).mpr (by simpa using hx)))

private lemma isMaximalStrongVertexCover_preimage_iso' {V₁ V₂ : Type*} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} (φ : D₁.Iso D₂) {w₁ : V₁ → ℕ} {w₂ : V₂ → ℕ}
    (hw : ∀ u : V₁, w₁ u = w₂ (φ u)) {C : Set V₂} :
    IsMaximalStrongVertexCover D₁ w₁ (φ ⁻¹' C) ↔ IsMaximalStrongVertexCover D₂ w₂ C := by
  refine ⟨fun h ↦ isMaximalStrongVertexCover_iff.mpr ⟨(isStrongVertexCover_preimage_iso' φ hw).mp
      h.isStrongVertexCover, fun C' hC' hsub x hx ↦ ?_⟩,
    fun h ↦ isMaximalStrongVertexCover_iff.mpr ⟨(isStrongVertexCover_preimage_iso' φ hw).mpr
      h.isStrongVertexCover, fun C' hC' hsub u hu ↦ ?_⟩⟩
  · simpa using h.subset_of_subset ((isStrongVertexCover_preimage_iso' φ hw).mpr hC')
      (fun u hu ↦ hsub hu) (a := φ.symm x) (by simpa using hx)
  · have hpre : φ ⁻¹' (φ.symm ⁻¹' C') = C' := by ext z; simp
    exact h.subset_of_subset ((isStrongVertexCover_preimage_iso' φ hw).mp (hpre.symm ▸ hC'))
      (fun y hy ↦ by simpa using hsub (a := φ.symm y) (by simpa using hy)) (by simpa using hu)

private lemma map_rename_weightedEdgeIdeal_pow_le_of_iso' {V₁ V₂ : Type*}
    (R : Type*) [CommSemiring R] {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂)
    {w₁ : V₁ → ℕ} {w₂ : V₂ → ℕ} (hw : ∀ u : V₁, w₁ u = w₂ (φ u)) (s : ℕ) :
    (MvPolynomial.weightedEdgeIdeal R D₁ w₁ ^ s).map (MvPolynomial.rename φ.toEquiv).toRingHom ≤
      MvPolynomial.weightedEdgeIdeal R D₂ w₂ ^ s := by
  rw [Ideal.map_pow]; refine Ideal.pow_right_mono ?_ s
  rw [MvPolynomial.weightedEdgeIdeal_def, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.weightedEdgeMonomial_def,
    map_mul, map_pow, MvPolynomial.rename_X, SetLike.mem_coe, hw v]
  exact MvPolynomial.weightedEdgeMonomial_def R w₂ (φ u) (φ v) ▸
    MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w₂ (φ.map_rel_iff.mpr huv)

private lemma map_rename_assocSymbolicPow_le_of_iso' {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (R : Type*) [CommRing R] [IsDomain R] {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : D₁.Iso D₂) {w₁ : V₁ → ℕ} {w₂ : V₂ → ℕ} (hD₁ : IsWeightedOrientedGraph D₁ w₁)
    (hD₂ : IsWeightedOrientedGraph D₂ w₂) (hw : ∀ u : V₁, w₁ u = w₂ (φ u)) (s : ℕ) :
    (assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D₁ w₁) s).map
        (MvPolynomial.rename φ.toEquiv).toRingHom ≤
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D₂ w₂) s := by
  have hmap_irr : ∀ C : Set V₂,
      (coverIrreducibleIdeal R D₁ w₁ (φ ⁻¹' C)).map (MvPolynomial.rename φ.toEquiv).toRingHom ≤
        coverIrreducibleIdeal R D₂ w₂ C := fun C ↦ by
    rw [coverIrreducibleIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩), rfl⟩
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, SetLike.mem_coe]
      obtain ⟨huC, y, huy, hyC⟩ := mem_coverL1_iff.mp hu; rw [coverIrreducibleIdeal_def]
      exact Ideal.subset_span (.inl ⟨φ u, mem_coverL1_iff.mpr
        ⟨huC, φ y, φ.map_rel_iff.mpr huy, hyC⟩, rfl⟩)
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, MvPolynomial.rename_X,
        SetLike.mem_coe]
      rw [coverL2_union_coverL3_eq] at hu
      have hφu : φ u ∈ coverL2 D₂ C ∪ coverL3 D₂ C := by
        rw [coverL2_union_coverL3_eq]; refine ⟨hu.1, fun h1 ↦ hu.2 ?_⟩
        obtain ⟨_, z, hφuz, hzC⟩ := mem_coverL1_iff.mp h1
        exact mem_coverL1_iff.mpr
          ⟨hu.1, φ.symm z, φ.map_rel_iff.mp (by simpa using hφuz), by simpa using hzC⟩
      rw [hw u, coverIrreducibleIdeal_def]; exact Ideal.subset_span (.inr ⟨φ u, hφu, rfl⟩)
  have hmap_sub : ∀ C : Set V₂,
      (coverSubIdeal R D₁ w₁ (φ ⁻¹' C)).map (MvPolynomial.rename φ.toEquiv).toRingHom ≤
        coverSubIdeal R D₂ w₂ C := fun C ↦ by
    rw [coverSubIdeal_def, coverSubIdeal_def]
    exact le_iInf₂ fun C' hC' ↦ le_iInf fun hsub ↦ (Ideal.map_mono (iInf₂_le_of_le (φ ⁻¹' C')
      ((isStrongVertexCover_preimage_iso' φ hw).mpr hC')
      (iInf_le _ fun u hu ↦ hsub hu))).trans (hmap_irr C')
  rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD₁ s,
    assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD₂ s]
  refine le_iInf₂ fun C hC ↦ ?_
  have hC₁ := (isMaximalStrongVertexCover_preimage_iso' φ hw).mpr hC
  exact (Ideal.map_mono (iInf₂_le (φ ⁻¹' C) hC₁)).trans
    ((Ideal.map_pow _ _ s).trans_le (Ideal.pow_right_mono (hmap_sub C) s))

/-- Digraph isomorphism invariance for symbolic-ordinary power equality at any exponent `s`. -/
theorem assocSymbolicPow_eq_pow_iff_of_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (R : Type*) [CommRing R] [IsDomain R] {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : D₁.Iso D₂) {w₁ : V₁ → ℕ} {w₂ : V₂ → ℕ} (hD₁ : IsWeightedOrientedGraph D₁ w₁)
    (hD₂ : IsWeightedOrientedGraph D₂ w₂) (hw : ∀ u : V₁, w₁ u = w₂ (φ u)) (s : ℕ) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D₁ w₁) s =
        MvPolynomial.weightedEdgeIdeal R D₁ w₁ ^ s ↔
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D₂ w₂) s =
        MvPolynomial.weightedEdgeIdeal R D₂ w₂ ^ s := by
  have hw_symm : ∀ v : V₂, w₂ v = w₁ (φ.symm v) := fun v ↦ by rw [hw (φ.symm v)]; simp
  refine ⟨fun heq ↦ le_antisymm (fun g hg ↦ ?_) (pow_le_assocSymbolicPow _ s),
    fun heq ↦ le_antisymm (fun f hf ↦ ?_) (pow_le_assocSymbolicPow _ s)⟩
  · have hg' := map_rename_assocSymbolicPow_le_of_iso' R φ.symm hD₂ hD₁ hw_symm s
      (Ideal.mem_map_of_mem _ hg)
    rw [heq] at hg'
    simpa [MvPolynomial.rename_rename] using
      map_rename_weightedEdgeIdeal_pow_le_of_iso' R φ hw s (Ideal.mem_map_of_mem _ hg')
  · have hf' := map_rename_assocSymbolicPow_le_of_iso' R φ hD₁ hD₂ hw s
      (Ideal.mem_map_of_mem _ hf)
    rw [heq] at hf'
    simpa [MvPolynomial.rename_rename] using
      map_rename_weightedEdgeIdeal_pow_le_of_iso' R φ.symm hw_symm s (Ideal.mem_map_of_mem _ hf')

/-- Reversing the orientation of edges whose endpoints both carry weight `1` leaves
`MvPolynomial.weightedEdgeIdeal R D w` unchanged. -/
theorem weightedEdgeIdeal_eq_of_edge_flip_trivial (R : Type*) [CommSemiring R] {V : Type*}
    {D₁ D₂ : Digraph V} {w : V → ℕ}
    (h₁₂ : ∀ u v : V, D₁.Adj u v → D₂.Adj u v ∨ (D₂.Adj v u ∧ w u = 1 ∧ w v = 1))
    (h₂₁ : ∀ u v : V, D₂.Adj u v → D₁.Adj u v ∨ (D₁.Adj v u ∧ w u = 1 ∧ w v = 1)) :
    MvPolynomial.weightedEdgeIdeal R D₁ w = MvPolynomial.weightedEdgeIdeal R D₂ w := by
  have hle : ∀ {DA DB : Digraph V},
      (∀ u v : V, DA.Adj u v → DB.Adj u v ∨ (DB.Adj v u ∧ w u = 1 ∧ w v = 1)) →
      MvPolynomial.weightedEdgeIdeal R DA w ≤ MvPolynomial.weightedEdgeIdeal R DB w := by
    intro DA DB hAB
    rw [MvPolynomial.weightedEdgeIdeal_def, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    rcases hAB u v huv with h | ⟨h, hwu, hwv⟩
    · exact MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w h
    · have hswap : MvPolynomial.weightedEdgeMonomial R w u v =
          MvPolynomial.weightedEdgeMonomial R w v u := by
        simp [MvPolynomial.weightedEdgeMonomial_def, hwu, hwv, mul_comm]
      exact hswap ▸ MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w h
  exact le_antisymm (hle h₁₂) (hle h₂₁)

/-- Reversing edges with weight-1 endpoints preserves symbolic-ordinary power equality for all
exponents `s`. -/
theorem assocSymbolicPow_eq_pow_iff_of_edge_flip_trivial (R : Type*) [CommRing R] {V : Type*}
    {D₁ D₂ : Digraph V} {w : V → ℕ}
    (h₁₂ : ∀ u v : V, D₁.Adj u v → D₂.Adj u v ∨ (D₂.Adj v u ∧ w u = 1 ∧ w v = 1))
    (h₂₁ : ∀ u v : V, D₂.Adj u v → D₁.Adj u v ∨ (D₁.Adj v u ∧ w u = 1 ∧ w v = 1)) (s : ℕ) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D₁ w) s =
        MvPolynomial.weightedEdgeIdeal R D₁ w ^ s ↔
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D₂ w) s =
        MvPolynomial.weightedEdgeIdeal R D₂ w ^ s := by
  rw [weightedEdgeIdeal_eq_of_edge_flip_trivial R h₁₂ h₂₁]

end InvarianceTools

/-! ### 2. General leaf-edge contraction theorem -/

section LeafContraction

private noncomputable def coverSubGenSet {V : Type*} (D : Digraph V) (w : V → ℕ) (C : Set V) :
    Set (V →₀ ℕ) :=
  ((fun x : V ↦ Finsupp.single x 1) '' coverL1 D C) ∪
  ((fun x : V ↦ Finsupp.single x (w x)) '' coverL2 D C) ∪
  {α : V →₀ ℕ | ∃ x y : V, D.Adj x y ∧
    x ∈ coverL2 D C ∪ coverL3 D C ∧ y ∈ coverL3 D C ∧
    α = MvPolynomial.weightedEdgeExponent w x y}

private lemma nsmul_mem_pow_of_mem {R V : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} {α : V →₀ ℕ}
    (hα : MvPolynomial.monomial α (1 : R) ∈ I) (k : ℕ) :
    MvPolynomial.monomial (k • α) (1 : R) ∈ I ^ k := by
  induction k with
  | zero => simp [Ideal.one_eq_top]
  | succ k ih =>
    rw [succ_nsmul, pow_succ]
    have hm := Ideal.mul_mem_mul ih hα
    rwa [MvPolynomial.monomial_mul_monomial, mul_one] at hm

private lemma list_sum_take_le {V : Type*} (l : List (V →₀ ℕ)) (k : ℕ) :
    (l.take k).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop k l]
  rw [List.sum_append]; exact le_self_add

private lemma list_sum_filter_le {V : Type*} (l : List (V →₀ ℕ)) (p : (V →₀ ℕ) → Bool)
    (x : V) : (l.filter p).sum x ≤ l.sum x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp]; simp only [List.sum_cons, Finsupp.add_apply]; omega
    · rw [List.filter_cons_of_neg hp]; simp only [List.sum_cons, Finsupp.add_apply]; omega

private lemma list_sum_apply_zero_of_forall {V : Type*} (l : List (V →₀ ℕ)) (x : V)
    (hx : ∀ α ∈ l, α x = 0) : l.sum x = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, Finsupp.add_apply, hx a (by simp), zero_add]
    exact ih fun α h ↦ hx α (by simp [h])

private lemma list_sum_apply_ge_length {V : Type*} (l : List (V →₀ ℕ)) (x : V)
    (hx : ∀ α ∈ l, 1 ≤ α x) : l.length ≤ l.sum x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons, Finsupp.add_apply]
    have ha := hx a (by simp)
    have ht := ih fun b hb ↦ hx b (by simp [hb])
    omega

private lemma monomial_one_mem_span_monomial_pow_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    (G : Set (V →₀ ℕ)) (s : ℕ) (β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : R) ∈
        Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' G) ^ s ↔
      ∃ l : List (V →₀ ℕ), l.length = s ∧ (∀ α ∈ l, α ∈ G) ∧ l.sum ≤ β := by
  classical
  let M : Ideal (MvPolynomial V R) :=
    Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' G)
  have hM : MvPolynomial.IsMonomialIdeal M :=
    MvPolynomial.isMonomialIdeal_span_monomial_image G
  constructor
  · induction s generalizing β with
    | zero =>
      intro _; exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim, by simp⟩
    | succ s ih =>
      intro hmem
      rw [pow_succ, ← MvPolynomial.mem_monomialUpperSet_iff,
        (hM.pow s).mem_monomialUpperSet_mul_iff hM] at hmem
      obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := hmem
      obtain ⟨l, hl_len, hl_mem, hl_sum⟩ := ih γ₁ (MvPolynomial.mem_monomialUpperSet_iff.mp hγ₁)
      have hγ₂' := MvPolynomial.mem_monomialUpperSet_iff.mp hγ₂
      rw [MvPolynomial.mem_ideal_span_monomial_image] at hγ₂'
      obtain ⟨α, hαG, hαγ⟩ := hγ₂' γ₂
        (by rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
            exact Finset.mem_singleton_self _)
      refine ⟨α :: l, by simp [hl_len], fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxt
        exacts [hαG, hl_mem x hxt]
      · simp only [List.sum_cons]
        exact (add_le_add hαγ hl_sum).trans ((add_comm γ₂ γ₁) ▸ hle)
  · rintro ⟨l, rfl, hlG, hsum⟩
    refine MvPolynomial.monomial_one_mem_of_le hsum ?_
    clear hsum
    induction l with
    | nil => simp [Ideal.one_eq_top]
    | cons α t ih =>
      simp only [List.length_cons, List.sum_cons, pow_succ]
      have hα : MvPolynomial.monomial α (1 : R) ∈ M :=
        Ideal.subset_span ⟨α, hlG α (by simp), rfl⟩
      have ht : MvPolynomial.monomial t.sum (1 : R) ∈ M ^ t.length :=
        ih fun x hx ↦ hlG x (by simp [hx])
      have hmul := Ideal.mul_mem_mul ht hα
      rwa [MvPolynomial.monomial_mul_monomial, one_mul, add_comm] at hmul

private lemma coverSubIdeal_eq_span_monomial {V R : Type*} [CommSemiring R] [Finite V]
    {D : Digraph V} (hloop : D.IsLoopless) {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v)
    {C : Set V} (hC : IsVertexCover D C) :
    coverSubIdeal R D w C =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' coverSubGenSet D w C) := by
  rw [coverSubIdeal_eq_of_isVertexCover R hloop hw hC, ← Ideal.span_union, ← Ideal.span_union]
  congr 1; ext m; simp only [coverSubGenSet, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, y, hxy, hx, hy, rfl⟩)
    · exact ⟨Finsupp.single x 1, .inl (.inl ⟨x, hx, rfl⟩), rfl⟩
    · exact ⟨Finsupp.single x (w x), .inl (.inr ⟨x, hx, rfl⟩), MvPolynomial.X_pow_eq_monomial.symm⟩
    · exact ⟨MvPolynomial.weightedEdgeExponent w x y, .inr ⟨x, y, hxy, hx, hy, rfl⟩,
        (MvPolynomial.weightedEdgeMonomial_eq_monomial R w x y).symm.trans
          (MvPolynomial.weightedEdgeMonomial_def R w x y)⟩
  · rintro ⟨_, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, y, hxy, hx, hy, rfl⟩, rfl⟩
    · exact .inl (.inl ⟨x, hx, rfl⟩)
    · exact .inl (.inr ⟨x, hx, MvPolynomial.X_pow_eq_monomial.symm⟩)
    · exact .inr ⟨x, y, hxy, hx, hy,
        (MvPolynomial.weightedEdgeMonomial_eq_monomial R w x y).symm.trans
          (MvPolynomial.weightedEdgeMonomial_def R w x y)⟩

private lemma sum_filter_apply_zero {V : Type*} (l : List (V →₀ ℕ)) (x : V) :
    (l.filter (fun α ↦ decide (α x = 0))).sum x = 0 :=
  list_sum_apply_zero_of_forall _ x fun _ hα ↦ of_decide_eq_true (List.mem_filter.mp hα).2

private lemma sum_map_comapDomain_apply {V : Type*} {T : Set V} (l : List (V →₀ ℕ)) (z : T) :
    (l.map (fun α ↦ α.comapDomain (Subtype.val : T → V) Subtype.val_injective.injOn)).sum z =
      l.sum z.1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.comapDomain_apply, ih]

private lemma sum_map_comapDomain_le_sum {V : Type*} {T : Set V} (l : List (V →₀ ℕ)) (z : T) :
    (l.map (fun α ↦ α.comapDomain (Subtype.val : T → V) Subtype.val_injective.injOn)).sum z ≤
      l.sum z.1 :=
  (sum_map_comapDomain_apply l z).le

private lemma filter_length_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun a ↦ !p a)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases h : p a <;> simp [h] <;> omega

private lemma comapDomain_single {V : Type*} {T : Set V} {x : V} (hx : x ∈ T) (k : ℕ) :
    (Finsupp.single x k).comapDomain Subtype.val Subtype.val_injective.injOn =
      Finsupp.single (⟨x, hx⟩ : T) k := by
  ext z; by_cases hzx : z = ⟨x, hx⟩
  · subst hzx; simp
  · rw [Finsupp.comapDomain_apply,
      Finsupp.single_eq_of_ne (show z.1 ≠ x from fun h ↦ hzx (Subtype.ext h)),
      Finsupp.single_eq_of_ne hzx]

private lemma comapDomain_weightedEdgeExponent {V : Type*} {D : Digraph V} {w : V → ℕ}
    {T : Set V} {x y : V} (hx : x ∈ T) (hy : y ∈ T) (hxy : D.Adj x y) :
    (MvPolynomial.weightedEdgeExponent w x y).comapDomain Subtype.val Subtype.val_injective.injOn =
      MvPolynomial.weightedEdgeExponent (inducedWeight D w T) ⟨x, hx⟩ ⟨y, hy⟩ := by
  let x' : T := ⟨x, hx⟩; let y' : T := ⟨y, hy⟩
  have hxy' : (D.induce T).Adj x' y' := Digraph.induce_adj.mpr hxy
  have hwy' : inducedWeight D w T y' = w y :=
    inducedWeight_of_not_isSource fun hs ↦ hs.not_adj x' hxy'
  have hzx' : ∀ z : T, z.1 = x ↔ z = x' := fun _ ↦
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hzy' : ∀ z : T, z.1 = y ↔ z = y' := fun _ ↦
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  ext z
  simp only [Finsupp.comapDomain_apply, MvPolynomial.weightedEdgeExponent_def, Finsupp.add_apply]
  change (Finsupp.single x 1) z.1 + (Finsupp.single y (w y)) z.1 =
    (Finsupp.single x' 1) z + (Finsupp.single y' (inducedWeight D w T y')) z
  rw [hwy']
  by_cases h1 : z = x'
  · rw [h1, show x'.1 = x from rfl, Finsupp.single_eq_same, Finsupp.single_eq_same]
    by_cases h2 : x' = y'
    · have hxy_eq : x = y := congrArg Subtype.val h2
      rw [h2, hxy_eq, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne (mt (hzy' x').mp h2)]
  · rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne (mt (hzx' z).mp h1)]
    by_cases h2 : z = y'
    · rw [h2, show y'.1 = y from rfl, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne (mt (hzy' z).mp h2)]

private lemma monomial_mem_pow_of_induce {R V : Type*} [CommRing R]
    {D : Digraph V} {w : V → ℕ} {x₀ x₁ : V} (hne : x₀ ≠ x₁) (hx₀₁ : D.Adj x₀ x₁)
    (hw₁ : w x₁ = 1) {s b : ℕ} (hb_s : b ≤ s) (T : Set V) (β : V →₀ ℕ)
    (hb_x₀ : b ≤ β x₀) (hb_x₁ : b ≤ β x₁)
    (hsub : MvPolynomial.monomial
      ((β - b • (Finsupp.single x₀ 1 + Finsupp.single x₁ 1)).comapDomain
        (Subtype.val : T → V) Subtype.val_injective.injOn) (1 : R) ∈
      MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T) ^ (s - b)) :
    MvPolynomial.monomial β (1 : R) ∈ MvPolynomial.weightedEdgeIdeal R D w ^ s := by
  let I := MvPolynomial.weightedEdgeIdeal R D w
  let β' : V →₀ ℕ := β - b • (Finsupp.single x₀ 1 + Finsupp.single x₁ 1)
  have hsub' : MvPolynomial.monomial
      (β'.comapDomain (Subtype.val : T → V) Subtype.val_injective.injOn) (1 : R) ∈
      MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T) ^ (s - b) := hsub
  have hβ_split : b • (Finsupp.single x₀ 1 + Finsupp.single x₁ 1) + β' = β := by
    ext z; by_cases hz₀ : z = x₀
    · subst hz₀; simp [β', hne, hb_x₀]
    · by_cases hz₁ : z = x₁
      · subst hz₁; simp [β', Ne.symm hne, hb_x₁]
      · simp [β', Ne.symm hz₀, Ne.symm hz₁]
  have hw_e01 : MvPolynomial.weightedEdgeExponent w x₀ x₁ =
      Finsupp.single x₀ 1 + Finsupp.single x₁ 1 := by
    ext z; simp [MvPolynomial.weightedEdgeExponent_def, hw₁]
  have he_mem_I : MvPolynomial.monomial (Finsupp.single x₀ 1 + Finsupp.single x₁ 1) (1 : R) ∈ I :=
    hw_e01 ▸ (MvPolynomial.weightedEdgeMonomial_eq_monomial R w x₀ x₁ ▸
      MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w hx₀₁)
  have hpow_I := nsmul_mem_pow_of_mem he_mem_I b
  have hmap := map_rename_weightedEdgeIdeal_induce_le R D w T
  have hpow_map : MvPolynomial.monomial
      ((β'.comapDomain (Subtype.val : T → V) Subtype.val_injective.injOn).mapDomain Subtype.val)
      (1 : R) ∈ I ^ (s - b) := by
    have hm := (Ideal.map_pow (MvPolynomial.rename (Subtype.val : T → V)).toRingHom
      (MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T)) (s - b)).le
      (Ideal.mem_map_of_mem _ hsub')
    have hpow_le := Ideal.pow_right_mono hmap (s - b) hm
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_monomial] using
      hpow_le
  have hmap_le : (β'.comapDomain (Subtype.val : T → V) Subtype.val_injective.injOn).mapDomain
      Subtype.val ≤ β' := fun z ↦ by
    by_cases hz : z ∈ T
    · rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ (⟨z, hz⟩ : T),
        Finsupp.comapDomain_apply]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨u, hu⟩ ↦ hz (hu ▸ u.2))]
      exact Nat.zero_le _
  have hβ'_mem : MvPolynomial.monomial β' (1 : R) ∈ I ^ (s - b) :=
    MvPolynomial.monomial_one_mem_of_le hmap_le hpow_map
  have hmul := Ideal.mul_mem_mul hpow_I hβ'_mem
  rwa [← pow_add, Nat.add_sub_of_le hb_s, MvPolynomial.monomial_mul_monomial, mul_one,
    hβ_split] at hmul

private lemma coverSubGen_not_mem_zero {V : Type*} {D : Digraph V} {w : V → ℕ}
    {C : Set V} {v₀ : V} (hv₀ : v₀ ∉ C) {α : V →₀ ℕ} (hα : α ∈ coverSubGenSet D w C) :
    α v₀ = 0 := by
  rcases hα with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, y, hxy, hx, hy, rfl⟩
  · exact Finsupp.single_eq_of_ne (fun heq ↦ hv₀ (heq ▸ coverL1_subset D C hx))
  · exact Finsupp.single_eq_of_ne (fun heq ↦ hv₀ (heq ▸ coverL2_subset D C hx))
  · have hxC : x ∈ C := hx.elim (fun h ↦ coverL2_subset D C h) (fun h ↦ coverL3_subset D C h)
    have hyC : y ∈ C := coverL3_subset D C hy
    exact MvPolynomial.weightedEdgeExponent_apply_of_ne w
      (fun h ↦ hv₀ (h ▸ hxC)) (fun h ↦ hv₀ (h ▸ hyC))

private lemma not_mem_coverL1_induce_of {V : Type*} {D : Digraph V} {T : Set V}
    {C : Set V} {C_T : Set T} (hCC : ∀ u : T, u ∈ C_T ↔ u.1 ∈ C)
    {u : T} (huC : u ∈ C_T) (hu : u.1 ∉ coverL1 D C) : u ∉ coverL1 (D.induce T) C_T := by
  intro h1; obtain ⟨_, z, huz, hzC_T⟩ := mem_coverL1_iff.mp h1
  exact hu (mem_coverL1_iff.mpr ⟨(hCC u).mp huC, z.1, Digraph.induce_adj.mp huz,
    mt (hCC z).mpr hzC_T⟩)

private lemma mem_coverL3_induce_of {V : Type*} {D : Digraph V} {T : Set V}
    {C : Set V} {C_T : Set T} (hCC : ∀ u : T, u ∈ C_T ↔ u.1 ∈ C)
    {u : T} (hu : u.1 ∈ coverL3 D C) : u ∈ coverL3 (D.induce T) C_T := by
  have hu₃ := mem_coverL3_iff.mp hu
  exact mem_coverL3_iff.mpr ⟨(hCC u).mpr hu₃.1,
    fun z huz ↦ (hCC z).mpr (hu₃.2.1 z.1 (Digraph.induce_adj.mp huz)),
    fun z hzu ↦ (hCC z).mpr (hu₃.2.2 z.1 (Digraph.induce_adj.mp hzu))⟩

private lemma mem_coverSubGenSet_comapDomain {V : Type*} {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) {T : Set V} {C : Set V} {C_T : Set T} {v₀ : V}
    (hCC : ∀ u : T, u ∈ C_T ↔ u.1 ∈ C)
    (hC_T : ∀ x : V, x ∈ C → x ≠ v₀ → x ∈ T)
    (hz_T : ∀ x z : V, D.Adj x z → x ∈ C → z ∉ C → x ∈ T → z ∈ T)
    (hu_T : ∀ u x : V, D.Adj u x → u ∉ C → x ∈ C → x ≠ v₀ → u ∈ T)
    {α : V →₀ ℕ} (hα : α ∈ coverSubGenSet D w C) (hα₀ : α v₀ = 0) :
    α.comapDomain Subtype.val Subtype.val_injective.injOn ∈
      coverSubGenSet (D.induce T) (inducedWeight D w T) C_T := by
  rcases hα with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, y, hxy, hx, hy, rfl⟩
  · have hxx₀ : x ≠ v₀ := fun h ↦ by subst h; simp at hα₀
    have hxC := coverL1_subset D C hx
    have hxT : x ∈ T := hC_T x hxC hxx₀
    obtain ⟨_, z, hxz, hzC⟩ := mem_coverL1_iff.mp hx
    have hzT : z ∈ T := hz_T x z hxz hxC hzC hxT
    have hmem : (⟨x, hxT⟩ : T) ∈ coverL1 (D.induce T) C_T := mem_coverL1_iff.mpr
      ⟨(hCC ⟨x, hxT⟩).mpr hxC, ⟨z, hzT⟩, Digraph.induce_adj.mpr hxz, mt (hCC ⟨z, hzT⟩).mp hzC⟩
    rw [comapDomain_single hxT]; exact .inl (.inl ⟨⟨x, hxT⟩, hmem, rfl⟩)
  · have hxx₀ : x ≠ v₀ := fun h ↦ by
      subst h; have := hD.one_le_weight x; simp at hα₀; omega
    have hxC := coverL2_subset D C hx
    have hxT : x ∈ T := hC_T x hxC hxx₀
    obtain ⟨_, hx_notL1, u, hux, huC⟩ := mem_coverL2_iff.mp hx
    have huT : u ∈ T := hu_T u x hux huC hxC hxx₀
    let x' : T := ⟨x, hxT⟩; let u' : T := ⟨u, huT⟩
    have hux' : (D.induce T).Adj u' x' := Digraph.induce_adj.mpr hux
    have hwx' : inducedWeight D w T x' = w x :=
      inducedWeight_of_not_isSource fun hs ↦ hs.not_adj u' hux'
    have hmem : x' ∈ coverL2 (D.induce T) C_T := mem_coverL2_iff.mpr
      ⟨(hCC x').mpr hxC, fun z hxz ↦ (hCC z).mpr (hx_notL1 z.1 (Digraph.induce_adj.mp hxz)),
        u', hux', mt (hCC u').mp huC⟩
    rw [comapDomain_single hxT, ← hwx']; exact .inl (.inr ⟨x', hmem, rfl⟩)
  · have hxy_ne := hD.isLoopless.ne_of_adj hxy
    have hxx₀ : x ≠ v₀ := fun h ↦ by
      subst h; simp [MvPolynomial.weightedEdgeExponent_apply_left hxy_ne] at hα₀
    have hyx₀ : y ≠ v₀ := fun h ↦ by
      subst h; have := hD.one_le_weight y
      simp [MvPolynomial.weightedEdgeExponent_apply_right hxy_ne] at hα₀; omega
    have hxC : x ∈ C := hx.elim (coverL2_subset D C ·) (coverL3_subset D C ·)
    have hyC : y ∈ C := coverL3_subset D C hy
    have hxT : x ∈ T := hC_T x hxC hxx₀; have hyT : y ∈ T := hC_T y hyC hyx₀
    let x' : T := ⟨x, hxT⟩; let y' : T := ⟨y, hyT⟩
    have hx_nL1 : x'.1 ∉ coverL1 D C := ((coverL2_union_coverL3_eq D C ▸ hx).2 : x ∉ coverL1 D C)
    have hx'_23 : x' ∈ coverL2 (D.induce T) C_T ∪ coverL3 (D.induce T) C_T := by
      rw [coverL2_union_coverL3_eq]
      exact ⟨(hCC x').mpr hxC, not_mem_coverL1_induce_of hCC ((hCC x').mpr hxC) hx_nL1⟩
    rw [comapDomain_weightedEdgeExponent hxT hyT hxy]
    exact .inr ⟨x', y', Digraph.induce_adj.mpr hxy, hx'_23, mem_coverL3_induce_of hCC hy, rfl⟩

private lemma filter_take_comapDomain_mem_coverSubIdeal_pow {R V : Type*}
    [CommRing R] [IsDomain R] [Finite V] {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) {T : Set V} {C : Set V} {C_T : Set T} {v₀ : V}
    (hCC : ∀ u : T, u ∈ C_T ↔ u.1 ∈ C)
    (hC_T : ∀ x : V, x ∈ C → x ≠ v₀ → x ∈ T)
    (hz_T : ∀ x z : V, D.Adj x z → x ∈ C → z ∉ C → x ∈ T → z ∈ T)
    (hu_T : ∀ u x : V, D.Adj u x → u ∉ C → x ∈ C → x ≠ v₀ → u ∈ T)
    (hCT_vc : IsVertexCover (D.induce T) C_T) {s b : ℕ} (hbs : b ≤ s) {l : List (V →₀ ℕ)}
    (hl_len : l.length = s) (hlG : ∀ α ∈ l, α ∈ coverSubGenSet D w C)
    (hl1_le : (l.filter (fun α ↦ !decide (α v₀ = 0))).length ≤ b)
    {β₁ : T →₀ ℕ} (hsum_T : ∀ z : T, (l.filter (fun α ↦ decide (α v₀ = 0))).sum z.1 ≤ β₁ z) :
    MvPolynomial.monomial β₁ (1 : R) ∈
      coverSubIdeal R (D.induce T) (inducedWeight D w T) C_T ^ (s - b) := by
  classical
  let p : (V →₀ ℕ) → Bool := fun α ↦ decide (α v₀ = 0)
  let l₀ := l.filter p; let l₁ := l.filter (fun α ↦ !p α)
  have hlen_split : l₀.length + l₁.length = s := hl_len ▸ filter_length_add_not l p
  have hl1_le' : l₁.length ≤ b := hl1_le
  rw [coverSubIdeal_eq_span_monomial (hD.induce T).isLoopless (hD.induce T).one_le_weight hCT_vc,
    monomial_one_mem_span_monomial_pow_iff]
  let l' := (l₀.map fun α ↦ α.comapDomain (Subtype.val : T → V)
    Subtype.val_injective.injOn).take (s - b)
  refine ⟨l', ?_, fun γ hγ ↦ ?_, fun z ↦ ?_⟩
  · rw [List.length_take, List.length_map, Nat.min_eq_left]; omega
  · obtain ⟨α, hαl₀, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hγ)
    have hα0 : α v₀ = 0 := of_decide_eq_true (List.mem_filter.mp hαl₀).2
    exact mem_coverSubGenSet_comapDomain hD hCC hC_T hz_T hu_T
      (hlG α (List.mem_of_mem_filter hαl₀)) hα0
  · exact (list_sum_take_le _ (s - b) z).trans
      ((sum_map_comapDomain_le_sum l₀ z).trans (hsum_T z))

/-- **General Leaf-Edge Contraction Theorem**: if `(x₀, x₁)` is a source-leaf edge of `(D, w)`
(`x₀` is a source with unique neighbor `x₁`, `x₁` has unique in-neighbor `x₀`, and `w x₁ = 1`)
such that both induced subdigraphs `D \ {x₀}` and `D \ {x₀, x₁}` have `assocSymbolicPow = pow`
at all exponents `k ≤ s`, then
`assocSymbolicPow (weightedEdgeIdeal R D w) s = weightedEdgeIdeal R D w ^ s`. -/
theorem assocSymbolicPow_eq_pow_of_contract_source_leaf (R : Type*) [CommRing R] [IsDomain R]
    {V : Type*} [Finite V] {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) {x₀ x₁ : V}
    (hx₀ : D.IsSource x₀) (hx₀₁ : D.Adj x₀ x₁)
    (hx₀_deg : ∀ y : V, D.Adj x₀ y → y = x₁)
    (hx₁_in : ∀ u : V, D.Adj u x₁ → u = x₀)
    (hw₁ : w x₁ = 1) (s : ℕ)
    (hD₁ : ∀ k ≤ s,
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R
        (D.induce {v : V | v ≠ x₀}) (inducedWeight D w {v : V | v ≠ x₀})) k =
        MvPolynomial.weightedEdgeIdeal R
          (D.induce {v : V | v ≠ x₀}) (inducedWeight D w {v : V | v ≠ x₀}) ^ k)
    (hD₂ : ∀ k ≤ s,
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R
        (D.induce {v : V | v ≠ x₀ ∧ v ≠ x₁})
        (inducedWeight D w {v : V | v ≠ x₀ ∧ v ≠ x₁})) k =
        MvPolynomial.weightedEdgeIdeal R
          (D.induce {v : V | v ≠ x₀ ∧ v ≠ x₁})
          (inducedWeight D w {v : V | v ≠ x₀ ∧ v ≠ x₁}) ^ k) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) s =
      MvPolynomial.weightedEdgeIdeal R D w ^ s := by
  classical
  let I := MvPolynomial.weightedEdgeIdeal R D w
  let T₁ : Set V := {v : V | v ≠ x₀}; let T₂ : Set V := {v : V | v ≠ x₀ ∧ v ≠ x₁}
  let D₁ := D.induce T₁; let w₁ := inducedWeight D w T₁
  let D₂ := D.induce T₂; let w₂ := inducedWeight D w T₂
  have hD₁_ok : IsWeightedOrientedGraph D₁ w₁ := hD.induce T₁
  have hD₂_ok : IsWeightedOrientedGraph D₂ w₂ := hD.induce T₂
  have hx₀₁_ne : x₀ ≠ x₁ := hD.isLoopless.ne_of_adj hx₀₁
  let x₁' : T₁ := ⟨x₁, hx₀₁_ne.symm⟩
  have hx₁'_src : D₁.IsSource x₁' := Digraph.isSource_iff.mpr fun z hz ↦
    z.2 (hx₁_in z.1 (Digraph.induce_adj.mp hz))
  have hw_e01 : MvPolynomial.weightedEdgeExponent w x₀ x₁ =
      Finsupp.single x₀ 1 + Finsupp.single x₁ 1 := by
    ext z; simp [MvPolynomial.weightedEdgeExponent_def, hw₁]
  have he_mem_I : MvPolynomial.monomial (Finsupp.single x₀ 1 + Finsupp.single x₁ 1) (1 : R) ∈ I :=
    hw_e01 ▸ (MvPolynomial.weightedEdgeMonomial_eq_monomial R w x₀ x₁ ▸
      MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w hx₀₁)
  have hpow_I := nsmul_mem_pow_of_mem he_mem_I
  have hsvc_lift : ∀ {T : Set V} {C : Set V} {C_T : Set T} (hCC : ∀ u : T, u ∈ C_T ↔ u.1 ∈ C)
      {v : V} (hvT : v ∈ T) {y : T}, (D.induce T).Adj y ⟨v, hvT⟩ →
      y ∈ coverL2 (D.induce T) C_T ∪ coverL3 (D.induce T) C_T → 2 ≤ inducedWeight D w T y →
      (∀ z : V, D.Adj y.1 z → z ∉ C → z ∈ T) → IsSVCSupported D w C v := by
    intro T C C_T hCC v hvT y hyv hy23 hwy hzT
    have hy_nsrc : ¬ (D.induce T).IsSource y := fun hs ↦ by
      have hsrc1 : inducedWeight D w T y = 1 := inducedWeight_of_isSource hs
      omega
    have hwy' : inducedWeight D w T y = w y.1 := inducedWeight_of_not_isSource hy_nsrc
    rw [coverL2_union_coverL3_eq] at hy23
    refine isSVCSupported_iff.mpr ⟨y.1, Digraph.induce_adj.mp hyv, ?_, hwy' ▸ hwy⟩
    rw [coverL2_union_coverL3_eq]
    refine ⟨(hCC y).mp hy23.1, fun hyL1 ↦ hy23.2 ?_⟩
    obtain ⟨_, z, hyz, hzC⟩ := mem_coverL1_iff.mp hyL1
    have hz := hzT z hyz hzC
    exact mem_coverL1_iff.mpr ⟨hy23.1, ⟨z, hz⟩, Digraph.induce_adj.mpr hyz, mt (hCC ⟨z, hz⟩).mp hzC⟩
  refine le_antisymm ?_ (pow_le_assocSymbolicPow I s)
  rw [(isMonomialIdeal_assocSymbolicPow_weightedEdgeIdeal R hD s).monomialUpperSet_subset_iff.symm]
  intro β hβ
  rw [SetLike.mem_coe, MvPolynomial.mem_monomialUpperSet_iff,
    assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD s,
    Ideal.mem_iInf] at hβ
  change MvPolynomial.monomial β (1 : R) ∈ I ^ s
  let b : ℕ := min (min (β x₀) (β x₁)) s
  have hb_s : b ≤ s := min_le_right _ _
  have hb_x₀ : b ≤ β x₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hb_x₁ : b ≤ β x₁ := (min_le_left _ _).trans (min_le_right _ _)
  let s' : ℕ := s - b
  let β' : V →₀ ℕ := β - b • (Finsupp.single x₀ 1 + Finsupp.single x₁ 1)
  have hβ'_out : ∀ z : V, z ≠ x₀ → z ≠ x₁ → β' z = β z := fun z hz₀ hz₁ ↦ by
    simp [β', Ne.symm hz₀, Ne.symm hz₁]
  rcases le_or_gt s (min (β x₀) (β x₁)) with hle | hlt
  · have hb_eq : b = s := min_eq_right hle
    refine MvPolynomial.monomial_one_mem_of_le (fun z ↦ ?_) (hpow_I s)
    by_cases hz₀ : z = x₀
    · subst hz₀
      simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hx₀₁_ne, add_zero, smul_eq_mul, mul_one]
      exact hb_eq ▸ hb_x₀
    · by_cases hz₁ : z = x₁
      · subst hz₁
        simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hx₀₁_ne.symm, zero_add, smul_eq_mul, mul_one]
        exact hb_eq ▸ hb_x₁
      · simp [Ne.symm hz₀, Ne.symm hz₁]
  · rcases le_or_gt (β x₀) (β x₁) with h01 | h10
    · have hb_eq : b = β x₀ := by dsimp [b]; omega
      refine monomial_mem_pow_of_induce hx₀₁_ne hx₀₁ hw₁ hb_s T₁ β hb_x₀ hb_x₁ ?_
      rw [← hD₁ s' (Nat.sub_le s b),
        assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD₁_ok s',
        Ideal.mem_iInf]
      intro C₁; rw [Ideal.mem_iInf]; intro hC₁max
      have hC₁ := hC₁max.isStrongVertexCover
      by_cases hx₁C₁ : x₁' ∈ C₁
      · have hx₁'_L1 : x₁' ∈ coverL1 D₁ C₁ := by
          rcases (coverL1_union_coverL2_union_coverL3 D₁ C₁ ▸ hx₁C₁) with (h1 | h2) | h3
          · exact h1
          · obtain ⟨_, _, u, hu, _⟩ := mem_coverL2_iff.mp h2; exact (hx₁'_src.not_adj u hu).elim
          · obtain ⟨u, hu, _⟩ := isSVCSupported_iff.mp (hC₁.isSVCSupported h3)
            exact (hx₁'_src.not_adj u hu).elim
        let C : Set V := Subtype.val '' C₁
        have hx₀C : x₀ ∉ C := by rintro ⟨u, _, hu⟩; exact u.2 hu
        have hx₁C : x₁ ∈ C := ⟨x₁', hx₁C₁, rfl⟩
        have hCC₁ : ∀ u : T₁, u ∈ C₁ ↔ u.1 ∈ C := fun u ↦
          ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨v, hv, heq⟩ ↦ Subtype.ext heq ▸ hv⟩
        have hC_vc : IsVertexCover D C := isVertexCover_iff.mpr fun u v huv ↦ by
          by_cases hu0 : u = x₀
          · exact .inr ((hx₀_deg v (hu0 ▸ huv)).symm ▸ hx₁C)
          · by_cases hv0 : v = x₀
            · exact (hx₀.not_adj u (hv0 ▸ huv)).elim
            · exact (hC₁.isVertexCover.mem_or_mem (u := ⟨u, hu0⟩) (v := ⟨v, hv0⟩)
                (Digraph.induce_adj.mpr huv)).imp (fun h ↦ ⟨_, h, rfl⟩) (fun h ↦ ⟨_, h, rfl⟩)
        have hC_str : IsStrongVertexCover D w C := isStrongVertexCover_iff.mpr ⟨hC_vc, fun v hv ↦ by
          have hv₀ : v ≠ x₀ := fun h ↦ hx₀C (h ▸ coverL3_subset D C hv)
          obtain ⟨y, hyv, hy23, hwy⟩ := isSVCSupported_iff.mp
            (hC₁.isSVCSupported (mem_coverL3_induce_of hCC₁ (u := ⟨v, hv₀⟩) hv))
          exact hsvc_lift hCC₁ hv₀ hyv hy23 hwy fun z hyz _ ↦ fun h ↦ hx₀.not_adj y.1 (h ▸ hyz)⟩
        obtain ⟨Cmax, hCsub, hCmax⟩ := hC_str.exists_subset_isMaximalStrongVertexCover
        have hβ_C : MvPolynomial.monomial β (1 : R) ∈ coverSubIdeal R D w C ^ s :=
          Ideal.pow_right_mono (coverSubIdeal_anti R D w hCsub) s
            (Ideal.mem_iInf.mp (hβ Cmax) hCmax)
        rw [coverSubIdeal_eq_span_monomial hD.isLoopless hD.one_le_weight hC_vc,
          monomial_one_mem_span_monomial_pow_iff] at hβ_C
        obtain ⟨l, hl_len, hlG, hl_sum⟩ := hβ_C
        let p : (V →₀ ℕ) → Bool := fun α ↦ decide (α x₁ = 0)
        let l₀ := l.filter p; let l₁ := l.filter (fun α ↦ !p α)
        have hlen_split : l₀.length + l₁.length = s := hl_len ▸ filter_length_add_not l p
        have hC_T₁ : ∀ x : V, x ∈ C → x ≠ x₁ → x ∈ T₁ := fun x hx _ h ↦ hx₀C (h ▸ hx)
        have hz_T₁ : ∀ x z : V, D.Adj x z → x ∈ C → z ∉ C → x ∈ T₁ → z ∈ T₁ :=
          fun x z hxz _ _ _ h ↦ hx₀.not_adj x (h ▸ hxz)
        have hu_T₁ : ∀ u x : V, D.Adj u x → u ∉ C → x ∈ C → x ≠ x₁ → u ∈ T₁ :=
          fun u x hux _ _ hne h ↦ hne (hx₀_deg x (h ▸ hux))
        by_cases hk : l₁.length ≤ b
        · refine filter_take_comapDomain_mem_coverSubIdeal_pow hD hCC₁ hC_T₁ hz_T₁ hu_T₁
            hC₁.isVertexCover hb_s hl_len hlG hk fun z ↦ ?_
          by_cases hzx₁ : z = x₁'
          · subst hzx₁; rw [sum_filter_apply_zero]; exact Nat.zero_le _
          · have hz1 : z.1 ≠ x₁ := fun h ↦ hzx₁ (Subtype.ext h)
            exact (list_sum_filter_le l p z.1).trans
              ((hl_sum z.1).trans (hβ'_out z.1 z.2 hz1).symm.le)
        · have hl₁_le : l₁.length ≤ β x₁ := by
            have h1 : ∀ α ∈ l₁, 1 ≤ α x₁ := fun α hα ↦ by
              have hp : (!p α) = true := (List.mem_filter.mp hα).2
              dsimp [p] at hp; rw [Bool.not_eq_true', decide_eq_false_iff_not] at hp; omega
            exact (list_sum_apply_ge_length l₁ x₁ h1).trans
              ((list_sum_filter_le l _ x₁).trans (hl_sum x₁))
          have hb_lt : b < l₁.length := lt_of_not_ge hk
          rw [coverSubIdeal_eq_span_monomial hD₁_ok.isLoopless hD₁_ok.one_le_weight
            hC₁.isVertexCover, monomial_one_mem_span_monomial_pow_iff]
          let l' := l₀.map (fun α ↦ α.comapDomain (Subtype.val : T₁ → V)
              Subtype.val_injective.injOn) ++
            List.replicate (l₁.length - b) (Finsupp.single x₁' 1)
          refine ⟨l', ?_, fun γ hγ ↦ ?_, fun z ↦ ?_⟩
          · rw [List.length_append, List.length_map, List.length_replicate]; dsimp [s']; omega
          · rcases List.mem_append.mp hγ with hγm | hγr
            · obtain ⟨α, hαl₀, rfl⟩ := List.mem_map.mp hγm
              have hα0 : α x₁ = 0 := of_decide_eq_true (List.mem_filter.mp hαl₀).2
              exact mem_coverSubGenSet_comapDomain hD hCC₁ hC_T₁ hz_T₁ hu_T₁
                (hlG α (List.mem_of_mem_filter hαl₀)) hα0
            · rw [List.eq_of_mem_replicate hγr]; exact .inl (.inl ⟨x₁', hx₁'_L1, rfl⟩)
          · rw [List.sum_append, Finsupp.add_apply, List.sum_replicate]
            by_cases hzx₁ : z = x₁'
            · subst hzx₁
              have h0 : (l₀.map fun α ↦ α.comapDomain (Subtype.val : T₁ → V)
                  Subtype.val_injective.injOn).sum x₁' = 0 := by
                rw [sum_map_comapDomain_apply]; exact sum_filter_apply_zero l x₁
              rw [h0, zero_add]
              simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
              change l₁.length - b ≤ β' x₁
              simp only [β', Finsupp.tsub_apply, Finsupp.smul_apply, Finsupp.add_apply,
                Finsupp.single_eq_same, Finsupp.single_eq_of_ne hx₀₁_ne.symm, zero_add,
                smul_eq_mul, mul_one]
              omega
            · have hz1 : z.1 ≠ x₁ := fun h ↦ hzx₁ (Subtype.ext h)
              have hrep0 : ((l₁.length - b) • Finsupp.single x₁' 1) z = 0 := by
                simp [Ne.symm hzx₁]
              rw [hrep0, add_zero, sum_map_comapDomain_apply]
              exact (list_sum_filter_le l p z.1).trans
                ((hl_sum z.1).trans (hβ'_out z.1 z.2 hz1).symm.le)
      · let C : Set V := (Subtype.val '' C₁) ∪ {x₀}
        have hx₁C : x₁ ∉ C := by
          rintro (⟨u, hu, heq⟩ | heq)
          · exact hx₁C₁ ((Subtype.ext heq : u = x₁') ▸ hu)
          · exact hx₀₁_ne heq.symm
        have hx₀C : x₀ ∈ C := .inr rfl
        have hCC₁ : ∀ u : T₁, u ∈ C₁ ↔ u.1 ∈ C := fun u ↦
          ⟨fun hu ↦ .inl ⟨u, hu, rfl⟩,
            fun h ↦ h.elim (fun ⟨v, hv, heq⟩ ↦ Subtype.ext heq ▸ hv) fun heq ↦ (u.2 heq).elim⟩
        have hC_vc : IsVertexCover D C := isVertexCover_iff.mpr fun u v huv ↦ by
          by_cases hu0 : u = x₀
          · exact .inl (hu0 ▸ hx₀C)
          · by_cases hv0 : v = x₀
            · exact .inr (hv0 ▸ hx₀C)
            · exact (hC₁.isVertexCover.mem_or_mem (u := ⟨u, hu0⟩) (v := ⟨v, hv0⟩)
                (Digraph.induce_adj.mpr huv)).imp (fun h ↦ .inl ⟨_, h, rfl⟩)
                (fun h ↦ .inl ⟨_, h, rfl⟩)
        have hC_str : IsStrongVertexCover D w C := isStrongVertexCover_iff.mpr ⟨hC_vc, fun v hv ↦ by
          have hv₀ : v ≠ x₀ := fun h ↦ by
            subst h
            exact hx₁C ((coverL3_eq D C ▸ hv).2 (mem_undirectedNeighborSet_iff.mpr (.inl hx₀₁)))
          obtain ⟨y, hyv, hy23, hwy⟩ := isSVCSupported_iff.mp
            (hC₁.isSVCSupported (mem_coverL3_induce_of hCC₁ (u := ⟨v, hv₀⟩) hv))
          exact hsvc_lift hCC₁ hv₀ hyv hy23 hwy fun z _ hzC h ↦ hzC (h ▸ hx₀C)⟩
        obtain ⟨Cmax, hCsub, hCmax⟩ := hC_str.exists_subset_isMaximalStrongVertexCover
        have hβ_C : MvPolynomial.monomial β (1 : R) ∈ coverSubIdeal R D w C ^ s :=
          Ideal.pow_right_mono (coverSubIdeal_anti R D w hCsub) s
            (Ideal.mem_iInf.mp (hβ Cmax) hCmax)
        rw [coverSubIdeal_eq_span_monomial hD.isLoopless hD.one_le_weight hC_vc,
          monomial_one_mem_span_monomial_pow_iff] at hβ_C
        obtain ⟨l, hl_len, hlG, hl_sum⟩ := hβ_C
        have hl₁_le : (l.filter (fun α ↦ !decide (α x₀ = 0))).length ≤ b := by
          have h1 : ∀ α ∈ l.filter (fun α ↦ !decide (α x₀ = 0)), 1 ≤ α x₀ := fun α hα ↦ by
            have hp := (List.mem_filter.mp hα).2
            rw [Bool.not_eq_true', decide_eq_false_iff_not] at hp; omega
          exact (list_sum_apply_ge_length _ x₀ h1).trans
            ((list_sum_filter_le l _ x₀).trans ((hl_sum x₀).trans hb_eq.ge))
        refine filter_take_comapDomain_mem_coverSubIdeal_pow hD hCC₁ (fun _ _ h ↦ h)
          (fun _ z _ _ hzC _ h ↦ hzC (h ▸ hx₀C))
          (fun u x hux _ hxC _ h ↦ hx₁C (hx₀_deg x (h ▸ hux) ▸ hxC))
          hC₁.isVertexCover hb_s hl_len hlG hl₁_le fun z ↦ ?_
        by_cases hzx₁ : z = x₁'
        · subst hzx₁
          have hz0 : (l.filter (fun α ↦ decide (α x₀ = 0))).sum x₁ = 0 :=
            list_sum_apply_zero_of_forall _ x₁ fun α hα ↦
              coverSubGen_not_mem_zero hx₁C (hlG α (List.mem_of_mem_filter hα))
          rw [hz0]; exact Nat.zero_le _
        · have hz1 : z.1 ≠ x₁ := fun h ↦ hzx₁ (Subtype.ext h)
          exact (list_sum_filter_le l _ z.1).trans
            ((hl_sum z.1).trans (hβ'_out z.1 z.2 hz1).symm.le)
    · have hb_eq : b = β x₁ := by dsimp [b]; omega
      refine monomial_mem_pow_of_induce hx₀₁_ne hx₀₁ hw₁ hb_s T₂ β hb_x₀ hb_x₁ ?_
      rw [← hD₂ s' (Nat.sub_le s b),
        assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD₂_ok s',
        Ideal.mem_iInf]
      intro C₂; rw [Ideal.mem_iInf]; intro hC₂max
      have hC₂ := hC₂max.isStrongVertexCover
      let C : Set V := (Subtype.val '' C₂) ∪ {x₁}
      have hx₀C : x₀ ∉ C := by
        rintro (⟨u, _, heq⟩ | heq)
        · exact u.2.1 heq
        · exact hx₀₁_ne heq
      have hx₁C : x₁ ∈ C := .inr rfl
      have hCC₂ : ∀ u : T₂, u ∈ C₂ ↔ u.1 ∈ C := fun u ↦
        ⟨fun hu ↦ .inl ⟨u, hu, rfl⟩,
          fun h ↦ h.elim (fun ⟨v, hv, heq⟩ ↦ Subtype.ext heq ▸ hv) fun heq ↦ (u.2.2 heq).elim⟩
      have hC_vc : IsVertexCover D C := isVertexCover_iff.mpr fun u v huv ↦ by
        by_cases hu0 : u = x₀
        · exact .inr ((hx₀_deg v (hu0 ▸ huv)).symm ▸ hx₁C)
        · by_cases hv0 : v = x₀
          · exact (hx₀.not_adj u (hv0 ▸ huv)).elim
          · by_cases hu1 : u = x₁
            · exact .inl (hu1 ▸ hx₁C)
            · by_cases hv1 : v = x₁
              · exact .inr (hv1 ▸ hx₁C)
              · exact (hC₂.isVertexCover.mem_or_mem (u := ⟨u, hu0, hu1⟩) (v := ⟨v, hv0, hv1⟩)
                  (Digraph.induce_adj.mpr huv)).imp (fun h ↦ .inl ⟨_, h, rfl⟩)
                  (fun h ↦ .inl ⟨_, h, rfl⟩)
      have hC_str : IsStrongVertexCover D w C := isStrongVertexCover_iff.mpr ⟨hC_vc, fun v hv ↦ by
        have hv₀ : v ≠ x₀ := fun h ↦ hx₀C (h ▸ coverL3_subset D C hv)
        have hv₁ : v ≠ x₁ := fun h ↦ by
          subst h
          exact hx₀C ((coverL3_eq D C ▸ hv).2 (mem_undirectedNeighborSet_iff.mpr (.inr hx₀₁)))
        obtain ⟨y, hyv, hy23, hwy⟩ := isSVCSupported_iff.mp
          (hC₂.isSVCSupported (mem_coverL3_induce_of hCC₂ (u := ⟨v, hv₀, hv₁⟩) hv))
        exact hsvc_lift hCC₂ ⟨hv₀, hv₁⟩ hyv hy23 hwy
          fun z hyz hzC ↦ ⟨fun h ↦ hx₀.not_adj y.1 (h ▸ hyz), fun h ↦ hzC (h ▸ hx₁C)⟩⟩
      obtain ⟨Cmax, hCsub, hCmax⟩ := hC_str.exists_subset_isMaximalStrongVertexCover
      have hβ_C : MvPolynomial.monomial β (1 : R) ∈ coverSubIdeal R D w C ^ s :=
        Ideal.pow_right_mono (coverSubIdeal_anti R D w hCsub) s
          (Ideal.mem_iInf.mp (hβ Cmax) hCmax)
      rw [coverSubIdeal_eq_span_monomial hD.isLoopless hD.one_le_weight hC_vc,
        monomial_one_mem_span_monomial_pow_iff] at hβ_C
      obtain ⟨l, hl_len, hlG, hl_sum⟩ := hβ_C
      have hl₁_le : (l.filter (fun α ↦ !decide (α x₁ = 0))).length ≤ b := by
        have h1 : ∀ α ∈ l.filter (fun α ↦ !decide (α x₁ = 0)), 1 ≤ α x₁ := fun α hα ↦ by
          have hp := (List.mem_filter.mp hα).2
          rw [Bool.not_eq_true', decide_eq_false_iff_not] at hp; omega
        exact (list_sum_apply_ge_length _ x₁ h1).trans
          ((list_sum_filter_le l _ x₁).trans ((hl_sum x₁).trans hb_eq.ge))
      refine filter_take_comapDomain_mem_coverSubIdeal_pow hD hCC₂
        (fun x hx hne ↦ ⟨fun h ↦ hx₀C (h ▸ hx), hne⟩)
        (fun x z hxz _ hzC _ ↦ ⟨fun h ↦ hx₀.not_adj x (h ▸ hxz), fun h ↦ hzC (h ▸ hx₁C)⟩)
        (fun u x hux huC _ hne ↦ ⟨fun h ↦ hne (hx₀_deg x (h ▸ hux)), fun h ↦ huC (h ▸ hx₁C)⟩)
        hC₂.isVertexCover hb_s hl_len hlG hl₁_le fun z ↦ ?_
      exact (list_sum_filter_le l _ z.1).trans
        ((hl_sum z.1).trans (hβ'_out z.1 z.2.1 z.2.2).symm.le)

end LeafContraction

end Papers.arxiv_2205_03765

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Stefanie Gerke, Gregory
   Gutin, Anders Yeo, Yacong Zhou, "Results on the small quasi-kernel conjecture",
   arXiv:2207.12157, https://arxiv.org/abs/2207.12157, DOI:
   https://doi.org/10.1016/j.disc.2023.113435. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12157.Defs

/-!
# Good Quasi-Kernels, Kernel-Free Witness `D^*`, and Digraph Composition (`arxiv-2207.12157`)

This module formalizes Section 4 of Ai–Gerke–Gutin–Yeo–Zhou,
*Results on the small quasi-kernel conjecture* (`arXiv:2207.12157v1`), strictly inside
`namespace Papers.arxiv_2207_12157`:

1. **Good quasi-kernel theorem (`T1`) and van Hulst kernel generalization (`boundedkernel`)**:
   every finite digraph with a good quasi-kernel admits a small quasi-kernel (via a minimum-size
   good quasi-kernel `Q` and a maximal matching from `N⁻(Q)` to `Q`), and every kernel in a
   sink-free digraph is a good quasi-kernel.
2. **Kernel-free connected digraphs with good quasi-kernels**: the 6-vertex digraph
   `digraphDStarFinSix` ($D^*$) is weakly connected, has no kernel (checking all independent sets
   across its two triangles), and admits the good quasi-kernel `{2, 5}`; lifting along
   `digraphComp` yields infinitely many finite connected kernel-free digraphs with a good
   quasi-kernel.
3. **Digraphs with no good quasi-kernel**: the directed 3-cycle `Digraph.cycTournamentFinThree`
   and every composition `C_3[H₁, H₂, H₃]` with arcless components admit no good quasi-kernel,
   giving infinitely many finite loopless sink-free digraphs without a good quasi-kernel.
4. **Composition theorem (`composition1`)**: for any loopless digraph `T` on at least two vertices
   with a good quasi-kernel and finite loopless nonempty components `H i`, the composition
   `digraphComp T H` has a good quasi-kernel and hence a small quasi-kernel.

## Main declarations

- `IsGoodQuasiKernel.hasSmallQK`, `exists_small_quasiKernel_of_isGoodQuasiKernel`,
  `hasSmallQuasiKernel_of_isGoodQuasiKernel`
- `isGoodQuasiKernel_of_isKernelSet`, `exists_small_quasiKernel_of_exists_isKernelSet`,
  `hasSmallQuasiKernel_of_exists_isKernelSet`
- `connected_digraphDStarFinSix`, `not_exists_isKernelSet_digraphDStarFinSix`,
  `isGoodQuasiKernel_digraphDStarFinSix`, `not_exists_isKernelSet_comp_digraphDStar`,
  `exists_isGoodQuasiKernel_comp_digraphDStar`,
  `exists_infinite_connected_kernelFree_goodQuasiKernel`
- `not_exists_isGoodQuasiKernel_cycTournamentFinThree`,
  `not_exists_isGoodQuasiKernel_comp_cycTournamentFinThree_bot`,
  `exists_infinite_loopless_no_goodQuasiKernel`
- `exists_isGoodQuasiKernel_digraphComp`, `exists_small_quasiKernel_digraphComp`,
  `hasSmallQuasiKernel_digraphComp`

## Source correspondence

- `main.tex` (`arXiv:2207.12157v1`), Section 4
  (`main.tex:337-429`):
  - `T1` (`main.tex:340-345`): `exists_small_quasiKernel_of_isGoodQuasiKernel`,
    `hasSmallQuasiKernel_of_isGoodQuasiKernel`.
  - `boundedkernel` (`main.tex:349-359`): `isGoodQuasiKernel_of_isKernelSet`,
    `exists_small_quasiKernel_of_exists_isKernelSet`, `hasSmallQuasiKernel_of_exists_isKernelSet`.
  - `fig:D` and Proposition (`main.tex:369-419`): `connected_digraphDStarFinSix`,
    `not_exists_isKernelSet_digraphDStarFinSix`, `isGoodQuasiKernel_digraphDStarFinSix`,
    `not_exists_isKernelSet_comp_digraphDStar`, `exists_isGoodQuasiKernel_comp_digraphDStar`,
    `exists_infinite_connected_kernelFree_goodQuasiKernel`.
  - $C_3$ remark (`main.tex:420`): `not_exists_isGoodQuasiKernel_cycTournamentFinThree`,
    `not_exists_isGoodQuasiKernel_comp_cycTournamentFinThree_bot`,
    `exists_infinite_loopless_no_goodQuasiKernel`.
  - `composition1` (`main.tex:422-428`): `exists_isGoodQuasiKernel_digraphComp`,
    `exists_small_quasiKernel_digraphComp`, `hasSmallQuasiKernel_digraphComp`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2207_12157

/-! ### 1. Good Quasi-Kernel Theorem (`T1`) and Kernel Corollary (`boundedkernel`) -/

section GoodQuasiKernelMain

private lemma isGoodQuasiKernel_matchingHeadSet {V : Type*} {D : Digraph V} {Q : Set V}
    (hQ : IsGoodQuasiKernel D Q) {M : Set (V × V)}
    (hM : IsMaximalDirectedMatching D (D.openInNeighborSet Q) Q M) :
    IsGoodQuasiKernel D (matchingHeadSet M) := by
  set M₁ := matchingHeadSet M
  have hM₁Q : M₁ ⊆ Q := matchingHeadSet_subset hM.prop
  have hN_eq : D.openInNeighborSet M₁ = D.openInNeighborSet Q :=
    openInNeighborSet_matchingHeadSet_eq hQ.1.isIndepSet hM
  rw [isGoodQuasiKernel_iff, Digraph.isQuasiKernel_iff_forall]
  refine ⟨⟨hQ.1.isIndepSet.mono hM₁Q, fun u ↦ ?_⟩, fun u huM ↦ ?_⟩
  · rcases (Digraph.isQuasiKernel_iff_forall.mp hQ.1).2 u with
      huQ | ⟨q, hqQ, huq⟩ | ⟨w, huw, q, hqQ, hwq⟩
    · by_cases huM : u ∈ M₁
      · exact .inl huM
      · obtain ⟨v, hvN, huv⟩ := (isGoodQuasiKernel_iff.mp hQ).2 u huQ
        rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at hvN
        obtain ⟨_, m, hm, hvm⟩ := hvN
        exact .inr (.inr ⟨v, huv, m, hm, hvm⟩)
    · have huN : u ∈ D.openInNeighborSet Q :=
        Digraph.mem_openInNeighborSet_iff.mpr ⟨fun huQ ↦ hQ.1.isIndepSet huQ hqQ huq, q, hqQ, huq⟩
      rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at huN
      obtain ⟨_, m, hm, hum⟩ := huN
      exact .inr (.inl ⟨m, hm, hum⟩)
    · by_cases hwQ : w ∈ Q
      · have huN : u ∈ D.openInNeighborSet Q :=
          Digraph.mem_openInNeighborSet_iff.mpr
            ⟨fun huQ ↦ hQ.1.isIndepSet huQ hwQ huw, w, hwQ, huw⟩
        rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at huN
        obtain ⟨_, m, hm, hum⟩ := huN
        exact .inr (.inl ⟨m, hm, hum⟩)
      · have hwN : w ∈ D.openInNeighborSet Q :=
          Digraph.mem_openInNeighborSet_iff.mpr ⟨hwQ, q, hqQ, hwq⟩
        rw [← hN_eq, Digraph.mem_openInNeighborSet_iff] at hwN
        obtain ⟨_, m, hm, hwm⟩ := hwN
        exact .inr (.inr ⟨w, huw, m, hm, hwm⟩)
  · obtain ⟨v, hvN, huv⟩ := (isGoodQuasiKernel_iff.mp hQ).2 u (hM₁Q huM)
    exact ⟨v, hN_eq ▸ hvN, huv⟩

private lemma exists_min_ncard_isGoodQuasiKernel {V : Type*} [Finite V] {D : Digraph V}
    (hgood : ∃ Q : Set V, IsGoodQuasiKernel D Q) :
    ∃ Q : Set V, IsGoodQuasiKernel D Q ∧
      ∀ Q' : Set V, IsGoodQuasiKernel D Q' → Q.ncard ≤ Q'.ncard := by
  cases nonempty_fintype V
  classical
  let S : Finset (Finset V) := Finset.univ.filter fun F ↦ IsGoodQuasiKernel D F
  obtain ⟨Q₀, hQ₀⟩ := hgood
  obtain ⟨F₀, hF₀⟩ := Q₀.toFinite.exists_finset_coe
  have hS : S.Nonempty := ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀ ▸ hQ₀⟩⟩
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image S Finset.card hS
  rw [Finset.mem_filter] at hF
  refine ⟨F, hF.2, fun Q' hQ' ↦ ?_⟩
  obtain ⟨F', hF'⟩ := Q'.toFinite.exists_finset_coe
  have hF'S : F' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF' ▸ hQ'⟩
  simpa [← hF', Set.ncard_coe_finset] using hmin F' hF'S

/-- Every finite digraph admitting a good quasi-kernel `Q` has a small quasi-kernel
(unconditional on `D.IsSinkFree`, which follows from `IsGoodQuasiKernel.isSinkFree`). -/
theorem IsGoodQuasiKernel.hasSmallQK {V : Type*} [Finite V] {D : Digraph V} {Q : Set V}
    (hQ : IsGoodQuasiKernel D Q) : HasSmallQK D := by
  obtain ⟨Qmin, hQmin, hmin⟩ := exists_min_ncard_isGoodQuasiKernel ⟨Q, hQ⟩
  obtain ⟨M, hM⟩ := exists_isMaximalDirectedMatching D (D.openInNeighborSet Qmin) Qmin
  have hM₁_good : IsGoodQuasiKernel D (matchingHeadSet M) :=
    isGoodQuasiKernel_matchingHeadSet hQmin hM
  have hQ_le_M₁ : Qmin.ncard ≤ (matchingHeadSet M).ncard := hmin _ hM₁_good
  have hM₁_eq_M₂ : (matchingHeadSet M).ncard = (matchingTailSet M).ncard :=
    hM.prop.ncard_head_eq_tail
  have hM₂_le_N : (matchingTailSet M).ncard ≤ (D.openInNeighborSet Qmin).ncard :=
    Set.ncard_le_ncard (matchingTailSet_subset hM.prop) (Set.toFinite _)
  have hQ_le_N : Qmin.ncard ≤ (D.openInNeighborSet Qmin).ncard :=
    hQ_le_M₁.trans (hM₁_eq_M₂.trans_le hM₂_le_N)
  have hsum : Qmin.ncard + (D.openInNeighborSet Qmin).ncard ≤ Nat.card V := by
    rw [← Set.ncard_union_eq (D.disjoint_openInNeighborSet Qmin) (Set.toFinite _)
        (Set.toFinite _),
      ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  exact ⟨Qmin, hQmin.1, by omega⟩

/-- **Theorem 1 (`T1`, `main.tex:340-345`)**: every finite sink-free digraph with a good
quasi-kernel has a small quasi-kernel (`|Q| ≤ |V(D)| / 2`). -/
theorem exists_small_quasiKernel_of_isGoodQuasiKernel {V : Type*} [Finite V] {D : Digraph V}
    (hD_sf : D.IsSinkFree) (hgood : ∃ Q : Set V, IsGoodQuasiKernel D Q) : HasSmallQK D :=
  let ⟨_, hQ⟩ := hgood
  (hasSmallQK_iff_hasSmallQuasiKernel hD_sf).mpr
    ((hasSmallQK_iff_hasSmallQuasiKernel hQ.isSinkFree).mp hQ.hasSmallQK)

/-- Real-ratio `HasSmallQuasiKernel (1 / 2)` form of Theorem 1 (`T1`). -/
theorem hasSmallQuasiKernel_of_isGoodQuasiKernel {V : Type*} [Finite V] {D : Digraph V}
    (hgood : ∃ Q : Set V, IsGoodQuasiKernel D Q) : D.HasSmallQuasiKernel (1 / 2) :=
  let ⟨_, hQ⟩ := hgood
  (hasSmallQK_iff_hasSmallQuasiKernel hQ.isSinkFree).mp hQ.hasSmallQK

/-- **Corollary 1 (`boundedkernel`, Part 1, `main.tex:349-359`)**: every kernel of a sink-free
digraph is a good quasi-kernel. -/
theorem isGoodQuasiKernel_of_isKernelSet {V : Type*} {D : Digraph V} (hD_sf : D.IsSinkFree)
    {K : Set V} (hK : D.IsKernelSet K) : IsGoodQuasiKernel D K := by
  rw [isGoodQuasiKernel_iff]
  refine ⟨hK.isQuasiKernel, fun u huK ↦ ?_⟩
  obtain ⟨v, huv⟩ := (Digraph.isSinkFree_iff.mp hD_sf) u
  have hvK : v ∉ K := fun hv ↦ hK.isIndepSet huK hv huv
  obtain ⟨w, hwK, hvw⟩ := (Digraph.isKernelSet_iff_sdiff.mp hK).2 v hvK
  exact ⟨v, Digraph.mem_openInNeighborSet_iff.mpr ⟨hvK, w, hwK, hvw⟩, huv⟩

/-- **Corollary 1 (`boundedkernel`, Part 2, `main.tex:349-359`)**, generalizing van Hulst:
every finite sink-free digraph with a kernel has a small quasi-kernel. -/
theorem exists_small_quasiKernel_of_exists_isKernelSet {V : Type*} [Finite V] {D : Digraph V}
    (hD_sf : D.IsSinkFree) (hK : ∃ K : Set V, D.IsKernelSet K) : HasSmallQK D :=
  let ⟨K, hK⟩ := hK
  exists_small_quasiKernel_of_isGoodQuasiKernel hD_sf
    ⟨K, isGoodQuasiKernel_of_isKernelSet hD_sf hK⟩

/-- Real-ratio `HasSmallQuasiKernel (1 / 2)` form of Corollary 1 (`boundedkernel`). -/
theorem hasSmallQuasiKernel_of_exists_isKernelSet {V : Type*} [Finite V] {D : Digraph V}
    (hK : ∃ K : Set V, D.IsKernelSet K) : D.HasSmallQuasiKernel (1 / 2) :=
  fun hD_sf ↦ (hasSmallQK_iff_hasSmallQuasiKernel hD_sf).mp
    (exists_small_quasiKernel_of_exists_isKernelSet hD_sf hK) hD_sf

end GoodQuasiKernelMain

/-! ### 2. Composition Lifting and `D^*` Kernel-Free Connected Family -/

section DStarAndLifting

private lemma exists_isKernelSet_of_isKernelSet_digraphComp {ι : Type*} {W : ι → Type*}
    [∀ i, Nonempty (W i)] {T : Digraph ι} (hT : T.IsLoopless) {H : ∀ i, Digraph (W i)}
    {K' : Set (Σ i : ι, W i)} (hK' : (digraphComp T H).IsKernelSet K') :
    T.IsKernelSet {i : ι | ∃ x : W i, ⟨i, x⟩ ∈ K'} := by
  rw [Digraph.isKernelSet_iff_sdiff]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rintro i ⟨x, hx⟩ j ⟨y, hy⟩ hij
    have hne : i ≠ j := hT.ne_of_adj hij
    exact hK'.isIndepSet hx hy ((digraphComp_adj_ne T H hne x y).mpr hij)
  · let x : W i := Classical.arbitrary (W i)
    have hix : ⟨i, x⟩ ∉ K' := fun h ↦ hi ⟨x, h⟩
    obtain ⟨⟨j, y⟩, hjy, hadj⟩ := (Digraph.isKernelSet_iff_sdiff.mp hK').2 ⟨i, x⟩ hix
    have hne : i ≠ j := by rintro rfl; exact hi ⟨y, hjy⟩
    exact ⟨j, ⟨y, hjy⟩, (digraphComp_adj_ne T H hne x y).mp hadj⟩

private lemma isGoodQuasiKernel_digraphComp_lift {ι : Type*} {W : ι → Type*}
    [∀ i, Nonempty (W i)] {T : Digraph ι} (hT_loop : T.IsLoopless)
    {Q : Set ι} (hQ : IsGoodQuasiKernel T Q)
    {H : ∀ i, Digraph (W i)} (Q_sub : ∀ i : ι, Set (W i))
    (hQ_sub : ∀ i ∈ Q, (H i).IsQuasiKernel (Q_sub i)) :
    IsGoodQuasiKernel (digraphComp T H) {p : Σ i, W i | p.1 ∈ Q ∧ p.2 ∈ Q_sub p.1} := by
  rw [isGoodQuasiKernel_iff, Digraph.isQuasiKernel_iff_forall]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, x⟩ ⟨hiQ, hx⟩ ⟨j, y⟩ ⟨hjQ, hy⟩ hxy
    by_cases hij : i = j
    · subst hij
      rw [digraphComp_adj_same] at hxy
      exact (hQ_sub i hiQ).isIndepSet hx hy hxy
    · rw [digraphComp_adj_ne _ _ hij] at hxy
      exact hQ.1.isIndepSet hiQ hjQ hxy
  · rintro ⟨i, x⟩
    by_cases hiQ : i ∈ Q
    · rcases (Digraph.isQuasiKernel_iff_forall.mp (hQ_sub i hiQ)).2 x with
        hx | ⟨y, hy, hxy⟩ | ⟨w, hxw, y, hy, hwy⟩
      · exact .inl ⟨hiQ, hx⟩
      · exact .inr (.inl ⟨⟨i, y⟩, ⟨hiQ, hy⟩, (digraphComp_adj_same T H i x y).mpr hxy⟩)
      · exact .inr (.inr ⟨⟨i, w⟩, (digraphComp_adj_same T H i x w).mpr hxw,
          ⟨i, y⟩, ⟨hiQ, hy⟩, (digraphComp_adj_same T H i w y).mpr hwy⟩)
    · rcases (Digraph.isQuasiKernel_iff_forall.mp hQ.1).2 i with
        hi | ⟨j, hjQ, hij⟩ | ⟨k, hik, j, hjQ, hkj⟩
      · exact (hiQ hi).elim
      · have hne : i ≠ j := fun heq ↦ hiQ (heq ▸ hjQ)
        obtain ⟨y, hy⟩ := (hQ_sub j hjQ).nonempty
        exact .inr (.inl ⟨⟨j, y⟩, ⟨hjQ, hy⟩, (digraphComp_adj_ne T H hne x y).mpr hij⟩)
      · have hik_ne : i ≠ k := hT_loop.ne_of_adj hik
        have hkj_ne : k ≠ j := hT_loop.ne_of_adj hkj
        let w : W k := Classical.arbitrary (W k)
        obtain ⟨y, hy⟩ := (hQ_sub j hjQ).nonempty
        exact .inr (.inr ⟨⟨k, w⟩, (digraphComp_adj_ne T H hik_ne x w).mpr hik,
          ⟨j, y⟩, ⟨hjQ, hy⟩, (digraphComp_adj_ne T H hkj_ne w y).mpr hkj⟩)
  · rintro ⟨i, x⟩ ⟨hiQ, _⟩
    obtain ⟨j, hjN, hij⟩ := (isGoodQuasiKernel_iff.mp hQ).2 i hiQ
    obtain ⟨hjQ, q, hqQ, hjq⟩ := Digraph.mem_openInNeighborSet_iff.mp hjN
    have hij_ne : i ≠ j := fun heq ↦ hjQ (heq ▸ hiQ)
    have hjq_ne : j ≠ q := fun heq ↦ hjQ (heq ▸ hqQ)
    let y : W j := Classical.arbitrary (W j)
    obtain ⟨z, hz⟩ := (hQ_sub q hqQ).nonempty
    refine ⟨⟨j, y⟩, Digraph.mem_openInNeighborSet_iff.mpr ⟨fun h ↦ hjQ h.1, ⟨q, z⟩,
      ⟨hqQ, hz⟩, (digraphComp_adj_ne T H hjq_ne y z).mpr hjq⟩,
      (digraphComp_adj_ne T H hij_ne x y).mpr hij⟩

/-- The underlying undirected graph of `digraphDStarFinSix` is connected. -/
theorem connected_digraphDStarFinSix : digraphDStarFinSix.toSimpleGraphInclusive.Connected := by
  let G := digraphDStarFinSix.toSimpleGraphInclusive
  have h01 : G.Adj 0 1 := ⟨by decide, .inl (by simp)⟩
  have h12 : G.Adj 1 2 := ⟨by decide, .inl (by simp)⟩
  have h24 : G.Adj 2 4 := ⟨by decide, .inl (by simp)⟩
  have h43 : G.Adj 4 3 := ⟨by decide, .inr (by simp)⟩
  have h35 : G.Adj 3 5 := ⟨by decide, .inr (by simp)⟩
  have hreach0 : ∀ v : Fin 6, G.Reachable 0 v := by
    intro v
    fin_cases v
    · exact .refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans (h24.reachable.trans h43.reachable))
    · exact h01.reachable.trans (h12.reachable.trans h24.reachable)
    · exact h01.reachable.trans (h12.reachable.trans
        (h24.reachable.trans (h43.reachable.trans h35.reachable)))
  exact SimpleGraph.Connected.mk (fun u v ↦ (hreach0 u).symm.trans (hreach0 v))

/-- `digraphDStarFinSix` has no kernel: each independent set intersecting `{0, 1, 2}` and
`{3, 4, 5}` leaves a vertex outside `K` with no out-neighbor in `K`. -/
theorem not_exists_isKernelSet_digraphDStarFinSix :
    ¬ ∃ K : Set (Fin 6), digraphDStarFinSix.IsKernelSet K := by
  rintro ⟨K, hK⟩
  have hind := hK.isIndepSet
  have hdom := (Digraph.isKernelSet_iff_sdiff.mp hK).2
  have htop : 0 ∈ K ∨ 1 ∈ K ∨ 2 ∈ K := by
    by_contra h
    push Not at h
    obtain ⟨v, hv, h0v⟩ := hdom 0 h.1
    fin_cases v <;> simp at h0v
    exact h.2.1 hv
  have hbot : 3 ∈ K ∨ 4 ∈ K ∨ 5 ∈ K := by
    by_contra h
    push Not at h
    obtain ⟨v, hv, h3v⟩ := hdom 3 h.1
    fin_cases v <;> simp at h3v
    exact h.2.1 hv
  rcases htop with h0 | h1 | h2 <;> rcases hbot with h3 | h4 | h5
  · have h1n : 1 ∉ K := fun h1 ↦ hind h0 h1 (by simp)
    have h2n : 2 ∉ K := fun h2 ↦ hind h2 h0 (by simp)
    have h4n : 4 ∉ K := fun h4 ↦ hind h3 h4 (by simp)
    obtain ⟨v, hv, h1v⟩ := hdom 1 h1n
    fin_cases v <;> simp at h1v <;> contradiction
  · have h5n : 5 ∉ K := fun h5 ↦ hind h4 h5 (by simp)
    have h3n : 3 ∉ K := fun h3 ↦ hind h3 h4 (by simp)
    have h1n : 1 ∉ K := fun h1 ↦ hind h0 h1 (by simp)
    obtain ⟨v, hv, h5v⟩ := hdom 5 h5n
    fin_cases v <;> simp at h5v <;> contradiction
  · have h1n : 1 ∉ K := fun h1 ↦ hind h0 h1 (by simp)
    have h2n : 2 ∉ K := fun h2 ↦ hind h2 h0 (by simp)
    have h4n : 4 ∉ K := fun h4 ↦ hind h4 h5 (by simp)
    obtain ⟨v, hv, h1v⟩ := hdom 1 h1n
    fin_cases v <;> simp at h1v <;> contradiction
  · have h2n : 2 ∉ K := fun h2 ↦ hind h1 h2 (by simp)
    have h0n : 0 ∉ K := fun h0 ↦ hind h0 h1 (by simp)
    have h4n : 4 ∉ K := fun h4 ↦ hind h3 h4 (by simp)
    obtain ⟨v, hv, h2v⟩ := hdom 2 h2n
    fin_cases v <;> simp at h2v <;> contradiction
  · exact hind h1 h4 (by simp)
  · exact hind h5 h1 (by simp)
  · have h0n : 0 ∉ K := fun h0 ↦ hind h2 h0 (by simp)
    have h1n : 1 ∉ K := fun h1 ↦ hind h1 h2 (by simp)
    obtain ⟨v, hv, h0v⟩ := hdom 0 h0n
    fin_cases v <;> simp at h0v
    contradiction
  · exact hind h2 h4 (by simp)
  · have h0n : 0 ∉ K := fun h0 ↦ hind h2 h0 (by simp)
    have h1n : 1 ∉ K := fun h1 ↦ hind h1 h2 (by simp)
    obtain ⟨v, hv, h0v⟩ := hdom 0 h0n
    fin_cases v <;> simp at h0v
    contradiction

/-- `{2, 5}` (corresponding to `{3, 6}` in 1-indexed `fig:D`) is a good quasi-kernel of
`digraphDStarFinSix`. -/
theorem isGoodQuasiKernel_digraphDStarFinSix : IsGoodQuasiKernel digraphDStarFinSix {2, 5} := by
  rw [isGoodQuasiKernel_iff, Digraph.isQuasiKernel_iff_forall]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u hu v hv huv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at huv
  · intro u
    fin_cases u
    · exact .inr (.inr ⟨1, by simp, 2, by simp, by simp⟩)
    · exact .inr (.inl ⟨2, by simp, by simp⟩)
    · exact .inl (by simp)
    · exact .inr (.inr ⟨4, by simp, 5, by simp, by simp⟩)
    · exact .inr (.inl ⟨5, by simp, by simp⟩)
    · exact .inl (by simp)
  · intro u hu
    rcases hu with rfl | rfl
    · exact ⟨4, Digraph.mem_openInNeighborSet_iff.mpr ⟨by simp, 5, by simp, by simp⟩, by simp⟩
    · exact ⟨1, Digraph.mem_openInNeighborSet_iff.mpr ⟨by simp, 2, by simp, by simp⟩, by simp⟩

/-- Substituting arbitrary nonempty digraphs `H i` into `digraphDStarFinSix` produces a digraph
with no kernel. -/
theorem not_exists_isKernelSet_comp_digraphDStar {W : Fin 6 → Type*} [∀ i, Nonempty (W i)]
    (H : ∀ i, Digraph (W i)) :
    ¬ ∃ K' : Set (Σ i : Fin 6, W i), (digraphComp digraphDStarFinSix H).IsKernelSet K' := by
  rintro ⟨K', hK'⟩
  exact not_exists_isKernelSet_digraphDStarFinSix
    ⟨_, exists_isKernelSet_of_isKernelSet_digraphComp isLoopless_digraphDStarFinSix hK'⟩

/-- Substituting finite loopless nonempty digraphs `H i` into `digraphDStarFinSix` produces a
digraph with a good quasi-kernel `Q₂ ∪ Q₅`. -/
theorem exists_isGoodQuasiKernel_comp_digraphDStar {W : Fin 6 → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] {H : ∀ i, Digraph (W i)}
    (hH : ∀ i, (H i).IsLoopless) :
    ∃ Q' : Set (Σ i : Fin 6, W i), IsGoodQuasiKernel (digraphComp digraphDStarFinSix H) Q' := by
  have hQ_sub : ∀ i : Fin 6, ∃ Q : Set (W i), (H i).IsQuasiKernel Q :=
    fun i ↦ (hH i).exists_isQuasiKernel
  choose Q_sub hQ_sub using hQ_sub
  exact ⟨_, isGoodQuasiKernel_digraphComp_lift isLoopless_digraphDStarFinSix
    isGoodQuasiKernel_digraphDStarFinSix Q_sub fun i _ ↦ hQ_sub i⟩

/-- **Proposition (`main.tex:406-408`)**: there are arbitrarily large finite connected loopless
digraphs without a kernel but with a good quasi-kernel. -/
theorem exists_infinite_connected_kernelFree_goodQuasiKernel :
    ∀ n : ℕ, ∃ (V : Type) (_ : Fintype V) (D : Digraph V),
      n ≤ Fintype.card V ∧ D.IsLoopless ∧ D.toSimpleGraphInclusive.Connected ∧
      (¬ ∃ K : Set V, D.IsKernelSet K) ∧ ∃ Q : Set V, IsGoodQuasiKernel D Q := by
  intro n
  let W : Fin 6 → Type := fun _ ↦ Fin (n + 1)
  let H : ∀ i : Fin 6, Digraph (W i) := fun _ ↦ (⊥ : Digraph (Fin (n + 1)))
  have hH_loop : ∀ i : Fin 6, (H i).IsLoopless := fun _ _ h ↦ h
  refine ⟨Σ i : Fin 6, W i, inferInstance, digraphComp digraphDStarFinSix H, ?_,
    isLoopless_digraphComp hH_loop,
    connected_digraphComp connected_digraphDStarFinSix H,
    not_exists_isKernelSet_comp_digraphDStar H,
    exists_isGoodQuasiKernel_comp_digraphDStar hH_loop⟩
  simp only [W, Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  omega

end DStarAndLifting

/-! ### 3. Directed `C₃` and Infinite Digraphs Without Good Quasi-Kernels -/

section NoGoodQuasiKernel

/-- The directed 3-cycle `Digraph.cycTournamentFinThree` has no good quasi-kernel. -/
theorem not_exists_isGoodQuasiKernel_cycTournamentFinThree :
    ¬ ∃ Q : Set (Fin 3), IsGoodQuasiKernel Digraph.cycTournamentFinThree Q := by
  rintro ⟨Q, hQ⟩
  obtain ⟨v, rfl⟩ := Digraph.cycTournamentFinThree_isQuasiKernel_iff.mp hQ.1
  obtain ⟨w, hwN, hvw⟩ := (isGoodQuasiKernel_iff.mp hQ).2 v rfl
  rw [Digraph.mem_openInNeighborSet_iff] at hwN
  obtain ⟨_, z, hz, hwz⟩ := hwN
  obtain rfl : v = z := hz.symm
  fin_cases v <;> fin_cases w <;> simp_all [Digraph.cycTournamentFinThree_adj]

/-- Substituting arcless nonempty digraphs into `Digraph.cycTournamentFinThree` produces a digraph
with no good quasi-kernel (`main.tex:420`). -/
theorem not_exists_isGoodQuasiKernel_comp_cycTournamentFinThree_bot
    {W : Fin 3 → Type*} [∀ i : Fin 3, Nonempty (W i)] :
    ¬ ∃ Q' : Set (Σ i : Fin 3, W i),
      IsGoodQuasiKernel
        (digraphComp Digraph.cycTournamentFinThree (fun _ ↦ (⊥ : Digraph (W _)))) Q' := by
  rintro ⟨Q', hQ'⟩
  have : Nonempty (Σ i : Fin 3, W i) := ⟨⟨0, Classical.arbitrary (W 0)⟩⟩
  obtain ⟨⟨q, x⟩, hqx⟩ := hQ'.1.nonempty
  have hfirst : ∀ {k : Fin 3} {z : W k}, ⟨k, z⟩ ∈ Q' → k = q := by
    intro k z hkz
    by_contra hne
    rcases Digraph.isTournament_cycTournamentFinThree.adj_or_adj hne with hkq | hqk
    · exact hQ'.1.isIndepSet hkz hqx ((digraphComp_adj_ne _ _ hne z x).mpr hkq)
    · exact hQ'.1.isIndepSet hqx hkz ((digraphComp_adj_ne _ _ (Ne.symm hne) x z).mpr hqk)
  obtain ⟨⟨j, y⟩, hjyN, hxj⟩ := (isGoodQuasiKernel_iff.mp hQ').2 ⟨q, x⟩ hqx
  have hqj : q ≠ j := by
    rintro rfl
    rw [digraphComp_adj_same] at hxj
    exact hxj
  have hTqj : Digraph.cycTournamentFinThree.Adj q j :=
    (digraphComp_adj_ne _ _ hqj x y).mp hxj
  obtain ⟨_, ⟨k, z⟩, hkz, hjk⟩ := Digraph.mem_openInNeighborSet_iff.mp hjyN
  obtain rfl : q = k := (hfirst hkz).symm
  have hTjq : Digraph.cycTournamentFinThree.Adj j q :=
    (digraphComp_adj_ne _ _ hqj.symm y z).mp hjk
  fin_cases q <;> fin_cases j <;> simp_all [Digraph.cycTournamentFinThree_adj]

/-- There are arbitrarily large finite loopless sink-free digraphs without a good quasi-kernel
(`main.tex:420`). -/
theorem exists_infinite_loopless_no_goodQuasiKernel :
    ∀ n : ℕ, ∃ (V : Type) (_ : Fintype V) (D : Digraph V),
      n ≤ Fintype.card V ∧ D.IsLoopless ∧ D.IsSinkFree ∧
        ¬ ∃ Q : Set V, IsGoodQuasiKernel D Q := by
  intro n
  let W : Fin 3 → Type := fun _ ↦ Fin (n + 1)
  let H : ∀ i : Fin 3, Digraph (W i) := fun _ ↦ (⊥ : Digraph (Fin (n + 1)))
  have hH_loop : ∀ i : Fin 3, (H i).IsLoopless := fun _ _ h ↦ h
  refine ⟨Σ i : Fin 3, W i, inferInstance, digraphComp Digraph.cycTournamentFinThree H, ?_,
    isLoopless_digraphComp hH_loop,
    isSinkFree_digraphComp Digraph.isTournament_cycTournamentFinThree.isLoopless
      Digraph.isSinkFree_cycTournamentFinThree H,
    not_exists_isGoodQuasiKernel_comp_cycTournamentFinThree_bot⟩
  simp only [W, Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  omega

end NoGoodQuasiKernel

/-! ### 4. Composition Proposition (`composition1`, `main.tex:422-428`) -/

section CompositionProp

/-- **Proposition (`composition1`, `main.tex:422-428`, good quasi-kernel part)**: if `T` is a
finite loopless digraph on at least two vertices with a good quasi-kernel and `H i` are finite
loopless nonempty digraphs, then `digraphComp T H` has a good quasi-kernel. -/
theorem exists_isGoodQuasiKernel_digraphComp {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] {T : Digraph ι} (hT_loop : T.IsLoopless)
    (_hm : 2 ≤ Nat.card ι) (hT_good : ∃ Q : Set ι, IsGoodQuasiKernel T Q)
    {H : ∀ i, Digraph (W i)} (hH : ∀ i, (H i).IsLoopless) :
    ∃ Q' : Set (Σ i, W i), IsGoodQuasiKernel (digraphComp T H) Q' := by
  obtain ⟨Q, hQ⟩ := hT_good
  classical
  obtain ⟨S, hS⟩ := Q.toFinite.exists_finset_coe
  have hQ_S : IsGoodQuasiKernel T (S : Set ι) := hS ▸ hQ
  have hQ_sub : ∀ i : ι, ∃ Q_i : Set (W i), (H i).IsQuasiKernel Q_i :=
    fun i ↦ (hH i).exists_isQuasiKernel
  choose Q_sub hQ_sub using hQ_sub
  exact ⟨_, isGoodQuasiKernel_digraphComp_lift hT_loop hQ_S Q_sub fun i _ ↦ hQ_sub i⟩

/-- **Proposition (`composition1`, `main.tex:422-428`, small quasi-kernel part)**: under the same
hypotheses, `digraphComp T H` has a small quasi-kernel. -/
theorem exists_small_quasiKernel_digraphComp {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] {T : Digraph ι} (hT_loop : T.IsLoopless)
    (hm : 2 ≤ Nat.card ι) (hT_good : ∃ Q : Set ι, IsGoodQuasiKernel T Q)
    {H : ∀ i, Digraph (W i)} (hH : ∀ i, (H i).IsLoopless) :
    HasSmallQK (digraphComp T H) :=
  let ⟨_, hQ'⟩ := exists_isGoodQuasiKernel_digraphComp hT_loop hm hT_good hH
  hQ'.hasSmallQK

/-- Real-ratio `HasSmallQuasiKernel (1 / 2)` form of `composition1`. -/
theorem hasSmallQuasiKernel_digraphComp {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] {T : Digraph ι} (hT_loop : T.IsLoopless)
    (hm : 2 ≤ Nat.card ι) (hT_good : ∃ Q : Set ι, IsGoodQuasiKernel T Q)
    {H : ∀ i, Digraph (W i)} (hH : ∀ i, (H i).IsLoopless) :
    (digraphComp T H).HasSmallQuasiKernel (1 / 2) :=
  hasSmallQuasiKernel_of_isGoodQuasiKernel
    (exists_isGoodQuasiKernel_digraphComp hT_loop hm hT_good hH)

end CompositionProp

end Papers.arxiv_2207_12157

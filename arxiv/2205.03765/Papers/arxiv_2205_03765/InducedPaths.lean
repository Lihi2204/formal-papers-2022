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

public import Papers.arxiv_2205_03765.InducedDigraphs

/-!
# Induced Weighted Oriented Path Criteria

Unconditional induced-path criteria transferring symbolic-ordinary power inequality from prefix,
suffix, and interior path segments, together with the 5-vertex path obstruction from
`\label{fig.5}`.

## Main declarations

- `hasUniqueMaxStrongSubcover_of_prefix_path`, `assocSymbolicPow_ne_pow_of_prefix_path`,
  `hasUniqueMaxStrongSubcover_of_suffix_path`, `assocSymbolicPow_ne_pow_of_suffix_path`,
  `assocSymbolicPow_ne_pow_of_segment_path`,
  `assocSymbolicPow_three_ne_pow_of_induced_orientedPath_five`.

## Source correspondence

Formalizes Section 4 path transfer theorems (`\label{inducedpath}`, and `\label{fig.5}`) of
Mousumi Mandal and Dipak Kumar Pradhan,
*Properties of symbolic powers of edge ideals of weighted oriented graphs*, `arXiv:2205.03765v1`.
-/

public section

namespace Papers.arxiv_2205_03765
/-! ### 3. Induced weighted oriented paths -/

section InducedPaths

private lemma path_adj_val {N : ℕ} {D : Digraph (Fin N)}
    (hpath : D.IsOrientationOf (SimpleGraph.pathGraph N)) {u v : Fin N} (huv : D.Adj u v) :
    u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  have hadj := hpath.adj_of_adj huv; rw [SimpleGraph.pathGraph_adj] at hadj; omega

private lemma path_mem_undirectedNeighborSet {N : ℕ} {D : Digraph (Fin N)}
    (hpath : D.IsOrientationOf (SimpleGraph.pathGraph N)) {u v : Fin N}
    (h : u.val + 1 = v.val ∨ v.val + 1 = u.val) :
    v ∈ undirectedNeighborSet D u :=
  mem_undirectedNeighborSet_iff.mpr
    (hpath.adj_or_adj_of_adj (by rw [SimpleGraph.pathGraph_adj]; omega))

private lemma inducedWeight_prefix_eq {N n : ℕ} {D : Digraph (Fin N)} {w : Fin N → ℕ}
    (hD : IsWeightedOrientedGraph D w) (hpath : D.IsOrientationOf (SimpleGraph.pathGraph N))
    {u : {i : Fin N | i.val < n}} (hu : u.1.val + 1 < n) :
    inducedWeight D w {i : Fin N | i.val < n} u = w u.1 := by
  by_cases hsrc : (D.induce {i : Fin N | i.val < n}).IsSource u
  · rw [inducedWeight_of_isSource hsrc]
    symm; refine hD.weight_eq_one_of_isSource (Digraph.isSource_iff.mpr fun z hzu ↦ ?_)
    have hz_lt : z.val < n := by have := path_adj_val hpath hzu; omega
    exact hsrc.not_adj ⟨z, hz_lt⟩ (Digraph.induce_adj.mpr hzu)
  · exact inducedWeight_of_not_isSource hsrc

/-- If `(D, w)` is a weighted oriented path on `Fin N` and `2 ≤ n ≤ N` satisfies
`D.inNeighborSet ⟨n - 2, _⟩ ∩ nontrivialWeightVertices w = ∅`, then the prefix vertex set
`{i : Fin N | i.val < n}` satisfies `HasUniqueMaxStrongSubcover D w`. -/
theorem hasUniqueMaxStrongSubcover_of_prefix_path {N n : ℕ} (hn₂ : 2 ≤ n) (hnN : n ≤ N)
    {D : Digraph (Fin N)} {w : Fin N → ℕ} (hD : IsWeightedOrientedGraph D w)
    (hpath : D.IsOrientationOf (SimpleGraph.pathGraph N))
    (hin : D.inNeighborSet ⟨n - 2, by omega⟩ ∩ nontrivialWeightVertices w = ∅) :
    HasUniqueMaxStrongSubcover D w {i : Fin N | i.val < n} := by
  let T : Set (Fin N) := {i : Fin N | i.val < n}
  let D' := D.induce T; let w' := inducedWeight D w T
  let p : Fin N := ⟨n - 2, by omega⟩; let q : Fin N := ⟨n - 1, by omega⟩
  let p' : T := ⟨p, by change n - 2 < n; omega⟩; let q' : T := ⟨q, by change n - 1 < n; omega⟩
  have hp_val : p'.1.val = n - 2 := rfl; have hq_val : q'.1.val = n - 1 := rfl
  have hpq_N' : p' ∈ undirectedNeighborSet D' q' := by
    rcases mem_undirectedNeighborSet_iff.mp
      (path_mem_undirectedNeighborSet hpath (u := p) (v := q)
        (.inl (by dsimp [p, q]; omega))) with h | h
    exacts [mem_undirectedNeighborSet_iff.mpr (.inr (Digraph.induce_adj.mpr h)),
      mem_undirectedNeighborSet_iff.mpr (.inl (Digraph.induce_adj.mpr h))]
  rw [hasUniqueMaxStrongSubcover_iff]; intro C hCmax
  have hC := hCmax.isStrongVertexCover
  have hp_not_L3 : p ∉ coverL3 D C := fun hp₃ ↦ by
    obtain ⟨y, ⟨⟨hyp, hwy⟩, _⟩⟩ := isSVCSupported_iff_nonempty.mp (hC.isSVCSupported hp₃)
    exact Set.notMem_empty y (hin ▸ ⟨hyp, hwy⟩)
  let C₁ : Set T := Subtype.val ⁻¹' C
  have hC₁vc : IsVertexCover D' C₁ := hC.isVertexCover.induce T
  by_cases hbad : q' ∈ coverL3 D' C₁ ∧ ¬ IsSVCSupported D' w' C₁ q'
  · rcases hbad with ⟨hq'₃, hq'_nosvc⟩
    have hqC : q ∈ C := coverL3_subset D' C₁ hq'₃
    have hpC : p ∈ C := (coverL3_eq D' C₁ ▸ hq'₃).2 hpq_N'
    obtain ⟨r, hrNp, hrC⟩ := Set.not_subset.mp fun hNp ↦ hp_not_L3 (coverL3_eq D C ▸ ⟨hpC, hNp⟩)
    have hr_val : r.val + 1 = n - 2 := by
      have hadj : p.val + 1 = r.val ∨ r.val + 1 = p.val :=
        (mem_undirectedNeighborSet_iff.mp hrNp).elim (path_adj_val hpath)
          fun hrp ↦ (path_adj_val hpath hrp).symm
      exact hadj.resolve_left fun hpr ↦
        hrC ((Fin.ext (by dsimp [p, q] at hpr ⊢; omega) : r = q) ▸ hqC)
    let r' : T := ⟨r, by change r.val < n; omega⟩
    have hr'p' : p' ∈ undirectedNeighborSet D' r' :=
      (mem_undirectedNeighborSet_iff.mp hrNp).elim
        (fun hpr ↦ mem_undirectedNeighborSet_iff.mpr (.inr (Digraph.induce_adj.mpr hpr)))
        (fun hrp ↦ mem_undirectedNeighborSet_iff.mpr (.inl (Digraph.induce_adj.mpr hrp)))
    let C₂ : Set T := C₁ \ {q'}
    have hC₂str : IsStrongVertexCover D' w' C₂ := isStrongVertexCover_iff.mpr
      ⟨hC₁vc.sdiff_singleton_of_mem_coverL3 (hD.induce T).isLoopless hq'₃, fun u hu₃ ↦ by
        have huC₂ := coverL3_subset D' C₂ hu₃
        have hu_ne_p' : u ≠ p' := fun hup ↦ by
          subst hup
          have hq'_in : q' ∈ undirectedNeighborSet D' p' :=
            (mem_undirectedNeighborSet_iff.mp hpq_N').elim
              (fun hqp ↦ mem_undirectedNeighborSet_iff.mpr (.inr hqp))
              (fun hpq ↦ mem_undirectedNeighborSet_iff.mpr (.inl hpq))
          exact ((coverL3_eq D' C₂ ▸ hu₃).2 hq'_in).2 rfl
        have hu_lt : u.1.val + 3 < n := by
          have hlt : u.1.val < n := u.2
          have h1 : u.1.val ≠ n - 1 := fun h ↦ huC₂.2 (Subtype.ext (Fin.ext (hq_val ▸ h)))
          have h2 : u.1.val ≠ n - 2 := fun h ↦ hu_ne_p' (Subtype.ext (Fin.ext (hp_val ▸ h)))
          have h3 : u.1.val + 1 ≠ n - 2 := fun h ↦
            hrC ((Fin.ext (by omega) : u.1 = r) ▸ (huC₂.1 : u.1 ∈ C))
          omega
        have hu₃_D : u.1 ∈ coverL3 D C := mem_coverL3_iff.mpr
          ⟨huC₂.1, fun z huz ↦ ((mem_coverL3_iff.mp hu₃).2.1
              ⟨z, by change z.val < n; have := path_adj_val hpath huz; omega⟩
              (Digraph.induce_adj.mpr huz)).1,
            fun z hzu ↦ ((mem_coverL3_iff.mp hu₃).2.2
              ⟨z, by change z.val < n; have := path_adj_val hpath hzu; omega⟩
              (Digraph.induce_adj.mpr hzu)).1⟩
        obtain ⟨y, hyu, hy23, hwy⟩ := isSVCSupported_iff.mp (hC.isSVCSupported hu₃_D)
        have hy_lt2 : y.val + 2 < n := by have := path_adj_val hpath hyu; omega
        let y' : T := ⟨y, by change y.val < n; omega⟩
        have hy'_val : y'.1.val = y.val := rfl
        have hw'y' : w' y' = w y :=
          inducedWeight_prefix_eq hD hpath (by change y.val + 1 < n; omega)
        rw [coverL2_union_coverL3_eq] at hy23
        refine isSVCSupported_iff.mpr ⟨y', Digraph.induce_adj.mpr hyu, ?_, by rwa [hw'y']⟩
        rw [coverL2_union_coverL3_eq]
        refine ⟨⟨hy23.1, fun h ↦ by have := congrArg (fun x : T ↦ x.1.val) h; omega⟩,
          fun hy'L1 ↦ ?_⟩
        obtain ⟨_, z', hy'z', hz'C₂⟩ := mem_coverL1_iff.mp hy'L1
        have hyz := Digraph.induce_adj.mp hy'z'
        exact hz'C₂ ⟨by_contra fun hz ↦ hy23.2 (mem_coverL1_iff.mpr ⟨hy23.1, z'.1, hyz, hz⟩),
          fun h ↦ by
            have := congrArg (fun x : T ↦ x.1.val) h; have := path_adj_val hpath hyz; omega⟩⟩
    refine ⟨C₂, Set.sdiff_subset, hC₂str, fun C' hC' hC'sub z hz ↦ ⟨hC'sub hz, ?_⟩⟩
    rintro rfl
    have hr'_not : r' ∉ C' := fun hr' ↦ hrC (hC'sub hr')
    have hp'_in : p' ∈ C' := (mem_undirectedNeighborSet_iff.mp hr'p').elim
      (fun hrp ↦ (hC'.isVertexCover.mem_or_mem hrp).resolve_left hr'_not)
      (fun hpr ↦ (hC'.isVertexCover.mem_or_mem hpr).resolve_right hr'_not)
    have hq'_nb : ∀ z : T, z.1.val + 1 = q.val ∨ q.val + 1 = z.1.val → z ∈ C' := fun z hadj ↦
      (Subtype.ext (Fin.ext (by
      have hzlt : z.1.val < n := z.2; dsimp [p, q] at hadj ⊢; omega)) : z = p') ▸ hp'_in
    have hq'_L3 : q' ∈ coverL3 D' C' := mem_coverL3_iff.mpr ⟨hz,
      fun z hqz ↦ hq'_nb z (path_adj_val hpath (Digraph.induce_adj.mp hqz)).symm,
      fun z hzq ↦ hq'_nb z (path_adj_val hpath (Digraph.induce_adj.mp hzq))⟩
    exact hq'_nosvc (IsSVCSupported.mono_cover hC'sub hq'_L3 (hC'.isSVCSupported hq'_L3)).2
  · refine ⟨C₁, Set.Subset.rfl, isStrongVertexCover_iff.mpr ⟨hC₁vc, fun u hu₃ ↦ ?_⟩,
      fun _ _ hsub ↦ hsub⟩
    by_cases huq : u = q'
    · subst huq; exact by_contra fun hnot ↦ hbad ⟨hu₃, hnot⟩
    · have hu_lt1 : u.1.val + 1 < n := by
        have : u.1.val < n := u.2
        have : u.1.val ≠ n - 1 := fun h ↦ huq (Subtype.ext (Fin.ext (hq_val ▸ h))); omega
      have hu₃_D : u.1 ∈ coverL3 D C := mem_coverL3_iff.mpr
        ⟨coverL3_subset D' C₁ hu₃, fun z huz ↦ (mem_coverL3_iff.mp hu₃).2.1
            ⟨z, by change z.val < n; have := path_adj_val hpath huz; omega⟩
            (Digraph.induce_adj.mpr huz),
          fun z hzu ↦ (mem_coverL3_iff.mp hu₃).2.2
            ⟨z, by change z.val < n; have := path_adj_val hpath hzu; omega⟩
            (Digraph.induce_adj.mpr hzu)⟩
      have hu_lt2 : u.1.val + 2 < n := by
        have : u.1.val ≠ n - 2 := fun h ↦ hp_not_L3 ((Fin.ext (hp_val ▸ h) : u.1 = p) ▸ hu₃_D)
        omega
      obtain ⟨y, hyu, hy23, hwy⟩ := isSVCSupported_iff.mp (hC.isSVCSupported hu₃_D)
      have hy_lt1 : y.val + 1 < n := by have := path_adj_val hpath hyu; omega
      let y' : T := ⟨y, by change y.val < n; omega⟩
      have hw'y' : w' y' = w y := inducedWeight_prefix_eq hD hpath hy_lt1
      rw [coverL2_union_coverL3_eq] at hy23
      refine isSVCSupported_iff.mpr ⟨y', Digraph.induce_adj.mpr hyu, ?_, by
        change 2 ≤ w' y'; rwa [hw'y']⟩
      rw [coverL2_union_coverL3_eq]
      exact ⟨hy23.1, fun hy'L1 ↦ by
        obtain ⟨_, z', hy'z', hz'C₁⟩ := mem_coverL1_iff.mp hy'L1
        exact hy23.2 (mem_coverL1_iff.mpr ⟨hy23.1, z'.1, Digraph.induce_adj.mp hy'z', hz'C₁⟩)⟩

/-- On a weighted oriented path `(D, w)` on `Fin N`, if `2 ≤ n ≤ N` and
`D.inNeighborSet ⟨n - 2, _⟩ ∩ nontrivialWeightVertices w = ∅`, then symbolic-ordinary power
inequality at `s` lifts from the induced prefix path on `{i : Fin N | i.val < n}` to `D`. -/
theorem assocSymbolicPow_ne_pow_of_prefix_path (R : Type*) [CommRing R] [IsDomain R]
    {N n : ℕ} (hn₂ : 2 ≤ n) (hnN : n ≤ N) {D : Digraph (Fin N)} {w : Fin N → ℕ}
    (hD : IsWeightedOrientedGraph D w) (hpath : D.IsOrientationOf (SimpleGraph.pathGraph N))
    (hin : D.inNeighborSet ⟨n - 2, by omega⟩ ∩ nontrivialWeightVertices w = ∅) {s : ℕ}
    (hne : assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal R (D.induce {i : Fin N | i.val < n})
          (inducedWeight D w {i : Fin N | i.val < n})) s ≠
      MvPolynomial.weightedEdgeIdeal R (D.induce {i : Fin N | i.val < n})
        (inducedWeight D w {i : Fin N | i.val < n}) ^ s) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) s ≠
      MvPolynomial.weightedEdgeIdeal R D w ^ s :=
  assocSymbolicPow_ne_pow_of_induce R hD
    (hasUniqueMaxStrongSubcover_of_prefix_path hn₂ hnN hD hpath hin) hne

private lemma isStrongVertexCover_preimage_iso {V₁ V₂ : Type*} {D₁ : Digraph V₁}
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

private lemma isMaximalStrongVertexCover_preimage_iso {V₁ V₂ : Type*} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} (φ : D₁.Iso D₂) {w₁ : V₁ → ℕ} {w₂ : V₂ → ℕ}
    (hw : ∀ u : V₁, w₁ u = w₂ (φ u)) {C : Set V₂} :
    IsMaximalStrongVertexCover D₁ w₁ (φ ⁻¹' C) ↔ IsMaximalStrongVertexCover D₂ w₂ C := by
  refine ⟨fun h ↦ isMaximalStrongVertexCover_iff.mpr ⟨(isStrongVertexCover_preimage_iso φ hw).mp
      h.isStrongVertexCover, fun C' hC' hsub x hx ↦ ?_⟩,
    fun h ↦ isMaximalStrongVertexCover_iff.mpr ⟨(isStrongVertexCover_preimage_iso φ hw).mpr
      h.isStrongVertexCover, fun C' hC' hsub u hu ↦ ?_⟩⟩
  · simpa using h.subset_of_subset ((isStrongVertexCover_preimage_iso φ hw).mpr hC')
      (fun u hu ↦ hsub hu) (a := φ.symm x) (by simpa using hx)
  · have hpre : φ ⁻¹' (φ.symm ⁻¹' C') = C' := by ext z; simp
    exact h.subset_of_subset ((isStrongVertexCover_preimage_iso φ hw).mp (hpre.symm ▸ hC'))
      (fun y hy ↦ by simpa using hsub (a := φ.symm y) (by simpa using hy)) (by simpa using hu)

/-- If `(D, w)` is a weighted oriented path on `Fin N` and `k + 2 ≤ N` satisfies
`D.inNeighborSet ⟨k + 1, _⟩ ∩ nontrivialWeightVertices w = ∅`, then the suffix vertex set
`{i : Fin N | k ≤ i.val}` satisfies `HasUniqueMaxStrongSubcover D w`. -/
theorem hasUniqueMaxStrongSubcover_of_suffix_path {N k : ℕ} (hk : k + 2 ≤ N)
    {D : Digraph (Fin N)} {w : Fin N → ℕ} (hD : IsWeightedOrientedGraph D w)
    (hpath : D.IsOrientationOf (SimpleGraph.pathGraph N))
    (hin : D.inNeighborSet ⟨k + 1, by omega⟩ ∩ nontrivialWeightVertices w = ∅) :
    HasUniqueMaxStrongSubcover D w {i : Fin N | k ≤ i.val} := by
  let e : Fin N ≃ Fin N := Fin.revPerm
  let Dr : Digraph (Fin N) := ⟨fun u v ↦ D.Adj (e u) (e v)⟩
  let wr : Fin N → ℕ := fun u ↦ w (e u)
  let φ : Dr.Iso D := { toEquiv := e, map_rel_iff' := .rfl }
  have hDr : IsWeightedOrientedGraph Dr wr := isWeightedOrientedGraph_iff.mpr
    ⟨Digraph.isOriented_iff.mpr fun u v huv hvu ↦ hD.isOriented huv hvu,
      fun v ↦ hD.one_le_weight (e v), fun v hv ↦ hD.weight_eq_one_of_isSource
        (Digraph.isSource_iff.mpr fun z hzv ↦
          hv.not_adj (e.symm z) (by change D.Adj (e (e.symm z)) (e v); simpa using hzv))⟩
  have hpath_r : Dr.IsOrientationOf (SimpleGraph.pathGraph N) := by
    rw [Digraph.isOrientationOf_iff]; refine ⟨hDr.isOriented, ?_⟩; ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨fun heq ↦ by subst heq; omega, ?_⟩⟩
    · have hv := h.elim (path_adj_val hpath) fun hvu ↦ (path_adj_val hpath hvu).symm
      simp only [e, Fin.revPerm_apply, Fin.val_rev] at hv; have := u.isLt; have := v.isLt; omega
    · exact hpath.adj_or_adj_of_adj (by
        rw [SimpleGraph.pathGraph_adj]; simp only [e, Fin.revPerm_apply, Fin.val_rev]
        have := u.isLt; have := v.isLt; omega)
  have hin_r : Dr.inNeighborSet ⟨N - k - 2, by omega⟩ ∩ nontrivialWeightVertices wr = ∅ := by
    ext u; simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff,
      mem_nontrivialWeightVertices_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hadj hwu
    have heq : e ⟨N - k - 2, by omega⟩ = ⟨k + 1, by omega⟩ :=
      Fin.ext (by simp [e, Fin.revPerm_apply, Fin.val_rev]; omega)
    have hmem : e u ∈ D.inNeighborSet ⟨k + 1, by omega⟩ ∩ nontrivialWeightVertices w :=
      ⟨Digraph.mem_inNeighborSet_iff.mpr (heq ▸ hadj), mem_nontrivialWeightVertices_iff.mpr hwu⟩
    rw [hin] at hmem; exact hmem
  have huniq_r := hasUniqueMaxStrongSubcover_of_prefix_path (n := N - k) (by omega) (by omega)
    hDr hpath_r hin_r
  let S : Set (Fin N) := {i : Fin N | k ≤ i.val}
  let Sr : Set (Fin N) := {j : Fin N | j.val < N - k}
  let ψ : (Dr.induce Sr).Iso (D.induce S) :=
    { toFun := fun u ↦ ⟨e u.1, by
        have : u.1.val < N - k := u.2; change k ≤ (e u.1).val
        simp [e, Fin.revPerm_apply, Fin.val_rev]; omega⟩
      invFun := fun v ↦ ⟨e v.1, by
        have : k ≤ v.1.val := v.2; change (e v.1).val < N - k
        simp [e, Fin.revPerm_apply, Fin.val_rev]; have := v.1.isLt; omega⟩
      left_inv := fun u ↦ Subtype.ext (e.left_inv u.1)
      right_inv := fun v ↦ Subtype.ext (e.left_inv v.1)
      map_rel_iff' := by intro a b; simp only [Digraph.induce_adj]; rfl }
  have hwψ : ∀ u : Sr, inducedWeight Dr wr Sr u = inducedWeight D w S (ψ u) := fun u ↦ by
    by_cases hs : (D.induce S).IsSource (ψ u)
    · rw [inducedWeight_of_isSource ((Digraph.Iso.isSource_iff ψ).mp hs),
        inducedWeight_of_isSource hs]
    · rw [inducedWeight_of_not_isSource (mt (Digraph.Iso.isSource_iff ψ).mpr hs),
        inducedWeight_of_not_isSource hs]; rfl
  rw [hasUniqueMaxStrongSubcover_iff]; intro C hC
  obtain ⟨C₀r, hC₀r_sub, hC₀r_str, hC₀r_max⟩ :=
    hasUniqueMaxStrongSubcover_iff.mp huniq_r
      ((isMaximalStrongVertexCover_preimage_iso φ (fun _ ↦ rfl)).mpr hC)
  refine ⟨ψ.symm ⁻¹' C₀r, fun v hv ↦ by
      have hmem := hC₀r_sub hv; simpa [φ, ψ, e] using hmem,
    (isStrongVertexCover_preimage_iso ψ.symm
      (fun v ↦ by simpa using (hwψ (ψ.symm v)).symm)).mpr hC₀r_str,
    fun C₁ hC₁ hC₁sub v hv ↦ hC₀r_max ((isStrongVertexCover_preimage_iso ψ hwψ).mpr hC₁)
      (fun u hu ↦ hC₁sub hu) (a := ψ.symm v) (by simpa using hv)⟩

/-- On a weighted oriented path `(D, w)` on `Fin N`, if `k + 2 ≤ N` and
`D.inNeighborSet ⟨k + 1, _⟩ ∩ nontrivialWeightVertices w = ∅`, then symbolic-ordinary power
inequality at `s` lifts from the induced suffix path on `{i : Fin N | k ≤ i.val}` to `D`. -/
theorem assocSymbolicPow_ne_pow_of_suffix_path (R : Type*) [CommRing R] [IsDomain R]
    {N k : ℕ} (hk : k + 2 ≤ N) {D : Digraph (Fin N)} {w : Fin N → ℕ}
    (hD : IsWeightedOrientedGraph D w) (hpath : D.IsOrientationOf (SimpleGraph.pathGraph N))
    (hin : D.inNeighborSet ⟨k + 1, by omega⟩ ∩ nontrivialWeightVertices w = ∅) {s : ℕ}
    (hne : assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal R (D.induce {i : Fin N | k ≤ i.val})
          (inducedWeight D w {i : Fin N | k ≤ i.val})) s ≠
      MvPolynomial.weightedEdgeIdeal R (D.induce {i : Fin N | k ≤ i.val})
        (inducedWeight D w {i : Fin N | k ≤ i.val}) ^ s) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) s ≠
      MvPolynomial.weightedEdgeIdeal R D w ^ s :=
  assocSymbolicPow_ne_pow_of_induce R hD
    (hasUniqueMaxStrongSubcover_of_suffix_path hk hD hpath hin) hne

private lemma map_rename_weightedEdgeIdeal_pow_le_of_iso {V₁ V₂ : Type*}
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

private lemma map_rename_assocSymbolicPow_le_of_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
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
      ((isStrongVertexCover_preimage_iso φ hw).mpr hC')
      (iInf_le _ fun u hu ↦ hsub hu))).trans (hmap_irr C')
  rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD₁ s,
    assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD₂ s]
  refine le_iInf₂ fun C hC ↦ ?_
  have hC₁ := (isMaximalStrongVertexCover_preimage_iso φ hw).mpr hC
  exact (Ideal.map_mono (iInf₂_le (φ ⁻¹' C) hC₁)).trans
    ((Ideal.map_pow _ _ s).trans_le (Ideal.pow_right_mono (hmap_sub C) s))

private lemma assocSymbolicPow_eq_pow_iff_of_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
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
  · have hg' := map_rename_assocSymbolicPow_le_of_iso R φ.symm hD₂ hD₁ hw_symm s
      (Ideal.mem_map_of_mem _ hg)
    rw [heq] at hg'
    simpa [MvPolynomial.rename_rename] using
      map_rename_weightedEdgeIdeal_pow_le_of_iso R φ hw s (Ideal.mem_map_of_mem _ hg')
  · have hf' := map_rename_assocSymbolicPow_le_of_iso R φ hD₁ hD₂ hw s
      (Ideal.mem_map_of_mem _ hf)
    rw [heq] at hf'
    simpa [MvPolynomial.rename_rename] using
      map_rename_weightedEdgeIdeal_pow_le_of_iso R φ.symm hw_symm s (Ideal.mem_map_of_mem _ hf')

/-- On a weighted oriented path `(D, w)` on `Fin N`, if `2 ≤ m`, `k + m ≤ N`,
`D.inNeighborSet ⟨k + 1, _⟩ ∩ nontrivialWeightVertices w = ∅`, and
`D.inNeighborSet ⟨k + m - 2, _⟩ ∩ nontrivialWeightVertices w = ∅`, then symbolic-ordinary power
inequality at `s` lifts from the induced interior path segment
`{i : Fin N | k ≤ i.val ∧ i.val < k + m}` to `D`. -/
theorem assocSymbolicPow_ne_pow_of_segment_path (R : Type*) [CommRing R] [IsDomain R]
    {N k m : ℕ} (hm : 2 ≤ m) (hkm : k + m ≤ N) {D : Digraph (Fin N)} {w : Fin N → ℕ}
    (hD : IsWeightedOrientedGraph D w) (hpath : D.IsOrientationOf (SimpleGraph.pathGraph N))
    (hin_left : D.inNeighborSet ⟨k + 1, by omega⟩ ∩ nontrivialWeightVertices w = ∅)
    (hin_right : D.inNeighborSet ⟨k + m - 2, by omega⟩ ∩ nontrivialWeightVertices w = ∅) {s : ℕ}
    (hne : assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal R
          (D.induce {i : Fin N | k ≤ i.val ∧ i.val < k + m})
          (inducedWeight D w {i : Fin N | k ≤ i.val ∧ i.val < k + m})) s ≠
      MvPolynomial.weightedEdgeIdeal R
        (D.induce {i : Fin N | k ≤ i.val ∧ i.val < k + m})
        (inducedWeight D w {i : Fin N | k ≤ i.val ∧ i.val < k + m}) ^ s) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) s ≠
      MvPolynomial.weightedEdgeIdeal R D w ^ s := by
  let T₁ : Set (Fin N) := {i : Fin N | i.val < k + m}
  let e₁ : Fin (k + m) ≃ T₁ :=
    { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, i.isLt⟩, invFun := fun u ↦ ⟨u.1.val, u.2⟩
      left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  let D₁ : Digraph (Fin (k + m)) := ⟨fun i j ↦ (D.induce T₁).Adj (e₁ i) (e₁ j)⟩
  let w₁ : Fin (k + m) → ℕ := fun i ↦ inducedWeight D w T₁ (e₁ i)
  let φ₁ : D₁.Iso (D.induce T₁) := { toEquiv := e₁, map_rel_iff' := .rfl }
  have hD₁ : IsWeightedOrientedGraph D₁ w₁ := isWeightedOrientedGraph_iff.mpr
    ⟨(Digraph.Iso.isOriented_iff φ₁).mpr (hD.induce T₁).isOriented,
      fun i ↦ (hD.induce T₁).one_le_weight (e₁ i),
      fun i hi ↦ (hD.induce T₁).weight_eq_one_of_isSource ((Digraph.Iso.isSource_iff φ₁).mpr hi)⟩
  have hpath₁ : D₁.IsOrientationOf (SimpleGraph.pathGraph (k + m)) := by
    rw [Digraph.isOrientationOf_iff]; refine ⟨hD₁.isOriented, ?_⟩; ext i j
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ path_adj_val hpath (Digraph.induce_adj.mp h'))
        (fun h' ↦ (path_adj_val hpath (Digraph.induce_adj.mp h')).symm),
      fun h ↦ ⟨fun heq ↦ by subst heq; omega, (hpath.adj_or_adj_of_adj
        (by rw [SimpleGraph.pathGraph_adj]; exact h)).imp
          Digraph.induce_adj.mpr Digraph.induce_adj.mpr⟩⟩
  have hin₁ : D₁.inNeighborSet ⟨k + 1, by omega⟩ ∩ nontrivialWeightVertices w₁ = ∅ := by
    ext i; simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff,
      mem_nontrivialWeightVertices_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hadj hwi
    have hnot_src : ¬ (D.induce T₁).IsSource (e₁ i) := fun hs ↦ by
      have : w₁ i = 1 := inducedWeight_of_isSource hs; omega
    have hwi_eq : w₁ i = w ⟨i.val, by omega⟩ := inducedWeight_of_not_isSource hnot_src
    have hmem : (⟨i.val, by omega⟩ : Fin N) ∈
        D.inNeighborSet ⟨k + 1, by omega⟩ ∩ nontrivialWeightVertices w :=
      ⟨Digraph.mem_inNeighborSet_iff.mpr (Digraph.induce_adj.mp hadj),
        mem_nontrivialWeightVertices_iff.mpr (hwi_eq ▸ hwi)⟩
    rw [hin_left] at hmem; exact hmem
  let S : Set (Fin N) := {i : Fin N | k ≤ i.val ∧ i.val < k + m}
  let S₁ : Set (Fin (k + m)) := {i : Fin (k + m) | k ≤ i.val}
  let ψ : (D₁.induce S₁).Iso (D.induce S) :=
    { toFun := fun u ↦ ⟨⟨u.1.val, by omega⟩, ⟨u.2, u.1.isLt⟩⟩
      invFun := fun v ↦ ⟨⟨v.1.val, v.2.2⟩, v.2.1⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      map_rel_iff' := by
        intro a b; rw [Digraph.induce_adj, Digraph.induce_adj]
        dsimp [D₁, e₁]; rw [Digraph.induce_adj] }
  have hwψ : ∀ u : S₁, inducedWeight D₁ w₁ S₁ u = inducedWeight D w S (ψ u) := fun u ↦ by
    by_cases hs : (D.induce S).IsSource (ψ u)
    · rw [inducedWeight_of_isSource ((Digraph.Iso.isSource_iff ψ).mp hs),
        inducedWeight_of_isSource hs]
    · have hs₁ : ¬ (D₁.induce S₁).IsSource u := mt (Digraph.Iso.isSource_iff ψ).mpr hs
      rw [inducedWeight_of_not_isSource hs₁, inducedWeight_of_not_isSource hs]
      exact inducedWeight_of_not_isSource fun hsrc ↦ hs₁
        (Digraph.isSource_iff.mpr fun z hzu ↦ hsrc.not_adj (e₁ z.1) (Digraph.induce_adj.mp hzu))
  have hne_D₁ := assocSymbolicPow_ne_pow_of_suffix_path R (N := k + m) (k := k) (by omega)
    hD₁ hpath₁ hin₁
    (mt (assocSymbolicPow_eq_pow_iff_of_iso R ψ (hD₁.induce S₁) (hD.induce S) hwψ s).mp hne)
  exact assocSymbolicPow_ne_pow_of_prefix_path R (by omega) hkm hD hpath hin_right
    (mt (assocSymbolicPow_eq_pow_iff_of_iso R φ₁ hD₁ (hD.induce T₁) (fun _ ↦ rfl) s).mpr hne_D₁)

/-- Any weighted oriented path `(D, w)` on `Fin N` containing at `k, …, k + 4` (`k + 5 ≤ N`) an
induced naturally oriented 5-vertex path `x₁ → x₂ → x₃ → x₄ → x₅` with `w(x₁) = 1`, `2 ≤ w(x₂)`,
and `w(x₃) = 1` satisfies `assocSymbolicPow (weightedEdgeIdeal R D w) 3 ≠ weightedEdgeIdeal R D w ^
3` (unifying the prefix, suffix, and two-sided path families built around this 5-vertex path). -/
theorem assocSymbolicPow_three_ne_pow_of_induced_orientedPath_five (R : Type*) [CommRing R]
    [IsDomain R] {N k : ℕ} (hk : k + 5 ≤ N) {D : Digraph (Fin N)} {w : Fin N → ℕ}
    (hD : IsWeightedOrientedGraph D w) (hpath : D.IsOrientationOf (SimpleGraph.pathGraph N))
    (h₀₁ : D.Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩)
    (h₁₂ : D.Adj ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩)
    (h₂₃ : D.Adj ⟨k + 2, by omega⟩ ⟨k + 3, by omega⟩)
    (h₃₄ : D.Adj ⟨k + 3, by omega⟩ ⟨k + 4, by omega⟩)
    (hw₀ : w ⟨k, by omega⟩ = 1) (hw₁ : 2 ≤ w ⟨k + 1, by omega⟩) (hw₂ : w ⟨k + 2, by omega⟩ = 1) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) 3 ≠
      MvPolynomial.weightedEdgeIdeal R D w ^ 3 := by
  let S : Set (Fin N) := {i : Fin N | k ≤ i.val ∧ i.val < k + 5}
  have hpred : ∀ {z u : Fin N}, k ≤ u.val → u.val < k + 5 →
      (u.val < k + 4 ∨ z.val < k + 5) → D.Adj z u → z.val + 1 = u.val := by
    intro z u huk hu5 hbd hzu
    refine (path_adj_val hpath hzu).resolve_right fun huz ↦ ?_
    have hcases : u.val = k ∨ u.val = k + 1 ∨ u.val = k + 2 ∨ u.val = k + 3 ∨ u.val = k + 4 := by
      omega
    rcases hcases with hu | hu | hu | hu | hu
    · exact hD.isOriented h₀₁ (by convert hzu using 1 <;> exact Fin.ext (by dsimp; omega))
    · exact hD.isOriented h₁₂ (by convert hzu using 1 <;> exact Fin.ext (by dsimp; omega))
    · exact hD.isOriented h₂₃ (by convert hzu using 1 <;> exact Fin.ext (by dsimp; omega))
    · exact hD.isOriented h₃₄ (by convert hzu using 1 <;> exact Fin.ext (by dsimp; omega))
    · omega
  have hin_left : D.inNeighborSet ⟨k + 1, by omega⟩ ∩ nontrivialWeightVertices w = ∅ := by
    ext z; simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff,
      mem_nontrivialWeightVertices_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz hwz
    have hzv := hpred (by dsimp; omega) (by dsimp; omega) (.inl (by dsimp; omega)) hz
    rw [(Fin.ext (by dsimp at hzv ⊢; omega) : z = ⟨k, by omega⟩), hw₀] at hwz; omega
  have hin_right : D.inNeighborSet ⟨k + 5 - 2, by omega⟩ ∩ nontrivialWeightVertices w = ∅ := by
    ext z; simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff,
      mem_nontrivialWeightVertices_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz hwz
    have hzv := hpred (by dsimp; omega) (by dsimp; omega) (.inl (by dsimp; omega)) hz
    rw [(Fin.ext (by dsimp at hzv ⊢; omega) : z = ⟨k + 2, by omega⟩), hw₂] at hwz; omega
  refine assocSymbolicPow_ne_pow_of_segment_path R (by omega) hk hD hpath hin_left hin_right ?_
  let v₀ : S := ⟨⟨k, by omega⟩, by simp [S]⟩; let v₁ : S := ⟨⟨k + 1, by omega⟩, by simp [S]⟩
  let v₂ : S := ⟨⟨k + 2, by omega⟩, by simp [S]⟩; let v₃ : S := ⟨⟨k + 3, by omega⟩, by simp [S]⟩
  have hv₀₁ : (D.induce S).Adj v₀ v₁ := Digraph.induce_adj.mpr h₀₁
  have hv₁₂ : (D.induce S).Adj v₁ v₂ := Digraph.induce_adj.mpr h₁₂
  have hv₂₃ : (D.induce S).Adj v₂ v₃ := Digraph.induce_adj.mpr h₂₃
  refine assocSymbolicPow_three_ne_pow_of_induced_path_three R (hD.induce S)
    (fun u x hx y hy ↦ Subtype.ext (Fin.ext (by
      have h1 := hpred u.2.1 u.2.2 (.inr x.2.2)
        (Digraph.induce_adj.mp (Digraph.mem_inNeighborSet_iff.mp hx))
      have h2 := hpred u.2.1 u.2.2 (.inr y.2.2)
        (Digraph.induce_adj.mp (Digraph.mem_inNeighborSet_iff.mp hy))
      omega)))
    (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃)
    (fun h ↦ by have := congrArg (fun x : S ↦ x.1.val) h; dsimp [v₀, v₂] at this; omega)
    (fun h ↦ by have := congrArg (fun x : S ↦ x.1.val) h; dsimp [v₀, v₃] at this; omega)
    (fun h ↦ by have := congrArg (fun x : S ↦ x.1.val) h; dsimp [v₁, v₃] at this; omega)
    hv₀₁ hv₁₂ hv₂₃ (fun u v hu hv huv ↦ ?_)
    (by rw [inducedWeight_of_not_isSource fun hs ↦ hs.not_adj v₀ hv₀₁]; exact hw₁)
    (by rw [inducedWeight_of_not_isSource fun hs ↦ hs.not_adj v₁ hv₁₂]; exact hw₂)
  have huv_val := hpred v.2.1 v.2.2 (.inr u.2.2) (Digraph.induce_adj.mp huv)
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    first | exact .inl ⟨rfl, rfl⟩ | exact .inr (.inl ⟨rfl, rfl⟩) | exact .inr (.inr ⟨rfl, rfl⟩)
          | exfalso; dsimp [v₀, v₁, v₂, v₃] at huv_val; omega

/-- Unconditional non-degenerate joint-hypothesis witness for `\label{induced}`, and
`\label{fig.5}` on `Digraph.orientedPath 5` with weights
`![1, 1, 2, 1, 1]` and induced suffix `{1, 2, 3, 4}`. -/
theorem exists_hasUniqueMaxStrongSubcover_and_assocSymbolicPow_ne_pow (R : Type*) [CommRing R]
    [IsDomain R] :
    ∃ (D : Digraph (Fin 5)) (w : Fin 5 → ℕ) (T : Set (Fin 5)),
      IsWeightedOrientedGraph D w ∧
      HasUniqueMaxStrongSubcover D w T ∧
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T)) 3 ≠
        MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T) ^ 3 ∧
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) 3 ≠
        MvPolynomial.weightedEdgeIdeal R D w ^ 3 := by
  let D := Digraph.orientedPath 5
  let w : Fin 5 → ℕ := ![1, 1, 2, 1, 1]
  let T : Set (Fin 5) := {i : Fin 5 | 1 ≤ i.val}
  have hD : IsWeightedOrientedGraph D w := by
    rw [isWeightedOrientedGraph_iff]
    refine ⟨Digraph.isOriented_orientedPath 5, fun v ↦ by fin_cases v <;> decide,
      fun v hv ↦ ?_⟩
    rcases v with ⟨_ | k, hk⟩
    · rfl
    · exact (hv.not_adj ⟨k, by omega⟩ (by rw [Digraph.orientedPath_adj])).elim
  have hpath : D.IsOrientationOf (SimpleGraph.pathGraph 5) :=
    ⟨Digraph.isOriented_orientedPath 5, by
      ext u v; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
        SimpleGraph.pathGraph_adj]
      refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ .inl h') (fun h' ↦ .inr h'),
        fun h ↦ ⟨fun heq ↦ by subst heq; omega, h⟩⟩⟩
  have hin : D.inNeighborSet ⟨1 + 1, by omega⟩ ∩ nontrivialWeightVertices w = ∅ := by
    ext z; simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff,
      mem_nontrivialWeightVertices_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz hwz
    rw [Digraph.orientedPath_adj] at hz
    have hz1 : z = (1 : Fin 5) := Fin.ext (by dsimp at hz ⊢; omega)
    rw [hz1] at hwz; revert hwz; decide
  have huniq : HasUniqueMaxStrongSubcover D w T :=
    hasUniqueMaxStrongSubcover_of_suffix_path (N := 5) (k := 1) (by omega) hD hpath hin
  have hin_T : ∀ v : T, ((D.induce T).inNeighborSet v).Subsingleton := by
    intro v x hx y hy
    rw [Digraph.mem_inNeighborSet_iff, Digraph.induce_adj, Digraph.orientedPath_adj] at hx hy
    exact Subtype.ext (Fin.ext (by omega))
  let v₀ : T := ⟨1, by decide⟩; let v₁ : T := ⟨2, by decide⟩
  let v₂ : T := ⟨3, by decide⟩; let v₃ : T := ⟨4, by decide⟩
  have hv₀₁ : (D.induce T).Adj v₀ v₁ :=
    Digraph.induce_adj.mpr ((Digraph.orientedPath_adj 5 1 2).mpr rfl)
  have hv₁₂ : (D.induce T).Adj v₁ v₂ :=
    Digraph.induce_adj.mpr ((Digraph.orientedPath_adj 5 2 3).mpr rfl)
  have hv₂₃ : (D.induce T).Adj v₂ v₃ :=
    Digraph.induce_adj.mpr ((Digraph.orientedPath_adj 5 3 4).mpr rfl)
  have hne_sub : assocSymbolicPow
      (MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T)) 3 ≠
      MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T) ^ 3 :=
    assocSymbolicPow_three_ne_pow_of_induced_path_three R (hD.induce T) hin_T
      (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃)
      (by decide) (by decide) (by decide) hv₀₁ hv₁₂ hv₂₃
      (fun u v _ _ huv ↦ by
        rw [Digraph.induce_adj, Digraph.orientedPath_adj] at huv
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        fin_cases u <;> fin_cases v <;> simp_all [v₀, v₁, v₂, v₃])
      (by rw [inducedWeight_of_not_isSource fun hs ↦ hs.not_adj v₀ hv₀₁]; decide)
      (by rw [inducedWeight_of_not_isSource fun hs ↦ hs.not_adj v₁ hv₁₂]; rfl)
  exact ⟨D, w, T, hD, huniq, hne_sub, assocSymbolicPow_ne_pow_of_induce R hD huniq hne_sub⟩

end InducedPaths


end Papers.arxiv_2205_03765

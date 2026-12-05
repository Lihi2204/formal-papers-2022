module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Sandi Klavzar, R. Prabha,
   Andrew Arokiaraj, "The geodesic cover problem for butterfly networks", arXiv:2210.12675v3,
   https://arxiv.org/abs/2210.12675, DOI: https://doi.org/10.46298/fi.10201. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_12675.BoundarySets

/-!
# Partition of Boundary Maximal Geodesics and Reduced Family

Formalization of  and the reduced boundary geodesic family
$M'_{U,W}(\mathrm{BF}(r))$ from Section 3.1.1 of
Paul Manuel, Sandi Klavžar, R. Prabha, and Andrew Arokiaraj, *The geodesic cover problem for
butterfly networks* (`geodesic_cover_problem.tex`,
arXiv:2210.12675v3, CC0 1.0):

1. **Six-part boundary maximal family**: `boundaryMaximalGeodesics`
   ($M_{U,W}(\mathrm{BF}(r))$) partitioned into pairwise disjoint parts `mUUBlue`, `mUURed`,
   `mWWBlue`, `mWWRed`, `mUUMixed`, and `mWWMixed`.
2. **Reduced boundary geodesic family ($M'_{U,W}(\mathrm{BF}(r))$)**: `fixedSameColorGeodesic`,
   `reducedBoundaryGeodesics`, and uniqueness lemmas for same-color and opposite-color triples.

## Main declarations

* `boundaryMaximalGeodesics`, `mUUBlue`, `mUURed`, `mWWBlue`, `mWWRed`, `mUUMixed`, `mWWMixed`,
  `boundaryMaximalGeodesics_eq_union`, `pairwise_disjoint_boundaryMaximal_parts`,
  `fixedSameColorGeodesic`, `reducedBoundaryGeodesics`,
  `existsUnique_reducedBoundaryGeodesics_same_color`,
  `existsUnique_reducedBoundaryGeodesics_uMixed`,
  `existsUnique_reducedBoundaryGeodesics_wMixed`.

## Source correspondence

*  and $M'_{U,W}(\mathrm{BF}(r))$: `boundaryMaximalGeodesics`, `mUUBlue`,
  `mUURed`, `mWWBlue`, `mWWRed`, `mUUMixed`, `mWWMixed`, `boundaryMaximalGeodesics_eq_union`,
  `pairwise_disjoint_boundaryMaximal_parts`, `reducedBoundaryGeodesics`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_12675

open SimpleGraph

/-! ### 1. Partition of Boundary Maximal Geodesics and Reduced Family -/

section BoundaryMaximalFamily

/-- The set `M_{U,W}(BF(r))` of maximal geodesics with both endpoints in `levelZeroSet r` or both
in `levelLastSet r`. -/
def boundaryMaximalGeodesics (r : ℕ) :
    Set (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) :=
  {p | p.2.2.IsMaximalGeodesic ∧ ((p.1 ∈ levelZeroSet r ∧ p.2.1 ∈ levelZeroSet r) ∨
    (p.1 ∈ levelLastSet r ∧ p.2.1 ∈ levelLastSet r))}

/-- Part (i): maximal geodesics with both endpoints in `uBlueSet r hr`. -/
def mUUBlue (r : ℕ) (hr : 1 ≤ r) :
    Set (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) :=
  {p | p.2.2.IsMaximalGeodesic ∧ p.1 ∈ uBlueSet r hr ∧ p.2.1 ∈ uBlueSet r hr}

/-- Part (ii): maximal geodesics with both endpoints in `uRedSet r hr`. -/
def mUURed (r : ℕ) (hr : 1 ≤ r) :
    Set (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) :=
  {p | p.2.2.IsMaximalGeodesic ∧ p.1 ∈ uRedSet r hr ∧ p.2.1 ∈ uRedSet r hr}

/-- Part (iii): maximal geodesics with both endpoints in `wBlueSet r hr`. -/
def mWWBlue (r : ℕ) (hr : 1 ≤ r) :
    Set (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) :=
  {p | p.2.2.IsMaximalGeodesic ∧ p.1 ∈ wBlueSet r hr ∧ p.2.1 ∈ wBlueSet r hr}

/-- Part (iv): maximal geodesics with both endpoints in `wRedSet r hr`. -/
def mWWRed (r : ℕ) (hr : 1 ≤ r) :
    Set (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) :=
  {p | p.2.2.IsMaximalGeodesic ∧ p.1 ∈ wRedSet r hr ∧ p.2.1 ∈ wRedSet r hr}

/-- Part (v): maximal geodesics with opposite-color endpoints in `levelZeroSet r`. -/
def mUUMixed (r : ℕ) (hr : 1 ≤ r) :
    Set (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) :=
  {p | p.2.2.IsMaximalGeodesic ∧ ((p.1 ∈ uBlueSet r hr ∧ p.2.1 ∈ uRedSet r hr) ∨
    (p.1 ∈ uRedSet r hr ∧ p.2.1 ∈ uBlueSet r hr))}

/-- Part (vi): maximal geodesics with opposite-color endpoints in `levelLastSet r`. -/
def mWWMixed (r : ℕ) (hr : 1 ≤ r) :
    Set (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) :=
  {p | p.2.2.IsMaximalGeodesic ∧ ((p.1 ∈ wBlueSet r hr ∧ p.2.1 ∈ wRedSet r hr) ∨
    (p.1 ∈ wRedSet r hr ∧ p.2.1 ∈ wBlueSet r hr))}

/-- Definitional expansion of `boundaryMaximalGeodesics`. -/
theorem boundaryMaximalGeodesics_def (r : ℕ) : boundaryMaximalGeodesics r =
    {p | p.2.2.IsMaximalGeodesic ∧ ((p.1 ∈ levelZeroSet r ∧ p.2.1 ∈ levelZeroSet r) ∨
      (p.1 ∈ levelLastSet r ∧ p.2.1 ∈ levelLastSet r))} := by rfl

@[simp, grind =] theorem mem_boundaryMaximalGeodesics_iff {r : ℕ} {p} :
    p ∈ boundaryMaximalGeodesics r ↔ p.2.2.IsMaximalGeodesic ∧ ((p.1 ∈ levelZeroSet r ∧
      p.2.1 ∈ levelZeroSet r) ∨ (p.1 ∈ levelLastSet r ∧ p.2.1 ∈ levelLastSet r)) := Iff.rfl

@[simp, grind =] theorem mem_mUUBlue_iff {r : ℕ} {hr : 1 ≤ r} {p} : p ∈ mUUBlue r hr ↔
    p.2.2.IsMaximalGeodesic ∧ p.1 ∈ uBlueSet r hr ∧ p.2.1 ∈ uBlueSet r hr := Iff.rfl

@[simp, grind =] theorem mem_mUURed_iff {r : ℕ} {hr : 1 ≤ r} {p} : p ∈ mUURed r hr ↔
    p.2.2.IsMaximalGeodesic ∧ p.1 ∈ uRedSet r hr ∧ p.2.1 ∈ uRedSet r hr := Iff.rfl

@[simp, grind =] theorem mem_mWWBlue_iff {r : ℕ} {hr : 1 ≤ r} {p} : p ∈ mWWBlue r hr ↔
    p.2.2.IsMaximalGeodesic ∧ p.1 ∈ wBlueSet r hr ∧ p.2.1 ∈ wBlueSet r hr := Iff.rfl

@[simp, grind =] theorem mem_mWWRed_iff {r : ℕ} {hr : 1 ≤ r} {p} : p ∈ mWWRed r hr ↔
    p.2.2.IsMaximalGeodesic ∧ p.1 ∈ wRedSet r hr ∧ p.2.1 ∈ wRedSet r hr := Iff.rfl

@[simp, grind =] theorem mem_mUUMixed_iff {r : ℕ} {hr : 1 ≤ r} {p} : p ∈ mUUMixed r hr ↔
    p.2.2.IsMaximalGeodesic ∧ ((p.1 ∈ uBlueSet r hr ∧ p.2.1 ∈ uRedSet r hr) ∨
      (p.1 ∈ uRedSet r hr ∧ p.2.1 ∈ uBlueSet r hr)) := Iff.rfl

@[simp, grind =] theorem mem_mWWMixed_iff {r : ℕ} {hr : 1 ≤ r} {p} : p ∈ mWWMixed r hr ↔
    p.2.2.IsMaximalGeodesic ∧ ((p.1 ∈ wBlueSet r hr ∧ p.2.1 ∈ wRedSet r hr) ∨
      (p.1 ∈ wRedSet r hr ∧ p.2.1 ∈ wBlueSet r hr)) := Iff.rfl

/-- Every walk in `boundaryMaximalGeodesics r` is a maximal geodesic of `butterflyGraph r`. -/
theorem boundaryMaximalGeodesics_subset_maximalGeodesicWalks (r : ℕ) :
    boundaryMaximalGeodesics r ⊆ (butterflyGraph r).maximalGeodesicWalks := fun _ hp ↦
  (mem_boundaryMaximalGeodesics_iff.mp hp).1

/-- Six-part union decomposition of `boundaryMaximalGeodesics r`. -/
theorem boundaryMaximalGeodesics_eq_union (r : ℕ) (hr : 1 ≤ r) :
    boundaryMaximalGeodesics r =
      mUUBlue r hr ∪ mUURed r hr ∪ mWWBlue r hr ∪ mWWRed r hr ∪ mUUMixed r hr ∪ mWWMixed r hr := by
  ext p; simp only [Set.mem_union, mem_boundaryMaximalGeodesics_iff, mem_mUUBlue_iff,
    mem_mUURed_iff, mem_mWWBlue_iff, mem_mWWRed_iff, mem_mUUMixed_iff, mem_mWWMixed_iff]
  refine ⟨fun ⟨hm, hp⟩ ↦ ?_, ?_⟩
  · rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases (Set.mem_union _ _ _).mp ((uBlueSet_union_uRedSet r hr).symm ▸ h1) with b1 | r1 <;>
        rcases (Set.mem_union _ _ _).mp ((uBlueSet_union_uRedSet r hr).symm ▸ h2) with b2 | r2
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hm, b1, b2⟩))))
      · exact Or.inl (Or.inr ⟨hm, Or.inl ⟨b1, r2⟩⟩)
      · exact Or.inl (Or.inr ⟨hm, Or.inr ⟨r1, b2⟩⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hm, r1, r2⟩))))
    · rcases (Set.mem_union _ _ _).mp ((wBlueSet_union_wRedSet r hr).symm ▸ h1) with b1 | r1 <;>
        rcases (Set.mem_union _ _ _).mp ((wBlueSet_union_wRedSet r hr).symm ▸ h2) with b2 | r2
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hm, b1, b2⟩)))
      · exact Or.inr ⟨hm, Or.inl ⟨b1, r2⟩⟩
      · exact Or.inr ⟨hm, Or.inr ⟨r1, b2⟩⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hm, r1, r2⟩))
  · rintro (((((⟨h, a, b⟩ | ⟨h, a, b⟩) | ⟨h, a, b⟩) |
        ⟨h, a, b⟩) | ⟨h, ⟨a, b⟩ | ⟨a, b⟩⟩) | ⟨h, ⟨a, b⟩ | ⟨a, b⟩⟩)
    · exact ⟨h, Or.inl ⟨mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp a).1,
        mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp b).1⟩⟩
    · exact ⟨h, Or.inl ⟨mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp a).1,
        mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp b).1⟩⟩
    · exact ⟨h, Or.inr ⟨mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp a).1,
        mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp b).1⟩⟩
    · exact ⟨h, Or.inr ⟨mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp a).1,
        mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp b).1⟩⟩
    · exact ⟨h, Or.inl ⟨mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp a).1,
        mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp b).1⟩⟩
    · exact ⟨h, Or.inl ⟨mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp a).1,
        mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp b).1⟩⟩
    · exact ⟨h, Or.inr ⟨mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp a).1,
        mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp b).1⟩⟩
    · exact ⟨h, Or.inr ⟨mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp a).1,
        mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp b).1⟩⟩

/-- The six parts partitioning `boundaryMaximalGeodesics r` are pairwise disjoint. -/
theorem pairwise_disjoint_boundaryMaximal_parts (r : ℕ) (hr : 1 ≤ r) :
    List.Pairwise Disjoint
      [mUUBlue r hr, mUURed r hr, mWWBlue r hr, mWWRed r hr, mUUMixed r hr, mWWMixed r hr] := by
  have hu0w : ∀ {u : Fin (r + 1) × (Fin r → Bool)}, u.1 = 0 → u.1 = Fin.last r → False :=
    fun h0 hl ↦ Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr)
      (mem_levelZeroSet_iff.mpr h0) (mem_levelLastSet_iff.mpr hl)
  have hubr : ∀ {v : Fin (r + 1) × (Fin r → Bool)}, v ∈ uBlueSet r hr → v ∈ uRedSet r hr →
      False := fun hb hr' ↦ Set.disjoint_left.mp (disjoint_uBlueSet_uRedSet r hr) hb hr'
  have hwbr : ∀ {v : Fin (r + 1) × (Fin r → Bool)}, v ∈ wBlueSet r hr → v ∈ wRedSet r hr →
      False := fun hb hr' ↦ Set.disjoint_left.mp (disjoint_wBlueSet_wRedSet r hr) hb hr'
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Set.disjoint_left, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true,
    mem_mUUBlue_iff, mem_mUURed_iff, mem_mWWBlue_iff, mem_mWWRed_iff, mem_mUUMixed_iff,
    mem_mWWMixed_iff]
  repeat' refine And.intro ?_ ?_
  · exact fun p a b ↦ hubr a.2.1 b.2.1
  · exact fun p a b ↦ hu0w (mem_uBlueSet_iff.mp a.2.1).1 (mem_wBlueSet_iff.mp b.2.1).1
  · exact fun p a b ↦ hu0w (mem_uBlueSet_iff.mp a.2.1).1 (mem_wRedSet_iff.mp b.2.1).1
  · intro p a b; rcases b.2 with ⟨_, q⟩ | ⟨q, _⟩ <;> [exact hubr a.2.2 q; exact hubr a.2.1 q]
  · intro p a b; rcases b.2 with ⟨q, _⟩ | ⟨q, _⟩
    · exact hu0w (mem_uBlueSet_iff.mp a.2.1).1 (mem_wBlueSet_iff.mp q).1
    · exact hu0w (mem_uBlueSet_iff.mp a.2.1).1 (mem_wRedSet_iff.mp q).1
  · exact fun p a b ↦ hu0w (mem_uRedSet_iff.mp a.2.1).1 (mem_wBlueSet_iff.mp b.2.1).1
  · exact fun p a b ↦ hu0w (mem_uRedSet_iff.mp a.2.1).1 (mem_wRedSet_iff.mp b.2.1).1
  · intro p a b; rcases b.2 with ⟨q, _⟩ | ⟨_, q⟩ <;> [exact hubr q a.2.1; exact hubr q a.2.2]
  · intro p a b; rcases b.2 with ⟨q, _⟩ | ⟨q, _⟩
    · exact hu0w (mem_uRedSet_iff.mp a.2.1).1 (mem_wBlueSet_iff.mp q).1
    · exact hu0w (mem_uRedSet_iff.mp a.2.1).1 (mem_wRedSet_iff.mp q).1
  · exact fun p a b ↦ hwbr a.2.1 b.2.1
  · intro p a b; rcases b.2 with ⟨q, _⟩ | ⟨q, _⟩
    · exact hu0w (mem_uBlueSet_iff.mp q).1 (mem_wBlueSet_iff.mp a.2.1).1
    · exact hu0w (mem_uRedSet_iff.mp q).1 (mem_wBlueSet_iff.mp a.2.1).1
  · intro p a b; rcases b.2 with ⟨_, q⟩ | ⟨q, _⟩ <;> [exact hwbr a.2.2 q; exact hwbr a.2.1 q]
  · intro p a b; rcases b.2 with ⟨q, _⟩ | ⟨q, _⟩
    · exact hu0w (mem_uBlueSet_iff.mp q).1 (mem_wRedSet_iff.mp a.2.1).1
    · exact hu0w (mem_uRedSet_iff.mp q).1 (mem_wRedSet_iff.mp a.2.1).1
  · intro p a b; rcases b.2 with ⟨q, _⟩ | ⟨_, q⟩ <;> [exact hwbr q a.2.1; exact hwbr q a.2.2]
  · intro p a b; rcases a.2 with ⟨x, _⟩ | ⟨x, _⟩ <;> rcases b.2 with ⟨y, _⟩ | ⟨y, _⟩
    · exact hu0w (mem_uBlueSet_iff.mp x).1 (mem_wBlueSet_iff.mp y).1
    · exact hu0w (mem_uBlueSet_iff.mp x).1 (mem_wRedSet_iff.mp y).1
    · exact hu0w (mem_uRedSet_iff.mp x).1 (mem_wBlueSet_iff.mp y).1
    · exact hu0w (mem_uRedSet_iff.mp x).1 (mem_wRedSet_iff.mp y).1

/-- Fixed geodesic walk between any two vertices `u` and `v` of `butterflyGraph r`, chosen via
`Classical.choose` on connectedness. -/
noncomputable def fixedSameColorGeodesic {r : ℕ}
    (u v : Fin (r + 1) × (Fin r → Bool)) : (butterflyGraph r).Walk u v :=
  Classical.choose ((connected_butterflyGraph r).exists_walk_length_eq_dist u v)

/-- `fixedSameColorGeodesic u v` is a geodesic of `butterflyGraph r`. -/
theorem isGeodesic_fixedSameColorGeodesic {r : ℕ}
    (u v : Fin (r + 1) × (Fin r → Bool)) : (fixedSameColorGeodesic u v).IsGeodesic :=
  Walk.isGeodesic_iff.mpr
    (Classical.choose_spec ((connected_butterflyGraph r).exists_walk_length_eq_dist u v))

/-- Whenever `u ≠ v` and both lie at level `0` or both lie at level `r`,
`fixedSameColorGeodesic u v` is a maximal geodesic of `butterflyGraph r`. -/
theorem isMaximalGeodesic_fixedSameColorGeodesic {r : ℕ}
    {u v : Fin (r + 1) × (Fin r → Bool)} (huv : u ≠ v) (hlev : (u ∈ levelZeroSet r ∧
      v ∈ levelZeroSet r) ∨ (u ∈ levelLastSet r ∧ v ∈ levelLastSet r)) :
    (fixedSameColorGeodesic u v).IsMaximalGeodesic := by
  refine isMaximalGeodesic_of_endpoints_level_zero_or_last huv
    (isGeodesic_fixedSameColorGeodesic u v) ?_
  rcases hlev with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨congrArg Fin.val (mem_levelZeroSet_iff.mp hu),
      congrArg Fin.val (mem_levelZeroSet_iff.mp hv)⟩
  · exact Or.inr ⟨by simpa [Fin.val_last] using congrArg Fin.val (mem_levelLastSet_iff.mp hu),
      by simpa [Fin.val_last] using congrArg Fin.val (mem_levelLastSet_iff.mp hv)⟩

/-- The reduced boundary geodesic family `M'_{U,W}(BF(r))`. -/
def reducedBoundaryGeodesics (r : ℕ) (hr : 1 ≤ r) :
    Set (Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) :=
  {p | (p.1 ∈ uBlueSet r hr ∧ p.2.1 ∈ uBlueSet r hr ∧ p.1 ≠ p.2.1 ∧
      p.2.2 = fixedSameColorGeodesic p.1 p.2.1) ∨ (p.1 ∈ uRedSet r hr ∧ p.2.1 ∈ uRedSet r hr ∧
      p.1 ≠ p.2.1 ∧ p.2.2 = fixedSameColorGeodesic p.1 p.2.1) ∨ (p.1 ∈ wBlueSet r hr ∧
      p.2.1 ∈ wBlueSet r hr ∧ p.1 ≠ p.2.1 ∧ p.2.2 = fixedSameColorGeodesic p.1 p.2.1) ∨
    (p.1 ∈ wRedSet r hr ∧ p.2.1 ∈ wRedSet r hr ∧ p.1 ≠ p.2.1 ∧
      p.2.2 = fixedSameColorGeodesic p.1 p.2.1) ∨ p ∈ mUUMixed r hr ∨ p ∈ mWWMixed r hr}

/-- Definitional expansion of `reducedBoundaryGeodesics`. -/
theorem reducedBoundaryGeodesics_def (r : ℕ) (hr : 1 ≤ r) : reducedBoundaryGeodesics r hr =
    {p | (p.1 ∈ uBlueSet r hr ∧ p.2.1 ∈ uBlueSet r hr ∧ p.1 ≠ p.2.1 ∧
        p.2.2 = fixedSameColorGeodesic p.1 p.2.1) ∨ (p.1 ∈ uRedSet r hr ∧ p.2.1 ∈ uRedSet r hr ∧
        p.1 ≠ p.2.1 ∧ p.2.2 = fixedSameColorGeodesic p.1 p.2.1) ∨ (p.1 ∈ wBlueSet r hr ∧
        p.2.1 ∈ wBlueSet r hr ∧ p.1 ≠ p.2.1 ∧ p.2.2 = fixedSameColorGeodesic p.1 p.2.1) ∨
      (p.1 ∈ wRedSet r hr ∧ p.2.1 ∈ wRedSet r hr ∧ p.1 ≠ p.2.1 ∧
        p.2.2 = fixedSameColorGeodesic p.1 p.2.1) ∨ p ∈ mUUMixed r hr ∨ p ∈ mWWMixed r hr} := by
  rfl

@[simp, grind =] theorem mem_reducedBoundaryGeodesics_iff {r : ℕ} {hr : 1 ≤ r} {p} :
    p ∈ reducedBoundaryGeodesics r hr ↔ (p.1 ∈ uBlueSet r hr ∧ p.2.1 ∈ uBlueSet r hr ∧
      p.1 ≠ p.2.1 ∧ p.2.2 = fixedSameColorGeodesic p.1 p.2.1) ∨ (p.1 ∈ uRedSet r hr ∧
      p.2.1 ∈ uRedSet r hr ∧ p.1 ≠ p.2.1 ∧ p.2.2 = fixedSameColorGeodesic p.1 p.2.1) ∨
      (p.1 ∈ wBlueSet r hr ∧ p.2.1 ∈ wBlueSet r hr ∧ p.1 ≠ p.2.1 ∧
        p.2.2 = fixedSameColorGeodesic p.1 p.2.1) ∨ (p.1 ∈ wRedSet r hr ∧ p.2.1 ∈ wRedSet r hr ∧
        p.1 ≠ p.2.1 ∧ p.2.2 = fixedSameColorGeodesic p.1 p.2.1) ∨
      p ∈ mUUMixed r hr ∨ p ∈ mWWMixed r hr := Iff.rfl

/-- `reducedBoundaryGeodesics r hr ⊆ boundaryMaximalGeodesics r`. -/
theorem reducedBoundaryGeodesics_subset_boundaryMaximalGeodesics (r : ℕ) (hr : 1 ≤ r) :
    reducedBoundaryGeodesics r hr ⊆ boundaryMaximalGeodesics r := by
  rintro ⟨u, v, p⟩ hp
  simp only [mem_reducedBoundaryGeodesics_iff, mem_mUUMixed_iff, mem_mWWMixed_iff] at hp
  refine mem_boundaryMaximalGeodesics_iff.mpr ?_
  rcases hp with ⟨h1, h2, hne, e⟩ | ⟨h1, h2, hne, e⟩ | ⟨h1, h2, hne, e⟩ | ⟨h1, h2, hne, e⟩ |
      hp | hp
  · exact ⟨e ▸ isMaximalGeodesic_fixedSameColorGeodesic hne
        (Or.inl ⟨mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp h1).1,
          mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp h2).1⟩),
      Or.inl ⟨mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp h1).1,
        mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp h2).1⟩⟩
  · exact ⟨e ▸ isMaximalGeodesic_fixedSameColorGeodesic hne
        (Or.inl ⟨mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp h1).1,
          mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp h2).1⟩),
      Or.inl ⟨mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp h1).1,
        mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp h2).1⟩⟩
  · exact ⟨e ▸ isMaximalGeodesic_fixedSameColorGeodesic hne
        (Or.inr ⟨mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp h1).1,
          mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp h2).1⟩),
      Or.inr ⟨mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp h1).1,
        mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp h2).1⟩⟩
  · exact ⟨e ▸ isMaximalGeodesic_fixedSameColorGeodesic hne
        (Or.inr ⟨mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp h1).1,
          mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp h2).1⟩),
      Or.inr ⟨mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp h1).1,
        mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp h2).1⟩⟩
  · rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hp.1, Or.inl ⟨mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp h1).1,
        mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp h2).1⟩⟩
    · exact ⟨hp.1, Or.inl ⟨mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp h1).1,
        mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp h2).1⟩⟩
  · rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hp.1, Or.inr ⟨mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp h1).1,
        mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp h2).1⟩⟩
    · exact ⟨hp.1, Or.inr ⟨mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp h1).1,
        mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp h2).1⟩⟩

/-- `reducedBoundaryGeodesics r hr ⊆ (butterflyGraph r).maximalGeodesicWalks`. -/
theorem reducedBoundaryGeodesics_subset_maximalGeodesicWalks (r : ℕ) (hr : 1 ≤ r) :
    reducedBoundaryGeodesics r hr ⊆ (butterflyGraph r).maximalGeodesicWalks :=
  (reducedBoundaryGeodesics_subset_boundaryMaximalGeodesics r hr).trans
    (boundaryMaximalGeodesics_subset_maximalGeodesicWalks r)

/-- Uniqueness of the chosen geodesic in `reducedBoundaryGeodesics r hr` for each distinct
same-color pair `(u, v)` in `uBlueSet`, `uRedSet`, `wBlueSet`, or `wRedSet`. -/
theorem existsUnique_reducedBoundaryGeodesics_same_color {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} (huv : u ≠ v)
    (hsame : (u ∈ uBlueSet r hr ∧ v ∈ uBlueSet r hr) ∨
      (u ∈ uRedSet r hr ∧ v ∈ uRedSet r hr) ∨
      (u ∈ wBlueSet r hr ∧ v ∈ wBlueSet r hr) ∨
      (u ∈ wRedSet r hr ∧ v ∈ wRedSet r hr)) :
    ∃! p : (butterflyGraph r).Walk u v,
      (⟨u, v, p⟩ : Σ x y, (butterflyGraph r).Walk x y) ∈ reducedBoundaryGeodesics r hr := by
  refine ⟨fixedSameColorGeodesic u v, mem_reducedBoundaryGeodesics_iff.mpr ?_, fun q hq ↦ ?_⟩
  · rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first
      | exact Or.inl ⟨h1, h2, huv, rfl⟩ | exact Or.inr (Or.inl ⟨h1, h2, huv, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨h1, h2, huv, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, huv, rfl⟩)))
  · simp only [mem_reducedBoundaryGeodesics_iff, mem_mUUMixed_iff, mem_mWWMixed_iff] at hq
    rcases hq with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | hm | hm
    · exact h
    · exact h
    · exact h
    · exact h
    · exfalso; rcases hsame with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        rcases hm.2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · exact Set.disjoint_left.mp (disjoint_uBlueSet_uRedSet r hr) hv q2
      · exact Set.disjoint_left.mp (disjoint_uBlueSet_uRedSet r hr) hu q1
      · exact Set.disjoint_left.mp (disjoint_uBlueSet_uRedSet r hr) q1 hu
      · exact Set.disjoint_left.mp (disjoint_uBlueSet_uRedSet r hr) q2 hv
      · exact Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr)
          (mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp q1).1)
          (mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp hu).1)
      · exact Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr)
          (mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp q1).1)
          (mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp hu).1)
      · exact Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr)
          (mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp q1).1)
          (mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp hu).1)
      · exact Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr)
          (mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp q1).1)
          (mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp hu).1)
    · exfalso; rcases hsame with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        rcases hm.2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · exact Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr)
          (mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp hu).1)
          (mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp q1).1)
      · exact Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr)
          (mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp hu).1)
          (mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp q1).1)
      · exact Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr)
          (mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp hu).1)
          (mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp q1).1)
      · exact Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr)
          (mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp hu).1)
          (mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp q1).1)
      · exact Set.disjoint_left.mp (disjoint_wBlueSet_wRedSet r hr) hv q2
      · exact Set.disjoint_left.mp (disjoint_wBlueSet_wRedSet r hr) hu q1
      · exact Set.disjoint_left.mp (disjoint_wBlueSet_wRedSet r hr) q1 hu
      · exact Set.disjoint_left.mp (disjoint_wBlueSet_wRedSet r hr) q2 hv

/-- Uniqueness in `reducedBoundaryGeodesics r hr` for each opposite-color triple `(u₁, u₂, w)`
with `u₁, u₂ ∈ levelZeroSet r` of opposite colors and `w ∈ levelLastSet r`. -/
theorem existsUnique_reducedBoundaryGeodesics_uMixed {r : ℕ} (hr : 1 ≤ r)
    {u₁ u₂ w : Fin (r + 1) × (Fin r → Bool)}
    (hu : (u₁ ∈ uBlueSet r hr ∧ u₂ ∈ uRedSet r hr) ∨ (u₁ ∈ uRedSet r hr ∧ u₂ ∈ uBlueSet r hr))
    (hw : w ∈ levelLastSet r) : ∃! p : (butterflyGraph r).Walk u₁ u₂,
      (⟨u₁, u₂, p⟩ : Σ x y, (butterflyGraph r).Walk x y) ∈ reducedBoundaryGeodesics r hr ∧
        w ∈ p.support := by
  have h10 := hu.elim (fun h ↦ (mem_uBlueSet_iff.mp h.1).1) (fun h ↦ (mem_uRedSet_iff.mp h.1).1)
  have h20 := hu.elim (fun h ↦ (mem_uRedSet_iff.mp h.2).1) (fun h ↦ (mem_uBlueSet_iff.mp h.2).1)
  have hc : levelZeroColor hr u₁.2 ≠ levelZeroColor hr u₂.2 := by
    rcases hu with ⟨a, b⟩ | ⟨a, b⟩
    · rw [(mem_uBlueSet_iff.mp a).2, (mem_uRedSet_iff.mp b).2]; decide
    · rw [(mem_uRedSet_iff.mp a).2, (mem_uBlueSet_iff.mp b).2]; decide
  exact ⟨diametralWalkThroughW r w u₁ u₂ (mem_levelLastSet_iff.mp hw) h10 h20,
    ⟨mem_reducedBoundaryGeodesics_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (mem_mUUMixed_iff.mpr
        ⟨isMaximalGeodesic_diametralWalkThroughW hr (mem_levelLastSet_iff.mp hw) h10 h20 hc,
          hu⟩)))))),
      mem_support_diametralWalkThroughW_mid r w u₁ u₂ (mem_levelLastSet_iff.mp hw) h10 h20⟩,
    fun p ⟨hm, hwp⟩ ↦ eq_diametralWalkThroughW_of_isGeodesic (mem_levelLastSet_iff.mp hw) h10 h20
      (reducedBoundaryGeodesics_subset_maximalGeodesicWalks r hr hm).isGeodesic hwp⟩

/-- Uniqueness in `reducedBoundaryGeodesics r hr` for each opposite-color triple `(w₁, w₂, u)`
with `w₁, w₂ ∈ levelLastSet r` of opposite colors and `u ∈ levelZeroSet r`. -/
theorem existsUnique_reducedBoundaryGeodesics_wMixed {r : ℕ} (hr : 1 ≤ r)
    {w₁ w₂ u : Fin (r + 1) × (Fin r → Bool)}
    (hw : (w₁ ∈ wBlueSet r hr ∧ w₂ ∈ wRedSet r hr) ∨ (w₁ ∈ wRedSet r hr ∧ w₂ ∈ wBlueSet r hr))
    (hu : u ∈ levelZeroSet r) : ∃! p : (butterflyGraph r).Walk w₁ w₂,
      (⟨w₁, w₂, p⟩ : Σ x y, (butterflyGraph r).Walk x y) ∈ reducedBoundaryGeodesics r hr ∧
        u ∈ p.support := by
  have h1r := hw.elim (fun h ↦ (mem_wBlueSet_iff.mp h.1).1) (fun h ↦ (mem_wRedSet_iff.mp h.1).1)
  have h2r := hw.elim (fun h ↦ (mem_wRedSet_iff.mp h.2).1) (fun h ↦ (mem_wBlueSet_iff.mp h.2).1)
  have hc : levelLastColor hr w₁.2 ≠ levelLastColor hr w₂.2 := by
    rcases hw with ⟨a, b⟩ | ⟨a, b⟩
    · rw [(mem_wBlueSet_iff.mp a).2, (mem_wRedSet_iff.mp b).2]; decide
    · rw [(mem_wRedSet_iff.mp a).2, (mem_wBlueSet_iff.mp b).2]; decide
  exact ⟨diametralWalkThroughU r u w₁ w₂ (mem_levelZeroSet_iff.mp hu) h1r h2r,
    ⟨mem_reducedBoundaryGeodesics_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (mem_mWWMixed_iff.mpr
        ⟨isMaximalGeodesic_diametralWalkThroughU hr (mem_levelZeroSet_iff.mp hu) h1r h2r hc,
          hw⟩)))))),
      mem_support_diametralWalkThroughU_mid r u w₁ w₂ (mem_levelZeroSet_iff.mp hu) h1r h2r⟩,
    fun p ⟨hm, hup⟩ ↦ eq_diametralWalkThroughU_of_isGeodesic (mem_levelZeroSet_iff.mp hu) h1r h2r
      (reducedBoundaryGeodesics_subset_maximalGeodesicWalks r hr hm).isGeodesic hup⟩

end BoundaryMaximalFamily

end Papers.arxiv_2210_12675

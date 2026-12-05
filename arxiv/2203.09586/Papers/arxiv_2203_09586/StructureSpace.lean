module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themba Dube, Amartya Goswami, "Ideal
   spaces: An extension of structure spaces of rings", arXiv:2203.09586,
   https://arxiv.org/abs/2203.09586, DOI: https://doi.org/10.1142/s0219498823502456. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Sets.CechClosure
public import Papers.arxiv_2203_09586.HullKernel

/-!
# Structure Spaces, the Meet-Irreducibility Property, and Non-Kuratowski Spectra

Formalization (inside `namespace Papers.«arxiv-2203.09586»`, under standard Lean axioms) of
Section 2 (Structure spaces) and the opening examples and topology-coincidence
remark of Section 3 (Ideal spaces) of *Ideal spaces: An extension
of structure spaces of rings* by Themba Dube and Amartya Goswami (`arXiv:2203.09586v2`,
`hull-kernel.tex`).

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2203.09586»` under `IdealSpace`:

- **Meet-irreducibility & Kuratowski closure**: `IdealSpace.SatisfiesMIP`,
  `IdealSpace.satisfiesMIP_def`, `IdealSpace.satisfiesMIP_iff`,
  `IdealSpace.satisfiesMIP_of_subset_stronglyIrreducibleIdeals`,
  `IdealSpace.satisfiesMIP_iff_hull_inf_eq_union`,
  `IdealSpace.isKuratowskiClosureOp_hullKernel_iff_satisfiesMIP`, and specializations to
  `stronglyIrreducibleIdeals`, `primeIdeals`, `minimalPrimeIdeals`, and `maximalIdeals`.
- **Hull-kernel topology & coincidence**: `IdealSpace.hullKernelTopology`,
  `IdealSpace.hullKernelTopology_eq_instTopologicalSpace`,
  `IdealSpace.isClosed_iff_mem_hullKernelCloseds_of_satisfiesMIP`,
  `IdealSpace.isClosed_iff_mem_subbasicCloseds_of_satisfiesMIP`,
  `IdealSpace.closure_eq_hullKernel_of_satisfiesMIP`.
- **Kernel image & formalization note witnesses**: `IdealSpace.range_kernel_ne_self`,
  `IdealSpace.not_range_kernel_eq_properIdeals_int`, `IdealSpace.range_kernel_eq_self_iff`,
  `IdealSpace.range_kernel_eq_insert_top_iff`, `IdealSpace.image_kernel_nonempty_eq_iff`.
- **Closed-basis characterization**:
  `IdealSpace.isKuratowskiClosureOp_hullKernel_iff_isClosedBasis`,
  `IdealSpace.isKuratowskiClosureOp_hullKernel_iff_exists_isClosedBasis`,
  `IdealSpace.isClosedBasis_hull_principalIdeals_primeIdeals`,
  `IdealSpace.not_isClosedBasis_image_principalIdeals_zmod2`.
- **Non-Kuratowski spectra**: counterexamples failing `(m.i.p.)` and Kuratowski closure for
  `minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2)`, `properIdeals ℤ`, `principalIdeals ℤ`,
  `fgIdeals ℤ`, `radicalIdeals ℤ`, `irreducibleIdeals (Polynomial ℤ)`, and
  `primaryIdeals (Polynomial ℤ)`.

## Source correspondence

- Theorem 2.1: `SatisfiesMIP`, `satisfiesMIP_def`,
  `satisfiesMIP_iff`, `isKuratowskiClosureOp_hullKernel_iff_satisfiesMIP`.
- Definition 2.2 and Section 3 coincidence remark:
  `hullKernelTopology`, `hullKernelTopology_def`, `isOpen_hullKernelTopology_iff`,
  `isClosed_hullKernelTopology_iff`, `closure_hullKernelTopology_eq`,
  `hullKernelTopology_eq_instTopologicalSpace`,
  `isClosed_iff_mem_hullKernelCloseds_of_satisfiesMIP`,
  `isClosed_iff_mem_subbasicCloseds_of_satisfiesMIP`, `closure_eq_hullKernel_of_satisfiesMIP`.
- Proposition 2.3: `range_kernel_ne_self`,
  `not_range_kernel_eq_properIdeals_int`, `range_kernel_eq_self_iff`,
  `range_kernel_eq_insert_top_iff`, `image_kernel_nonempty_eq_iff`.
- Remarks after Proposition 2.3:
  `satisfiesMIP_of_subset_stronglyIrreducibleIdeals`, `satisfiesMIP_stronglyIrreducibleIdeals`,
  `satisfiesMIP_primeIdeals`, `satisfiesMIP_minimalPrimeIdeals`, `satisfiesMIP_maximalIdeals`,
  `isKuratowskiClosureOp_hullKernel_stronglyIrreducibleIdeals`,
  `isKuratowskiClosureOp_hullKernel_primeIdeals`,
  `isKuratowskiClosureOp_hullKernel_minimalPrimeIdeals`,
  `isKuratowskiClosureOp_hullKernel_maximalIdeals`, `satisfiesMIP_iff_hull_inf_eq_union`.
- Theorem 2.4 and principal closed-base remark:
  `closure_eq_hullKernel_of_isClosedBasis`,
  `isKuratowskiClosureOp_hullKernel_iff_isClosedBasis`,
  `isKuratowskiClosureOp_hullKernel_iff_exists_isClosedBasis`, `hull_eq_biInter_span_singleton`,
  `isClosedBasis_hull_span_singleton_of_satisfiesMIP`,
  `isClosedBasis_hull_principalIdeals_primeIdeals`,
  `not_isClosedBasis_image_principalIdeals_zmod2`.
- Example 3.1: `span_fst_mem_minimalIdeals_zmod2Prod`,
  `span_snd_fst_mem_minimalIdeals_zmod2Prod`, `span_snd_snd_mem_minimalIdeals_zmod2Prod`,
  `minimalIdeals_zmod2Prod_counterexample`, `not_satisfiesMIP_minimalIdeals_zmod2Prod`,
  `not_isKuratowskiClosureOp_hullKernel_minimalIdeals_zmod2Prod`.
- Examples 3.2: `not_satisfiesMIP_properIdeals_int`,
  `not_isKuratowskiClosureOp_hullKernel_properIdeals_int`, `not_satisfiesMIP_principalIdeals_int`,
  `not_isKuratowskiClosureOp_hullKernel_principalIdeals_int`, `not_satisfiesMIP_fgIdeals_int`,
  `not_isKuratowskiClosureOp_hullKernel_fgIdeals_int`, `not_satisfiesMIP_radicalIdeals_int`,
  `not_isKuratowskiClosureOp_hullKernel_radicalIdeals_int`.
- Examples 3.3:
  `span_four_X_sq_mem_irreducibleIdeals_intPolynomial`,
  `span_four_X_sq_mem_primaryIdeals_intPolynomial`,
  `span_X_add_two_mem_primeIdeals_intPolynomial`, `span_X_sub_two_mem_primeIdeals_intPolynomial`,
  `span_X_add_two_inf_X_sub_two_le_span_four_X_sq`, `not_span_X_add_two_le_span_four_X_sq`,
  `not_span_X_sub_two_le_span_four_X_sq`,
  `not_irreducibleIdeals_subset_stronglyIrreducibleIdeals_intPolynomial`,
  `not_primaryIdeals_subset_stronglyIrreducibleIdeals_intPolynomial`,
  `not_satisfiesMIP_irreducibleIdeals_intPolynomial`,
  `not_isKuratowskiClosureOp_hullKernel_irreducibleIdeals_intPolynomial`,
  `not_satisfiesMIP_primaryIdeals_intPolynomial`,
  `not_isKuratowskiClosureOp_hullKernel_primaryIdeals_intPolynomial`.

## Formalization notes

Two statement discrepancies occur in Section 2 of `hull-kernel.tex`:

1. **Proposition 2.3**: The proposition states $\mathtt{X}(R) = \mathtt{im}
   (\mathtt{k})$ iff $\mathtt{X}(R)$ is closed under intersections. Under the standing assumption
   $R \notin \mathtt{X}(R)$ (Introduction), $\mathtt{im}(\mathtt{k}) = \mathtt{X}(R)$ never holds
   because $R = \mathtt{k}(\emptyset) \in \mathtt{im}(\mathtt{k})$ (`range_kernel_ne_self`); on
   $R = \mathbb{Z}$, `properIdeals ℤ` is closed under nonempty intersections yet
   `Set.range (kernel (X := properIdeals ℤ)) ≠ properIdeals ℤ`
   (`not_range_kernel_eq_properIdeals_int`). Literal equality `Set.range kernel = X` is equivalent
   to closure under all intersections including `sInf ∅ = ⊤` (`range_kernel_eq_self_iff`), whereas
   closure under nonempty intersections is sharply equivalent to `Set.range kernel = insert ⊤ X`
   (`range_kernel_eq_insert_top_iff`) and to `kernel '' {S | S.Nonempty} = X`
   (`image_kernel_nonempty_eq_iff`).
2. **Principal closed-base remark (after Theorem 2.4)**: Writing $\{\mathtt{h}(\mathfrak{a}) \mid
   \mathfrak{a} \in \mathtt{Prn}(R)\}$ excludes $R = \langle 1 \rangle \notin \mathtt{Prn}(R)$, so
   over the field $\mathbb{Z}/2\mathbb{Z}$ one gets `{Set.univ}`, which is not a
   closed base (`not_isClosedBasis_image_principalIdeals_zmod2`). Including all principal ideals
   `Ideal.span {a}` for `a : R` yields a closed base for every commutative ring `R`
   (`isClosedBasis_hull_principalIdeals_primeIdeals`).
-/

@[expose] public section

namespace Papers.arxiv_2203_09586

open Set TopologicalSpace

namespace IdealSpace

/-! ### Meet-Irreducibility Property and Kuratowski Closure Characterization -/

section MeetIrreducibilityAndKuratowski

variable {R : Type*} [CommRing R]

/-- The meet-irreducibility property `(m.i.p.)` for a collection `X` of ideals of `R`:
for all `a, b` in the image of `kernel` and every `s ∈ X`, if `a ⊓ b ≤ s` then `a ≤ s` or
`b ≤ s`. -/
def SatisfiesMIP (X : Set (Ideal R)) : Prop :=
  ∀ a ∈ Set.range (kernel (X := X)), ∀ b ∈ Set.range (kernel (X := X)),
    ∀ s ∈ X, a ⊓ b ≤ s → a ≤ s ∨ b ≤ s

/-- Definitional equality unfolding `IdealSpace.SatisfiesMIP`. -/
lemma satisfiesMIP_def (X : Set (Ideal R)) :
    SatisfiesMIP X =
      (∀ a ∈ Set.range (kernel (X := X)), ∀ b ∈ Set.range (kernel (X := X)),
        ∀ s ∈ X, a ⊓ b ≤ s → a ≤ s ∨ b ≤ s) := rfl

/-- Unfolding characterization of `IdealSpace.SatisfiesMIP`. -/
@[grind =]
theorem satisfiesMIP_iff {X : Set (Ideal R)} :
    SatisfiesMIP X ↔
      ∀ a ∈ Set.range (kernel (X := X)), ∀ b ∈ Set.range (kernel (X := X)),
        ∀ s ∈ X, a ⊓ b ≤ s → a ≤ s ∨ b ≤ s := Iff.rfl

/-- Every ideal belonging to `X` lies in the range of `kernel` (as the kernel of its singleton). -/
theorem mem_range_kernel_of_mem {X : Set (Ideal R)} {a : Ideal R} (ha : a ∈ X) :
    a ∈ Set.range (kernel (X := X)) :=
  ⟨{⟨a, ha⟩}, kernel_singleton ⟨a, ha⟩⟩

/-- Any sub-spectrum of `stronglyIrreducibleIdeals R` satisfies `(m.i.p.)`. -/
theorem satisfiesMIP_of_subset_stronglyIrreducibleIdeals {X : Set (Ideal R)}
    (hX : X ⊆ stronglyIrreducibleIdeals R) : SatisfiesMIP X :=
  fun _ _ _ _ _ hs hab ↦ (mem_stronglyIrreducibleIdeals.mp (hX hs)).2 hab

variable (R) in
/-- The spectrum of strongly irreducible ideals satisfies `(m.i.p.)`. -/
theorem satisfiesMIP_stronglyIrreducibleIdeals : SatisfiesMIP (stronglyIrreducibleIdeals R) :=
  satisfiesMIP_of_subset_stronglyIrreducibleIdeals Subset.rfl

variable (R) in
/-- The spectrum of prime ideals satisfies `(m.i.p.)`. -/
theorem satisfiesMIP_primeIdeals : SatisfiesMIP (primeIdeals R) :=
  satisfiesMIP_of_subset_stronglyIrreducibleIdeals (primeIdeals_subset_stronglyIrreducibleIdeals R)

variable (R) in
/-- The spectrum of minimal prime ideals satisfies `(m.i.p.)`. -/
theorem satisfiesMIP_minimalPrimeIdeals : SatisfiesMIP (minimalPrimeIdeals R) :=
  satisfiesMIP_of_subset_stronglyIrreducibleIdeals
    ((minimalPrimeIdeals_subset_primeIdeals R).trans
      (primeIdeals_subset_stronglyIrreducibleIdeals R))

variable (R) in
/-- The spectrum of maximal ideals satisfies `(m.i.p.)`. -/
theorem satisfiesMIP_maximalIdeals : SatisfiesMIP (maximalIdeals R) :=
  satisfiesMIP_of_subset_stronglyIrreducibleIdeals
    ((maximalIdeals_subset_primeIdeals R).trans
      (primeIdeals_subset_stronglyIrreducibleIdeals R))

/-- The property `(m.i.p.)` is equivalent to `hull X` sending binary meets of kernel ideals to
binary unions of hulls. -/
theorem satisfiesMIP_iff_hull_inf_eq_union (X : Set (Ideal R)) :
    SatisfiesMIP X ↔
      ∀ a ∈ Set.range (kernel (X := X)), ∀ b ∈ Set.range (kernel (X := X)),
        hull X a ∪ hull X b = hull X (a ⊓ b) := by
  rw [satisfiesMIP_iff]
  refine ⟨fun h a ha b hb ↦ Subset.antisymm (hull_union_subset_hull_inf X a b)
      fun s hs ↦ h a ha b hb s.asIdeal s.mem (mem_hull.mp hs),
    fun h a ha b hb s hs hab ↦ ?_⟩
  have hmem : (⟨s, hs⟩ : IdealSpace X) ∈ hull X a ∪ hull X b := by
    rw [h a ha b hb]; exact mem_hull.mpr hab
  exact hmem

/-- The hull-kernel closure of the empty set is empty if and only if `⊤ ∉ X`. -/
theorem hullKernel_empty_eq_empty_iff (X : Set (Ideal R)) :
    hullKernel X ∅ = ∅ ↔ (⊤ : Ideal R) ∉ X := by
  refine ⟨fun h htop ↦ ?_, hullKernel_empty⟩
  have hmem : (⟨⊤, htop⟩ : IdealSpace X) ∈ hullKernel X ∅ := by rw [mem_hullKernel, kernel_empty]
  rw [h] at hmem; exact hmem

/-- If `hullKernel X` is a Kuratowski closure operator, then the improper ideal `⊤` cannot belong
to `X`. -/
theorem top_notMem_of_isKuratowskiClosureOp_hullKernel {X : Set (Ideal R)}
    (hk : IsKuratowskiClosureOp (hullKernel X)) : (⊤ : Ideal R) ∉ X :=
  (hullKernel_empty_eq_empty_iff X).mp hk.empty

/-- For a collection `X` of proper ideals (`⊤ ∉ X`), the composite operator `hullKernel X` is a
Kuratowski closure operator if and only if `X` satisfies `(m.i.p.)`. -/
theorem isKuratowskiClosureOp_hullKernel_iff_satisfiesMIP {X : Set (Ideal R)}
    (hX : (⊤ : Ideal R) ∉ X) :
    IsKuratowskiClosureOp (hullKernel X) ↔ SatisfiesMIP X := by
  rw [isKuratowskiClosureOp_iff, isCechClosureOp_iff, satisfiesMIP_iff_hull_inf_eq_union]
  refine ⟨?_, fun h ↦ ⟨⟨hullKernel_empty hX, subset_hullKernel X, fun S T ↦ by
      rw [hullKernel_def, kernel_union, ← h (kernel S) ⟨S, rfl⟩ (kernel T) ⟨T, rfl⟩,
        ← hullKernel_def, ← hullKernel_def]⟩, hullKernel_hullKernel X⟩⟩
  rintro ⟨⟨_, _, hunion⟩, _⟩ _ ⟨S, rfl⟩ _ ⟨T, rfl⟩
  simpa only [hullKernel_def, kernel_union] using (hunion S T).symm

variable (R)

/-- The hull-kernel operator on `stronglyIrreducibleIdeals R` is a Kuratowski closure operator. -/
theorem isKuratowskiClosureOp_hullKernel_stronglyIrreducibleIdeals :
    IsKuratowskiClosureOp (hullKernel (stronglyIrreducibleIdeals R)) :=
  (isKuratowskiClosureOp_hullKernel_iff_satisfiesMIP
    (top_notMem_stronglyIrreducibleIdeals R)).mpr (satisfiesMIP_stronglyIrreducibleIdeals R)

/-- The hull-kernel operator on `primeIdeals R` is a Kuratowski closure operator. -/
theorem isKuratowskiClosureOp_hullKernel_primeIdeals :
    IsKuratowskiClosureOp (hullKernel (primeIdeals R)) :=
  (isKuratowskiClosureOp_hullKernel_iff_satisfiesMIP
    (top_notMem_primeIdeals R)).mpr (satisfiesMIP_primeIdeals R)

/-- The hull-kernel operator on `minimalPrimeIdeals R` is a Kuratowski closure operator. -/
theorem isKuratowskiClosureOp_hullKernel_minimalPrimeIdeals :
    IsKuratowskiClosureOp (hullKernel (minimalPrimeIdeals R)) :=
  (isKuratowskiClosureOp_hullKernel_iff_satisfiesMIP
    (top_notMem_minimalPrimeIdeals R)).mpr (satisfiesMIP_minimalPrimeIdeals R)

/-- The hull-kernel operator on `maximalIdeals R` is a Kuratowski closure operator. -/
theorem isKuratowskiClosureOp_hullKernel_maximalIdeals :
    IsKuratowskiClosureOp (hullKernel (maximalIdeals R)) :=
  (isKuratowskiClosureOp_hullKernel_iff_satisfiesMIP
    (top_notMem_maximalIdeals R)).mpr (satisfiesMIP_maximalIdeals R)

end MeetIrreducibilityAndKuratowski

/-! ### Hull-Kernel Topology and Coincidence with the Ideal-Space Topology -/

section HullKernelTopology

variable {R : Type*} [CommRing R]

/-- The hull-kernel (or Stone) topology on `IdealSpace X` induced by the Kuratowski closure
operator `hullKernel X` when `⊤ ∉ X` and `SatisfiesMIP X`. -/
@[instance_reducible]
def hullKernelTopology (X : Set (Ideal R)) (hX : (⊤ : Ideal R) ∉ X) (h : SatisfiesMIP X) :
    TopologicalSpace (IdealSpace X) :=
  cechClosureTopology (hullKernel X)
    ((isKuratowskiClosureOp_hullKernel_iff_satisfiesMIP hX).mpr h).isCechClosureOp

/-- Definitional equality unfolding `IdealSpace.hullKernelTopology`. -/
lemma hullKernelTopology_def (X : Set (Ideal R)) (hX : (⊤ : Ideal R) ∉ X) (h : SatisfiesMIP X) :
    hullKernelTopology X hX h =
      cechClosureTopology (hullKernel X)
        ((isKuratowskiClosureOp_hullKernel_iff_satisfiesMIP hX).mpr h).isCechClosureOp := rfl

/-- Open sets of `hullKernelTopology X hX h` are those whose complements are fixed by
`hullKernel X`. -/
theorem isOpen_hullKernelTopology_iff {X : Set (Ideal R)} (hX : (⊤ : Ideal R) ∉ X)
    (h : SatisfiesMIP X) (U : Set (IdealSpace X)) :
    @IsOpen _ (hullKernelTopology X hX h) U ↔ hullKernel X Uᶜ = Uᶜ :=
  isOpen_cechClosureTopology_iff _ U

/-- Closed sets of `hullKernelTopology X hX h` are the fixed points of `hullKernel X`. -/
theorem isClosed_hullKernelTopology_iff {X : Set (Ideal R)} (hX : (⊤ : Ideal R) ∉ X)
    (h : SatisfiesMIP X) (S : Set (IdealSpace X)) :
    @IsClosed _ (hullKernelTopology X hX h) S ↔ hullKernel X S = S :=
  isClosed_cechClosureTopology_iff _ S

/-- Topological closure in `hullKernelTopology X hX h` coincides with `hullKernel X`. -/
theorem closure_hullKernelTopology_eq {X : Set (Ideal R)} (hX : (⊤ : Ideal R) ∉ X)
    (h : SatisfiesMIP X) (S : Set (IdealSpace X)) :
    @closure _ (hullKernelTopology X hX h) S = hullKernel X S :=
  closure_cechClosureTopology_eq
    ((isKuratowskiClosureOp_hullKernel_iff_satisfiesMIP hX).mpr h) S

/-- Whenever `⊤ ∉ X` and `X` satisfies `(m.i.p.)`, the hull-kernel topology coincides with the
canonical ideal-space (coarse lower) topology `instTopologicalSpace`. -/
theorem hullKernelTopology_eq_instTopologicalSpace {X : Set (Ideal R)} (hX : (⊤ : Ideal R) ∉ X)
    (h : SatisfiesMIP X) :
    hullKernelTopology X hX h = (instTopologicalSpace : TopologicalSpace (IdealSpace X)) := by
  refine le_antisymm ?_ fun U hU ↦ ?_
  · rw [instTopologicalSpace_def]
    refine le_generateFrom ?_
    rintro U ⟨a, rfl⟩
    rw [isOpen_hullKernelTopology_iff, compl_compl, hullKernel_def, ← xRadical_def, hull_xRadical]
  · rw [isOpen_hullKernelTopology_iff] at hU
    exact (by rw [← hullKernel_def, hU, compl_compl] : U = (hull X (kernel Uᶜ))ᶜ) ▸
      isOpen_compl_hull X (kernel Uᶜ)

/-- Whenever `⊤ ∉ X` and `X` satisfies `(m.i.p.)`, a subset of `IdealSpace X` is closed if and
only if it belongs to `hullKernelCloseds X`. -/
theorem isClosed_iff_mem_hullKernelCloseds_of_satisfiesMIP {X : Set (Ideal R)}
    (hX : (⊤ : Ideal R) ∉ X) (h : SatisfiesMIP X) {C : Set (IdealSpace X)} :
    IsClosed C ↔ C ∈ hullKernelCloseds X := by
  rw [← hullKernelTopology_eq_instTopologicalSpace hX h, isClosed_hullKernelTopology_iff,
    mem_hullKernelCloseds_iff]
  exact ⟨fun hC ↦ ⟨C, hC⟩, fun ⟨S, hS⟩ ↦ by rw [← hS, hullKernel_hullKernel]⟩

/-- Whenever `⊤ ∉ X` and `X` satisfies `(m.i.p.)`, a subset of `IdealSpace X` is closed if and
only if it is a hull `hull X a`. -/
theorem isClosed_iff_mem_subbasicCloseds_of_satisfiesMIP {X : Set (Ideal R)}
    (hX : (⊤ : Ideal R) ∉ X) (h : SatisfiesMIP X) {C : Set (IdealSpace X)} :
    IsClosed C ↔ C ∈ subbasicCloseds X :=
  subbasicCloseds_eq_hullKernelCloseds X ▸
    isClosed_iff_mem_hullKernelCloseds_of_satisfiesMIP hX h

/-- Whenever `⊤ ∉ X` and `X` satisfies `(m.i.p.)`, topological closure in `IdealSpace X` coincides
with `hullKernel X`. -/
theorem closure_eq_hullKernel_of_satisfiesMIP {X : Set (Ideal R)} (hX : (⊤ : Ideal R) ∉ X)
    (h : SatisfiesMIP X) (S : Set (IdealSpace X)) :
    closure S = hullKernel X S := by
  rw [← hullKernelTopology_eq_instTopologicalSpace hX h]
  exact closure_hullKernelTopology_eq hX h S

end HullKernelTopology

/-! ### Kernel Image Characterization and Formalization Note Witnesses -/

section KernelImage

variable {R : Type*} [CommRing R]

private lemma image_asIdeal_preimage_eq {X : Set (Ideal R)} {S : Set (Ideal R)} (hS : S ⊆ X) :
    asIdeal '' ({s : IdealSpace X | s.asIdeal ∈ S}) = S :=
  Set.ext fun a ↦ ⟨fun ⟨_, hs, h⟩ ↦ h ▸ hs, fun ha ↦ ⟨⟨a, hS ha⟩, ha, rfl⟩⟩

/-- Under the standing assumption `⊤ ∉ X`, the range of `kernel` never equals `X`, because
`⊤ = kernel ∅` always belongs to `Set.range kernel`. -/
theorem range_kernel_ne_self {X : Set (Ideal R)} (hX : (⊤ : Ideal R) ∉ X) :
    Set.range (kernel (X := X)) ≠ X := fun hEq ↦ hX (hEq ▸ ⟨∅, kernel_empty X⟩)

/-- The collection of proper ideals of any commutative ring is closed under nonempty
intersections. -/
theorem properIdeals_sInf_mem {S : Set (Ideal R)} (hS : S ⊆ properIdeals R) (hne : S.Nonempty) :
    sInf S ∈ properIdeals R := by
  obtain ⟨I, hI⟩ := hne
  exact fun htop ↦ hS hI (top_le_iff.mp (htop ▸ sInf_le hI))

/-- Concrete counterexample on `R = ℤ`: `properIdeals ℤ` is closed under nonempty intersections,
yet `Set.range (kernel (X := properIdeals ℤ)) ≠ properIdeals ℤ`. -/
theorem not_range_kernel_eq_properIdeals_int :
    (∀ S ⊆ properIdeals ℤ, S.Nonempty → sInf S ∈ properIdeals ℤ) ∧
      Set.range (kernel (X := properIdeals ℤ)) ≠ properIdeals ℤ :=
  ⟨fun _ hS hne ↦ properIdeals_sInf_mem hS hne, range_kernel_ne_self (top_notMem_properIdeals ℤ)⟩

/-- Without excluding `⊤`, the literal equality `Set.range kernel = X` holds if and only if `X` is
closed under all intersections (including `sInf ∅ = ⊤`, which forces `⊤ ∈ X`). -/
theorem range_kernel_eq_self_iff (X : Set (Ideal R)) :
    Set.range (kernel (X := X)) = X ↔ ∀ S ⊆ X, sInf S ∈ X := by
  refine ⟨fun hEq S hS ↦ hEq ▸ ⟨{s : IdealSpace X | s.asIdeal ∈ S},
      by rw [kernel_def, image_asIdeal_preimage_eq hS]⟩,
    fun hcl ↦ Subset.antisymm
      (by rintro _ ⟨T, rfl⟩; exact hcl _ (by rintro _ ⟨s, _, rfl⟩; exact s.mem))
      fun _ ha ↦ mem_range_kernel_of_mem ha⟩

/-- Sharp characterization of `Set.range kernel`: `Set.range kernel = insert ⊤ X` if and only if
`X` is closed under nonempty intersections. -/
theorem range_kernel_eq_insert_top_iff (X : Set (Ideal R)) :
    Set.range (kernel (X := X)) = insert ⊤ X ↔ ∀ S ⊆ X, S.Nonempty → sInf S ∈ X := by
  refine ⟨fun hEq S hS hne ↦ ?_, fun hcl ↦ Subset.antisymm ?_ ?_⟩
  · have hmem : sInf S ∈ insert (⊤ : Ideal R) X :=
      hEq ▸ ⟨{s : IdealSpace X | s.asIdeal ∈ S}, by rw [kernel_def, image_asIdeal_preimage_eq hS]⟩
    rcases hmem with htop | hin
    · obtain ⟨a, haS⟩ := hne
      exact (top_le_iff.mp (htop ▸ sInf_le haS) ▸ htop) ▸ hS haS
    · exact hin
  · rintro _ ⟨T, rfl⟩
    rcases T.eq_empty_or_nonempty with rfl | hne
    · rw [kernel_empty]; exact mem_insert ⊤ X
    · exact Or.inr (hcl _ (by rintro _ ⟨s, _, rfl⟩; exact s.mem) (hne.image asIdeal))
  · rintro a (rfl | ha)
    · exact ⟨∅, kernel_empty X⟩
    · exact mem_range_kernel_of_mem ha

/-- Sharp characterization of the nonempty kernel image: `kernel` maps the nonempty subsets of
`IdealSpace X` onto `X` if and only if `X` is closed under nonempty intersections. -/
theorem image_kernel_nonempty_eq_iff (X : Set (Ideal R)) :
    kernel '' {S : Set (IdealSpace X) | S.Nonempty} = X ↔
      ∀ S ⊆ X, S.Nonempty → sInf S ∈ X := by
  refine ⟨fun hEq S hS ⟨a, haS⟩ ↦ hEq ▸ ⟨{s : IdealSpace X | s.asIdeal ∈ S},
      ⟨⟨a, hS haS⟩, haS⟩, by rw [kernel_def, image_asIdeal_preimage_eq hS]⟩,
    fun hcl ↦ Subset.antisymm (by
      rintro _ ⟨T, hT, rfl⟩
      exact hcl _ (by rintro _ ⟨s, _, rfl⟩; exact s.mem) (hT.image asIdeal))
      fun a ha ↦ ⟨{⟨a, ha⟩}, singleton_nonempty _, kernel_singleton ⟨a, ha⟩⟩⟩

end KernelImage

/-! ### Closed-Basis Characterization and Principal Closed Basis -/

section ClosedBasisCharacterization

variable {R : Type*} [CommRing R]

/-- If `hullKernelCloseds X` is a closed basis for some topology `τ` on `IdealSpace X`, then
topological closure in `τ` coincides with `hullKernel X`. -/
theorem closure_eq_hullKernel_of_isClosedBasis {X : Set (Ideal R)}
    {τ : TopologicalSpace (IdealSpace X)} (hB : @IsClosedBasis _ τ (hullKernelCloseds X))
    (T : Set (IdealSpace X)) : @closure _ τ T = hullKernel X T := by
  rw [@IsClosedBasis.closure_eq_sInter _ τ _ hB T]
  refine Subset.antisymm ?_ ?_
  · exact sInter_subset_of_mem ⟨hullKernel_mem_hullKernelCloseds X T, subset_hullKernel X T⟩
  · refine subset_sInter ?_
    rintro F ⟨⟨S, rfl⟩, hTS⟩
    simpa only [hullKernel_hullKernel] using monotone_hullKernel X hTS

/-- The composite operator `hullKernel X` is a Kuratowski closure operator if and only if
`hullKernelCloseds X` is a closed basis for `IdealSpace X` (endowed with `instTopologicalSpace`).
Both sides automatically entail `⊤ ∉ X`. -/
theorem isKuratowskiClosureOp_hullKernel_iff_isClosedBasis (X : Set (Ideal R)) :
    IsKuratowskiClosureOp (hullKernel X) ↔ IsClosedBasis (hullKernelCloseds X) := by
  refine ⟨fun hk ↦ ?_, fun hB ↦ ?_⟩
  · have hX : (⊤ : Ideal R) ∉ X := top_notMem_of_isKuratowskiClosureOp_hullKernel hk
    have hmip : SatisfiesMIP X :=
      (isKuratowskiClosureOp_hullKernel_iff_satisfiesMIP hX).mp hk
    rw [isClosedBasis_iff_forall_isClosed]
    refine ⟨fun F hF ↦ (isClosed_iff_mem_hullKernelCloseds_of_satisfiesMIP hX hmip).mpr hF,
      fun C hC ↦ ⟨{C}, singleton_subset_iff.mpr
        ((isClosed_iff_mem_hullKernelCloseds_of_satisfiesMIP hX hmip).mp hC), by simp⟩⟩
  · have hEq : hullKernel X = closure :=
      funext fun T ↦ (closure_eq_hullKernel_of_isClosedBasis hB T).symm
    rw [hEq]
    exact isKuratowskiClosureOp_closure

/-- The composite operator `hullKernel X` is a Kuratowski closure operator if and only if there
exists some topology `τ` on `IdealSpace X` for which `hullKernelCloseds X` is a closed basis. -/
theorem isKuratowskiClosureOp_hullKernel_iff_exists_isClosedBasis (X : Set (Ideal R)) :
    IsKuratowskiClosureOp (hullKernel X) ↔
      ∃ τ : TopologicalSpace (IdealSpace X), @IsClosedBasis _ τ (hullKernelCloseds X) := by
  refine ⟨fun hk ↦ ⟨instTopologicalSpace,
      (isKuratowskiClosureOp_hullKernel_iff_isClosedBasis X).mp hk⟩,
    fun ⟨τ, hB⟩ ↦ ?_⟩
  have hEq : hullKernel X = @closure _ τ :=
    funext fun T ↦ (closure_eq_hullKernel_of_isClosedBasis hB T).symm
  rw [hEq]
  exact @isKuratowskiClosureOp_closure _ τ

/-- Every hull `hull X a` equals the intersection of the principal hulls `hull X (Ideal.span {r})`
as `r` ranges over `a`. -/
theorem hull_eq_biInter_span_singleton (X : Set (Ideal R)) (a : Ideal R) :
    hull X a = ⋂ r ∈ (a : Set R), hull X (Ideal.span {r}) := by
  ext s
  simp only [mem_hull, Set.mem_iInter, Ideal.span_singleton_le_iff_mem]
  exact IsConcreteLE.le_iff

/-- Whenever `⊤ ∉ X` and `X` satisfies `(m.i.p.)`, the family of all principal hulls
`{hull X (Ideal.span {a}) | a : R}` forms a closed basis for `IdealSpace X`. -/
theorem isClosedBasis_hull_span_singleton_of_satisfiesMIP {X : Set (Ideal R)}
    (hX : (⊤ : Ideal R) ∉ X) (h : SatisfiesMIP X) :
    IsClosedBasis {hull X (Ideal.span {a}) | a : R} := by
  rw [isClosedBasis_iff_forall_isClosed]
  refine ⟨?_, fun C hC ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact isClosed_hull X (Ideal.span {a})
  · obtain ⟨I, rfl⟩ := (isClosed_iff_mem_subbasicCloseds_of_satisfiesMIP hX h).mp hC
    refine ⟨(fun r : R ↦ hull X (Ideal.span {r})) '' (I : Set R), ?_, ?_⟩
    · rintro _ ⟨r, _, rfl⟩
      exact ⟨r, rfl⟩
    · rw [sInter_image, ← hull_eq_biInter_span_singleton]

variable (R) in
/-- The collection `{hull (primeIdeals R) (Ideal.span {a}) | a : R}` of principal hulls forms a
closed basis for `IdealSpace (primeIdeals R)`. -/
theorem isClosedBasis_hull_principalIdeals_primeIdeals :
    IsClosedBasis {hull (primeIdeals R) (Ideal.span {a}) | a : R} :=
  isClosedBasis_hull_span_singleton_of_satisfiesMIP
    (top_notMem_primeIdeals R) (satisfiesMIP_primeIdeals R)

/-- Over the field `ZMod 2`, restricting to proper principal ideals `principalIdeals (ZMod 2)`
omits `Ideal.span {1} = ⊤`, so `hull (primeIdeals (ZMod 2)) '' principalIdeals (ZMod 2)` is not a
closed basis for `IdealSpace (primeIdeals (ZMod 2))`. -/
theorem not_isClosedBasis_image_principalIdeals_zmod2 :
    ¬ IsClosedBasis (hull (primeIdeals (ZMod 2)) '' principalIdeals (ZMod 2)) := by
  intro hB
  have hbotPrime : (⊥ : Ideal (ZMod 2)).IsPrime :=
    ⟨fun htop ↦ (by decide : (1 : ZMod 2) ≠ 0) (Ideal.mem_bot.mp (htop ▸ Submodule.mem_top)),
      fun {x y} hxy ↦ by
        simp only [Ideal.mem_bot] at hxy ⊢
        exact (by decide : ∀ a b : ZMod 2, a * b = 0 → a = 0 ∨ b = 0) x y hxy⟩
  have hmem : (⟨⊥, hbotPrime⟩ : IdealSpace (primeIdeals (ZMod 2))) ∈
      ⋂₀ (hull (primeIdeals (ZMod 2)) '' principalIdeals (ZMod 2)) := by
    rintro _ ⟨I, ⟨hne, _⟩, rfl⟩ x hx
    by_contra hx0
    have hx1 : x = 1 :=
      (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) x (fun h ↦ hx0 (Ideal.mem_bot.mpr h))
    exact hne (Ideal.eq_top_of_isUnit_mem I (hx1 ▸ hx) isUnit_one)
  rw [hB.sInter_eq_empty] at hmem; exact hmem

end ClosedBasisCharacterization

/-! ### Section 3 Examples: Spectra Failing `(m.i.p.)` -/

section Counterexamples

/-! #### Minimal Ideals of `ZMod 2 × ZMod 2 × ZMod 2` -/

private lemma mem_span_singleton_zmod2Prod_iff {e : ZMod 2 × ZMod 2 × ZMod 2}
    (hmul : ∀ r : ZMod 2 × ZMod 2 × ZMod 2, e * r = 0 ∨ e * r = e)
    {u : ZMod 2 × ZMod 2 × ZMod 2} : u ∈ Ideal.span {e} ↔ u = 0 ∨ u = e := by
  rw [Ideal.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ hmul r, fun hu ↦ hu.elim (fun h ↦ ⟨0, by simp [h]⟩)
    (fun h ↦ ⟨1, by simp [h]⟩)⟩

private lemma span_singleton_mem_minimalIdeals_zmod2Prod {e : ZMod 2 × ZMod 2 × ZMod 2}
    (he0 : e ≠ 0) (he1 : (1 : ZMod 2 × ZMod 2 × ZMod 2) ≠ e)
    (hmul : ∀ r : ZMod 2 × ZMod 2 × ZMod 2, e * r = 0 ∨ e * r = e) :
    Ideal.span {e} ∈ minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2) := by
  rw [mem_minimalIdeals]
  refine ⟨⟨fun hbot ↦ he0 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl)), fun J hJ ↦ ?_⟩,
    fun htop ↦ ?_⟩
  · by_contra hJne
    have hex : ∃ u ∈ J, u ≠ 0 := by
      by_contra hall; push Not at hall
      exact hJne (eq_bot_iff.mpr fun u hu ↦ Ideal.mem_bot.mpr (hall u hu))
    obtain ⟨u, huJ, hu0⟩ := hex
    have hue : u = e :=
      ((mem_span_singleton_zmod2Prod_iff hmul).mp (hJ.le huJ)).resolve_left hu0
    exact not_le_of_gt hJ ((Ideal.span_singleton_le_iff_mem J).mpr (hue ▸ huJ))
  · rcases (mem_span_singleton_zmod2Prod_iff hmul).mp (htop ▸ Submodule.mem_top) with h10 | h1e
    · exact (by decide : (1 : ZMod 2 × ZMod 2 × ZMod 2) ≠ 0) h10
    · exact he1 h1e

/-- The ideal generated by `(1, 0, 0)` is a proper minimal ideal of
`ZMod 2 × ZMod 2 × ZMod 2`. -/
theorem span_fst_mem_minimalIdeals_zmod2Prod :
    Ideal.span {((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2)} ∈
      minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2) :=
  span_singleton_mem_minimalIdeals_zmod2Prod (by decide) (by decide) (by decide)

/-- The ideal generated by `(0, 1, 0)` is a proper minimal ideal of
`ZMod 2 × ZMod 2 × ZMod 2`. -/
theorem span_snd_fst_mem_minimalIdeals_zmod2Prod :
    Ideal.span {((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2)} ∈
      minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2) :=
  span_singleton_mem_minimalIdeals_zmod2Prod (by decide) (by decide) (by decide)

/-- The ideal generated by `(0, 0, 1)` is a proper minimal ideal of
`ZMod 2 × ZMod 2 × ZMod 2`. -/
theorem span_snd_snd_mem_minimalIdeals_zmod2Prod :
    Ideal.span {((0, 0, 1) : ZMod 2 × ZMod 2 × ZMod 2)} ∈
      minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2) :=
  span_singleton_mem_minimalIdeals_zmod2Prod (by decide) (by decide) (by decide)

/-- In `ZMod 2 × ZMod 2 × ZMod 2`, the minimal ideals `x = ⟨(1, 0, 0)⟩`, `y = ⟨(0, 1, 0)⟩`, and
`z = ⟨(0, 0, 1)⟩` satisfy `x ⊓ y ≤ z`, `¬ x ≤ z`, and `¬ y ≤ z`. -/
theorem minimalIdeals_zmod2Prod_counterexample :
    let x : Ideal (ZMod 2 × ZMod 2 × ZMod 2) := Ideal.span {((1, 0, 0) : _)}
    let y : Ideal (ZMod 2 × ZMod 2 × ZMod 2) := Ideal.span {((0, 1, 0) : _)}
    let z : Ideal (ZMod 2 × ZMod 2 × ZMod 2) := Ideal.span {((0, 0, 1) : _)}
    x ⊓ y ≤ z ∧ ¬ x ≤ z ∧ ¬ y ≤ z := by
  refine ⟨fun u ⟨hux, huy⟩ ↦ ?_, fun hxz ↦ ?_, fun hyz ↦ ?_⟩
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hux
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp huy
    have hu0 : u = 0 := by
      ext
      · simpa using congrArg Prod.fst hs
      · simpa using congrArg (fun p : ZMod 2 × ZMod 2 × ZMod 2 ↦ p.2.1) hr
      · simpa using congrArg (fun p : ZMod 2 × ZMod 2 × ZMod 2 ↦ p.2.2) hr
    exact hu0 ▸ Submodule.zero_mem _
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hxz (Ideal.subset_span rfl))
    have := congrArg Prod.fst hr; simp at this
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hyz (Ideal.subset_span rfl))
    have := congrArg (fun p : ZMod 2 × ZMod 2 × ZMod 2 ↦ p.2.1) hr; simp at this

/-- The spectrum `minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2)` fails `(m.i.p.)`. -/
theorem not_satisfiesMIP_minimalIdeals_zmod2Prod :
    ¬ SatisfiesMIP (minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2)) := fun hmip ↦ by
  obtain ⟨hle, hnx, hny⟩ := minimalIdeals_zmod2Prod_counterexample
  rcases hmip _ (mem_range_kernel_of_mem span_fst_mem_minimalIdeals_zmod2Prod)
      _ (mem_range_kernel_of_mem span_snd_fst_mem_minimalIdeals_zmod2Prod)
      _ span_snd_snd_mem_minimalIdeals_zmod2Prod hle with h | h
  · exact hnx h
  · exact hny h

private lemma not_isKuratowski_of_not_mip {R : Type*} [CommRing R] {X : Set (Ideal R)}
    (h : ¬ SatisfiesMIP X) : ¬ IsKuratowskiClosureOp (hullKernel X) :=
  fun hk ↦ h ((isKuratowskiClosureOp_hullKernel_iff_satisfiesMIP
    (top_notMem_of_isKuratowskiClosureOp_hullKernel hk)).mp hk)

/-- The hull-kernel operator on `minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2)` is not a Kuratowski
closure operator. -/
theorem not_isKuratowskiClosureOp_hullKernel_minimalIdeals_zmod2Prod :
    ¬ IsKuratowskiClosureOp (hullKernel (minimalIdeals (ZMod 2 × ZMod 2 × ZMod 2))) :=
  not_isKuratowski_of_not_mip not_satisfiesMIP_minimalIdeals_zmod2Prod

/-! #### Proper, Principal, Finitely Generated, and Radical Ideals of `ℤ` -/

private lemma span_int_ne_top {n : ℤ} (hn : n ≠ 1 ∧ n ≠ -1) : Ideal.span ({n} : Set ℤ) ≠ ⊤ :=
  fun htop ↦ by rw [Ideal.span_singleton_eq_top, Int.isUnit_iff] at htop; omega

private lemma not_satisfiesMIP_of_two_three_six_mem {X : Set (Ideal ℤ)}
    (h2 : Ideal.span {(2 : ℤ)} ∈ X) (h3 : Ideal.span {(3 : ℤ)} ∈ X)
    (h6 : Ideal.span {(6 : ℤ)} ∈ X) : ¬ SatisfiesMIP X := by
  intro hmip
  have hle : Ideal.span {(2 : ℤ)} ⊓ Ideal.span {(3 : ℤ)} ≤ Ideal.span {(6 : ℤ)} := by
    intro n ⟨hn2, hn3⟩
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hn2
    obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp hn3
    exact Ideal.mem_span_singleton.mpr ⟨k - m, by omega⟩
  rcases hmip _ (mem_range_kernel_of_mem h2) _ (mem_range_kernel_of_mem h3) _ h6 hle with
    h | h <;> obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (h (Ideal.subset_span rfl)) <;> omega

private lemma prime_two_int : Prime (2 : ℤ) := by
  refine ⟨by decide, fun h ↦ by rw [Int.isUnit_iff] at h; omega, fun a b ⟨q, hq⟩ ↦ ?_⟩
  have hmod : (a * b) % 2 = 0 := by omega
  rw [Int.mul_emod] at hmod
  by_cases ha : a % 2 = 0
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha)
  · have ha1 : a % 2 = 1 := by omega
    rw [ha1] at hmod; exact Or.inr (Int.dvd_of_emod_eq_zero (by omega))

private lemma prime_three_int : Prime (3 : ℤ) := by
  refine ⟨by decide, fun h ↦ by rw [Int.isUnit_iff] at h; omega, fun a b ⟨q, hq⟩ ↦ ?_⟩
  have hmod : (a * b) % 3 = 0 := by omega
  rw [Int.mul_emod] at hmod
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha0 | ha | ha
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha0)
  all_goals rcases hb with hb0 | hb | hb; · exact Or.inr (Int.dvd_of_emod_eq_zero hb0)
  all_goals rw [ha, hb] at hmod; omega

private lemma isRadical_span_int_of_prime {p : ℤ} (hp : Prime p) :
    (Ideal.span ({p} : Set ℤ)).IsRadical := fun _ ⟨_, hk⟩ ↦
  Ideal.mem_span_singleton.mpr (hp.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hk))

private lemma isRadical_span_six_int : (Ideal.span {(6 : ℤ)}).IsRadical := by
  intro x ⟨k, hk⟩
  rw [Ideal.mem_span_singleton] at hk ⊢
  obtain ⟨a, ha⟩ := prime_two_int.dvd_of_dvd_pow (dvd_trans ⟨3, by norm_num⟩ hk)
  obtain ⟨b, hb⟩ := prime_three_int.dvd_of_dvd_pow (dvd_trans ⟨2, by norm_num⟩ hk)
  exact ⟨a - b, by omega⟩

/-- The spectrum `properIdeals ℤ` fails `(m.i.p.)`. -/
theorem not_satisfiesMIP_properIdeals_int : ¬ SatisfiesMIP (properIdeals ℤ) :=
  not_satisfiesMIP_of_two_three_six_mem
    (span_int_ne_top (by omega)) (span_int_ne_top (by omega)) (span_int_ne_top (by omega))

/-- The hull-kernel operator on `properIdeals ℤ` is not a Kuratowski closure operator. -/
theorem not_isKuratowskiClosureOp_hullKernel_properIdeals_int :
    ¬ IsKuratowskiClosureOp (hullKernel (properIdeals ℤ)) :=
  not_isKuratowski_of_not_mip not_satisfiesMIP_properIdeals_int

/-- The spectrum `principalIdeals ℤ` fails `(m.i.p.)`. -/
theorem not_satisfiesMIP_principalIdeals_int : ¬ SatisfiesMIP (principalIdeals ℤ) :=
  not_satisfiesMIP_of_two_three_six_mem ⟨span_int_ne_top (by omega), ⟨⟨2, rfl⟩⟩⟩
    ⟨span_int_ne_top (by omega), ⟨⟨3, rfl⟩⟩⟩ ⟨span_int_ne_top (by omega), ⟨⟨6, rfl⟩⟩⟩

/-- The hull-kernel operator on `principalIdeals ℤ` is not a Kuratowski closure operator. -/
theorem not_isKuratowskiClosureOp_hullKernel_principalIdeals_int :
    ¬ IsKuratowskiClosureOp (hullKernel (principalIdeals ℤ)) :=
  not_isKuratowski_of_not_mip not_satisfiesMIP_principalIdeals_int

/-- The spectrum `fgIdeals ℤ` fails `(m.i.p.)`. -/
theorem not_satisfiesMIP_fgIdeals_int : ¬ SatisfiesMIP (fgIdeals ℤ) :=
  not_satisfiesMIP_of_two_three_six_mem
    (principalIdeals_subset_fgIdeals ℤ ⟨span_int_ne_top (by omega), ⟨⟨2, rfl⟩⟩⟩)
    (principalIdeals_subset_fgIdeals ℤ ⟨span_int_ne_top (by omega), ⟨⟨3, rfl⟩⟩⟩)
    (principalIdeals_subset_fgIdeals ℤ ⟨span_int_ne_top (by omega), ⟨⟨6, rfl⟩⟩⟩)

/-- The hull-kernel operator on `fgIdeals ℤ` is not a Kuratowski closure operator. -/
theorem not_isKuratowskiClosureOp_hullKernel_fgIdeals_int :
    ¬ IsKuratowskiClosureOp (hullKernel (fgIdeals ℤ)) :=
  not_isKuratowski_of_not_mip not_satisfiesMIP_fgIdeals_int

/-- The spectrum `radicalIdeals ℤ` fails `(m.i.p.)`. -/
theorem not_satisfiesMIP_radicalIdeals_int : ¬ SatisfiesMIP (radicalIdeals ℤ) :=
  not_satisfiesMIP_of_two_three_six_mem
    ⟨span_int_ne_top (by omega), isRadical_span_int_of_prime prime_two_int⟩
    ⟨span_int_ne_top (by omega), isRadical_span_int_of_prime prime_three_int⟩
    ⟨span_int_ne_top (by omega), isRadical_span_six_int⟩

/-- The hull-kernel operator on `radicalIdeals ℤ` is not a Kuratowski closure operator. -/
theorem not_isKuratowskiClosureOp_hullKernel_radicalIdeals_int :
    ¬ IsKuratowskiClosureOp (hullKernel (radicalIdeals ℤ)) :=
  not_isKuratowski_of_not_mip not_satisfiesMIP_radicalIdeals_int

/-! #### Irreducible and Primary Ideals of `Polynomial ℤ` -/

private lemma coeff_mul_one_intPoly (f g : Polynomial ℤ) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]

private lemma mem_span_four_X_sq_iff (f : Polynomial ℤ) :
    f ∈ Ideal.span {(4 : Polynomial ℤ), Polynomial.X ^ 2} ↔
      (4 : ℤ) ∣ f.coeff 0 ∧ (4 : ℤ) ∣ f.coeff 1 := by
  refine ⟨fun hf ↦ ?_, fun ⟨⟨c0, hc0⟩, ⟨c1, hc1⟩⟩ ↦ ?_⟩
  · refine Submodule.span_induction ?_ ⟨dvd_zero 4, dvd_zero 4⟩
      (fun _ _ _ _ ⟨hp0, hp1⟩ ⟨hq0, hq1⟩ ↦
        ⟨by simpa using dvd_add hp0 hq0, by simpa using dvd_add hp1 hq1⟩)
      (fun r p _ ⟨hp0, hp1⟩ ↦ by
        rw [smul_eq_mul, Polynomial.mul_coeff_zero, coeff_mul_one_intPoly]
        exact ⟨dvd_mul_of_dvd_right hp0 _,
          dvd_add (dvd_mul_of_dvd_right hp1 _) (dvd_mul_of_dvd_right hp0 _)⟩) hf
    rintro _ (rfl | rfl)
    · exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
    · exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  · let i : Ideal (Polynomial ℤ) := Ideal.span {(4 : Polynomial ℤ), Polynomial.X ^ 2}
    have h4 : (4 : Polynomial ℤ) ∈ i := Ideal.subset_span (Or.inl rfl)
    have hX2 : (Polynomial.X : Polynomial ℤ) ^ 2 ∈ i := Ideal.subset_span (Or.inr rfl)
    let g : Polynomial ℤ := f - Polynomial.C (f.coeff 0) - Polynomial.C (f.coeff 1) * Polynomial.X
    obtain ⟨q, hq⟩ : (Polynomial.X : Polynomial ℤ) ^ 2 ∣ g := by
      rw [Polynomial.X_pow_dvd_iff]; intro d hd; interval_cases d
      · simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_mul_X_zero,
          sub_self]
      · simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_succ, Polynomial.coeff_mul_X,
          Polynomial.coeff_C_zero, sub_zero, sub_self]
    have h0_mem : Polynomial.C (f.coeff 0) ∈ i := by
      rw [hc0, map_mul, map_ofNat]; exact i.mul_mem_right (Polynomial.C c0) h4
    have h1_mem : Polynomial.C (f.coeff 1) * Polynomial.X ∈ i := by
      rw [hc1, map_mul, map_ofNat, mul_assoc]
      exact i.mul_mem_right (Polynomial.C c1 * Polynomial.X) h4
    exact (by dsimp only [g]; ring : f = g + Polynomial.C (f.coeff 0) +
        Polynomial.C (f.coeff 1) * Polynomial.X) ▸
      i.add_mem (i.add_mem (hq ▸ i.mul_mem_right q hX2) h0_mem) h1_mem

private lemma span_four_X_sq_ne_top : Ideal.span {(4 : Polynomial ℤ), Polynomial.X ^ 2} ≠ ⊤ := by
  intro htop
  obtain ⟨⟨k, hk⟩, _⟩ := (mem_span_four_X_sq_iff 1).mp (htop ▸ Submodule.mem_top)
  simp at hk; omega

private lemma dvd_four_of_dvd_four_mul_odd {a b : ℤ} (hb : ¬ (2 : ℤ) ∣ b) (h : (4 : ℤ) ∣ a * b) :
    (4 : ℤ) ∣ a := by
  have hb2 : b % 2 = 1 := by have : b % 2 ≠ 0 := fun h0 ↦ hb (Int.dvd_of_emod_eq_zero h0); omega
  obtain ⟨q, hq⟩ := h
  have hmod : (a * b) % 4 = 0 := by omega
  rw [Int.mul_emod] at hmod
  have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
  refine Int.dvd_of_emod_eq_zero ?_
  rcases ha4 with ha0 | ha | ha | ha
  · exact ha0
  all_goals rcases hb4 with hb | hb <;> simp [ha, hb] at hmod

private lemma two_X_mem_of_span_four_X_sq_lt {J : Ideal (Polynomial ℤ)}
    (hJ : Ideal.span {(4 : Polynomial ℤ), Polynomial.X ^ 2} < J) :
    (2 : Polynomial ℤ) * Polynomial.X ∈ J := by
  let i : Ideal (Polynomial ℤ) := Ideal.span {(4 : Polynomial ℤ), Polynomial.X ^ 2}
  have h4J : (4 : Polynomial ℤ) ∈ J := hJ.le (Ideal.subset_span (Or.inl rfl))
  have hX2J : (Polynomial.X : Polynomial ℤ) ^ 2 ∈ J := hJ.le (Ideal.subset_span (Or.inr rfl))
  obtain ⟨f, hfJ, hfi⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hJ)
  have hfg : f - Polynomial.C (f.coeff 0) - Polynomial.C (f.coeff 1) * Polynomial.X ∈ i :=
    (mem_span_four_X_sq_iff _).mpr
      ⟨by simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_mul_X_zero,
          sub_self, dvd_zero],
       by simp only [Polynomial.coeff_sub, Polynomial.coeff_C_succ, Polynomial.coeff_mul_X,
          Polynomial.coeff_C_zero, sub_zero, sub_self, dvd_zero]⟩
  have hlin : Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X ∈ J :=
    (by ring : Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X =
      f - (f - Polynomial.C (f.coeff 0) - Polynomial.C (f.coeff 1) * Polynomial.X)) ▸
      J.sub_mem hfJ (hJ.le hfg)
  have h2X_of_not_dvd4 : ∀ c : ℤ, ¬ (4 : ℤ) ∣ c → Polynomial.C c * Polynomial.X ∈ J →
      (2 : Polynomial ℤ) * Polynomial.X ∈ J := fun c hc hmem ↦ by
    have hc4 : c % 4 ≠ 0 := fun h ↦ hc (Int.dvd_of_emod_eq_zero h)
    have hmod2 : ∀ d : ℤ, d % 4 = 2 → Polynomial.C d * Polynomial.X ∈ J →
        (2 : Polynomial ℤ) * Polynomial.X ∈ J := fun d hd hdJ ↦ by
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, d = 4 * m + 2 := ⟨d / 4, by omega⟩
      exact (by simp [map_add, map_mul]; ring : (2 : Polynomial ℤ) * Polynomial.X =
        Polynomial.C (4 * m + 2) * Polynomial.X -
          (4 : Polynomial ℤ) * (Polynomial.C m * Polynomial.X)) ▸
        J.sub_mem hdJ (J.mul_mem_right _ h4J)
    by_cases hc2 : c % 4 = 2
    · exact hmod2 c hc2 hmem
    · exact hmod2 (2 * c) (by omega)
        ((by simp [map_mul, mul_assoc] : Polynomial.C (2 * c) * Polynomial.X =
          (2 : Polynomial ℤ) * (Polynomial.C c * Polynomial.X)) ▸ J.mul_mem_left 2 hmem)
  by_cases h0 : (4 : ℤ) ∣ f.coeff 0
  · obtain ⟨m, hm⟩ := h0
    have hC0 : Polynomial.C (f.coeff 0) ∈ J := by
      rw [hm, map_mul, map_ofNat]; exact J.mul_mem_right _ h4J
    exact h2X_of_not_dvd4 (f.coeff 1)
      (fun h1 ↦ hfi ((mem_span_four_X_sq_iff f).mpr ⟨⟨m, hm⟩, h1⟩))
      (by simpa using J.sub_mem hlin hC0)
  · exact h2X_of_not_dvd4 (f.coeff 0) h0
      ((by ring : Polynomial.C (f.coeff 0) * Polynomial.X =
          Polynomial.X * (Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X) -
            Polynomial.C (f.coeff 1) * Polynomial.X ^ 2) ▸
        J.sub_mem (J.mul_mem_left Polynomial.X hlin) (J.mul_mem_left _ hX2J))

/-- The ideal `⟨4, X^2⟩` of `ℤ[X]` is irreducible (`InfIrred`). -/
theorem span_four_X_sq_mem_irreducibleIdeals_intPolynomial :
    Ideal.span {(4 : Polynomial ℤ), Polynomial.X ^ 2} ∈ irreducibleIdeals (Polynomial ℤ) := by
  rw [mem_irreducibleIdeals]
  refine ⟨by rw [isMax_iff_eq_top]; exact span_four_X_sq_ne_top, fun J K hJK ↦ ?_⟩
  by_contra hne
  push Not at hne
  have h2X : (2 : Polynomial ℤ) * Polynomial.X ∈
      Ideal.span {(4 : Polynomial ℤ), Polynomial.X ^ 2} :=
    hJK ▸ ⟨two_X_mem_of_span_four_X_sq_lt (lt_of_le_of_ne (hJK ▸ inf_le_left) (Ne.symm hne.1)),
      two_X_mem_of_span_four_X_sq_lt (lt_of_le_of_ne (hJK ▸ inf_le_right) (Ne.symm hne.2))⟩
  obtain ⟨_, ⟨m, hm⟩⟩ := (mem_span_four_X_sq_iff ((2 : Polynomial ℤ) * Polynomial.X)).mp h2X
  have hc1 : ((2 : Polynomial ℤ) * Polynomial.X).coeff 1 = 2 := by simp
  rw [hc1] at hm; omega

/-- The ideal `⟨4, X^2⟩` of `ℤ[X]` is primary. -/
theorem span_four_X_sq_mem_primaryIdeals_intPolynomial :
    Ideal.span {(4 : Polynomial ℤ), Polynomial.X ^ 2} ∈ primaryIdeals (Polynomial ℤ) := by
  rw [mem_primaryIdeals, Ideal.isPrimary_iff]
  refine ⟨span_four_X_sq_ne_top, fun {f g} hfg ↦ ?_⟩
  obtain ⟨h0, h1⟩ := (mem_span_four_X_sq_iff (f * g)).mp hfg
  rw [Polynomial.mul_coeff_zero] at h0; rw [coeff_mul_one_intPoly] at h1
  by_cases hg2 : (2 : ℤ) ∣ g.coeff 0
  · obtain ⟨k, hk⟩ := hg2
    refine Or.inr ⟨2, (mem_span_four_X_sq_iff (g ^ 2)).mpr ?_⟩
    rw [sq, Polynomial.mul_coeff_zero, coeff_mul_one_intPoly, hk]
    exact ⟨⟨k * k, by ring⟩, ⟨k * g.coeff 1, by ring⟩⟩
  · have hf0 : (4 : ℤ) ∣ f.coeff 0 := dvd_four_of_dvd_four_mul_odd hg2 h0
    have hf1g0 : (4 : ℤ) ∣ f.coeff 1 * g.coeff 0 := by
      simpa using dvd_sub h1 (dvd_mul_of_dvd_left hf0 (g.coeff 1))
    exact Or.inl ((mem_span_four_X_sq_iff f).mpr ⟨hf0, dvd_four_of_dvd_four_mul_odd hg2 hf1g0⟩)

private lemma span_X_sub_C_eq_ker_eval (c : ℤ) :
    Ideal.span {Polynomial.X - Polynomial.C c} = RingHom.ker (Polynomial.evalRingHom c) := by
  ext f
  rw [Ideal.mem_span_singleton, RingHom.mem_ker, Polynomial.coe_evalRingHom,
    Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]

/-- The ideal `⟨X + 2⟩` of `ℤ[X]` is prime. -/
theorem span_X_add_two_mem_primeIdeals_intPolynomial :
    Ideal.span {Polynomial.X + (2 : Polynomial ℤ)} ∈ primeIdeals (Polynomial ℤ) := by
  have hEq : Ideal.span {Polynomial.X + (2 : Polynomial ℤ)} =
      RingHom.ker (Polynomial.evalRingHom (-2 : ℤ)) := by
    rw [← span_X_sub_C_eq_ker_eval (-2)]; simp [sub_neg_eq_add]
  rw [mem_primeIdeals, hEq]
  exact RingHom.ker_isPrime _

/-- The ideal `⟨X - 2⟩` of `ℤ[X]` is prime. -/
theorem span_X_sub_two_mem_primeIdeals_intPolynomial :
    Ideal.span {Polynomial.X - (2 : Polynomial ℤ)} ∈ primeIdeals (Polynomial ℤ) := by
  have hEq : Ideal.span {Polynomial.X - (2 : Polynomial ℤ)} =
      RingHom.ker (Polynomial.evalRingHom (2 : ℤ)) := by
    rw [← span_X_sub_C_eq_ker_eval 2]; simp
  rw [mem_primeIdeals, hEq]
  exact RingHom.ker_isPrime _

/-- In `ℤ[X]`, `⟨X + 2⟩ ⊓ ⟨X - 2⟩ ≤ ⟨4, X^2⟩`. -/
theorem span_X_add_two_inf_X_sub_two_le_span_four_X_sq :
    Ideal.span {Polynomial.X + (2 : Polynomial ℤ)} ⊓
        Ideal.span {Polynomial.X - (2 : Polynomial ℤ)} ≤
      Ideal.span {(4 : Polynomial ℤ), Polynomial.X ^ 2} := by
  intro f ⟨hf1, hf2⟩
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf1
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hf2
  have hev : ((Polynomial.X + (2 : Polynomial ℤ)) * g).eval 2 = 0 := by rw [hq]; simp
  have hg0 : g.eval 2 = 0 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat] at hev; omega
  obtain ⟨h, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hg0
  have hEq : (Polynomial.X + (2 : Polynomial ℤ)) * ((Polynomial.X - Polynomial.C (2 : ℤ)) * h) =
      (Polynomial.X ^ 2 - (4 : Polynomial ℤ)) * h := by simp only [map_ofNat]; ring
  rw [hEq]
  exact Ideal.mul_mem_right h _
    (Submodule.sub_mem _ (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inl rfl)))

/-- In `ℤ[X]`, `⟨X + 2⟩` is not contained in `⟨4, X^2⟩`. -/
theorem not_span_X_add_two_le_span_four_X_sq :
    ¬ Ideal.span {Polynomial.X + (2 : Polynomial ℤ)} ≤
      Ideal.span {(4 : Polynomial ℤ), Polynomial.X ^ 2} := fun hle ↦ by
  obtain ⟨⟨k, hk⟩, _⟩ :=
    (mem_span_four_X_sq_iff (Polynomial.X + 2)).mp (hle (Ideal.subset_span rfl))
  simp at hk; omega

/-- In `ℤ[X]`, `⟨X - 2⟩` is not contained in `⟨4, X^2⟩`. -/
theorem not_span_X_sub_two_le_span_four_X_sq :
    ¬ Ideal.span {Polynomial.X - (2 : Polynomial ℤ)} ≤
      Ideal.span {(4 : Polynomial ℤ), Polynomial.X ^ 2} := fun hle ↦ by
  obtain ⟨⟨k, hk⟩, _⟩ :=
    (mem_span_four_X_sq_iff (Polynomial.X - 2)).mp (hle (Ideal.subset_span rfl))
  simp at hk; omega

private lemma span_four_X_sq_notMem_stronglyIrreducibleIdeals :
    Ideal.span {(4 : Polynomial ℤ), Polynomial.X ^ 2} ∉ stronglyIrreducibleIdeals (Polynomial ℤ) :=
  fun hmem ↦ by
    rcases (mem_stronglyIrreducibleIdeals.mp hmem).2
        span_X_add_two_inf_X_sub_two_le_span_four_X_sq with h1 | h2
    · exact not_span_X_add_two_le_span_four_X_sq h1
    · exact not_span_X_sub_two_le_span_four_X_sq h2

/-- The spectrum of irreducible ideals of `ℤ[X]` is not contained in the spectrum of strongly
irreducible ideals of `ℤ[X]`. -/
theorem not_irreducibleIdeals_subset_stronglyIrreducibleIdeals_intPolynomial :
    ¬ irreducibleIdeals (Polynomial ℤ) ⊆ stronglyIrreducibleIdeals (Polynomial ℤ) :=
  fun hsub ↦ span_four_X_sq_notMem_stronglyIrreducibleIdeals
    (hsub span_four_X_sq_mem_irreducibleIdeals_intPolynomial)

/-- The spectrum of primary ideals of `ℤ[X]` is not contained in the spectrum of strongly
irreducible ideals of `ℤ[X]`. -/
theorem not_primaryIdeals_subset_stronglyIrreducibleIdeals_intPolynomial :
    ¬ primaryIdeals (Polynomial ℤ) ⊆ stronglyIrreducibleIdeals (Polynomial ℤ) :=
  fun hsub ↦ span_four_X_sq_notMem_stronglyIrreducibleIdeals
    (hsub span_four_X_sq_mem_primaryIdeals_intPolynomial)

private lemma not_satisfiesMIP_of_intPoly_witness {X : Set (Ideal (Polynomial ℤ))}
    (ha : Ideal.span {Polynomial.X + (2 : Polynomial ℤ)} ∈ X)
    (hb : Ideal.span {Polynomial.X - (2 : Polynomial ℤ)} ∈ X)
    (hi : Ideal.span {(4 : Polynomial ℤ), Polynomial.X ^ 2} ∈ X) : ¬ SatisfiesMIP X :=
  fun hmip ↦ by
    rcases hmip _ (mem_range_kernel_of_mem ha) _ (mem_range_kernel_of_mem hb) _ hi
        span_X_add_two_inf_X_sub_two_le_span_four_X_sq with h1 | h2
    · exact not_span_X_add_two_le_span_four_X_sq h1
    · exact not_span_X_sub_two_le_span_four_X_sq h2

/-- The spectrum `irreducibleIdeals (Polynomial ℤ)` fails `(m.i.p.)`. -/
theorem not_satisfiesMIP_irreducibleIdeals_intPolynomial :
    ¬ SatisfiesMIP (irreducibleIdeals (Polynomial ℤ)) :=
  not_satisfiesMIP_of_intPoly_witness
    (stronglyIrreducibleIdeals_subset_irreducibleIdeals _
      (primeIdeals_subset_stronglyIrreducibleIdeals _ span_X_add_two_mem_primeIdeals_intPolynomial))
    (stronglyIrreducibleIdeals_subset_irreducibleIdeals _
      (primeIdeals_subset_stronglyIrreducibleIdeals _ span_X_sub_two_mem_primeIdeals_intPolynomial))
    span_four_X_sq_mem_irreducibleIdeals_intPolynomial

/-- The hull-kernel operator on `irreducibleIdeals (Polynomial ℤ)` is not a Kuratowski closure
operator. -/
theorem not_isKuratowskiClosureOp_hullKernel_irreducibleIdeals_intPolynomial :
    ¬ IsKuratowskiClosureOp (hullKernel (irreducibleIdeals (Polynomial ℤ))) :=
  not_isKuratowski_of_not_mip not_satisfiesMIP_irreducibleIdeals_intPolynomial

/-- The spectrum `primaryIdeals (Polynomial ℤ)` fails `(m.i.p.)`. -/
theorem not_satisfiesMIP_primaryIdeals_intPolynomial :
    ¬ SatisfiesMIP (primaryIdeals (Polynomial ℤ)) :=
  not_satisfiesMIP_of_intPoly_witness
    (primeIdeals_subset_primaryIdeals _ span_X_add_two_mem_primeIdeals_intPolynomial)
    (primeIdeals_subset_primaryIdeals _ span_X_sub_two_mem_primeIdeals_intPolynomial)
    span_four_X_sq_mem_primaryIdeals_intPolynomial

/-- The hull-kernel operator on `primaryIdeals (Polynomial ℤ)` is not a Kuratowski closure
operator. -/
theorem not_isKuratowskiClosureOp_hullKernel_primaryIdeals_intPolynomial :
    ¬ IsKuratowskiClosureOp (hullKernel (primaryIdeals (Polynomial ℤ))) :=
  not_isKuratowski_of_not_mip not_satisfiesMIP_primaryIdeals_intPolynomial

end Counterexamples

end IdealSpace

end Papers.arxiv_2203_09586

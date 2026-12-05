module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bijan Davvaz, Amartya Goswami, and
Karin-Therese Howell, "Primitive Hyperideals and Hyperstructure spaces of hyperrings",
arXiv:2212.14770 (v1), https://arxiv.org/abs/2212.14770. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14770.HyperstructureSpace

/-!
# Functoriality, Quotient Homeomorphisms, and Density in Hyperstructure Spaces

This module formalizes Sections 4.10–4.13 (`main.tex`, lines 413–452)
of Bijan Davvaz, Amartya Goswami, and Karin-Therese Howell, *Primitive Hyperideals and
Hyperstructure spaces of hyperrings* (`arXiv:2212.14770v1`), strictly inside
`namespace Papers.arxiv_2212_14770`, on top of `Papers.arxiv_2212_14770.HyperstructureSpace`.
All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations and source correspondence
1. **Prime radical and Jacobson radical**: `primeRadical`, `primeRadical_def`,
   `mem_primeRadical`, `primeRadical_eq_nilradical`, `mem_primeRadical_of_isNilpotent`,
   `jacobsonRadical`, `jacobsonRadical_def`, `mem_jacobsonRadical`,
   `primeRadical_le_jacobsonRadical`.
2. **Contravariant functoriality on $\mathrm{Prim}(R)$ (Prop. 4.10, ,
   `lines 415–425`)**: `PrimSpectrum.comap`, `PrimSpectrum.comap_def`,
   `PrimSpectrum.comap_asHyperideal`, `PrimSpectrum.mem_comap`,
   `PrimSpectrum.preimage_comap_hull`, `PrimSpectrum.continuous_comap`,
   `PrimSpectrum.comapOfSurjective`, `PrimSpectrum.comapOfSurjective_def`,
   `PrimSpectrum.comapOfSurjective_asHyperideal`, `PrimSpectrum.mem_comapOfSurjective`,
   `PrimSpectrum.preimage_comapOfSurjective_hull`, `PrimSpectrum.continuous_comapOfSurjective`,
   `PrimSpectrum.comapOfSurjective_injective`, `PrimSpectrum.range_comapOfSurjective`,
   `PrimSpectrum.image_comapOfSurjective_hull`, `PrimSpectrum.isClosedMap_comapOfSurjective`,
   `PrimSpectrum.isClosedEmbedding_comapOfSurjective`.
3. **Closed-hull and quotient homeomorphisms (Prop. 4.11, `lines 427–439`)**:
   `PrimSpectrum.homeomorphHullKerOfSurjective`,
   `PrimSpectrum.coe_homeomorphHullKerOfSurjective_apply`,
   `PrimSpectrum.homeomorphHullKerOfSurjective_symm_asHyperideal`,
   `PrimSpectrum.quotientHomeomorphHull`, `PrimSpectrum.hullHomeomorphQuotient`,
   `PrimSpectrum.coe_quotientHomeomorphHull_apply`,
   `PrimSpectrum.hullHomeomorphQuotient_asHyperideal`.
4. **Quotient homeomorphisms modulo radical hyperideals (Cor. 4.12, `lines 441–443`)**:
   `PrimSpectrum.hull_eq_univ_iff`, `PrimSpectrum.homeomorphQuotientOfLeJacobson`,
   `PrimSpectrum.homeomorphQuotientPrimeRadical`, `PrimSpectrum.homeomorphQuotientNilradical`,
   `PrimSpectrum.homeomorphQuotientJacobsonRadical`.
5. **Closure and density of spectral images (Prop. 4.13, `lines 445–451`)**:
   `PrimSpectrum.kernel_range_comap`, `PrimSpectrum.closure_range_comap`,
   `PrimSpectrum.dense_range_comap_iff`,
   `PrimSpectrum.dense_range_comap_of_comap_jacobsonRadical_le_primeRadical`,
   `PrimSpectrum.closure_range_comapOfSurjective`, `PrimSpectrum.dense_range_comapOfSurjective_iff`,
   `PrimSpectrum.dense_range_comapOfSurjective_of_ker_le_primeRadical`.

## Formalization Notes
1. **Primitive preimages in Proposition 4.10 (, `lines 415–425`)**: Over an
   arbitrary non-surjective strong homomorphism $\phi : R \to R'$, restricting scalars of a simple
   $R'$-hypermodule along $\phi$ need not preserve simplicity, so $\phi^{-1}(\mathfrak{p})$ need
   not belong to $\mathrm{Prim}(R)$. We formalize continuity of $\phi_*$ whenever $\phi^{-1}$
   maps $\mathrm{Prim}(R')$ into $\mathrm{Prim}(R)$ (`PrimSpectrum.continuous_comap`) and
   unconditional well-definedness, continuity, and closed embedding whenever $\phi$ is surjective
   (`PrimSpectrum.continuous_comapOfSurjective`,
   `PrimSpectrum.isClosedEmbedding_comapOfSurjective`).
2. **Jacobson radical vs. nilradical in Proposition 4.13 (`lines 445–451`)**: The closure of
   $\phi_*(\mathrm{Prim}(R'))$ is $\mathrm{hull}(\phi^{-1}(\mathcal{J}(R')))$, which equals
   $\mathrm{Prim}(R)$ if and only if $\phi^{-1}(\mathcal{J}(R')) \subseteq \mathcal{J}(R)$
   (`PrimSpectrum.dense_range_comap_iff`), specializing for surjective $\phi$ to $\ker(\phi)
   \subseteq \mathcal{J}(R)$ (`PrimSpectrum.dense_range_comapOfSurjective_iff`). Containment in the
   prime radical / nilradical is sufficient
   (`PrimSpectrum.dense_range_comap_of_comap_jacobsonRadical_le_primeRadical`,
   `PrimSpectrum.dense_range_comapOfSurjective_of_ker_le_primeRadical`), but not necessary.
-/

public section

namespace Papers.arxiv_2212_14770

universe u v w

/-! ### Section 1: Prime Radical and Jacobson Radical of a Krasner Hyperring -/

section Radicals

/-- Prime radical of a non-unital Krasner hyperring `R`, defined as the intersection of all prime
two-sided hyperideals of `R`. -/
def primeRadical (R : Type u) [NonUnitalKrasnerHyperring R] : Hyperideal R :=
  sInf {P : Hyperideal R | P.IsPrime}

lemma primeRadical_def (R : Type u) [NonUnitalKrasnerHyperring R] :
    primeRadical R = sInf {P : Hyperideal R | P.IsPrime} := by
  rfl

/-- Elementwise membership in `primeRadical R`: `x` lies in `primeRadical R` if and only if `x`
belongs to every prime two-sided hyperideal of `R`. -/
@[simp, grind =] theorem mem_primeRadical {R : Type u} [NonUnitalKrasnerHyperring R] {x : R} :
    x ∈ primeRadical R ↔ ∀ P : Hyperideal R, P.IsPrime → x ∈ P := by
  rw [primeRadical_def, hyperideal_mem_sInf]
  rfl

/-- The prime radical is contained in every prime two-sided hyperideal of `R`. -/
theorem primeRadical_le_of_isPrime {R : Type u} [NonUnitalKrasnerHyperring R]
    {P : Hyperideal R} (hP : P.IsPrime) : primeRadical R ≤ P :=
  fun _ hx ↦ mem_primeRadical.mp hx P hP

/-- Over a commutative unital Krasner hyperring `R`, `primeRadical R` coincides with the nilradical
`Hyperideal.nilradical R`. -/
theorem primeRadical_eq_nilradical {R : Type u} [CommKrasnerHyperring R] :
    primeRadical R = Hyperideal.nilradical R := by
  rw [primeRadical_def, Hyperideal.nilradical_eq_sInf]

/-- Every nilpotent element of a commutative unital Krasner hyperring `R` belongs to
`primeRadical R`. -/
theorem mem_primeRadical_of_isNilpotent {R : Type u} [CommKrasnerHyperring R] {x : R}
    (hx : IsNilpotent x) : x ∈ primeRadical R := by
  rw [primeRadical_eq_nilradical, Hyperideal.mem_nilradical_iff]
  exact hx

/-- Jacobson radical $\mathcal{J}(R) = \bigcap_{\mathfrak{p} \in \mathrm{Prim}(R)} \mathfrak{p}$ of
a non-unital Krasner hyperring `R`, defined as the kernel hyperideal of the entire primitive
spectrum `PrimSpectrum R`. -/
def jacobsonRadical (R : Type u) [NonUnitalKrasnerHyperring R] : Hyperideal R :=
  PrimSpectrum.kernel (Set.univ : Set (PrimSpectrum R))

lemma jacobsonRadical_def (R : Type u) [NonUnitalKrasnerHyperring R] :
    jacobsonRadical R = PrimSpectrum.kernel (Set.univ : Set (PrimSpectrum R)) := by
  rfl

/-- Elementwise membership in `jacobsonRadical R`: `x` lies in `jacobsonRadical R` if and only if
`x` belongs to every primitive two-sided hyperideal of `R`. -/
@[simp, grind =] theorem mem_jacobsonRadical {R : Type u} [NonUnitalKrasnerHyperring R] {x : R} :
    x ∈ jacobsonRadical R ↔ ∀ p : PrimSpectrum R, x ∈ p.asHyperideal := by
  simp [jacobsonRadical_def]

/-- The Jacobson radical is contained in every primitive two-sided hyperideal of `R`. -/
theorem jacobsonRadical_le_of_isPrimitive {R : Type u} [NonUnitalKrasnerHyperring R]
    {P : Hyperideal R} (hP : IsPrimitive P) : jacobsonRadical R ≤ P :=
  fun _ hx ↦ mem_jacobsonRadical.mp hx ⟨P, hP⟩

/-- Since every primitive two-sided hyperideal is prime, `primeRadical R` is always contained in
`jacobsonRadical R`. -/
theorem primeRadical_le_jacobsonRadical {R : Type u} [NonUnitalKrasnerHyperring R] :
    primeRadical R ≤ jacobsonRadical R :=
  fun _ hx ↦ mem_jacobsonRadical.mpr fun p ↦ mem_primeRadical.mp hx p.asHyperideal p.isPrime

end Radicals

/-! ### Section 2: Contravariant Functoriality on `PrimSpectrum` -/

namespace PrimSpectrum

section ComapGeneral
variable {R : Type u} {S : Type v} {T : Type w} [NonUnitalKrasnerHyperring R]
  [NonUnitalKrasnerHyperring S] [NonUnitalKrasnerHyperring T]

/-- Contravariant spectral map $\phi_* : \mathrm{Prim}(S) \to \mathrm{Prim}(R)$ induced by a
strong Krasner homomorphism `φ : KrasnerHom R S` whenever `Hyperideal.comap φ` preserves
primitivity on `PrimSpectrum S`. -/
def comap (φ : KrasnerHom R S)
    (hφ : ∀ q : PrimSpectrum S, IsPrimitive (Hyperideal.comap φ q.asHyperideal))
    (q : PrimSpectrum S) : PrimSpectrum R where
  asHyperideal := Hyperideal.comap φ q.asHyperideal
  isPrimitive := hφ q

lemma comap_def (φ : KrasnerHom R S)
    (hφ : ∀ q : PrimSpectrum S, IsPrimitive (Hyperideal.comap φ q.asHyperideal))
    (q : PrimSpectrum S) :
    comap φ hφ q = ⟨Hyperideal.comap φ q.asHyperideal, hφ q⟩ := by
  rfl

/-- Underlying two-sided hyperideal of `comap φ hφ q`. -/
@[simp, grind =] theorem comap_asHyperideal (φ : KrasnerHom R S)
    (hφ : ∀ q : PrimSpectrum S, IsPrimitive (Hyperideal.comap φ q.asHyperideal))
    (q : PrimSpectrum S) :
    (comap φ hφ q).asHyperideal = Hyperideal.comap φ q.asHyperideal := by
  rw [comap_def]

/-- Elementwise membership in `comap φ hφ q`. -/
@[simp, grind =] theorem mem_comap {φ : KrasnerHom R S}
    {hφ : ∀ q : PrimSpectrum S, IsPrimitive (Hyperideal.comap φ q.asHyperideal)}
    {q : PrimSpectrum S} {x : R} :
    x ∈ comap φ hφ q ↔ φ x ∈ q.asHyperideal := by
  rw [← mem_asHyperideal, comap_asHyperideal, Hyperideal.mem_comap]

/-- Preimage of a closed hull `hull I` under `comap φ hφ` equals `hull (Hyperideal.map φ I)`. -/
theorem preimage_comap_hull (φ : KrasnerHom R S)
    (hφ : ∀ q : PrimSpectrum S, IsPrimitive (Hyperideal.comap φ q.asHyperideal))
    (I : Hyperideal R) :
    (comap φ hφ) ⁻¹' hull I = hull (Hyperideal.map φ I) := by
  ext q
  simp only [Set.mem_preimage, mem_hull, comap_asHyperideal, (Hyperideal.gc_map_comap φ).le_iff_le]

/-- Whenever `Hyperideal.comap φ` maps `PrimSpectrum S` into `PrimSpectrum R`, the induced map
`comap φ hφ : PrimSpectrum S → PrimSpectrum R` is continuous for the Jacobson topology. -/
theorem continuous_comap (φ : KrasnerHom R S)
    (hφ : ∀ q : PrimSpectrum S, IsPrimitive (Hyperideal.comap φ q.asHyperideal)) :
    Continuous (comap φ hφ) :=
  continuous_iff_isClosed.mpr fun C hC ↦ by
    obtain ⟨I, rfl⟩ := isClosed_iff_exists_hull.mp hC
    rw [preimage_comap_hull]
    exact isClosed_hull (Hyperideal.map φ I)

/-- Functoriality on identity homomorphisms: `comap (KrasnerHom.id R)` is the identity map on
`PrimSpectrum R`. -/
@[simp] theorem comap_id
    (hid : ∀ p : PrimSpectrum R, IsPrimitive (Hyperideal.comap (KrasnerHom.id R) p.asHyperideal)) :
    comap (KrasnerHom.id R) hid = id := by
  ext p x
  simp

/-- Functoriality on compositions: `comap (ψ.comp φ)` equals `(comap φ hφ) ∘ (comap ψ hψ)`. -/
theorem comap_comp (φ : KrasnerHom R S) (ψ : KrasnerHom S T)
    (hφ : ∀ q : PrimSpectrum S, IsPrimitive (Hyperideal.comap φ q.asHyperideal))
    (hψ : ∀ r : PrimSpectrum T, IsPrimitive (Hyperideal.comap ψ r.asHyperideal))
    (hψφ : ∀ r : PrimSpectrum T, IsPrimitive (Hyperideal.comap (ψ.comp φ) r.asHyperideal)) :
    comap (ψ.comp φ) hψφ = comap φ hφ ∘ comap ψ hψ := by
  ext r x
  simp [KrasnerHom.comp_apply]

end ComapGeneral

section ComapSurjective
variable {R : Type u} {S : Type v} [NonUnitalKrasnerHyperring R] [NonUnitalKrasnerHyperring S]

/-- Contravariant spectral map $\phi_* : \mathrm{Prim}(S) \to \mathrm{Prim}(R)$ induced
unconditionally by any surjective strong Krasner homomorphism `φ : KrasnerHom R S`. -/
def comapOfSurjective (φ : KrasnerHom R S) (hφ : Function.Surjective φ) :
    PrimSpectrum S → PrimSpectrum R :=
  comap φ fun q ↦ isPrimitive_comap_of_surjective hφ q.isPrimitive

lemma comapOfSurjective_def (φ : KrasnerHom R S) (hφ : Function.Surjective φ) :
    comapOfSurjective φ hφ =
      comap φ fun q ↦ isPrimitive_comap_of_surjective hφ q.isPrimitive := by
  rfl

/-- Underlying two-sided hyperideal of `comapOfSurjective φ hφ q`. -/
@[simp, grind =] theorem comapOfSurjective_asHyperideal (φ : KrasnerHom R S)
    (hφ : Function.Surjective φ) (q : PrimSpectrum S) :
    (comapOfSurjective φ hφ q).asHyperideal = Hyperideal.comap φ q.asHyperideal := by
  rw [comapOfSurjective_def, comap_asHyperideal]

/-- Elementwise membership in `comapOfSurjective φ hφ q`. -/
@[simp, grind =] theorem mem_comapOfSurjective {φ : KrasnerHom R S}
    {hφ : Function.Surjective φ} {q : PrimSpectrum S} {x : R} :
    x ∈ comapOfSurjective φ hφ q ↔ φ x ∈ q.asHyperideal := by
  rw [comapOfSurjective_def, mem_comap]

/-- Preimage of `hull I` under `comapOfSurjective φ hφ` equals `hull (Hyperideal.map φ I)`. -/
theorem preimage_comapOfSurjective_hull (φ : KrasnerHom R S) (hφ : Function.Surjective φ)
    (I : Hyperideal R) :
    (comapOfSurjective φ hφ) ⁻¹' hull I = hull (Hyperideal.map φ I) := by
  rw [comapOfSurjective_def, preimage_comap_hull]

/-- Every surjective strong Krasner homomorphism `φ : KrasnerHom R S` induces a continuous map
`comapOfSurjective φ hφ : PrimSpectrum S → PrimSpectrum R`. -/
theorem continuous_comapOfSurjective (φ : KrasnerHom R S) (hφ : Function.Surjective φ) :
    Continuous (comapOfSurjective φ hφ) := by
  rw [comapOfSurjective_def]
  exact continuous_comap _ _

/-- For a surjective strong Krasner homomorphism `φ : KrasnerHom R S`, the induced spectral map
`comapOfSurjective φ hφ` is injective. -/
theorem comapOfSurjective_injective (φ : KrasnerHom R S) (hφ : Function.Surjective φ) :
    Function.Injective (comapOfSurjective φ hφ) := fun q₁ q₂ h ↦ by
  apply PrimSpectrum.ext
  have hcomap : Hyperideal.comap φ q₁.asHyperideal = Hyperideal.comap φ q₂.asHyperideal := by
    simpa only [comapOfSurjective_asHyperideal] using congrArg asHyperideal h
  calc q₁.asHyperideal
    _ = Hyperideal.map φ (Hyperideal.comap φ q₁.asHyperideal) :=
        (hyperideal_map_comap_of_surjective hφ q₁.asHyperideal).symm
    _ = Hyperideal.map φ (Hyperideal.comap φ q₂.asHyperideal) :=
        congrArg (Hyperideal.map φ) hcomap
    _ = q₂.asHyperideal := hyperideal_map_comap_of_surjective hφ q₂.asHyperideal

/-- The range of `comapOfSurjective φ hφ` in `PrimSpectrum R` is `hull (Hyperideal.ker φ)`. -/
theorem range_comapOfSurjective (φ : KrasnerHom R S) (hφ : Function.Surjective φ) :
    Set.range (comapOfSurjective φ hφ) = hull (Hyperideal.ker φ) := by
  ext p
  simp only [Set.mem_range, mem_hull]
  refine ⟨?_, fun hker ↦ ?_⟩
  · rintro ⟨q, rfl⟩ x hx
    rw [comapOfSurjective_asHyperideal, Hyperideal.mem_comap, Hyperideal.mem_ker.mp hx]
    exact q.asHyperideal.zero_mem
  · refine ⟨⟨Hyperideal.map φ p.asHyperideal,
        isPrimitive_map_of_surjective hφ p.isPrimitive hker⟩, ?_⟩
    apply PrimSpectrum.ext
    rw [comapOfSurjective_asHyperideal, Hyperideal.comap_map_of_ker_le hφ hker]

/-- Direct image of a closed hull `hull J` under `comapOfSurjective φ hφ` equals
`hull (Hyperideal.comap φ J)`. -/
theorem image_comapOfSurjective_hull (φ : KrasnerHom R S) (hφ : Function.Surjective φ)
    (J : Hyperideal S) :
    (comapOfSurjective φ hφ) '' hull J = hull (Hyperideal.comap φ J) := by
  ext p
  simp only [Set.mem_image, mem_hull]
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro ⟨q, hJq, rfl⟩
    rw [comapOfSurjective_asHyperideal]
    exact (Hyperideal.gc_map_comap φ).monotone_u hJq
  · have hker_le : Hyperideal.ker φ ≤ Hyperideal.comap φ J := fun x hx ↦
      Hyperideal.mem_comap.mpr (by rw [Hyperideal.mem_ker.mp hx]; exact J.zero_mem)
    have hker : Hyperideal.ker φ ≤ p.asHyperideal := hker_le.trans hle
    refine ⟨⟨Hyperideal.map φ p.asHyperideal,
        isPrimitive_map_of_surjective hφ p.isPrimitive hker⟩, ?_, ?_⟩
    · rw [← hyperideal_map_comap_of_surjective hφ J]
      exact (Hyperideal.gc_map_comap φ).monotone_l hle
    · apply PrimSpectrum.ext
      rw [comapOfSurjective_asHyperideal, Hyperideal.comap_map_of_ker_le hφ hker]

/-- For a surjective strong Krasner homomorphism `φ : KrasnerHom R S`, `comapOfSurjective φ hφ` is
a closed map. -/
theorem isClosedMap_comapOfSurjective (φ : KrasnerHom R S) (hφ : Function.Surjective φ) :
    IsClosedMap (comapOfSurjective φ hφ) := fun C hC ↦ by
  obtain ⟨J, rfl⟩ := isClosed_iff_exists_hull.mp hC
  rw [image_comapOfSurjective_hull]
  exact isClosed_hull (Hyperideal.comap φ J)

/-- Every surjective strong Krasner homomorphism `φ : KrasnerHom R S` induces a closed topological
embedding `PrimSpectrum S → PrimSpectrum R` onto `hull (Hyperideal.ker φ)`. -/
theorem isClosedEmbedding_comapOfSurjective (φ : KrasnerHom R S) (hφ : Function.Surjective φ) :
    Topology.IsClosedEmbedding (comapOfSurjective φ hφ) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_comapOfSurjective φ hφ)
    (comapOfSurjective_injective φ hφ)
    (isClosedMap_comapOfSurjective φ hφ)

end ComapSurjective

/-! ### Section 3: Closed-Hull and Quotient Homeomorphisms -/

section QuotientHomeomorphisms
variable {R : Type u} {S : Type v} [NonUnitalKrasnerHyperring R] [NonUnitalKrasnerHyperring S]

/-- For a surjective strong Krasner homomorphism `φ : KrasnerHom R S`, `PrimSpectrum S` is
homeomorphic to the closed subspace `hull (Hyperideal.ker φ)` of `PrimSpectrum R`. -/
noncomputable def homeomorphHullKerOfSurjective (φ : KrasnerHom R S)
    (hφ : Function.Surjective φ) :
    PrimSpectrum S ≃ₜ hull (Hyperideal.ker φ) :=
  (isClosedEmbedding_comapOfSurjective φ hφ).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_comapOfSurjective φ hφ))

/-- Underlying point in `PrimSpectrum R` of `homeomorphHullKerOfSurjective φ hφ q`. -/
@[simp, grind =] theorem coe_homeomorphHullKerOfSurjective_apply (φ : KrasnerHom R S)
    (hφ : Function.Surjective φ) (q : PrimSpectrum S) :
    ((homeomorphHullKerOfSurjective φ hφ q : hull (Hyperideal.ker φ)) : PrimSpectrum R) =
      comapOfSurjective φ hφ q := by
  rfl

/-- Underlying hyperideal in `S` of the inverse image `(homeomorphHullKerOfSurjective φ hφ).symm p`.
-/
@[simp, grind =] theorem homeomorphHullKerOfSurjective_symm_asHyperideal (φ : KrasnerHom R S)
    (hφ : Function.Surjective φ) (p : hull (Hyperideal.ker φ)) :
    ((homeomorphHullKerOfSurjective φ hφ).symm p).asHyperideal =
      Hyperideal.map φ p.1.asHyperideal := by
  have h : comapOfSurjective φ hφ ((homeomorphHullKerOfSurjective φ hφ).symm p) = p.1 :=
    congrArg Subtype.val ((homeomorphHullKerOfSurjective φ hφ).apply_symm_apply p)
  have hcomap :
      Hyperideal.comap φ ((homeomorphHullKerOfSurjective φ hφ).symm p).asHyperideal =
        p.1.asHyperideal := by
    simpa only [comapOfSurjective_asHyperideal] using congrArg asHyperideal h
  rw [← hyperideal_map_comap_of_surjective hφ
    ((homeomorphHullKerOfSurjective φ hφ).symm p).asHyperideal, hcomap]

/-- For any two-sided hyperideal `I` of `R`, `PrimSpectrum (R ⧸ I)` is homeomorphic to the closed
subspace `hull I` of `PrimSpectrum R`. -/
noncomputable def quotientHomeomorphHull (I : Hyperideal R) :
    PrimSpectrum (R ⧸ I) ≃ₜ hull I :=
  (homeomorphHullKerOfSurjective (Hyperideal.mkQ I) (Hyperideal.mkQ_surjective I)).trans
    (Homeomorph.setCongr (congrArg hull (Hyperideal.ker_mkQ I)))

/-- Inverse homeomorphism identifying the closed subspace `hull I` of `PrimSpectrum R` with
`PrimSpectrum (R ⧸ I)`. -/
noncomputable def hullHomeomorphQuotient (I : Hyperideal R) :
    hull I ≃ₜ PrimSpectrum (R ⧸ I) :=
  (quotientHomeomorphHull I).symm

/-- Underlying point in `PrimSpectrum R` of `quotientHomeomorphHull I q`. -/
@[simp, grind =] theorem coe_quotientHomeomorphHull_apply (I : Hyperideal R)
    (q : PrimSpectrum (R ⧸ I)) :
    ((quotientHomeomorphHull I q : hull I) : PrimSpectrum R) =
      comapOfSurjective (Hyperideal.mkQ I) (Hyperideal.mkQ_surjective I) q := by
  rfl

/-- Underlying hyperideal in `R ⧸ I` of `hullHomeomorphQuotient I p`. -/
@[simp, grind =] theorem hullHomeomorphQuotient_asHyperideal (I : Hyperideal R) (p : hull I) :
    (hullHomeomorphQuotient I p).asHyperideal =
      Hyperideal.map (Hyperideal.mkQ I) p.1.asHyperideal := by
  have h : comapOfSurjective (Hyperideal.mkQ I) (Hyperideal.mkQ_surjective I)
      (hullHomeomorphQuotient I p) = p.1 :=
    congrArg Subtype.val ((quotientHomeomorphHull I).apply_symm_apply p)
  have hcomap :
      Hyperideal.comap (Hyperideal.mkQ I) (hullHomeomorphQuotient I p).asHyperideal =
        p.1.asHyperideal := by
    simpa only [comapOfSurjective_asHyperideal] using congrArg asHyperideal h
  rw [← hyperideal_map_comap_of_surjective (Hyperideal.mkQ_surjective I)
    (hullHomeomorphQuotient I p).asHyperideal, hcomap]

end QuotientHomeomorphisms

/-! ### Section 4: Homeomorphisms Modulo Radical Hyperideals -/

section RadicalHomeomorphisms
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- The closed hull `hull I` equals the entire space `Set.univ : Set (PrimSpectrum R)` if and
only if `I` is contained in `jacobsonRadical R`. -/
theorem hull_eq_univ_iff {I : Hyperideal R} :
    hull I = Set.univ ↔ I ≤ jacobsonRadical R := by
  rw [Set.eq_univ_iff_forall]
  exact ⟨fun h _ hx ↦ mem_jacobsonRadical.mpr fun p ↦ mem_hull.mp (h p) hx,
    fun h p ↦ mem_hull.mpr fun _ hx ↦ mem_jacobsonRadical.mp (h hx) p⟩

/-- For any two-sided hyperideal `I` contained in `jacobsonRadical R`, `PrimSpectrum R` is
homeomorphic to `PrimSpectrum (R ⧸ I)`. -/
noncomputable def homeomorphQuotientOfLeJacobson {I : Hyperideal R}
    (hI : I ≤ jacobsonRadical R) :
    PrimSpectrum R ≃ₜ PrimSpectrum (R ⧸ I) :=
  (Homeomorph.Set.univ (PrimSpectrum R)).symm.trans
    ((Homeomorph.setCongr (hull_eq_univ_iff.mpr hI).symm).trans (hullHomeomorphQuotient I))

/-- Over any non-unital Krasner hyperring `R`, `PrimSpectrum R` is homeomorphic to
`PrimSpectrum (R ⧸ primeRadical R)`. -/
noncomputable def homeomorphQuotientPrimeRadical :
    PrimSpectrum R ≃ₜ PrimSpectrum (R ⧸ primeRadical R) :=
  homeomorphQuotientOfLeJacobson primeRadical_le_jacobsonRadical

/-- Over any commutative unital Krasner hyperring `R`, `PrimSpectrum R` is homeomorphic to
`PrimSpectrum (R ⧸ Hyperideal.nilradical R)`. -/
noncomputable def homeomorphQuotientNilradical {R : Type u} [CommKrasnerHyperring R] :
    PrimSpectrum R ≃ₜ PrimSpectrum (R ⧸ Hyperideal.nilradical R) :=
  homeomorphQuotientOfLeJacobson
    (primeRadical_eq_nilradical (R := R) ▸ primeRadical_le_jacobsonRadical)

/-- Over any non-unital Krasner hyperring `R`, `PrimSpectrum R` is homeomorphic to
`PrimSpectrum (R ⧸ jacobsonRadical R)`. -/
noncomputable def homeomorphQuotientJacobsonRadical :
    PrimSpectrum R ≃ₜ PrimSpectrum (R ⧸ jacobsonRadical R) :=
  homeomorphQuotientOfLeJacobson le_rfl

end RadicalHomeomorphisms

/-! ### Section 5: Closure and Density of Spectral Images -/

section Density
variable {R : Type u} {S : Type v} [NonUnitalKrasnerHyperring R] [NonUnitalKrasnerHyperring S]

/-- The kernel hyperideal of the spectral image `Set.range (comap φ hφ)` equals
`Hyperideal.comap φ (jacobsonRadical S)`. -/
theorem kernel_range_comap (φ : KrasnerHom R S)
    (hφ : ∀ q : PrimSpectrum S, IsPrimitive (Hyperideal.comap φ q.asHyperideal)) :
    kernel (Set.range (comap φ hφ)) = Hyperideal.comap φ (jacobsonRadical S) :=
  SetLike.ext fun _ ↦ by
    simp only [mem_kernel, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      comap_asHyperideal, Hyperideal.mem_comap, mem_jacobsonRadical]

/-- Topological closure of `Set.range (comap φ hφ)` in `PrimSpectrum R` equals
`hull (Hyperideal.comap φ (jacobsonRadical S))`. -/
theorem closure_range_comap (φ : KrasnerHom R S)
    (hφ : ∀ q : PrimSpectrum S, IsPrimitive (Hyperideal.comap φ q.asHyperideal)) :
    closure (Set.range (comap φ hφ)) = hull (Hyperideal.comap φ (jacobsonRadical S)) := by
  rw [closure_eq_cl, cl_def, kernel_range_comap]

/-- Exact density criterion for `comap φ hφ`: `Set.range (comap φ hφ)` is dense in
`PrimSpectrum R` if and only if `Hyperideal.comap φ (jacobsonRadical S) ≤ jacobsonRadical R`. -/
theorem dense_range_comap_iff (φ : KrasnerHom R S)
    (hφ : ∀ q : PrimSpectrum S, IsPrimitive (Hyperideal.comap φ q.asHyperideal)) :
    Dense (Set.range (comap φ hφ)) ↔
      Hyperideal.comap φ (jacobsonRadical S) ≤ jacobsonRadical R := by
  rw [dense_iff_closure_eq, closure_range_comap, hull_eq_univ_iff]

/-- Sufficient prime-radical density criterion for `comap φ hφ`: if
`Hyperideal.comap φ (jacobsonRadical S) ≤ primeRadical R`, then `Set.range (comap φ hφ)` is
dense in `PrimSpectrum R`. -/
theorem dense_range_comap_of_comap_jacobsonRadical_le_primeRadical (φ : KrasnerHom R S)
    (hφ : ∀ q : PrimSpectrum S, IsPrimitive (Hyperideal.comap φ q.asHyperideal))
    (hle : Hyperideal.comap φ (jacobsonRadical S) ≤ primeRadical R) :
    Dense (Set.range (comap φ hφ)) :=
  (dense_range_comap_iff φ hφ).mpr (hle.trans primeRadical_le_jacobsonRadical)

/-- Topological closure of `Set.range (comapOfSurjective φ hφ)` in `PrimSpectrum R` equals
`hull (Hyperideal.ker φ)`. -/
theorem closure_range_comapOfSurjective (φ : KrasnerHom R S) (hφ : Function.Surjective φ) :
    closure (Set.range (comapOfSurjective φ hφ)) = hull (Hyperideal.ker φ) := by
  rw [range_comapOfSurjective, (isClosed_hull (Hyperideal.ker φ)).closure_eq]

/-- Exact density criterion for a surjective strong Krasner homomorphism `φ : KrasnerHom R S`:
`Set.range (comapOfSurjective φ hφ)` is dense in `PrimSpectrum R` if and only if
`Hyperideal.ker φ ≤ jacobsonRadical R`. -/
theorem dense_range_comapOfSurjective_iff (φ : KrasnerHom R S) (hφ : Function.Surjective φ) :
    Dense (Set.range (comapOfSurjective φ hφ)) ↔ Hyperideal.ker φ ≤ jacobsonRadical R := by
  rw [dense_iff_closure_eq, closure_range_comapOfSurjective, hull_eq_univ_iff]

/-- Sufficient prime-radical density criterion for a surjective strong Krasner homomorphism
`φ : KrasnerHom R S`: if `Hyperideal.ker φ ≤ primeRadical R`, then
`Set.range (comapOfSurjective φ hφ)` is dense in `PrimSpectrum R`. -/
theorem dense_range_comapOfSurjective_of_ker_le_primeRadical (φ : KrasnerHom R S)
    (hφ : Function.Surjective φ) (hle : Hyperideal.ker φ ≤ primeRadical R) :
    Dense (Set.range (comapOfSurjective φ hφ)) :=
  (dense_range_comapOfSurjective_iff φ hφ).mpr (hle.trans primeRadical_le_jacobsonRadical)

end Density

end PrimSpectrum

end Papers.arxiv_2212_14770

end

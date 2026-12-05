module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Cohomology of
   modified Rota-Baxter Leibniz algebra of weight $\lambda$", arXiv:2211.07944,
   https://arxiv.org/abs/2211.07944. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07944.Cohomology

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Module

/-!
# Abelian Extensions of Modified Rota–Baxter Leibniz Algebras of Weight `λ`

This module formalizes Section 6 (`\label{sec6}`, lines 476–605) of Bibhash Mondal and Ripan Saha,
*"Cohomology of modified Rota-Baxter Leibniz algebra of weight $\lambda$"* (`arXiv:2211.07944`):
the trivial-bracket modified Rota–Baxter Leibniz algebra `(V, 0, T_V)`, abelian extensions
`0 → (V, 0, T_V) → (𝔤̂, [·, ·]_∧, T̂) → (𝔤, [·, ·], T) → 0`, isomorphisms of abelian extensions,
linear sections, the induced representation `(V, l̄_V, r̄_V, T_V)` and its independence of section,
the `2`-cocycle `(ψ, χ) ∈ Z^2_{mRBLA}(𝔤, V)` and section-independence of its cohomology class in
`H^2_{mRBLA}(𝔤, V)`, invariance under extension isomorphism, and the canonical split cocycle
abelian extension on `B.CocycleExt`.

## Main declarations

- `Papers.arxiv_2211_07944.AbelianMRBModule`,
  `Papers.arxiv_2211_07944.AbelianMRBModule.instIsModifiedRotaBaxterOp`: any `K`-module `V`
  equipped with the zero bracket and an arbitrary `K`-linear endomorphism `T_V` forms a modified
  Rota–Baxter Leibniz algebra of weight `lam`.
- `Papers.arxiv_2211_07944.AbelianMRBExtension`: abelian extension
  `0 → (V, 0, T_V) → (gHat, [·, ·], THat) → (𝔤, [·, ·], T) → 0` (Definition 6.1).
- `Papers.arxiv_2211_07944.AbelianMRBExtensionIso`: isomorphism of abelian extensions
  (Definition 6.2).
- `Papers.arxiv_2211_07944.AbelianMRBSection`,
  `Papers.arxiv_2211_07944.AbelianMRBExtension.exists_section`: `K`-linear section `s` with
  `p ∘ s = id` and existence over a field (Definition 6.3).
- `Papers.arxiv_2211_07944.AbelianMRBExtension.inducedBimodule`,
  `Papers.arxiv_2211_07944.AbelianMRBExtension.instIsMRBLeibnizBimoduleInduced`: Theorem 6.4,
  showing `(V, l̄_V, r̄_V, T_V)` is a representation of `(𝔤, [·, ·], T)` of weight `lam`.
- `Papers.arxiv_2211_07944.AbelianMRBExtension.inducedBimodule_eq_of_sections`: Proposition 6.5,
  section-independence of the induced representation.
- `Papers.arxiv_2211_07944.AbelianMRBExtension.sectionCocycle_mem_mrbCocycle`,
  `Papers.arxiv_2211_07944.AbelianMRBExtension.sectionCohomologyClass`,
  `Papers.arxiv_2211_07944.AbelianMRBExtension.sectionCohomologyClass_eq_of_sections`:
  Proposition 6.6, showing `(ψ, χ)` is a `2`-cocycle whose class in `H^2_{mRBLA}(𝔤, V)` is
  independent of the choice of section.
- `Papers.arxiv_2211_07944.AbelianMRBExtensionIso.sectionCohomologyClass_compSection`,
  `Papers.arxiv_2211_07944.AbelianMRBExtensionIso.exists_section_induced_eq_of_iso`: Theorem 6.7,
  showing isomorphic abelian extensions induce the same representation and cohomology class.
- `Papers.arxiv_2211_07944.cocycleAbelianExtension`,
  `Papers.arxiv_2211_07944.cocycleAbelianExtension_sectionCohomologyClass`: canonical split
  abelian extension constructed from any `2`-cocycle `(ω, χ) ∈ Z^2_{mRBLA}(𝔤, V)`.

## Source correspondence

- `main.tex`, Section 6 (`\label{sec6}`):
  - Lines 477–478: `AbelianMRBModule`, `AbelianMRBModule.instIsModifiedRotaBaxterOp`.
  - Definition 6.1 (lines 478–494): `AbelianMRBExtension`.
  - Definition 6.2 (lines 495–504): `AbelianMRBExtensionIso`.
  - Definition 6.3 (lines 505–507): `AbelianMRBSection`, `AbelianMRBExtension.exists_section`.
  - Theorem 6.4 (lines 509–543): `AbelianMRBExtension.inducedBimodule`,
    `AbelianMRBExtension.instIsMRBLeibnizBimoduleInduced`.
  - Proposition 6.5 (lines 544–556): `AbelianMRBExtension.inducedBimodule_eq_of_sections`.
  - Proposition 6.6 (lines 558–586): `AbelianMRBExtension.sectionCocycleTwo`,
    `AbelianMRBExtension.sectionCocycleOne`,
    `AbelianMRBExtension.sectionCocycle_mem_mrbCocycle`,
    `AbelianMRBExtension.sectionCohomologyClass_eq_of_sections`.
  - Theorem 6.7 (lines 587–605): `AbelianMRBExtensionIso.sectionCohomologyClass_compSection`,
    `AbelianMRBExtensionIso.exists_section_induced_eq_of_iso`, `cocycleAbelianExtension`.
-/

@[expose] public section

namespace Papers.arxiv_2211_07944

universe u v w z z₁ z₂

/-! ### Abelian modified Rota–Baxter Leibniz algebra on a `K`-module -/

section AbelianModule

/-- Type synonym equipping a `K`-module `V` with the zero left Leibniz bracket `⁅u, v⁆ = 0`
(Section 6, lines 477–478). -/
def AbelianMRBModule (_K : Type u) (V : Type w) : Type w := V

namespace AbelianMRBModule

/-- Canonical equivalence `V ≃ AbelianMRBModule K V`. -/
def ofAbelian (K : Type u) (V : Type w) : V ≃ AbelianMRBModule K V := Equiv.refl V

section Structure

variable {K : Type u} {V : Type w}

/-- Additive commutative group structure on `AbelianMRBModule K V`. -/
instance instAddCommGroup [AddCommGroup V] : AddCommGroup (AbelianMRBModule K V) :=
  inferInstanceAs (AddCommGroup V)

/-- Trivial bracket `⁅u, v⁆ = 0` on `AbelianMRBModule K V`. -/
instance instBracket [AddCommGroup V] : Bracket (AbelianMRBModule K V) (AbelianMRBModule K V) where
  bracket _ _ := 0

/-- Evaluation of the bracket on `AbelianMRBModule K V`. -/
@[simp] theorem lie_apply [AddCommGroup V] (u v : AbelianMRBModule K V) : ⁅u, v⁆ = 0 := rfl

/-- Left Leibniz ring instance on `AbelianMRBModule K V`. -/
instance instLeftLeibnizRing [AddCommGroup V] : LeftLeibnizRing (AbelianMRBModule K V) where
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  leibniz_lie _ _ _ := by simp

section Module

variable [CommRing K] [AddCommGroup V] [Module K V]

/-- `K`-module structure on `AbelianMRBModule K V`. -/
instance instModule : Module K (AbelianMRBModule K V) :=
  inferInstanceAs (Module K V)

/-- Left Leibniz `K`-algebra instance on `AbelianMRBModule K V`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra K (AbelianMRBModule K V) where
  smul_lie _ _ _ := by simp
  lie_smul _ _ _ := by simp

variable (K) in
/-- View a `K`-linear operator `TV : V →ₗ[K] V` as a `K`-linear endomorphism of
`AbelianMRBModule K V`. -/
def liftOp (TV : V →ₗ[K] V) : AbelianMRBModule K V →ₗ[K] AbelianMRBModule K V := TV

/-- Any `K`-linear operator `TV` on `V` with the zero bracket is a modified Rota–Baxter operator
of arbitrary weight `lam` (Section 6, lines 477–478). -/
instance instIsModifiedRotaBaxterOp (lam : K) (TV : V →ₗ[K] V) :
    IsModifiedRotaBaxterOp lam (liftOp (V := V) K TV) where
  map_lie_mrb _ _ := by simp

end Module

end Structure

end AbelianMRBModule

/-- Any `K`-linear operator on a left Leibniz algebra with identically zero bracket is a modified
Rota–Baxter operator of arbitrary weight `lam`. -/
theorem isModifiedRotaBaxterOp_of_bracket_eq_zero {K : Type u} {V : Type w} [CommRing K]
    [LeftLeibnizRing V] [LeftLeibnizAlgebra K V] (hzero : ∀ u v : V, ⁅u, v⁆ = 0)
    (lam : K) (TV : V →ₗ[K] V) : IsModifiedRotaBaxterOp lam TV where
  map_lie_mrb a b := by simp [hzero]

end AbelianModule

/-! ### Definition 6.1, Definition 6.2, and Definition 6.3 -/

section ExtensionDefs

/-- Definition 6.1: an abelian extension of a modified Rota–Baxter Leibniz algebra `(𝔤, [·, ·], T)`
of weight `lam` by `(V, 0, TV)` consists of a modified Rota–Baxter Leibniz algebra
`(gHat, [·, ·], THat)` of weight `lam` and a short exact sequence
`0 → (V, 0, TV) →[inj] (gHat, [·, ·], THat) →[proj] (𝔤, [·, ·], T) → 0`. -/
structure AbelianMRBExtension {K : Type u} {𝔤 : Type v} {V : Type w} (gHat : Type z)
    [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
    [AddCommGroup V] [Module K V] [LeftLeibnizRing gHat] [LeftLeibnizAlgebra K gHat]
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) (TV : V →ₗ[K] V) (THat : gHat →ₗ[K] gHat) where
  /-- Canonical inclusion `i : V →ₗ[K] gHat`. -/
  inj : V →ₗ[K] gHat
  /-- Canonical projection `p : gHat →ₗ[K] 𝔤`. -/
  proj : gHat →ₗ[K] 𝔤
  /-- Injectivity of `i`. -/
  inj_injective : Function.Injective inj
  /-- Surjectivity of `p`. -/
  proj_surjective : Function.Surjective proj
  /-- Exactness at `gHat`: `im(i) = ker(p)`. -/
  exact : LinearMap.range inj = LinearMap.ker proj
  /-- Abelian image condition `[i(u), i(v)] = 0` for all `u, v : V`. -/
  inj_lie : ∀ u v : V, ⁅inj u, inj v⁆ = 0
  /-- Intertwining `THat (i u) = i (TV u)`. -/
  inj_op : ∀ u : V, THat (inj u) = inj (TV u)
  /-- Bracket preservation `p ⁅x, y⁆ = ⁅p x, p y⁆`. -/
  proj_lie : ∀ x y : gHat, proj ⁅x, y⁆ = ⁅proj x, proj y⁆
  /-- Intertwining `p (THat x) = T (p x)`. -/
  proj_op : ∀ x : gHat, proj (THat x) = T (proj x)

namespace AbelianMRBExtension

section Exactness

variable {K : Type u} {𝔤 : Type v} {V : Type w} {gHat : Type z}
variable [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
variable [AddCommGroup V] [Module K V] [LeftLeibnizRing gHat] [LeftLeibnizAlgebra K gHat]
variable {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {TV : V →ₗ[K] V} {THat : gHat →ₗ[K] gHat}
variable (ext : AbelianMRBExtension gHat lam T TV THat)

/-- The inclusion `inj` viewed as a morphism of modified Rota–Baxter Leibniz algebras
`(V, 0, TV) → (gHat, [·, ·], THat)`. -/
def injHom : MRBLeibnizHom lam (AbelianMRBModule.liftOp (V := V) K TV) THat where
  toLinearMap := ext.inj
  map_lie' u v := (ext.inj.map_zero).trans (ext.inj_lie u v).symm
  map_op' := ext.inj_op

/-- The projection `proj` viewed as a morphism of modified Rota–Baxter Leibniz algebras
`(gHat, [·, ·], THat) → (𝔤, [·, ·], T)`. -/
def projHom : MRBLeibnizHom lam THat T where
  toLinearMap := ext.proj
  map_lie' := ext.proj_lie
  map_op' x := (ext.proj_op x).symm

/-- Composition `p (i u) = 0` for every `u : V`. -/
@[simp] theorem proj_comp_inj (u : V) : ext.proj (ext.inj u) = 0 :=
  LinearMap.mem_ker.mp (ext.exact ▸ LinearMap.mem_range_self ext.inj u)

/-- Any element `x : gHat` with `p x = 0` lies in the image of `i`. -/
theorem mem_range_inj_of_proj_eq_zero {x : gHat} (hx : ext.proj x = 0) :
    x ∈ LinearMap.range ext.inj :=
  ext.exact ▸ LinearMap.mem_ker.mpr hx

/-- Unique preimage in `V` of any element `x : gHat` satisfying `p x = 0`. -/
theorem exists_inj_of_proj_eq_zero (x : gHat) (hx : ext.proj x = 0) :
    ∃! u : V, ext.inj u = x := by
  obtain ⟨u, hu⟩ := ext.mem_range_inj_of_proj_eq_zero hx
  exact ⟨u, hu, fun v hv ↦ ext.inj_injective (hv.trans hu.symm)⟩

/-- Chosen preimage in `V` of an element `x ∈ ker(p)`. -/
noncomputable def liftKer {x : gHat} (hx : ext.proj x = 0) : V :=
  (ext.mem_range_inj_of_proj_eq_zero hx).choose

/-- Right-inverse property `i (ext.liftKer hx) = x` for `x ∈ ker(p)`. -/
@[simp] theorem inj_liftKer {x : gHat} (hx : ext.proj x = 0) :
    ext.inj (ext.liftKer hx) = x :=
  (ext.mem_range_inj_of_proj_eq_zero hx).choose_spec

end Exactness

end AbelianMRBExtension

/-- Definition 6.2: an isomorphism between two abelian extensions `(gHat₁, THat₁)` and
`(gHat₂, THat₂)` of `(𝔤, [·, ·], T)` by `(V, 0, TV)` is an isomorphism `ξ : gHat₁ ≃ gHat₂` of
modified Rota–Baxter Leibniz algebras of weight `lam` satisfying `ξ ∘ i₁ = i₂` and
`p₂ ∘ ξ = p₁`. -/
structure AbelianMRBExtensionIso {K : Type u} {𝔤 : Type v} {V : Type w}
    {gHat₁ : Type z₁} {gHat₂ : Type z₂}
    [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
    [AddCommGroup V] [Module K V]
    [LeftLeibnizRing gHat₁] [LeftLeibnizAlgebra K gHat₁]
    [LeftLeibnizRing gHat₂] [LeftLeibnizAlgebra K gHat₂]
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {TV : V →ₗ[K] V}
    {THat₁ : gHat₁ →ₗ[K] gHat₁} {THat₂ : gHat₂ →ₗ[K] gHat₂}
    (ext₁ : AbelianMRBExtension gHat₁ lam T TV THat₁)
    (ext₂ : AbelianMRBExtension gHat₂ lam T TV THat₂) where
  /-- Underlying isomorphism of modified Rota–Baxter Leibniz algebras. -/
  equiv : MRBLeibnizEquiv lam THat₁ THat₂
  /-- Compatibility with inclusions: `ξ (i₁ u) = i₂ u`. -/
  comp_inj : ∀ u : V, equiv (ext₁.inj u) = ext₂.inj u
  /-- Compatibility with projections: `p₂ (ξ x) = p₁ x`. -/
  proj_comp : ∀ x : gHat₁, ext₂.proj (equiv x) = ext₁.proj x

namespace AbelianMRBExtensionIso

variable {K : Type u} {𝔤 : Type v} {V : Type w}
variable {gHat₁ : Type z₁} {gHat₂ : Type z₂} {gHat₃ : Type z}
variable [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
variable [AddCommGroup V] [Module K V]
variable [LeftLeibnizRing gHat₁] [LeftLeibnizAlgebra K gHat₁]
variable [LeftLeibnizRing gHat₂] [LeftLeibnizAlgebra K gHat₂]
variable [LeftLeibnizRing gHat₃] [LeftLeibnizAlgebra K gHat₃]
variable {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {TV : V →ₗ[K] V}
variable {THat₁ : gHat₁ →ₗ[K] gHat₁} {THat₂ : gHat₂ →ₗ[K] gHat₂} {THat₃ : gHat₃ →ₗ[K] gHat₃}

/-- Identity isomorphism of an abelian extension. -/
def refl (ext : AbelianMRBExtension gHat₁ lam T TV THat₁) :
    AbelianMRBExtensionIso ext ext where
  equiv := MRBLeibnizEquiv.refl lam THat₁
  comp_inj _ := rfl
  proj_comp _ := rfl

/-- Inverse of an isomorphism of abelian extensions. -/
def symm {ext₁ : AbelianMRBExtension gHat₁ lam T TV THat₁}
    {ext₂ : AbelianMRBExtension gHat₂ lam T TV THat₂}
    (iso : AbelianMRBExtensionIso ext₁ ext₂) :
    AbelianMRBExtensionIso ext₂ ext₁ where
  equiv := iso.equiv.symm
  comp_inj u := by
    calc
      iso.equiv.symm (ext₂.inj u) = iso.equiv.symm (iso.equiv (ext₁.inj u)) :=
        congrArg iso.equiv.symm (iso.comp_inj u).symm
      _ = ext₁.inj u := iso.equiv.symm_apply_apply (ext₁.inj u)
  proj_comp y := by
    calc
      ext₁.proj (iso.equiv.symm y) = ext₂.proj (iso.equiv (iso.equiv.symm y)) :=
        (iso.proj_comp (iso.equiv.symm y)).symm
      _ = ext₂.proj y := congrArg ext₂.proj (iso.equiv.apply_symm_apply y)

/-- Composition of isomorphisms of abelian extensions. -/
def trans {ext₁ : AbelianMRBExtension gHat₁ lam T TV THat₁}
    {ext₂ : AbelianMRBExtension gHat₂ lam T TV THat₂}
    {ext₃ : AbelianMRBExtension gHat₃ lam T TV THat₃}
    (iso₁ : AbelianMRBExtensionIso ext₁ ext₂)
    (iso₂ : AbelianMRBExtensionIso ext₂ ext₃) :
    AbelianMRBExtensionIso ext₁ ext₃ where
  equiv := iso₁.equiv.trans iso₂.equiv
  comp_inj u := by
    change iso₂.equiv (iso₁.equiv (ext₁.inj u)) = ext₃.inj u
    rw [iso₁.comp_inj u, iso₂.comp_inj u]
  proj_comp x := by
    change ext₃.proj (iso₂.equiv (iso₁.equiv x)) = ext₁.proj x
    rw [iso₂.proj_comp, iso₁.proj_comp]

end AbelianMRBExtensionIso

/-- Definition 6.3: a `K`-linear section of an abelian extension `ext` is a `K`-linear map
`s : 𝔤 →ₗ[K] gHat` satisfying `p ∘ s = id_𝔤`. -/
structure AbelianMRBSection {K : Type u} {𝔤 : Type v} {V : Type w} {gHat : Type z}
    [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
    [AddCommGroup V] [Module K V] [LeftLeibnizRing gHat] [LeftLeibnizAlgebra K gHat]
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {TV : V →ₗ[K] V} {THat : gHat →ₗ[K] gHat}
    (ext : AbelianMRBExtension gHat lam T TV THat) where
  /-- Underlying `K`-linear map `s : 𝔤 →ₗ[K] gHat`. -/
  toLinearMap : 𝔤 →ₗ[K] gHat
  /-- Right inverse condition `p (s a) = a`. -/
  right_inv : ∀ a : 𝔤, ext.proj (toLinearMap a) = a

namespace AbelianMRBSection

section Basic

variable {K : Type u} {𝔤 : Type v} {V : Type w} {gHat : Type z}
variable [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
variable [AddCommGroup V] [Module K V] [LeftLeibnizRing gHat] [LeftLeibnizAlgebra K gHat]
variable {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {TV : V →ₗ[K] V} {THat : gHat →ₗ[K] gHat}
variable {ext : AbelianMRBExtension gHat lam T TV THat}

/-- Function coercion for `AbelianMRBSection`. -/
instance instCoeFun : CoeFun (AbelianMRBSection ext) (fun _ ↦ 𝔤 → gHat) where
  coe s := s.toLinearMap

/-- Additivity of a section. -/
@[simp] theorem map_add (s : AbelianMRBSection ext) (a b : 𝔤) : s (a + b) = s a + s b :=
  s.toLinearMap.map_add a b

/-- Scalar linearity of a section. -/
theorem map_smul (s : AbelianMRBSection ext) (r : K) (a : 𝔤) : s (r • a) = r • s a :=
  s.toLinearMap.map_smul r a

/-- Zero preservation of a section. -/
@[simp] theorem map_zero (s : AbelianMRBSection ext) : s 0 = 0 :=
  s.toLinearMap.map_zero

/-- Right inverse identity `p (s a) = a`. -/
@[simp] theorem proj_apply (s : AbelianMRBSection ext) (a : 𝔤) : ext.proj (s a) = a :=
  s.right_inv a

end Basic

/-- Extensionality for `AbelianMRBSection`. -/
@[ext] theorem ext {K : Type u} {𝔤 : Type v} {V : Type w} {gHat : Type z}
    [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
    [AddCommGroup V] [Module K V] [LeftLeibnizRing gHat] [LeftLeibnizAlgebra K gHat]
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {TV : V →ₗ[K] V} {THat : gHat →ₗ[K] gHat}
    {ext : AbelianMRBExtension gHat lam T TV THat}
    {s₁ s₂ : AbelianMRBSection ext} (h : ∀ a, s₁ a = s₂ a) : s₁ = s₂ := by
  cases s₁; cases s₂; congr
  exact LinearMap.ext h

end AbelianMRBSection

namespace AbelianMRBExtension

/-- Existence of a `K`-linear section whenever `𝔤` is projective over `K`. -/
theorem exists_section_of_projective {K : Type u} {𝔤 : Type v} {V : Type w} {gHat : Type z}
    [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] [Module.Projective K 𝔤]
    [AddCommGroup V] [Module K V] [LeftLeibnizRing gHat] [LeftLeibnizAlgebra K gHat]
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {TV : V →ₗ[K] V} {THat : gHat →ₗ[K] gHat}
    (ext : AbelianMRBExtension gHat lam T TV THat) :
    Nonempty (AbelianMRBSection ext) := by
  obtain ⟨g, hg⟩ := ext.proj.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ext.proj_surjective)
  exact ⟨⟨g, fun a ↦ DFunLike.congr_fun hg a⟩⟩

/-- Existence of a `K`-linear section when `K` is a field (Section 6, line 506). -/
theorem exists_section {K : Type u} {𝔤 : Type v} {V : Type w} {gHat : Type z}
    [Field K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
    [AddCommGroup V] [Module K V] [LeftLeibnizRing gHat] [LeftLeibnizAlgebra K gHat]
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {TV : V →ₗ[K] V} {THat : gHat →ₗ[K] gHat}
    (ext : AbelianMRBExtension gHat lam T TV THat) :
    Nonempty (AbelianMRBSection ext) :=
  ext.exists_section_of_projective

end AbelianMRBExtension

end ExtensionDefs

/-! ### Theorem 6.4 and Proposition 6.5: Induced representation and section independence -/

section InducedRepresentation

namespace AbelianMRBExtension

variable {K : Type u} {𝔤 : Type v} {V : Type w} {gHat : Type z}
variable [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
variable [AddCommGroup V] [Module K V] [LeftLeibnizRing gHat] [LeftLeibnizAlgebra K gHat]
variable {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {TV : V →ₗ[K] V} {THat : gHat →ₗ[K] gHat}
variable (ext : AbelianMRBExtension gHat lam T TV THat)

/-- `p ⁅s a, i u⁆ = 0` for any section `s`, `a : 𝔤`, and `u : V`. -/
theorem proj_lie_section_inj (s : AbelianMRBSection ext) (a : 𝔤) (u : V) :
    ext.proj ⁅s a, ext.inj u⁆ = 0 := by
  rw [ext.proj_lie, ext.proj_comp_inj, LeftLeibnizRing.lie_zero]

/-- `p ⁅i u, s a⁆ = 0` for any section `s`, `u : V`, and `a : 𝔤`. -/
theorem proj_lie_inj_section (s : AbelianMRBSection ext) (u : V) (a : 𝔤) :
    ext.proj ⁅ext.inj u, s a⁆ = 0 := by
  rw [ext.proj_lie, ext.proj_comp_inj, LeftLeibnizRing.zero_lie]

/-- `⁅s a, i u⁆ ∈ range(i)` for any section `s`, `a : 𝔤`, and `u : V`. -/
theorem lie_section_inj_mem_range (s : AbelianMRBSection ext) (a : 𝔤) (u : V) :
    ⁅s a, ext.inj u⁆ ∈ LinearMap.range ext.inj :=
  ext.mem_range_inj_of_proj_eq_zero (ext.proj_lie_section_inj s a u)

/-- `⁅i u, s a⁆ ∈ range(i)` for any section `s`, `u : V`, and `a : 𝔤`. -/
theorem lie_inj_section_mem_range (s : AbelianMRBSection ext) (u : V) (a : 𝔤) :
    ⁅ext.inj u, s a⁆ ∈ LinearMap.range ext.inj :=
  ext.mem_range_inj_of_proj_eq_zero (ext.proj_lie_inj_section s u a)

/-- Induced left action `l̄_V : 𝔤 →ₗ[K] V →ₗ[K] V` defined by `i (l̄_V a u) = ⁅s a, i u⁆`
(Section 6, line 508). -/
noncomputable def inducedLact (s : AbelianMRBSection ext) : 𝔤 →ₗ[K] V →ₗ[K] V :=
  LinearMap.mk₂ K (fun a u ↦ ext.liftKer (ext.proj_lie_section_inj s a u))
    (fun a₁ a₂ u ↦ ext.inj_injective <| by
      simp only [ext.inj_liftKer, map_add, s.map_add, LeftLeibnizRing.add_lie])
    (fun r a u ↦ ext.inj_injective <| by
      simp only [ext.inj_liftKer, map_smul, s.map_smul, LeftLeibnizAlgebra.smul_lie])
    (fun a u₁ u₂ ↦ ext.inj_injective <| by
      simp only [ext.inj_liftKer, map_add, LeftLeibnizRing.lie_add])
    (fun r a u ↦ ext.inj_injective <| by
      simp only [ext.inj_liftKer, map_smul, LeftLeibnizAlgebra.lie_smul])

/-- Characterizing identity `i (l̄_V a u) = ⁅s a, i u⁆`. -/
@[simp] theorem inj_inducedLact (s : AbelianMRBSection ext) (a : 𝔤) (u : V) :
    ext.inj (ext.inducedLact s a u) = ⁅s a, ext.inj u⁆ :=
  ext.inj_liftKer (ext.proj_lie_section_inj s a u)

/-- Uniqueness characterization of `ext.inducedLact s a u`. -/
theorem inducedLact_eq_of_inj (s : AbelianMRBSection ext) {a : 𝔤} {u w : V}
    (hw : ext.inj w = ⁅s a, ext.inj u⁆) :
    ext.inducedLact s a u = w :=
  ext.inj_injective ((ext.inj_inducedLact s a u).trans hw.symm)

/-- Induced right action `r̄_V : V →ₗ[K] 𝔤 →ₗ[K] V` defined by `i (r̄_V u a) = ⁅i u, s a⁆`
(Section 6, line 508). -/
noncomputable def inducedRact (s : AbelianMRBSection ext) : V →ₗ[K] 𝔤 →ₗ[K] V :=
  LinearMap.mk₂ K (fun u a ↦ ext.liftKer (ext.proj_lie_inj_section s u a))
    (fun u₁ u₂ a ↦ ext.inj_injective <| by
      simp only [ext.inj_liftKer, map_add, LeftLeibnizRing.add_lie])
    (fun r u a ↦ ext.inj_injective <| by
      simp only [ext.inj_liftKer, map_smul, LeftLeibnizAlgebra.smul_lie])
    (fun u a₁ a₂ ↦ ext.inj_injective <| by
      simp only [ext.inj_liftKer, map_add, s.map_add, LeftLeibnizRing.lie_add])
    (fun r u a ↦ ext.inj_injective <| by
      simp only [ext.inj_liftKer, map_smul, s.map_smul, LeftLeibnizAlgebra.lie_smul])

/-- Characterizing identity `i (r̄_V u a) = ⁅i u, s a⁆`. -/
@[simp] theorem inj_inducedRact (s : AbelianMRBSection ext) (u : V) (a : 𝔤) :
    ext.inj (ext.inducedRact s u a) = ⁅ext.inj u, s a⁆ :=
  ext.inj_liftKer (ext.proj_lie_inj_section s u a)

/-- Uniqueness characterization of `ext.inducedRact s u a`. -/
theorem inducedRact_eq_of_inj (s : AbelianMRBSection ext) {u : V} {a : 𝔤} {w : V}
    (hw : ext.inj w = ⁅ext.inj u, s a⁆) :
    ext.inducedRact s u a = w :=
  ext.inj_injective ((ext.inj_inducedRact s u a).trans hw.symm)

private theorem lie_section_bracket_inj (s : AbelianMRBSection ext) (a b : 𝔤) (u : V) :
    ⁅s ⁅a, b⁆, ext.inj u⁆ = ⁅⁅s a, s b⁆, ext.inj u⁆ := by
  have hker : ext.proj (s ⁅a, b⁆ - ⁅s a, s b⁆) = 0 := by
    rw [map_sub, ext.proj_lie, s.proj_apply, s.proj_apply, s.proj_apply, sub_self]
  obtain ⟨w, hw⟩ := ext.mem_range_inj_of_proj_eq_zero hker
  have h0 : ⁅s ⁅a, b⁆ - ⁅s a, s b⁆, ext.inj u⁆ = 0 := by
    rw [← hw]; exact ext.inj_lie w u
  rwa [LeftLeibnizRing.sub_lie, sub_eq_zero] at h0

private theorem lie_inj_section_bracket (s : AbelianMRBSection ext) (u : V) (a b : 𝔤) :
    ⁅ext.inj u, s ⁅a, b⁆⁆ = ⁅ext.inj u, ⁅s a, s b⁆⁆ := by
  have hker : ext.proj (s ⁅a, b⁆ - ⁅s a, s b⁆) = 0 := by
    rw [map_sub, ext.proj_lie, s.proj_apply, s.proj_apply, s.proj_apply, sub_self]
  obtain ⟨w, hw⟩ := ext.mem_range_inj_of_proj_eq_zero hker
  have h0 : ⁅ext.inj u, s ⁅a, b⁆ - ⁅s a, s b⁆⁆ = 0 := by
    rw [← hw]; exact ext.inj_lie u w
  rwa [LeftLeibnizRing.lie_sub, sub_eq_zero] at h0

private theorem lie_section_op_inj (s : AbelianMRBSection ext) (a : 𝔤) (u : V) :
    ⁅s (T a), ext.inj u⁆ = ⁅THat (s a), ext.inj u⁆ := by
  have hker : ext.proj (s (T a) - THat (s a)) = 0 := by
    rw [map_sub, ext.proj_op, s.proj_apply, s.proj_apply, sub_self]
  obtain ⟨w, hw⟩ := ext.mem_range_inj_of_proj_eq_zero hker
  have h0 : ⁅s (T a) - THat (s a), ext.inj u⁆ = 0 := by
    rw [← hw]; exact ext.inj_lie w u
  rwa [LeftLeibnizRing.sub_lie, sub_eq_zero] at h0

private theorem lie_inj_section_op (s : AbelianMRBSection ext) (u : V) (a : 𝔤) :
    ⁅ext.inj u, s (T a)⁆ = ⁅ext.inj u, THat (s a)⁆ := by
  have hker : ext.proj (s (T a) - THat (s a)) = 0 := by
    rw [map_sub, ext.proj_op, s.proj_apply, s.proj_apply, sub_self]
  obtain ⟨w, hw⟩ := ext.mem_range_inj_of_proj_eq_zero hker
  have h0 : ⁅ext.inj u, s (T a) - THat (s a)⁆ = 0 := by
    rw [← hw]; exact ext.inj_lie u w
  rwa [LeftLeibnizRing.lie_sub, sub_eq_zero] at h0

/-- Theorem 6.4 (Leibniz bimodule part): `(V, l̄_V, r̄_V)` is a Leibniz bimodule over `(𝔤, [·, ·])`
(lines 512–529). -/
noncomputable def inducedBimodule (s : AbelianMRBSection ext) : LeibnizBimodule K 𝔤 V where
  lact := ext.inducedLact s
  ract := ext.inducedRact s
  lact_lact a b u := ext.inj_injective <| by
    simp only [ext.inj_inducedLact, map_add, LeftLeibnizRing.leibniz_lie (s a) (s b) (ext.inj u),
      ext.lie_section_bracket_inj s a b u]
  lact_ract a b u := ext.inj_injective <| by
    simp only [ext.inj_inducedLact, ext.inj_inducedRact, map_add,
      LeftLeibnizRing.leibniz_lie (s a) (ext.inj u) (s b), ext.lie_inj_section_bracket s u a b]
  ract_lie a b u := ext.inj_injective <| by
    simp only [ext.inj_inducedLact, ext.inj_inducedRact, map_add,
      ext.lie_inj_section_bracket s u a b, LeftLeibnizRing.leibniz_lie (ext.inj u) (s a) (s b)]

/-- Evaluation of the left action of `ext.inducedBimodule s`. -/
@[simp] theorem inducedBimodule_lact (s : AbelianMRBSection ext) :
    (ext.inducedBimodule s).lact = ext.inducedLact s := rfl

/-- Evaluation of the right action of `ext.inducedBimodule s`. -/
@[simp] theorem inducedBimodule_ract (s : AbelianMRBSection ext) :
    (ext.inducedBimodule s).ract = ext.inducedRact s := rfl

/-- Theorem 6.4 (modified Rota–Baxter representation part): `(V, l̄_V, r̄_V, T_V)` is a
representation of the modified Rota–Baxter Leibniz algebra `(𝔤, [·, ·], T)` of weight `lam`
(lines 509–543). -/
noncomputable instance instIsMRBLeibnizBimoduleInduced
    [hTHat : IsModifiedRotaBaxterOp lam THat]
    (s : AbelianMRBSection ext) :
    IsMRBLeibnizBimodule lam T (ext.inducedBimodule s) TV where
  lact_op a u := ext.inj_injective <| by
    rw [inducedBimodule_lact, map_add, map_smul, ext.inj_inducedLact,
      ext.lie_section_op_inj s a (TV u), ← ext.inj_op, map_add, map_add,
      ← ext.inj_op, ext.inj_inducedLact, ← ext.inj_op, ext.inj_inducedLact,
      ext.lie_section_op_inj s a u, ← ext.inj_op, ext.inj_inducedLact,
      ← map_add, add_comm ⁅THat (s a), ext.inj u⁆ ⁅s a, THat (ext.inj u)⁆]
    exact hTHat.map_lie_mrb (s a) (ext.inj u)
  ract_op a u := ext.inj_injective <| by
    rw [inducedBimodule_ract, map_add, map_smul, ext.inj_inducedRact,
      ext.lie_inj_section_op s (TV u) a, ← ext.inj_op, map_add, map_add,
      ← ext.inj_op, ext.inj_inducedRact, ← ext.inj_op, ext.inj_inducedRact,
      ← ext.inj_op, ext.inj_inducedRact, ext.lie_inj_section_op s u a,
      ← map_add, add_comm ⁅THat (ext.inj u), s a⁆ ⁅ext.inj u, THat (s a)⁆]
    exact hTHat.map_lie_mrb (ext.inj u) (s a)

/-- Difference map `β : 𝔤 →ₗ[K] V` between two sections `s₁` and `s₂`, characterized by
`i (β a) = s₁ a - s₂ a` (Section 6, lines 548–549). -/
noncomputable def sectionDiff (s₁ s₂ : AbelianMRBSection ext) : 𝔤 →ₗ[K] V where
  toFun a := ext.liftKer (by simp : ext.proj (s₁ a - s₂ a) = 0)
  map_add' a b := ext.inj_injective <| by
    simp only [ext.inj_liftKer, map_add, s₁.map_add, s₂.map_add]
    abel
  map_smul' r a := ext.inj_injective <| by
    simp only [ext.inj_liftKer, map_smul, s₁.map_smul, s₂.map_smul, RingHom.id_apply, smul_sub]

/-- Characterizing identity `i (sectionDiff s₁ s₂ a) = s₁ a - s₂ a`. -/
@[simp] theorem inj_sectionDiff (s₁ s₂ : AbelianMRBSection ext) (a : 𝔤) :
    ext.inj (ext.sectionDiff s₁ s₂ a) = s₁ a - s₂ a :=
  ext.inj_liftKer (by simp : ext.proj (s₁ a - s₂ a) = 0)

/-- Proposition 6.5: different choices of section of an abelian extension induce the same
Leibniz bimodule structure (lines 544–556). -/
theorem inducedBimodule_eq_of_sections (s₁ s₂ : AbelianMRBSection ext) :
    ext.inducedBimodule s₁ = ext.inducedBimodule s₂ := by
  ext a u
  · apply ext.inj_injective
    have hs : s₁ a = ext.inj (ext.sectionDiff s₁ s₂ a) + s₂ a :=
      eq_add_of_sub_eq (ext.inj_sectionDiff s₁ s₂ a).symm
    simp only [inducedBimodule_lact, ext.inj_inducedLact]
    rw [hs, LeftLeibnizRing.add_lie, ext.inj_lie, zero_add]
  · apply ext.inj_injective
    have hs : s₁ u = ext.inj (ext.sectionDiff s₁ s₂ u) + s₂ u :=
      eq_add_of_sub_eq (ext.inj_sectionDiff s₁ s₂ u).symm
    simp only [inducedBimodule_ract, ext.inj_inducedRact]
    rw [hs, LeftLeibnizRing.lie_add, ext.inj_lie, zero_add]

/-- Corollary of Proposition 6.5: the induced modified Rota–Baxter Leibniz bimodule instances
for any two sections are heterogeneously equal. -/
theorem instIsMRBLeibnizBimoduleInduced_heq_of_sections
    [IsModifiedRotaBaxterOp lam THat]
    (s₁ s₂ : AbelianMRBSection ext) :
    HEq (ext.instIsMRBLeibnizBimoduleInduced s₁) (ext.instIsMRBLeibnizBimoduleInduced s₂) :=
  proof_irrel_heq _ _

end AbelianMRBExtension

end InducedRepresentation

/-! ### Proposition 6.6: Section `2`-cocycle and section-independence in `H^2_{mRBLA}(𝔤, V)` -/

section SectionCocycle

namespace AbelianMRBExtension

variable {K : Type u} {𝔤 : Type v} {V : Type w} {gHat : Type z}
variable [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
variable [AddCommGroup V] [Module K V] [LeftLeibnizRing gHat] [LeftLeibnizAlgebra K gHat]
variable {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {TV : V →ₗ[K] V} {THat : gHat →ₗ[K] gHat}
variable (ext : AbelianMRBExtension gHat lam T TV THat)

/-- The `2`-cochain `ψ ∈ C^2_{LA}(𝔤, V)` associated to a section `s`, characterized by
`i (ψ ![a, b]) = ⁅s a, s b⁆ - s ⁅a, b⁆` (Section 6, line 560). -/
noncomputable def sectionCocycleTwo (s : AbelianMRBSection ext) :
    MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V :=
  (LeibnizBimodule.cochainTwoEquiv K 𝔤 V).symm <| LinearMap.mk₂ K
    (fun a b ↦ ext.liftKer (by
      rw [map_sub, ext.proj_lie, s.proj_apply, s.proj_apply, s.proj_apply, sub_self] :
      ext.proj (⁅s a, s b⁆ - s ⁅a, b⁆) = 0))
    (fun a₁ a₂ b ↦ ext.inj_injective <| by
      simp only [ext.inj_liftKer, map_add, s.map_add, LeftLeibnizRing.add_lie]
      abel)
    (fun r a b ↦ ext.inj_injective <| by
      simp only [ext.inj_liftKer, map_smul, s.map_smul, LeftLeibnizAlgebra.smul_lie, smul_sub])
    (fun a b₁ b₂ ↦ ext.inj_injective <| by
      simp only [ext.inj_liftKer, map_add, s.map_add, LeftLeibnizRing.lie_add]
      abel)
    (fun r a b ↦ ext.inj_injective <| by
      simp only [ext.inj_liftKer, map_smul, s.map_smul, LeftLeibnizAlgebra.lie_smul, smul_sub])

/-- Characterizing identity `i (ψ ![a, b]) = ⁅s a, s b⁆ - s ⁅a, b⁆`. -/
@[simp] theorem inj_sectionCocycleTwo (s : AbelianMRBSection ext) (a b : 𝔤) :
    ext.inj (ext.sectionCocycleTwo s ![a, b]) = ⁅s a, s b⁆ - s ⁅a, b⁆ := by
  dsimp only [sectionCocycleTwo, LeibnizBimodule.cochainTwoEquiv_symm_apply, LinearMap.mk₂_apply]
  exact ext.inj_liftKer _

/-- The `1`-cochain `χ ∈ C^1_{mRBO}(𝔤, V)` associated to a section `s`, characterized by
`i (χ ![a]) = THat (s a) - s (T a)` (Section 6, line 561). -/
noncomputable def sectionCocycleOne [IsModifiedRotaBaxterOp lam T]
    (s : AbelianMRBSection ext) :
    MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V :=
  (LeibnizBimodule.cochainOneEquiv K (InducedMRBLeibniz lam T) V).symm
    { toFun := fun x ↦ ext.liftKer (by
        rw [map_sub, ext.proj_op, s.proj_apply, s.proj_apply, sub_self] :
        ext.proj (THat (s ((InducedMRBLeibniz.ofInduced lam T).symm x)) -
          s (T ((InducedMRBLeibniz.ofInduced lam T).symm x))) = 0)
      map_add' := fun x y ↦ ext.inj_injective <| by
        simp only [ext.inj_liftKer, InducedMRBLeibniz.symm_add, map_add, s.map_add]
        abel
      map_smul' := fun r x ↦ ext.inj_injective <| by
        simp only [ext.inj_liftKer, map_smul, RingHom.id_apply, InducedMRBLeibniz.symm_smul,
          s.map_smul, smul_sub] }

/-- Characterizing identity `i (χ ![a]) = THat (s a) - s (T a)`. -/
@[simp] theorem inj_sectionCocycleOne [IsModifiedRotaBaxterOp lam T]
    (s : AbelianMRBSection ext) (a : 𝔤) :
    ext.inj (ext.sectionCocycleOne s ![InducedMRBLeibniz.ofInduced lam T a]) =
      THat (s a) - s (T a) := by
  dsimp only [sectionCocycleOne, LeibnizBimodule.cochainOneEquiv_symm_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact ext.inj_liftKer _

/-- Proposition 6.6 (cocycle part): `(ψ, χ) ∈ Z^2_{mRBLA}(𝔤, V)` for every section `s`. -/
theorem sectionCocycle_mem_mrbCocycle
    [hT : IsModifiedRotaBaxterOp lam T] [hTHat : IsModifiedRotaBaxterOp lam THat]
    (s : AbelianMRBSection ext) :
    (ext.sectionCocycleTwo s, ext.sectionCocycleOne s) ∈
      MRBCocycle lam T (ext.inducedBimodule s) TV 2 := by
  rw [mem_mrbCocycle_two_iff]
  set ψ := ext.sectionCocycleTwo s
  set χ := ext.sectionCocycleOne s
  constructor
  · ext x
    have hx : x = ![x 0, x 1, x 2] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx, LeibnizBimodule.coboundary_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    generalize x 0 = a, x 1 = b, x 2 = c
    apply ext.inj_injective
    have h0 : (0 : MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ 𝔤) V) ![a, b, c] = 0 := rfl
    rw [h0, map_zero]
    dsimp only [ψ]
    simp only [map_sub, map_add, inducedBimodule_lact, inducedBimodule_ract,
      ext.inj_inducedLact, ext.inj_inducedRact, ext.inj_sectionCocycleTwo,
      LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub]
    have hleib1 := LeftLeibnizRing.leibniz_lie (s a) (s b) (s c)
    have hleib2 : s ⁅a, ⁅b, c⁆⁆ = s ⁅⁅a, b⁆, c⁆ + s ⁅b, ⁅a, c⁆⁆ := by
      rw [LeftLeibnizRing.leibniz_lie a b c, s.map_add]
    rw [hleib1, hleib2]
    abel
  · ext y
    have hy : y = ![y 0, y 1] := funext fun i ↦ by fin_cases i <;> rfl
    set a : 𝔤 := (InducedMRBLeibniz.ofInduced lam T).symm (y 0)
    set b : 𝔤 := (InducedMRBLeibniz.ofInduced lam T).symm (y 1)
    have hy0 : y 0 = InducedMRBLeibniz.ofInduced lam T a := rfl
    have hy1 : y 1 = InducedMRBLeibniz.ofInduced lam T b := rfl
    rw [hy, hy0, hy1]
    simp only [sub_apply, neg_apply, zero_apply]
    have h1 : (inducedLeibnizBimodule lam T (ext.inducedBimodule s) TV).coboundary 1 χ
        ![InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b] =
        (inducedLeibnizBimodule lam T (ext.inducedBimodule s) TV).d1
          (LeibnizBimodule.cochainOneEquiv K (InducedMRBLeibniz lam T) V χ)
          (InducedMRBLeibniz.ofInduced lam T a) (InducedMRBLeibniz.ofInduced lam T b) := by
      rw [← LeibnizBimodule.cochainTwoEquiv_apply,
        LeibnizBimodule.cochainTwoEquiv_coboundary_one]
    have hfab : (⁅InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b⁆ :
        InducedMRBLeibniz lam T) =
        InducedMRBLeibniz.ofInduced lam T (⁅a, T b⁆ + ⁅T a, b⁆) := rfl
    rw [h1, LeibnizBimodule.d1_apply, LeibnizBimodule.cochainOneEquiv_apply,
      LeibnizBimodule.cochainOneEquiv_apply, LeibnizBimodule.cochainOneEquiv_apply,
      hfab, inducedLeibnizBimodule_lact_apply, inducedLeibnizBimodule_ract_apply,
      mrbChainMap_two]
    simp only [Equiv.symm_apply_apply, inducedBimodule_lact, inducedBimodule_ract]
    apply ext.inj_injective
    dsimp only [ψ, χ]
    simp only [map_sub, map_add, map_neg, map_zero, map_smul,
      ext.inj_inducedLact, ext.inj_inducedRact]
    rw [ext.lie_section_op_inj s a (ext.sectionCocycleOne s ![InducedMRBLeibniz.ofInduced lam T b]),
      ext.lie_inj_section_op s (ext.sectionCocycleOne s ![InducedMRBLeibniz.ofInduced lam T a]) b,
      ← ext.inj_op, ← ext.inj_op, ← ext.inj_op, ← ext.inj_op]
    simp only [ext.inj_inducedLact, ext.inj_inducedRact, ext.inj_sectionCocycleOne,
      ext.inj_sectionCocycleTwo, LeftLeibnizRing.lie_sub, LeftLeibnizRing.sub_lie,
      map_sub, s.map_add]
    have hTHat := hTHat.map_lie_mrb (s a) (s b)
    have hT : s (T (⁅a, T b⁆ + ⁅T a, b⁆)) = s ⁅T a, T b⁆ - lam • s ⁅a, b⁆ := by
      rw [eq_sub_of_add_eq (hT.map_lie_mrb a b).symm, map_sub, s.map_smul]
    have hnull : ⁅THat (s a) - s (T a), THat (s b) - s (T b)⁆ = 0 := by
      rw [← ext.inj_sectionCocycleOne s a, ← ext.inj_sectionCocycleOne s b]
      exact ext.inj_lie _ _
    have hnull' : ⁅THat (s a), THat (s b)⁆ - ⁅THat (s a), s (T b)⁆ -
        ⁅s (T a), THat (s b)⁆ + ⁅s (T a), s (T b)⁆ = 0 := by
      have hexp : ⁅THat (s a) - s (T a), THat (s b) - s (T b)⁆ =
          ⁅THat (s a), THat (s b)⁆ - ⁅THat (s a), s (T b)⁆ -
            ⁅s (T a), THat (s b)⁆ + ⁅s (T a), s (T b)⁆ := by
        simp only [LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub]
        abel
      rwa [← hexp]
    rw [← neg_zero, ← hnull', hTHat, hT, map_add, map_add, smul_sub]
    abel

/-- The cohomology class `[(ψ, χ)] ∈ H^2_{mRBLA}(𝔤, V)` induced by a section `s`
(Section 6, line 563). -/
noncomputable def sectionCohomologyClass
    [IsModifiedRotaBaxterOp lam T] [IsModifiedRotaBaxterOp lam THat]
    (s : AbelianMRBSection ext) :
    MRBCohomology lam T (ext.inducedBimodule s) TV 2 :=
  Submodule.Quotient.mk ⟨(ext.sectionCocycleTwo s, ext.sectionCocycleOne s),
    ext.sectionCocycle_mem_mrbCocycle s⟩

/-- Coboundary difference formula `(ψ₁, χ₁) - (ψ₂, χ₂) = d^1(β, 0)` for two sections `s₁, s₂`
with `β = s₁ - s₂` (Section 6, lines 567–585). -/
theorem sectionCocycle_sub_eq_mrbDifferential
    [IsModifiedRotaBaxterOp lam T] [IsModifiedRotaBaxterOp lam THat]
    (s₁ s₂ : AbelianMRBSection ext) :
    (ext.sectionCocycleTwo s₁, ext.sectionCocycleOne s₁) -
        (ext.sectionCocycleTwo s₂, ext.sectionCocycleOne s₂) =
      mrbDifferential lam T (ext.inducedBimodule s₁) TV 1
        ((LeibnizBimodule.cochainOneEquiv K 𝔤 V).symm (ext.sectionDiff s₁ s₂), 0) := by
  set β : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ 𝔤) V :=
    (LeibnizBimodule.cochainOneEquiv K 𝔤 V).symm (ext.sectionDiff s₁ s₂)
  rw [mrbDifferential_succ, map_zero, neg_zero, zero_sub]
  apply Prod.ext
  · ext x
    have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx]
    generalize x 0 = a, x 1 = b
    have hlp : (ext.inducedBimodule s₁).coboundary 1 β ![a, b] =
        (ext.inducedBimodule s₁).d1 (LeibnizBimodule.cochainOneEquiv K 𝔤 V β) a b := by
      rw [← LeibnizBimodule.cochainTwoEquiv_apply,
        LeibnizBimodule.cochainTwoEquiv_coboundary_one]
    rw [hlp, LeibnizBimodule.d1_apply]
    dsimp only [β]
    simp only [inducedBimodule_lact, inducedBimodule_ract, LinearEquiv.apply_symm_apply]
    have hB : ext.inducedBimodule s₁ = ext.inducedBimodule s₂ :=
      ext.inducedBimodule_eq_of_sections s₁ s₂
    have hB_lact : ext.inducedLact s₁ = ext.inducedLact s₂ := congrArg LeibnizBimodule.lact hB
    have hB_ract : ext.inducedRact s₁ = ext.inducedRact s₂ := congrArg LeibnizBimodule.ract hB
    rw [hB_lact, hB_ract]
    apply ext.inj_injective
    simp only [Prod.fst_sub, sub_apply, map_sub, map_add,
      ext.inj_sectionCocycleTwo, ext.inj_inducedLact, ext.inj_inducedRact]
    have hs1a : s₁ a = ext.inj (ext.sectionDiff s₁ s₂ a) + s₂ a :=
      eq_add_of_sub_eq (ext.inj_sectionDiff s₁ s₂ a).symm
    have hs1b : s₁ b = ext.inj (ext.sectionDiff s₁ s₂ b) + s₂ b :=
      eq_add_of_sub_eq (ext.inj_sectionDiff s₁ s₂ b).symm
    have hbr : ⁅s₁ a, s₁ b⁆ = ⁅ext.inj (ext.sectionDiff s₁ s₂ a), s₂ b⁆ +
        ⁅s₂ a, ext.inj (ext.sectionDiff s₁ s₂ b)⁆ + ⁅s₂ a, s₂ b⁆ := by
      conv_lhs => rw [hs1a, hs1b]
      simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, ext.inj_lie, zero_add]
      abel
    rw [hbr]
    simp only [ext.inj_sectionDiff]
    abel
  · ext y
    have hy : y = ![y 0] := funext fun i ↦ by fin_cases i; rfl
    set a : 𝔤 := (InducedMRBLeibniz.ofInduced lam T).symm (y 0)
    have hy0 : y 0 = InducedMRBLeibniz.ofInduced lam T a := rfl
    rw [hy, hy0]
    simp only [Prod.snd_sub, sub_apply, neg_apply]
    have hfa' : (![InducedMRBLeibniz.ofInduced lam T a] : Fin 1 → InducedMRBLeibniz lam T) =
        fun _ ↦ InducedMRBLeibniz.ofInduced lam T a := funext fun i ↦ by fin_cases i; rfl
    rw [hfa', mrbChainMap_one, ← hfa']
    have hfa : (fun _ : Fin 1 ↦ a) = ![a] := funext fun i ↦ by fin_cases i; rfl
    have hfTa : (fun _ : Fin 1 ↦ T a) = ![T a] := funext fun i ↦ by fin_cases i; rfl
    rw [hfa, hfTa]
    apply ext.inj_injective
    simp only [β, LeibnizBimodule.cochainOneEquiv_symm_apply, Matrix.cons_val_zero, map_sub,
      map_neg, ext.inj_sectionCocycleOne]
    rw [← ext.inj_op, ext.inj_sectionDiff, ext.inj_sectionDiff, map_sub]
    abel

end AbelianMRBExtension

end SectionCocycle

/-! ### Transport of `H^2_{mRBLA}(𝔤, V)` along bimodule equalities -/

section CohomologyTransport

variable {K : Type u} {𝔤 : Type v} {V : Type w}
variable [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
variable [AddCommGroup V] [Module K V]

/-- Transport a cohomology class in `H^2_{mRBLA}(𝔤, V)` along an equality of Leibniz bimodules
`B₁ = B₂`. -/
def castMRBCohomology
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T] {TV : V →ₗ[K] V}
    {B₁ B₂ : LeibnizBimodule K 𝔤 V}
    [IsMRBLeibnizBimodule lam T B₁ TV] [IsMRBLeibnizBimodule lam T B₂ TV]
    (hB : B₁ = B₂)
    (c : MRBCohomology lam T B₂ TV 2) :
    MRBCohomology lam T B₁ TV 2 := by
  subst hB
  exact c

/-- `castMRBCohomology` along `rfl` is the identity. -/
@[simp] theorem castMRBCohomology_rfl
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T] {TV : V →ₗ[K] V}
    {B : LeibnizBimodule K 𝔤 V} [IsMRBLeibnizBimodule lam T B TV]
    (c : MRBCohomology lam T B TV 2) :
    castMRBCohomology rfl c = c := rfl

/-- Composition of `castMRBCohomology` transports. -/
@[simp] theorem castMRBCohomology_trans
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T] {TV : V →ₗ[K] V}
    {B₁ B₂ B₃ : LeibnizBimodule K 𝔤 V}
    [IsMRBLeibnizBimodule lam T B₁ TV]
    [IsMRBLeibnizBimodule lam T B₂ TV]
    [IsMRBLeibnizBimodule lam T B₃ TV]
    (h₁₂ : B₁ = B₂) (h₂₃ : B₂ = B₃)
    (c : MRBCohomology lam T B₃ TV 2) :
    castMRBCohomology h₁₂ (castMRBCohomology h₂₃ c) =
      castMRBCohomology (h₁₂.trans h₂₃) c := by
  subst h₁₂; subst h₂₃; rfl

/-- `castMRBCohomology` is heterogeneously equal to its input. -/
theorem castMRBCohomology_heq
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T] {TV : V →ₗ[K] V}
    {B₁ B₂ : LeibnizBimodule K 𝔤 V}
    [IsMRBLeibnizBimodule lam T B₁ TV] [IsMRBLeibnizBimodule lam T B₂ TV]
    (hB : B₁ = B₂)
    (c : MRBCohomology lam T B₂ TV 2) :
    HEq (castMRBCohomology hB c) c := by
  subst hB; exact HEq.rfl

/-- Quotient equality criterion for `castMRBCohomology`. -/
theorem castMRBCohomology_mk_eq
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T] {TV : V →ₗ[K] V}
    {B₁ B₂ : LeibnizBimodule K 𝔤 V}
    [IsMRBLeibnizBimodule lam T B₁ TV] [IsMRBLeibnizBimodule lam T B₂ TV]
    (hB : B₁ = B₂)
    (z₁ : MRBCocycle lam T B₁ TV 2) (z₂ : MRBCocycle lam T B₂ TV 2)
    (hsub : z₁.1 - z₂.1 ∈ MRBCoboundary lam T B₁ TV 2) :
    (Submodule.Quotient.mk z₁ : MRBCohomology lam T B₁ TV 2) =
      castMRBCohomology hB (Submodule.Quotient.mk z₂ : MRBCohomology lam T B₂ TV 2) := by
  subst hB
  exact (Submodule.Quotient.eq _).mpr hsub

end CohomologyTransport

section SectionCohomologyIndependence

namespace AbelianMRBExtension

variable {K : Type u} {𝔤 : Type v} {V : Type w} {gHat : Type z}
variable [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
variable [AddCommGroup V] [Module K V] [LeftLeibnizRing gHat] [LeftLeibnizAlgebra K gHat]
variable {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {TV : V →ₗ[K] V} {THat : gHat →ₗ[K] gHat}
variable (ext : AbelianMRBExtension gHat lam T TV THat)

/-- Proposition 6.6: the cohomology class `[(ψ, χ)] ∈ H^2_{mRBLA}(𝔤, V)` is independent of the
choice of section `s` (lines 558–586). -/
theorem sectionCohomologyClass_eq_of_sections
    [IsModifiedRotaBaxterOp lam T] [IsModifiedRotaBaxterOp lam THat]
    (s₁ s₂ : AbelianMRBSection ext) :
    ext.sectionCohomologyClass s₁ =
      castMRBCohomology (ext.inducedBimodule_eq_of_sections s₁ s₂)
        (ext.sectionCohomologyClass s₂) :=
  castMRBCohomology_mk_eq (ext.inducedBimodule_eq_of_sections s₁ s₂)
    ⟨(ext.sectionCocycleTwo s₁, ext.sectionCocycleOne s₁),
      ext.sectionCocycle_mem_mrbCocycle s₁⟩
    ⟨(ext.sectionCocycleTwo s₂, ext.sectionCocycleOne s₂),
      ext.sectionCocycle_mem_mrbCocycle s₂⟩
    ⟨_, (ext.sectionCocycle_sub_eq_mrbDifferential s₁ s₂).symm⟩

/-- Heterogeneous equality form of Proposition 6.6 across `ext.inducedBimodule s₁` and
`ext.inducedBimodule s₂`. -/
theorem sectionCohomologyClass_heq_of_sections
    [IsModifiedRotaBaxterOp lam T] [IsModifiedRotaBaxterOp lam THat]
    (s₁ s₂ : AbelianMRBSection ext) :
    HEq (ext.sectionCohomologyClass s₁) (ext.sectionCohomologyClass s₂) := by
  rw [ext.sectionCohomologyClass_eq_of_sections s₁ s₂]
  exact castMRBCohomology_heq _ _

end AbelianMRBExtension

end SectionCohomologyIndependence

/-! ### Theorem 6.7 and Canonical Split Cocycle Abelian Extension -/

section IsomorphismAndCocycleExt

namespace AbelianMRBExtensionIso

variable {K : Type u} {𝔤 : Type v} {V : Type w}
variable {gHat₁ : Type z₁} {gHat₂ : Type z₂}
variable [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
variable [AddCommGroup V] [Module K V]
variable [LeftLeibnizRing gHat₁] [LeftLeibnizAlgebra K gHat₁]
variable [LeftLeibnizRing gHat₂] [LeftLeibnizAlgebra K gHat₂]
variable {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {TV : V →ₗ[K] V}
variable {THat₁ : gHat₁ →ₗ[K] gHat₁} {THat₂ : gHat₂ →ₗ[K] gHat₂}
variable {ext₁ : AbelianMRBExtension gHat₁ lam T TV THat₁}
variable {ext₂ : AbelianMRBExtension gHat₂ lam T TV THat₂}

/-- Transport a section `s₁` of `ext₁` along an extension isomorphism `iso : ext₁ ≃ ext₂` to
`s₂ := iso.equiv ∘ s₁` (Section 6, line 592). -/
def compSection (iso : AbelianMRBExtensionIso ext₁ ext₂) (s₁ : AbelianMRBSection ext₁) :
    AbelianMRBSection ext₂ where
  toLinearMap := iso.equiv.toLinearEquiv.toLinearMap.comp s₁.toLinearMap
  right_inv a := by
    change ext₂.proj (iso.equiv (s₁ a)) = a
    rw [iso.proj_comp, s₁.proj_apply]

/-- Evaluation of `iso.compSection s₁`. -/
@[simp] theorem compSection_apply (iso : AbelianMRBExtensionIso ext₁ ext₂)
    (s₁ : AbelianMRBSection ext₁) (a : 𝔤) :
    iso.compSection s₁ a = iso.equiv (s₁ a) := rfl

/-- The transported section `iso.compSection s₁` induces the identical Leibniz bimodule
structure on `V` (Section 6, line 593). -/
theorem inducedBimodule_compSection (iso : AbelianMRBExtensionIso ext₁ ext₂)
    (s₁ : AbelianMRBSection ext₁) :
    ext₂.inducedBimodule (iso.compSection s₁) = ext₁.inducedBimodule s₁ := by
  ext a u
  · apply ext₂.inj_injective
    rw [AbelianMRBExtension.inducedBimodule_lact, AbelianMRBExtension.inducedBimodule_lact,
      ext₂.inj_inducedLact, compSection_apply, ← iso.comp_inj u, ← iso.equiv.map_lie,
      ← ext₁.inj_inducedLact s₁ a u, iso.comp_inj]
  · apply ext₂.inj_injective
    rw [AbelianMRBExtension.inducedBimodule_ract, AbelianMRBExtension.inducedBimodule_ract,
      ext₂.inj_inducedRact, compSection_apply, ← iso.comp_inj a, ← iso.equiv.map_lie,
      ← ext₁.inj_inducedRact s₁ a u, iso.comp_inj]

/-- The `2`-cochain `ψ₂` of `iso.compSection s₁` agrees identically with `ψ₁`
(Section 6, lines 595–598). -/
theorem sectionCocycleTwo_compSection (iso : AbelianMRBExtensionIso ext₁ ext₂)
    (s₁ : AbelianMRBSection ext₁) :
    ext₂.sectionCocycleTwo (iso.compSection s₁) = ext₁.sectionCocycleTwo s₁ := by
  ext x
  have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a, x 1 = b
  apply ext₂.inj_injective
  rw [ext₂.inj_sectionCocycleTwo, compSection_apply, compSection_apply,
    compSection_apply, ← iso.equiv.map_lie, ← map_sub,
    ← ext₁.inj_sectionCocycleTwo s₁ a b, iso.comp_inj]

/-- The `1`-cochain `χ₂` of `iso.compSection s₁` agrees identically with `χ₁`
(Section 6, lines 600–603). -/
theorem sectionCocycleOne_compSection [IsModifiedRotaBaxterOp lam T]
    (iso : AbelianMRBExtensionIso ext₁ ext₂) (s₁ : AbelianMRBSection ext₁) :
    ext₂.sectionCocycleOne (iso.compSection s₁) = ext₁.sectionCocycleOne s₁ := by
  ext y
  have hy : y = ![y 0] := funext fun i ↦ by fin_cases i; rfl
  set a : 𝔤 := (InducedMRBLeibniz.ofInduced lam T).symm (y 0)
  have hy0 : y 0 = InducedMRBLeibniz.ofInduced lam T a := rfl
  rw [hy, hy0]
  apply ext₂.inj_injective
  rw [ext₂.inj_sectionCocycleOne, compSection_apply, compSection_apply,
    iso.equiv.map_op, ← map_sub, ← ext₁.inj_sectionCocycleOne s₁ a, iso.comp_inj]

/-- Theorem 6.7 (section-transported form): for any section `s₁` of `ext₁`, the transported
section `s₂ = iso.compSection s₁` of `ext₂` induces the same representation and the same
cohomology class in `H^2_{mRBLA}(𝔤, V)` (lines 587–605). -/
theorem sectionCohomologyClass_compSection
    [IsModifiedRotaBaxterOp lam T]
    [IsModifiedRotaBaxterOp lam THat₁] [IsModifiedRotaBaxterOp lam THat₂]
    (iso : AbelianMRBExtensionIso ext₁ ext₂) (s₁ : AbelianMRBSection ext₁) :
    ext₂.sectionCohomologyClass (iso.compSection s₁) =
      castMRBCohomology (iso.inducedBimodule_compSection s₁)
        (ext₁.sectionCohomologyClass s₁) := by
  have hψ := iso.sectionCocycleTwo_compSection s₁
  have hχ := iso.sectionCocycleOne_compSection s₁
  refine castMRBCohomology_mk_eq (iso.inducedBimodule_compSection s₁) _ _ ?_
  change (ext₂.sectionCocycleTwo (iso.compSection s₁),
      ext₂.sectionCocycleOne (iso.compSection s₁)) -
    (ext₁.sectionCocycleTwo s₁, ext₁.sectionCocycleOne s₁) ∈
    MRBCoboundary lam T (ext₂.inducedBimodule (iso.compSection s₁)) TV 2
  rw [hψ, hχ, sub_self]
  exact Submodule.zero_mem _

/-- Arbitrary-section form of Theorem 6.7: for any two isomorphic abelian extensions `ext₁, ext₂`
and arbitrary sections `s₁` of `ext₁` and `s₂` of `ext₂`, the induced bimodules coincide and the
induced cohomology classes in `H^2_{mRBLA}(𝔤, V)` are equal. -/
theorem forall_sections_induced_eq_of_iso
    [IsModifiedRotaBaxterOp lam T]
    [IsModifiedRotaBaxterOp lam THat₁] [IsModifiedRotaBaxterOp lam THat₂]
    (iso : AbelianMRBExtensionIso ext₁ ext₂)
    (s₁ : AbelianMRBSection ext₁) (s₂ : AbelianMRBSection ext₂) :
    ∃ hB : ext₂.inducedBimodule s₂ = ext₁.inducedBimodule s₁,
      ext₂.sectionCohomologyClass s₂ =
        castMRBCohomology hB (ext₁.sectionCohomologyClass s₁) := by
  have hB : ext₂.inducedBimodule s₂ = ext₁.inducedBimodule s₁ :=
    (ext₂.inducedBimodule_eq_of_sections s₂ (iso.compSection s₁)).trans
      (iso.inducedBimodule_compSection s₁)
  refine ⟨hB, ?_⟩
  rw [ext₂.sectionCohomologyClass_eq_of_sections s₂ (iso.compSection s₁),
    iso.sectionCohomologyClass_compSection s₁, castMRBCohomology_trans]

end AbelianMRBExtensionIso

end IsomorphismAndCocycleExt

section IsoField

namespace AbelianMRBExtensionIso

variable {K : Type u} {𝔤 : Type v} {V : Type w}
variable {gHat₁ : Type z₁} {gHat₂ : Type z₂}
variable [Field K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
variable [AddCommGroup V] [Module K V]
variable [LeftLeibnizRing gHat₁] [LeftLeibnizAlgebra K gHat₁]
variable [LeftLeibnizRing gHat₂] [LeftLeibnizAlgebra K gHat₂]
variable {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {TV : V →ₗ[K] V}
variable {THat₁ : gHat₁ →ₗ[K] gHat₁} {THat₂ : gHat₂ →ₗ[K] gHat₂}
variable {ext₁ : AbelianMRBExtension gHat₁ lam T TV THat₁}
variable {ext₂ : AbelianMRBExtension gHat₂ lam T TV THat₂}

/-- Theorem 6.7 (section-free `[Field K]` form): any two isomorphic abelian extensions over a
field `K` admit sections inducing the same representation and the same element in
`H^2_{mRBLA}(𝔤, V)` (lines 587–605). -/
theorem exists_section_induced_eq_of_iso
    [IsModifiedRotaBaxterOp lam T]
    [IsModifiedRotaBaxterOp lam THat₁] [IsModifiedRotaBaxterOp lam THat₂]
    (iso : AbelianMRBExtensionIso ext₁ ext₂) :
    ∃ (s₁ : AbelianMRBSection ext₁) (s₂ : AbelianMRBSection ext₂)
      (hB : ext₂.inducedBimodule s₂ = ext₁.inducedBimodule s₁),
      ext₂.sectionCohomologyClass s₂ =
        castMRBCohomology hB (ext₁.sectionCohomologyClass s₁) := by
  obtain ⟨s₁⟩ := ext₁.exists_section
  obtain ⟨s₂⟩ := ext₂.exists_section
  obtain ⟨hB, hcls⟩ := iso.forall_sections_induced_eq_of_iso s₁ s₂
  exact ⟨s₁, s₂, hB, hcls⟩

end AbelianMRBExtensionIso

end IsoField

end Papers.arxiv_2211_07944

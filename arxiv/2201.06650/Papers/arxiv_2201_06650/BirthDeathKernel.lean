module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Burak Gulen, Alexander McCleary,
   "Galois Connections in Persistent Homology", arXiv:2201.06650,
   https://arxiv.org/abs/2201.06650. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06650.FreePresentations

import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Birth-Death and Kernel Functions of Persistence Modules

This module formalizes Subsection 5.1 of Gülen and McCleary, *Galois Connections in Persistent
Homology* (`arXiv:2201.06650`), under standard Lean axioms:

- **Birth-death and kernel functions** (`main.tex:673–737`):
  `birthDeathSubmodule`, `birthDeathFun` ($m_\varphi$), `kernelFun` ($\ker_M$), and Lemma 5.3
  (`kernelFun_eq_birthDeathFun_sub`, ).
- **Constructibility and Möbius inversion**:
  constructibility of `kernelFun` (`isConstructibleFun_kernelFun`) and of `birthDeathFun` on
  bounded join-semilattices and finite posets (`isConstructibleFun_birthDeathFun_of_semilatticeSup`,
  `isConstructibleFun_birthDeathFun_of_finite`), invariance under natural isomorphism and pullback
  (`kernelFun_eq_of_natIso`, `kernelFun_comp_monotone`), unconditional existence of finitely
  supported Möbius inversions for `birthDeathFun` on arbitrary posets
  (`moebiusInv_birthDeathFun_eq_add_diag`, `isMoebiusInversion_birthDeathFun`), and a
  counterexample showing `birthDeathFun` need not be constructible on arbitrary posets
  (`erratum_birthDeathFun_not_constructible`).

## Main declarations

- `Papers.arxiv_2201_06650.birthDeathSubmodule`
- `Papers.arxiv_2201_06650.birthDeathFun`, `Papers.arxiv_2201_06650.kernelFun`
- `Papers.arxiv_2201_06650.kernelFun_eq_birthDeathFun_sub`
- `Papers.arxiv_2201_06650.isConstructibleFun_kernelFun`,
  `Papers.arxiv_2201_06650.isMoebiusInversion_birthDeathFun`
- `Papers.arxiv_2201_06650.erratum_birthDeathFun_not_constructible`

## Source correspondence

- `main.tex` (`arXiv:2201.06650`):
  - Subsection 5.1 (`main.tex:673–737`, ): `birthDeathSubmodule`,
    `birthDeathFun`, `kernelFun`, `kernelFun_eq_birthDeathFun_sub`,
    `isConstructibleFun_kernelFun`, `isConstructibleFun_birthDeathFun_of_semilatticeSup`,
    `isMoebiusInversion_birthDeathFun`.

## Formalization Notes

- `main.tex:736` asserts that birth-death functions of persistence modules are always constructible
  functions. On `TwoBotZeroPoset` (a poset without finite joins: bottom `bot`, two incomparable
  elements `minGen false`, `minGen true`, and an infinite antichain `topAntichain n` above both),
  there exist a constructible persistence module $M$ (equal to $\mathbb{Q}$ on
  $\{\mathrm{bot}, \mathrm{minGen\ true}\}$ and $0$ elsewhere) and a constructible free
  presentation $F = \mathbb{Q}^{\uparrow \mathrm{bot}} \oplus \mathbb{Q}^{\uparrow \mathrm{minGen\
  true}}
  \twoheadrightarrow M$ whose birth-death function $m_\varphi$ is not constructible
  (`erratum_birthDeathFun_not_constructible`). Lemma 5.3 (`main.tex:710–734`), Proposition 5.6,
  Corollary 5.7, and Proposition 5.8 still hold unconditionally because every `birthDeathFun φ`
  admits a finitely supported Möbius inversion (`isMoebiusInversion_birthDeathFun`).
-/

public section

namespace Papers.arxiv_2201_06650

open CategoryTheory CategoryTheory.Limits

universe u v

/-! ### 1. Birth-Death and Kernel Functions (Subsection 5.1) -/

section BirthDeathAndKernel

variable {K : Type u} [Field K] {P : Type v} [PartialOrder P]

/-- The intersection submodule $F(a) \cap \ker(\varphi_b) \le F(b)$ for a free presentation
$\varphi : F \Rightarrow M$ and interval $I = [a, b] \in \bar P$ (`main.tex:686–695`), realized
as the pullback of $F(a) \hookrightarrow F(b)$ and $\ker(\varphi_b) \hookrightarrow F(b)$. -/
noncomputable def birthDeathSubmodule {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M)
    (I : ProdInterval P) : Submodule K (φ.free.obj I.snd) :=
  Submodule.map (φ.free.map (homOfLE I.fst_le_snd)).hom.hom ⊤ ⊓
    LinearMap.ker (φ.hom.app I.snd).hom.hom

theorem birthDeathSubmodule_def {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M)
    (I : ProdInterval P) :
    birthDeathSubmodule φ I =
      Submodule.map (φ.free.map (homOfLE I.fst_le_snd)).hom.hom ⊤ ⊓
        LinearMap.ker (φ.hom.app I.snd).hom.hom := by
  unfold birthDeathSubmodule; rfl

theorem birthDeathSubmodule_eq_range_inf_ker {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M)
    (I : ProdInterval P) :
    birthDeathSubmodule φ I =
      LinearMap.range (φ.free.map (homOfLE I.fst_le_snd)).hom.hom ⊓
        LinearMap.ker (φ.hom.app I.snd).hom.hom := by
  rw [birthDeathSubmodule_def, LinearMap.range_eq_map]

theorem mem_birthDeathSubmodule_iff {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M)
    (I : ProdInterval P) (y : φ.free.obj I.snd) :
    y ∈ birthDeathSubmodule φ I ↔
      y ∈ LinearMap.range (φ.free.map (homOfLE I.fst_le_snd)).hom.hom ∧
        (φ.hom.app I.snd).hom.hom y = 0 := by
  rw [birthDeathSubmodule_eq_range_inf_ker, Submodule.mem_inf, LinearMap.mem_ker]

private theorem range_map_homOfLE_eq_top {F : P ⥤ FGModuleCat.{u} K} {a b : P} (h : a = b) :
    LinearMap.range (F.map (homOfLE h.le)).hom.hom = ⊤ := by
  subst h
  have hid : (homOfLE (le_rfl : a ≤ a) : a ⟶ a) = 𝟙 a := Subsingleton.elim _ _
  rw [hid, F.map_id]
  exact LinearMap.range_id

theorem birthDeathSubmodule_of_isDiag {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M)
    {I : ProdInterval P} (hI : I.IsDiag) :
    birthDeathSubmodule φ I = LinearMap.ker (φ.hom.app I.snd).hom.hom := by
  rw [birthDeathSubmodule_eq_range_inf_ker,
    range_map_homOfLE_eq_top ((ProdInterval.isDiag_iff I).mp hI), top_inf_eq]

/-- The birth-death function $m_\varphi(a, b) = \dim(F(a) \cap \ker(\varphi_b))$ associated to a
free presentation $\varphi : F \Rightarrow M$ (`main.tex:683–696`). -/
noncomputable def birthDeathFun {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M)
    (I : ProdInterval P) : ℤ :=
  (Module.finrank K (birthDeathSubmodule φ I) : ℤ)

theorem birthDeathFun_def {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M)
    (I : ProdInterval P) :
    birthDeathFun φ I = (Module.finrank K (birthDeathSubmodule φ I) : ℤ) := by
  unfold birthDeathFun; rfl

theorem birthDeathFun_nonneg {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M)
    (I : ProdInterval P) : 0 ≤ birthDeathFun φ I := by
  rw [birthDeathFun_def]
  exact Int.natCast_nonneg _

private theorem finrank_ker_app_congr {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M)
    {a b : P} (h : a = b) :
    Module.finrank K (LinearMap.ker (φ.hom.app a).hom.hom) =
      Module.finrank K (LinearMap.ker (φ.hom.app b).hom.hom) := by
  subst h; rfl

@[simp]
theorem birthDeathFun_diag {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M) (a : P) :
    birthDeathFun φ (ProdInterval.diag a) =
      (Module.finrank K (LinearMap.ker (φ.hom.app a).hom.hom) : ℤ) := by
  rw [birthDeathFun_def, birthDeathSubmodule_of_isDiag φ (ProdInterval.isDiag_diag a)]
  exact congrArg Nat.cast (finrank_ker_app_congr φ (ProdInterval.diag_snd a))

/-- On the diagonal, $m_\varphi(a, a) = \dim F(a) - \dim M(a)$ by rank-nullity and surjectivity
of $\varphi_a : F(a) \twoheadrightarrow M(a)$. -/
theorem birthDeathFun_diag_eq_finrank_sub {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M)
    (a : P) :
    birthDeathFun φ (ProdInterval.diag a) =
      (Module.finrank K (φ.free.obj a) : ℤ) - (Module.finrank K (M.obj a) : ℤ) := by
  rw [birthDeathFun_diag]
  have hrk := LinearMap.finrank_range_add_finrank_ker (φ.hom.app a).hom.hom
  have hrange : LinearMap.range (φ.hom.app a).hom.hom = ⊤ :=
    LinearMap.range_eq_top.mpr (φ.epi a)
  rw [hrange, finrank_top] at hrk
  have hk := congrArg (Nat.cast (R := ℤ)) hrk
  push_cast at hk
  change (Module.finrank K (M.obj a) : ℤ) +
      (Module.finrank K (LinearMap.ker (φ.hom.app a).hom.hom) : ℤ) =
    (Module.finrank K (φ.free.obj a) : ℤ) at hk
  omega

/-- The kernel function $\ker_M(a, b) = \dim(\ker M(a \le b))$ of a persistence module
$M : P \to \mathsf{Vec}_K$ (`main.tex:701–706`). -/
noncomputable def kernelFun (M : P ⥤ FGModuleCat.{u} K) (I : ProdInterval P) : ℤ :=
  (Module.finrank K (LinearMap.ker (M.map (homOfLE I.fst_le_snd)).hom.hom) : ℤ)

theorem kernelFun_def (M : P ⥤ FGModuleCat.{u} K) (I : ProdInterval P) :
    kernelFun M I =
      (Module.finrank K (LinearMap.ker (M.map (homOfLE I.fst_le_snd)).hom.hom) : ℤ) := by
  unfold kernelFun; rfl

theorem kernelFun_nonneg (M : P ⥤ FGModuleCat.{u} K) (I : ProdInterval P) :
    0 ≤ kernelFun M I := by
  rw [kernelFun_def]
  exact Int.natCast_nonneg _

theorem kernelFun_of_isDiag (M : P ⥤ FGModuleCat.{u} K) {I : ProdInterval P} (hI : I.IsDiag) :
    kernelFun M I = 0 := by
  rw [kernelFun_def]
  have heq : I.fst = I.snd := (ProdInterval.isDiag_iff I).mp hI
  cases I with
  | mk a b hab =>
    dsimp only at heq
    subst heq
    have hid : (homOfLE hab : a ⟶ a) = 𝟙 a := Subsingleton.elim _ _
    rw [hid, M.map_id]
    have hker : LinearMap.ker ((𝟙 (M.obj a) : M.obj a ⟶ M.obj a).hom.hom) = ⊥ :=
      LinearMap.ker_id
    rw [hker, finrank_bot]
    rfl

@[simp]
theorem kernelFun_diag (M : P ⥤ FGModuleCat.{u} K) (a : P) :
    kernelFun M (ProdInterval.diag a) = 0 :=
  kernelFun_of_isDiag M (ProdInterval.isDiag_diag a)

/-- **Lemma 5.3**: for any free presentation $\varphi : F \Rightarrow M$
and any $(a, b) \in \bar P$, $\ker_M(a, b) = m_\varphi(a, b) - m_\varphi(a, a)$. -/
theorem kernelFun_eq_birthDeathFun_sub {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M)
    (I : ProdInterval P) :
    kernelFun M I = birthDeathFun φ I - birthDeathFun φ (ProdInterval.diag I.fst) := by
  let a := I.fst
  let b := I.snd
  let h : (φ.free.obj a : Type u) →ₗ[K] (φ.free.obj b : Type u) :=
    (φ.free.map (homOfLE I.fst_le_snd)).hom.hom
  let φa : (φ.free.obj a : Type u) →ₗ[K] (M.obj a : Type u) := (φ.hom.app a).hom.hom
  let φb : (φ.free.obj b : Type u) →ₗ[K] (M.obj b : Type u) := (φ.hom.app b).hom.hom
  let mMap : (M.obj a : Type u) →ₗ[K] (M.obj b : Type u) :=
    (M.map (homOfLE I.fst_le_snd)).hom.hom
  have hinj : Function.Injective h := φ.free_map_injective I.fst_le_snd
  let W : Submodule K (φ.free.obj a) := (LinearMap.ker φb).comap h
  have hWmap : W.map h = birthDeathSubmodule φ I := by
    rw [birthDeathSubmodule_eq_range_inf_ker, Submodule.map_comap_eq]
  have eW : W ≃ₗ[K] birthDeathSubmodule φ I :=
    (Submodule.equivMapOfInjective h hinj W).trans (LinearEquiv.ofEq _ _ hWmap)
  have hnat : ∀ x : φ.free.obj a, φb (h x) = mMap (φa x) := by
    intro x
    exact congrArg (fun f : φ.free.obj a ⟶ M.obj b ↦ f.hom.hom x)
      (φ.hom.naturality (homOfLE I.fst_le_snd))
  have hle_ker : ∀ x : W, φa x.1 ∈ LinearMap.ker mMap := fun x ↦ by
    rw [LinearMap.mem_ker, ← hnat x.1]
    exact LinearMap.mem_ker.mp x.2
  let ψ : W →ₗ[K] LinearMap.ker mMap := (φa.domRestrict W).codRestrict (LinearMap.ker mMap) hle_ker
  have hsurj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := φ.epi a y
    have hxW : x ∈ W := by
      rw [Submodule.mem_comap, LinearMap.mem_ker, hnat x, hx]
      exact LinearMap.mem_ker.mp hy
    refine ⟨⟨x, hxW⟩, Subtype.ext hx⟩
  have hrange_ψ : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker_eq : LinearMap.ker ψ = (LinearMap.ker φa).comap W.subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, ψ]
    exact Subtype.ext_iff
  have hker_le : LinearMap.ker φa ≤ W := fun x hx ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker, hnat x, LinearMap.mem_ker.mp hx, map_zero]
  let eKer : LinearMap.ker ψ ≃ₗ[K] LinearMap.ker φa :=
    (LinearEquiv.ofEq _ _ hker_eq).trans (Submodule.comapSubtypeEquivOfLe hker_le)
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrange_ψ, finrank_top, LinearEquiv.finrank_eq eKer, LinearEquiv.finrank_eq eW] at hrk
  rw [kernelFun_def, birthDeathFun_def, birthDeathFun_diag]
  have hk := congrArg (Nat.cast (R := ℤ)) hrk
  push_cast at hk
  dsimp only [φa, mMap, a, b] at hk
  change (Module.finrank K (LinearMap.ker (M.map (homOfLE I.fst_le_snd)).hom.hom) : ℤ) +
      (Module.finrank K (LinearMap.ker (φ.hom.app I.fst).hom.hom) : ℤ) =
    (Module.finrank K (birthDeathSubmodule φ I) : ℤ) at hk
  omega

end BirthDeathAndKernel

/-! ### 2. Constructibility and Möbius Inversion of Birth-Death and Kernel Functions -/

section Constructibility

variable {K : Type u} [Field K]

private theorem finrank_ker_map_congr {P : Type*} [PartialOrder P]
    {M : P ⥤ FGModuleCat.{u} K} {a₁ a₂ b₁ b₂ : P}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    Module.finrank K (LinearMap.ker (M.map (homOfLE h₁)).hom.hom) =
      Module.finrank K (LinearMap.ker (M.map (homOfLE h₂)).hom.hom) := by
  subst ha; subst hb
  have heq : homOfLE h₁ = homOfLE h₂ := Subsingleton.elim _ _
  rw [heq]

/-- Naturally isomorphic functors have equal kernel functions. -/
theorem kernelFun_eq_of_natIso {P : Type v} [PartialOrder P]
    {M N : P ⥤ FGModuleCat.{u} K} (e : M ≅ N) (I : ProdInterval P) :
    kernelFun M I = kernelFun N I := by
  rw [kernelFun_def, kernelFun_def]
  congr 1
  let eA : (M.obj I.fst : Type u) ≃ₗ[K] (N.obj I.fst : Type u) :=
    FGModuleCat.isoToLinearEquiv (e.app I.fst)
  let eB : (M.obj I.snd : Type u) ≃ₗ[K] (N.obj I.snd : Type u) :=
    FGModuleCat.isoToLinearEquiv (e.app I.snd)
  have hnat : (eB.toLinearMap).comp (M.map (homOfLE I.fst_le_snd)).hom.hom =
      (N.map (homOfLE I.fst_le_snd)).hom.hom.comp (eA.toLinearMap) := by
    apply LinearMap.ext
    intro x
    exact congrArg (fun m : M.obj I.fst ⟶ N.obj I.snd ↦ m.hom.hom x)
      (e.hom.naturality (homOfLE I.fst_le_snd))
  have hker : LinearMap.ker (M.map (homOfLE I.fst_le_snd)).hom.hom =
      (LinearMap.ker (N.map (homOfLE I.fst_le_snd)).hom.hom).comap eA.toLinearMap := by
    rw [← LinearEquiv.ker_comp eB (M.map (homOfLE I.fst_le_snd)).hom.hom, hnat,
      LinearMap.ker_comp]
  have hmap : (LinearMap.ker (M.map (homOfLE I.fst_le_snd)).hom.hom).map eA.toLinearMap =
      LinearMap.ker (N.map (homOfLE I.fst_le_snd)).hom.hom := by
    rw [hker, Submodule.map_comap_eq_of_surjective eA.surjective]
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq eA _).symm

/-- Kernel function of a precomposition `g.monotone.functor ⋙ M'` equals pullback along
`ProdInterval.map g`. -/
theorem kernelFun_comp_monotone {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (g : P →o Q) (M' : Q ⥤ FGModuleCat.{u} K) (I : ProdInterval P) :
    kernelFun (g.monotone.functor ⋙ M') I = kernelFun M' (ProdInterval.map g I) := by
  rw [kernelFun_def, kernelFun_def]
  congr 1
  exact finrank_ker_map_congr (M := M') (a₁ := g I.fst) (a₂ := (ProdInterval.map g I).fst)
    (b₁ := g I.snd) (b₂ := (ProdInterval.map g I).snd)
    (ProdInterval.map_fst g I).symm (ProdInterval.map_snd g I).symm
    (g.monotone I.fst_le_snd) (ProdInterval.map g I).fst_le_snd

/-- The kernel function $\ker_M : \bar P \to \mathbb{Z}$ of any persistence module
$M \in \mathsf{PMod}$ is constructible (`main.tex:736`). -/
theorem isConstructibleFun_kernelFun (M : PersistenceModule.{u, v} K) :
    IsConstructibleFun (kernelFun M.functor) := by
  rcases M.constructible.elim with ⟨S, instS, hfin, α, β, gc, M', ⟨eIso⟩⟩
  let _ : PartialOrder S := instS
  have hS : IsSConstructibleFun (ProdInterval S) (kernelFun M.functor) :=
    IsSConstructibleFun.mk' inferInstance
      (ProdInterval.map ⟨α, gc.monotone_l⟩) (ProdInterval.map ⟨β, gc.monotone_u⟩)
      (ProdInterval.galoisConnection gc) (kernelFun M') (funext fun I ↦ by
        rw [pullback_apply, ← kernelFun_comp_monotone ⟨β, gc.monotone_u⟩ M' I]
        exact (kernelFun_eq_of_natIso eIso I).symm)
  exact hS.isConstructibleFun

/-- Sum of two constructible functions on a join-semilattice is constructible. -/
theorem IsConstructibleFun.add_of_semilatticeSup {Q : Type*} [SemilatticeSup Q]
    {m₁ m₂ : Q → ℤ} (h₁ : IsConstructibleFun m₁) (h₂ : IsConstructibleFun m₂) :
    IsConstructibleFun (m₁ + m₂) := by
  classical
  rcases h₁.elim with ⟨S₁, inst₁, hfin₁, α₁, β₁, gc₁, m₁', rfl⟩
  rcases h₂.elim with ⟨S₂, inst₂, hfin₂, α₂, β₂, gc₂, m₂', rfl⟩
  let _ : PartialOrder S₁ := inst₁
  let _ : PartialOrder S₂ := inst₂
  let _ : Finite S₁ := hfin₁
  let _ : Finite S₂ := hfin₂
  let α : S₁ × S₂ → Q := fun s ↦ α₁ s.1 ⊔ α₂ s.2
  let β : Q → S₁ × S₂ := fun q ↦ (β₁ q, β₂ q)
  have hgc : GaloisConnection α β := fun s q ↦ by
    change α₁ s.1 ⊔ α₂ s.2 ≤ q ↔ s.1 ≤ β₁ q ∧ s.2 ≤ β₂ q
    rw [sup_le_iff, gc₁ s.1 q, gc₂ s.2 q]
  exact (IsSConstructibleFun.mk' (S := S₁ × S₂) inferInstance α β hgc
    (fun s ↦ m₁' s.1 + m₂' s.2)
    (funext fun q ↦ by simp only [Pi.add_apply, pullback_apply, β])).isConstructibleFun

/-- Negation of a constructible function is constructible. -/
theorem IsConstructibleFun.neg {Q : Type*} [PartialOrder Q] {m : Q → ℤ}
    (hm : IsConstructibleFun m) : IsConstructibleFun (-m) := by
  rcases hm.elim with ⟨S, instS, hfin, α, β, gc, m', rfl⟩
  let _ : PartialOrder S := instS
  exact (IsSConstructibleFun.mk' hfin α β gc (-m')
    (funext fun q ↦ by simp only [Pi.neg_apply, pullback_apply])).isConstructibleFun

/-- Difference of two constructible functions on a join-semilattice is constructible. -/
theorem IsConstructibleFun.sub_of_semilatticeSup {Q : Type*} [SemilatticeSup Q]
    {m₁ m₂ : Q → ℤ} (h₁ : IsConstructibleFun m₁) (h₂ : IsConstructibleFun m₂) :
    IsConstructibleFun (m₁ - m₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add_of_semilatticeSup h₂.neg

private instance instSemilatticeSupProdInterval {P : Type*} [SemilatticeSup P] :
    SemilatticeSup (ProdInterval P) where
  sup I J := ⟨I.fst ⊔ J.fst, I.snd ⊔ J.snd, sup_le_sup I.fst_le_snd J.fst_le_snd⟩
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩

private theorem isConstructibleFun_finrank_of_isConstructibleFunctor {P : Type v} [PartialOrder P]
    {F : P ⥤ FGModuleCat.{u} K} (hF : IsConstructibleFunctor F) :
    IsConstructibleFun (fun a : P ↦ (Module.finrank K (F.obj a) : ℤ)) := by
  rcases hF.elim with ⟨S, instS, hfin, α, β, gc, F', ⟨eIso⟩⟩
  let _ : PartialOrder S := instS
  have hS : IsSConstructibleFun S (fun a : P ↦ (Module.finrank K (F.obj a) : ℤ)) :=
    IsSConstructibleFun.mk' hfin α β gc (fun s ↦ (Module.finrank K (F'.obj s) : ℤ))
      (funext fun p ↦ by
        rw [pullback_apply]
        exact congrArg Nat.cast
          (LinearEquiv.finrank_eq (FGModuleCat.isoToLinearEquiv (eIso.app p))).symm)
  exact hS.isConstructibleFun

private theorem isConstructibleFun_diagPullback_of_isConstructibleFun {P : Type v}
    [PartialOrder P] {ℓ : P → ℤ} (hℓ : IsConstructibleFun ℓ) :
    IsConstructibleFun (fun I : ProdInterval P ↦ ℓ I.fst) := by
  rcases hℓ.elim with ⟨S, instS, hfin, α, β, gc, ℓ', rfl⟩
  let _ : PartialOrder S := instS
  let α' : S → ProdInterval P := fun s ↦ ProdInterval.diag (α s)
  let β' : ProdInterval P → S := fun I ↦ β I.fst
  have hgc' : GaloisConnection α' β' := fun s I ↦ by
    change ProdInterval.diag (α s) ≤ I ↔ s ≤ β I.fst
    rw [ProdInterval.le_iff, ProdInterval.diag_fst, ProdInterval.diag_snd, ← gc s I.fst]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.trans I.fst_le_snd⟩⟩
  exact (IsSConstructibleFun.mk' hfin α' β' hgc' ℓ'
    (funext fun I ↦ by simp only [pullback_apply, β'])).isConstructibleFun

/-- Every function on a finite poset is constructible. -/
theorem isConstructibleFun_of_finite {Q : Type*} [PartialOrder Q] [Finite Q] (m : Q → ℤ) :
    IsConstructibleFun m :=
  (IsSConstructibleFun.mk' (S := Q) inferInstance _root_.id _root_.id GaloisConnection.id m
    (pullback_id m).symm).isConstructibleFun

/-- On any finite poset, the birth-death function of any free presentation is constructible. -/
theorem isConstructibleFun_birthDeathFun_of_finite {P : Type v} [PartialOrder P] [Finite P]
    {M : P ⥤ FGModuleCat.{u} K} (φ : FreePresentation M) :
    IsConstructibleFun (birthDeathFun φ) :=
  isConstructibleFun_of_finite (birthDeathFun φ)

/-- On any bounded join-semilattice `[OrderBot P] [SemilatticeSup P]`, the birth-death function
of any free presentation of a persistence module $M \in \mathsf{PMod}$ is constructible
(`main.tex:736`). -/
theorem isConstructibleFun_birthDeathFun_of_semilatticeSup {P : Type v} [SemilatticeSup P]
    [OrderBot P] {M : P ⥤ FGModuleCat.{u} K} (hM : IsConstructibleFunctor M)
    (φ : FreePresentation M) :
    IsConstructibleFun (birthDeathFun φ) := by
  let Mod : PersistenceModule.{u, v} K := ⟨P, M, hM⟩
  have hKer : IsConstructibleFun (kernelFun M) := isConstructibleFun_kernelFun Mod
  have hFreeConst : IsConstructibleFunctor φ.free :=
    φ.isFree.isConstructibleFunctor_of_semilatticeSup
  have hDimF :
      IsConstructibleFun (fun I : ProdInterval P ↦ (Module.finrank K (φ.free.obj I.fst) : ℤ)) :=
    isConstructibleFun_diagPullback_of_isConstructibleFun
      (isConstructibleFun_finrank_of_isConstructibleFunctor hFreeConst)
  have hDimM :
      IsConstructibleFun (fun I : ProdInterval P ↦ (Module.finrank K (M.obj I.fst) : ℤ)) :=
    isConstructibleFun_diagPullback_of_isConstructibleFun
      (isConstructibleFun_finrank_of_isConstructibleFunctor hM)
  have heq : birthDeathFun φ =
      kernelFun M + ((fun I : ProdInterval P ↦ (Module.finrank K (φ.free.obj I.fst) : ℤ)) -
        (fun I : ProdInterval P ↦ (Module.finrank K (M.obj I.fst) : ℤ))) := by
    funext I
    have hbd := kernelFun_eq_birthDeathFun_sub φ I
    have hdiag := birthDeathFun_diag_eq_finrank_sub φ I.fst
    change birthDeathFun φ I =
      kernelFun M I +
        ((Module.finrank K (φ.free.obj I.fst) : ℤ) - (Module.finrank K (M.obj I.fst) : ℤ))
    linarith
  rw [heq]
  exact hKer.add_of_semilatticeSup (hDimF.sub_of_semilatticeSup hDimM)

/-- Generalization of `moebiusInv_pullback_constructible` (`RotaGalois.lean`): whenever $m$ admits
a finitely supported Möbius inversion on $P$ and $f : P \leftrightarrows Q : g$ is a Galois
connection, $(g^\sharp m)$ admits a Möbius inversion given by $f_\sharp (\partial_P m)$. -/
theorem moebiusInv_pullback_eq_pushforward_of_isMoebiusInversion {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) {m : P → ℤ}
    (hm : IsMoebiusInversion m (moebiusInv m)) :
    moebiusInv (pullback g m) = pushforward f (moebiusInv m) := by
  classical
  refine moebiusInv_eq_of_isMoebiusInversion ?_
  rw [isMoebiusInversion_iff]
  intro q
  rw [zetaSum_pushforward_of_galoisConnection gc (moebiusInv m) q,
    (isMoebiusInversion_iff _ _).mp hm (g q), pullback_apply]

/-- Unconditional existence of finitely supported Möbius inversions for `birthDeathFun φ`: for ANY
free presentation $\varphi$ of ANY persistence module $M \in \mathsf{PMod}$ on ANY poset $P$,
`moebiusInv (birthDeathFun φ)` equals `moebiusInv (kernelFun M.functor)` plus a diagonal-supported
term `pushforward ProdInterval.diag ...` and satisfies
`IsMoebiusInversion (birthDeathFun φ) (moebiusInv (birthDeathFun φ))`. -/
theorem moebiusInv_birthDeathFun_eq_add_diag {M : PersistenceModule.{u, v} K}
    (φ : FreePresentation M.functor) :
    ∃ wDiag : M.Poset →₀ ℤ,
      moebiusInv (birthDeathFun φ) =
        moebiusInv (kernelFun M.functor) + pushforward ProdInterval.diag wDiag ∧
      IsMoebiusInversion (birthDeathFun φ) (moebiusInv (birthDeathFun φ)) := by
  classical
  have hKer : IsMoebiusInversion (kernelFun M.functor) (moebiusInv (kernelFun M.functor)) :=
    isMoebiusInversion_moebiusInv (isConstructibleFun_kernelFun M)
  obtain ⟨wF, hwF⟩ := φ.isFree.exists_finrank_moebiusInversion
  have hwM : IsMoebiusInversion
      (fun a : M.Poset ↦ (Module.finrank K (M.functor.obj a) : ℤ))
      (moebiusInv (fun a : M.Poset ↦ (Module.finrank K (M.functor.obj a) : ℤ))) :=
    isMoebiusInversion_moebiusInv
      (isConstructibleFun_finrank_of_isConstructibleFunctor M.constructible)
  let wDiag : M.Poset →₀ ℤ :=
    wF - moebiusInv (fun a : M.Poset ↦ (Module.finrank K (M.functor.obj a) : ℤ))
  have hwDiag : IsMoebiusInversion
      (fun I : ProdInterval M.Poset ↦ birthDeathFun φ (ProdInterval.diag I.fst))
      (pushforward ProdInterval.diag wDiag) := by
    rw [isMoebiusInversion_iff]
    intro I
    have hgc : GaloisConnection (ProdInterval.diag : M.Poset → ProdInterval M.Poset)
        (fun J : ProdInterval M.Poset ↦ J.fst) := fun a J ↦ by
      change ProdInterval.diag a ≤ J ↔ a ≤ J.fst
      simp only [ProdInterval.le_iff, ProdInterval.diag_fst, ProdInterval.diag_snd]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.trans J.fst_le_snd⟩⟩
    rw [zetaSum_pushforward_of_galoisConnection hgc wDiag I]
    have hsub := hwF.sub hwM
    rw [(isMoebiusInversion_iff _ _).mp hsub I.fst]
    exact (birthDeathFun_diag_eq_finrank_sub φ I.fst).symm
  have hsum : IsMoebiusInversion (birthDeathFun φ)
      (moebiusInv (kernelFun M.functor) + pushforward ProdInterval.diag wDiag) := by
    have heq : birthDeathFun φ =
        kernelFun M.functor +
          (fun I : ProdInterval M.Poset ↦ birthDeathFun φ (ProdInterval.diag I.fst)) := by
      funext I
      have hbd := kernelFun_eq_birthDeathFun_sub φ I
      change birthDeathFun φ I = kernelFun M.functor I + birthDeathFun φ (ProdInterval.diag I.fst)
      linarith
    rw [heq]
    exact hKer.add hwDiag
  have hmi := moebiusInv_eq_of_isMoebiusInversion hsum
  exact ⟨wDiag, hmi, hmi ▸ hsum⟩

/-- Unconditional existence of a finitely supported Möbius inversion for `birthDeathFun φ`. -/
theorem isMoebiusInversion_birthDeathFun (M : PersistenceModule.{u, v} K)
    (φ : FreePresentation M.functor) :
    IsMoebiusInversion (birthDeathFun φ) (moebiusInv (birthDeathFun φ)) :=
  (moebiusInv_birthDeathFun_eq_add_diag φ).choose_spec.2

end Constructibility

/-! ### 3. Counterexample to Universal Constructibility of Birth-Death Functions (`main.tex:736`) -/

section ConstructibilityErratum

private inductive TwoBotZeroPoset : Type
  | bot : TwoBotZeroPoset
  | minGen : Bool → TwoBotZeroPoset
  | topAntichain : ℕ → TwoBotZeroPoset
  deriving DecidableEq

private def twoBotZeroLE (x y : TwoBotZeroPoset) : Prop :=
  x = .bot ∨ x = y ∨ (∃ b : Bool, x = .minGen b ∧ ∃ n : ℕ, y = .topAntichain n)

private instance instPartialOrderTwoBotZero : PartialOrder TwoBotZeroPoset where
  le := twoBotZeroLE
  lt x y := twoBotZeroLE x y ∧ ¬ twoBotZeroLE y x
  le_refl _ := Or.inr (Or.inl rfl)
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | rfl | ⟨b, rfl, n, rfl⟩
    · exact Or.inl rfl
    · exact hyz
    · rcases hyz with h0 | rfl | ⟨b', hcontra, _⟩
      · cases h0
      · exact Or.inr (Or.inr ⟨b, rfl, n, rfl⟩)
      · cases hcontra
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | rfl | ⟨b, rfl, n, rfl⟩
    · rcases hyx with rfl | rfl | ⟨_, _, _, h'⟩
      · rfl
      · rfl
      · cases h'
    · rfl
    · rcases hyx with h0 | h1 | ⟨b', hcontra, _⟩
      · cases h0
      · cases h1
      · cases hcontra

private def erratumGen : Bool → TwoBotZeroPoset
  | false => .bot
  | true => .minGen true

private def twoBotZeroProjFalse (p : TwoBotZeroPoset) : Bool :=
  match p with
  | .bot | .minGen false => false
  | .minGen true | .topAntichain _ => true

private theorem twoBotZeroProjFalse_gc :
    GaloisConnection erratumGen twoBotZeroProjFalse := by
  intro b p
  cases b with
  | false =>
    simp only [erratumGen, Bool.false_le, iff_true]
    exact Or.inl rfl
  | true =>
    cases p with
    | bot =>
      change TwoBotZeroPoset.minGen true ≤ TwoBotZeroPoset.bot ↔ true ≤ false
      have hfalse : ¬ (true : Bool) ≤ false := by decide
      rw [iff_false_right hfalse]
      intro h
      rcases h with h0 | h1 | ⟨_, _, _, h2⟩
      · cases h0
      · cases h1
      · cases h2
    | minGen b' =>
      cases b' with
      | false =>
        change TwoBotZeroPoset.minGen true ≤ TwoBotZeroPoset.minGen false ↔ true ≤ false
        have hfalse : ¬ (true : Bool) ≤ false := by decide
        rw [iff_false_right hfalse]
        intro h
        rcases h with h0 | h1 | ⟨_, _, _, h2⟩
        · cases h0
        · cases h1
        · cases h2
      | true =>
        simp only [erratumGen, twoBotZeroProjFalse, le_refl]
    | topAntichain n =>
      simp only [erratumGen, twoBotZeroProjFalse, le_refl, iff_true]
      exact Or.inr (Or.inr ⟨true, rfl, n, rfl⟩)

private def twoBotZeroLeftM : Bool → TwoBotZeroPoset
  | false => .bot
  | true => .minGen false

private def twoBotZeroProjM (p : TwoBotZeroPoset) : Bool :=
  match p with
  | .bot | .minGen true => false
  | .minGen false | .topAntichain _ => true

private theorem twoBotZeroProjM_gc :
    GaloisConnection twoBotZeroLeftM twoBotZeroProjM := by
  intro b p
  cases b with
  | false =>
    simp only [twoBotZeroLeftM, Bool.false_le, iff_true]
    exact Or.inl rfl
  | true =>
    cases p with
    | bot =>
      change TwoBotZeroPoset.minGen false ≤ TwoBotZeroPoset.bot ↔ true ≤ false
      have hfalse : ¬ (true : Bool) ≤ false := by decide
      rw [iff_false_right hfalse]
      intro h
      rcases h with h0 | h1 | ⟨_, _, _, h2⟩
      · cases h0
      · cases h1
      · cases h2
    | minGen b' =>
      cases b' with
      | false =>
        simp only [twoBotZeroLeftM, twoBotZeroProjM, le_refl]
      | true =>
        change TwoBotZeroPoset.minGen false ≤ TwoBotZeroPoset.minGen true ↔ true ≤ false
        have hfalse : ¬ (true : Bool) ≤ false := by decide
        rw [iff_false_right hfalse]
        intro h
        rcases h with h0 | h1 | ⟨_, _, _, h2⟩
        · cases h0
        · cases h1
        · cases h2
    | topAntichain n =>
      simp only [twoBotZeroLeftM, twoBotZeroProjM, le_refl, iff_true]
      exact Or.inr (Or.inr ⟨false, rfl, n, rfl⟩)

private noncomputable def twoBotZeroModelM : Bool ⥤ FGModuleCat.{0} ℚ where
  obj b := match b with
    | false => FGModuleCat.of ℚ ℚ
    | true => FGModuleCat.of ℚ PUnit
  map {b₁ b₂} f := by
    cases b₁ with
    | false =>
      cases b₂ with
      | false => exact 𝟙 _
      | true => exact 0
    | true =>
      cases b₂ with
      | false => exact absurd f.le (by decide)
      | true => exact 𝟙 _
  map_id b := by cases b <;> rfl
  map_comp {a b c} f g := by
    cases a with
    | false =>
      cases b with
      | false =>
        cases c with
        | false => rfl
        | true => rfl
      | true =>
        cases c with
        | false => exact absurd g.le (by decide)
        | true => rfl
    | true =>
      cases b with
      | false => exact absurd f.le (by decide)
      | true =>
        cases c with
        | false => exact absurd g.le (by decide)
        | true => rfl

private noncomputable def twoBotZeroProjLinear (p : TwoBotZeroPoset) :
    (ActiveGen erratumGen p → ℚ) →ₗ[ℚ] (twoBotZeroModelM.obj (twoBotZeroProjM p) : Type) :=
  match p with
  | .bot | .minGen true =>
    { toFun := fun v ↦ v ⟨false, Or.inl rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  | .minGen false | .topAntichain _ => 0

/-- **Source erratum (`main.tex:736`)**: on a poset without finite joins (`TwoBotZeroPoset`, with
bottom `bot`, two incomparable elements `minGen false`, `minGen true`, and an infinite antichain
`topAntichain n` above both), the persistence module $M$ equal to $\mathbb{Q}$ on
$\{\mathrm{bot}, \mathrm{minGen\ true}\}$ and $0$ elsewhere is `Bool`-constructible, and its free
presentation by
$F = \mathbb{Q}^{\uparrow \mathrm{bot}} \oplus \mathbb{Q}^{\uparrow \mathrm{minGen\ true}}$
is constructible, yet its birth-death function `birthDeathFun φ` is not constructible. -/
theorem erratum_birthDeathFun_not_constructible :
    ∃ (M : PersistenceModule.{0, 0} ℚ) (φ : FreePresentation M.functor),
      IsConstructibleFunctor φ.free ∧ ¬ IsConstructibleFun (birthDeathFun φ) := by
  classical
  let Mfun : TwoBotZeroPoset ⥤ FGModuleCat.{0} ℚ :=
    twoBotZeroProjM_gc.monotone_u.functor ⋙ twoBotZeroModelM
  have hMconst : IsConstructibleFunctor Mfun :=
    (IsSConstructibleFunctor.mk' (S := Bool) inferInstance
      twoBotZeroLeftM twoBotZeroProjM twoBotZeroProjM_gc twoBotZeroModelM
      (Iso.refl _)).isConstructibleFunctor
  let M : PersistenceModule.{0, 0} ℚ := ⟨TwoBotZeroPoset, Mfun, hMconst⟩
  let F : TwoBotZeroPoset ⥤ FGModuleCat.{0} ℚ := freeModelFunctor ℚ erratumGen
  have hFconst : IsConstructibleFunctor F := by
    let F' : Bool ⥤ FGModuleCat.{0} ℚ := freeModelFunctor ℚ _root_.id
    have hiso : twoBotZeroProjFalse_gc.monotone_u.functor ⋙ F' ≅ F :=
      freeModelFunctorCompRightAdjIso twoBotZeroProjFalse_gc _root_.id
    exact (IsSConstructibleFunctor.mk' (S := Bool) inferInstance
      erratumGen twoBotZeroProjFalse twoBotZeroProjFalse_gc F' hiso).isConstructibleFunctor
  let projHom : F ⟶ Mfun :=
    { app := fun p ↦ FGModuleCat.ofHom
        ((twoBotZeroProjLinear p).comp (freeModelFunctorObjEquiv ℚ erratumGen p).toLinearMap)
      naturality := fun {p q} f ↦ by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext
        intro v
        have hbot_p : erratumGen false ≤ p := Or.inl rfl
        have hbot_q : erratumGen false ≤ q := Or.inl rfl
        have hmap_false : freeModelFunctorObjEquiv ℚ erratumGen q ((F.map f).hom.hom v)
            ⟨false, hbot_q⟩ =
            freeModelFunctorObjEquiv ℚ erratumGen p v ⟨false, hbot_p⟩ :=
          freeModelFunctor_map_apply_of_le ℚ erratumGen f.le v ⟨false, hbot_q⟩ hbot_p
        cases q with
        | minGen b' =>
          cases b' with
          | false => rfl
          | true =>
            cases p with
            | bot => exact hmap_false
            | minGen b0 =>
              cases b0 with
              | false =>
                exfalso
                have hle : twoBotZeroLE (.minGen false) (.minGen true) := f.le
                rcases hle with h0 | h1 | ⟨_, _, _, h2⟩
                · cases h0
                · cases h1
                · cases h2
              | true => exact hmap_false
            | topAntichain n =>
              exfalso
              have hle : twoBotZeroLE (.topAntichain n) (.minGen true) := f.le
              rcases hle with h0 | h1 | ⟨_, _, _, h2⟩
              · cases h0
              · cases h1
              · cases h2
        | topAntichain n => rfl
        | bot =>
          cases p with
          | bot => exact hmap_false
          | minGen b0 =>
            exfalso
            have hle : twoBotZeroLE (.minGen b0) .bot := f.le
            rcases hle with h0 | h1 | ⟨_, _, _, h2⟩
            · cases h0
            · cases h1
            · cases h2
          | topAntichain n =>
            exfalso
            have hle : twoBotZeroLE (.topAntichain n) .bot := f.le
            rcases hle with h0 | h1 | ⟨_, _, _, h2⟩
            · cases h0
            · cases h1
            · cases h2 }
  let φ : FreePresentation M.functor :=
    { free := F
      isFree := isFreeFunctor_freeModel erratumGen
      hom := projHom
      epi := fun p y ↦ by
        cases p with
        | minGen b' =>
          cases b' with
          | false => refine ⟨0, by cases y; rfl⟩
          | true =>
            let yQ : ℚ := y
            let w : ActiveGen erratumGen (.minGen true) → ℚ := fun _ ↦ yQ
            refine ⟨(freeModelFunctorObjEquiv ℚ erratumGen (.minGen true)).symm w, ?_⟩
            change (freeModelFunctorObjEquiv ℚ erratumGen (.minGen true)
              ((freeModelFunctorObjEquiv ℚ erratumGen (.minGen true)).symm w))
                ⟨false, Or.inl rfl⟩ = y
            rw [LinearEquiv.apply_symm_apply]
        | topAntichain n => refine ⟨0, by cases y; rfl⟩
        | bot =>
          let yQ : ℚ := y
          let w : ActiveGen erratumGen .bot → ℚ := fun _ ↦ yQ
          refine ⟨(freeModelFunctorObjEquiv ℚ erratumGen .bot).symm w, ?_⟩
          change (freeModelFunctorObjEquiv ℚ erratumGen .bot
            ((freeModelFunctorObjEquiv ℚ erratumGen .bot).symm w))
              ⟨false, Or.inl rfl⟩ = y
          rw [LinearEquiv.apply_symm_apply] }
  refine ⟨M, φ, hFconst, ?_⟩
  intro hC
  rcases hC.elim with ⟨S, _, hfin, α, β, gc, m', hm'⟩
  let _ : Finite S := hfin
  let diagInr : ℕ → ProdInterval TwoBotZeroPoset := fun n ↦ ProdInterval.diag (.topAntichain n)
  obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n ↦ β (diagInr n))
  let s : S := β (diagInr n₁)
  have h1 : α s ≤ diagInr n₁ := gc.l_u_le (diagInr n₁)
  have h2 : α s ≤ diagInr n₂ := by
    dsimp only [s]
    rw [heq]
    exact gc.l_u_le (diagInr n₂)
  have hsnd1 : twoBotZeroLE (α s).snd (.topAntichain n₁) := by
    change (α s).snd ≤ TwoBotZeroPoset.topAntichain n₁
    simpa only [diagInr, ProdInterval.diag_snd] using h1.2
  have hsnd2 : twoBotZeroLE (α s).snd (.topAntichain n₂) := by
    change (α s).snd ≤ TwoBotZeroPoset.topAntichain n₂
    simpa only [diagInr, ProdInterval.diag_snd] using h2.2
  have hdim_diag : ∀ p : TwoBotZeroPoset, birthDeathFun φ (ProdInterval.diag p) =
      (Fintype.card (ActiveGen erratumGen p) : ℤ) - (Module.finrank ℚ (M.functor.obj p) : ℤ) := by
    intro p
    rw [birthDeathFun_diag_eq_finrank_sub φ p]
    have hFdim : Module.finrank ℚ (F.obj p) = Fintype.card (ActiveGen erratumGen p) := by
      rw [LinearEquiv.finrank_eq (freeModelFunctorObjEquiv ℚ erratumGen p),
        Module.finrank_fintype_fun_eq_card]
    rw [hFdim]
  have hMdim_false : Module.finrank ℚ (M.functor.obj .bot) = 1 :=
    Module.finrank_self ℚ
  have hMdim_minFalse : Module.finrank ℚ (M.functor.obj (.minGen false)) = 0 := by
    change Module.finrank ℚ PUnit = 0
    exact Module.finrank_zero_of_subsingleton
  have hMdim_minTrue : Module.finrank ℚ (M.functor.obj (.minGen true)) = 1 :=
    Module.finrank_self ℚ
  have hMdim_top (n : ℕ) : Module.finrank ℚ (M.functor.obj (.topAntichain n)) = 0 := by
    change Module.finrank ℚ PUnit = 0
    exact Module.finrank_zero_of_subsingleton
  have hval_bot : birthDeathFun φ (ProdInterval.diag .bot) = 0 := by
    rw [hdim_diag, hMdim_false]
    have huniq : Unique (ActiveGen erratumGen .bot) :=
      { default := ⟨false, Or.inl rfl⟩
        uniq := fun ⟨b', hb'⟩ ↦ by
          cases b' with
          | false => rfl
          | true =>
            rcases hb' with h0 | h1 | ⟨_, _, _, h2⟩
            · cases h0
            · cases h1
            · cases h2 }
    simp
  have hval_minFalse : birthDeathFun φ (ProdInterval.diag (.minGen false)) = 1 := by
    rw [hdim_diag, hMdim_minFalse]
    have huniq : Unique (ActiveGen erratumGen (.minGen false)) :=
      { default := ⟨false, Or.inl rfl⟩
        uniq := fun ⟨b', hb'⟩ ↦ by
          cases b' with
          | false => rfl
          | true =>
            rcases hb' with h0 | h1 | ⟨_, _, _, h2⟩
            · cases h0
            · cases h1
            · cases h2 }
    simp
  have hval_minTrue : birthDeathFun φ (ProdInterval.diag (.minGen true)) = 1 := by
    rw [hdim_diag, hMdim_minTrue]
    have heq2 : ActiveGen erratumGen (.minGen true) ≃ Bool :=
      { toFun := fun x ↦ x.1
        invFun := fun b ↦ match b with
          | false => ⟨false, Or.inl rfl⟩
          | true => ⟨true, Or.inr (Or.inl rfl)⟩
        left_inv := fun ⟨b, hb⟩ ↦ by cases b <;> rfl
        right_inv := fun b ↦ by cases b <;> rfl }
    rw [Fintype.card_congr heq2, Fintype.card_bool]
    rfl
  have hval_inr : birthDeathFun φ (diagInr n₁) = 2 := by
    rw [hdim_diag, hMdim_top n₁]
    have heq2 : ActiveGen erratumGen (.topAntichain n₁) ≃ Bool :=
      { toFun := fun x ↦ x.1
        invFun := fun b ↦ match b with
          | false => ⟨false, Or.inl rfl⟩
          | true => ⟨true, Or.inr (Or.inr ⟨true, rfl, n₁, rfl⟩)⟩
        left_inv := fun ⟨b, hb⟩ ↦ by cases b <;> rfl
        right_inv := fun b ↦ by cases b <;> rfl }
    rw [Fintype.card_congr heq2, Fintype.card_bool]
    rfl
  have hsame : ∀ J : ProdInterval TwoBotZeroPoset, birthDeathFun φ J = m' (β J) := fun J ↦ by
    have := congr_fun hm' J
    rwa [pullback_apply] at this
  rcases hsnd1 with hbot | heq1 | ⟨b, hb, _, _⟩
  · have hfst0 : (α s).fst = .bot := by
      have hle : twoBotZeroLE (α s).fst (α s).snd := (α s).fst_le_snd
      rw [hbot] at hle
      rcases hle with h0 | h1 | ⟨_, _, _, h2⟩
      · exact h0
      · exact h1
      · cases h2
    have hs_le : s ≤ β (ProdInterval.diag .bot) := by
      rw [← gc, ProdInterval.le_iff, ProdInterval.diag_fst, ProdInterval.diag_snd, hfst0, hbot]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    have hle_s : β (ProdInterval.diag .bot) ≤ s := by
      apply gc.monotone_u
      rw [ProdInterval.le_iff, ProdInterval.diag_fst, ProdInterval.diag_snd]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    have hs_eq : s = β (ProdInterval.diag .bot) := le_antisymm hs_le hle_s
    have h20 : birthDeathFun φ (diagInr n₁) = birthDeathFun φ (ProdInterval.diag .bot) := by
      rw [hsame, hsame, ← hs_eq]
    rw [hval_inr, hval_bot] at h20
    omega
  · rw [heq1] at hsnd2
    rcases hsnd2 with h0 | h12 | ⟨_, h2, _⟩
    · cases h0
    · cases h12; exact hne rfl
    · cases h2
  · have hfst_le : twoBotZeroLE (α s).fst (.minGen b) := by
      have hle := (α s).fst_le_snd
      rw [hb] at hle
      exact hle
    have hs_le : s ≤ β (ProdInterval.diag (.minGen b)) := by
      rw [← gc, ProdInterval.le_iff, ProdInterval.diag_fst, ProdInterval.diag_snd, hb]
      exact ⟨hfst_le, Or.inr (Or.inl rfl)⟩
    have hle_s : β (ProdInterval.diag (.minGen b)) ≤ s := by
      apply gc.monotone_u
      dsimp only [s, diagInr]
      rw [ProdInterval.le_iff, ProdInterval.diag_fst, ProdInterval.diag_snd,
        ProdInterval.diag_fst, ProdInterval.diag_snd]
      exact ⟨Or.inr (Or.inr ⟨b, rfl, n₁, rfl⟩), Or.inr (Or.inr ⟨b, rfl, n₁, rfl⟩)⟩
    have hs_eq : s = β (ProdInterval.diag (.minGen b)) := le_antisymm hs_le hle_s
    have h21 : birthDeathFun φ (diagInr n₁) = birthDeathFun φ (ProdInterval.diag (.minGen b)) := by
      rw [hsame, hsame, ← hs_eq]
    cases b with
    | false =>
      rw [hval_inr, hval_minFalse] at h21
      omega
    | true =>
      rw [hval_inr, hval_minTrue] at h21
      omega

end ConstructibilityErratum

end Papers.arxiv_2201_06650

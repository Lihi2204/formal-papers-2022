module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Hu, Dieter van Melkebeek, Andrew
   Morgan, "Polynomial Identity Testing via Evaluation of Rational Functions", arXiv:2211.01062,
   https://arxiv.org/abs/2211.01062, DOI: https://doi.org/10.4086/toc.2024.v020a001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.PowersetCard
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Papers.arxiv_2211_01062.Membership
public import Papers.arxiv_2211_01062.ROABPPrep

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oriented Simplices and Polynomial-Weighted Boundary Operators

This module formalizes the exterior-algebra setup of Section 8 (`s.simplicial-repr.tex`):
`SimplexSpace`, `vdet`, `simplicialDecode`, `simplicialEncode`, `extSimplicialDecode`,
`polyBoundary`, and `iterPolyBoundary` (`def.simplex-space`, `def.Srepr-prim`, `def.polybdry`).
-/

public section

open scoped Polynomial BigOperators

namespace Papers.arxiv_2211_01062

open Finset MvPolynomial

section SimplicialDefs

variable (R : Type*) [CommRing R]

/-- The space of `t`-vertex oriented simplices over a commutative ring `R`
(`def.simplex-space`, `ExtSimplicest`). -/
abbrev SimplexSpace (n t : ℕ) : Type _ :=
  ⋀[R]^t (Fin n → R)

/-- The canonical basis of `SimplexSpace R n t` indexed by `t`-element subsets of `Fin n`. -/
@[expose] noncomputable def simplexBasis (n t : ℕ) :
    Module.Basis (Set.powersetCard (Fin n) t) R (SimplexSpace R n t) :=
  (Pi.basisFun R (Fin n)).exteriorPower t

/-- The oriented `t`-simplex `i_1 ∧ ⋯ ∧ i_t` in `SimplexSpace R n t`. -/
@[expose] noncomputable def orientedSimplex {n t : ℕ} (idx : Fin t → Fin n) : SimplexSpace R n t :=
  exteriorPower.ιMulti R t (fun r => Pi.single (idx r) (1 : R))

/-- The oriented `t`-simplex inside the full exterior algebra `ExteriorAlgebra R (Fin n → R)`. -/
theorem orientedSimplex_coe {n t : ℕ} (idx : Fin t → Fin n) :
    ((orientedSimplex R idx : SimplexSpace R n t) : ExteriorAlgebra R (Fin n → R)) =
      (List.ofFn fun r => ExteriorAlgebra.ι R (Pi.single (idx r) (1 : R))).prod := by
  simp [orientedSimplex, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]

/-- Permuting indices scales an oriented simplex by the sign of the permutation. -/
theorem orientedSimplex_comp_perm {n t : ℕ} (idx : Fin t → Fin n) (σ : Equiv.Perm (Fin t)) :
    orientedSimplex R (idx ∘ σ) = Equiv.Perm.sign σ • orientedSimplex R idx :=
  (exteriorPower.ιMulti R t).map_perm
    (fun r => Pi.single (M := fun _ : Fin n => R) (idx r) (1 : R)) σ

/-- An oriented simplex with a repeated vertex is zero. -/
theorem orientedSimplex_eq_zero_of_not_injective {n t : ℕ} {idx : Fin t → Fin n}
    (h : ¬ Function.Injective idx) :
    orientedSimplex R idx = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨r₁, r₂, heq, hne⟩ := h
  exact (exteriorPower.ιMulti R t).map_eq_zero_of_eq _ (by simp [heq]) hne

/-- The basis element `simplexBasis R n t s` equals `orientedSimplex R (ofFinEmbEquiv.symm s)`. -/
theorem simplexBasis_apply {n t : ℕ} (s : Set.powersetCard (Fin n) t) :
    simplexBasis R n t s =
      orientedSimplex R (fun r => Set.powersetCard.ofFinEmbEquiv.symm s r) := by
  rw [simplexBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1
  ext r i
  simp [Pi.basisFun_apply]

variable {R}

private theorem finsupp_degree_eq_weight {σ : Type*} (m : σ →₀ ℕ) :
    m.degree = Finsupp.weight 1 m := by
  simp [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]

/-- Vandermonde determinant `|i_1 ∧ ⋯ ∧ i_t|` (`s.simplicial-repr.tex` L450-457). -/
@[expose] def vdet {F : Type*} [Field F] {n t : ℕ} (a : Fin n → F) (idx : Fin t → Fin n) : F :=
  (descVandermonde (a ∘ idx)).det

/-- Determinant expression for `vdet`. -/
theorem vdet_eq_det {F : Type*} [Field F] {n t : ℕ} (a : Fin n → F) (idx : Fin t → Fin n) :
    vdet a idx = (descVandermonde (a ∘ idx)).det := rfl

/-- `vdet` is invariant under reindexing by `finCongr`. -/
theorem vdet_comp_finCongr {F : Type*} [Field F] {n t₁ t₂ : ℕ} (a : Fin n → F)
    (idx : Fin t₂ → Fin n) (h : t₁ = t₂) :
    vdet a (idx ∘ finCongr h) = vdet a idx := by
  subst h
  rfl

/-- `vdet` is alternating under index permutations. -/
theorem vdet_comp_perm {F : Type*} [Field F] {n t : ℕ} (a : Fin n → F) (idx : Fin t → Fin n)
    (σ : Equiv.Perm (Fin t)) :
    vdet a (idx ∘ σ) = (Equiv.Perm.sign σ : F) * vdet a idx := by
  rw [vdet, vdet, ← Function.comp_assoc, descVandermonde_comp, Matrix.det_permute]

/-- `vdet` vanishes when `idx` is not injective. -/
theorem vdet_eq_zero_of_not_injective {F : Type*} [Field F] {n t : ℕ} (a : Fin n → F)
    {idx : Fin t → Fin n} (h : ¬ Function.Injective idx) :
    vdet a idx = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨r₁, r₂, heq, hne⟩ := h
  exact Matrix.det_zero_of_row_eq hne
    (funext fun c => by simp [descVandermonde_apply, heq])

/-- For injective `a` and injective `idx`, `vdet a idx ≠ 0`. -/
theorem vdet_ne_zero {F : Type*} [Field F] {n t : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) {idx : Fin t → Fin n} (hidx : Function.Injective idx) :
    vdet a idx ≠ 0 := by
  rw [vdet, det_descVandermonde_ne_zero_iff]
  exact ha.comp hidx

/-- Factorization of `vdet` on the concatenation `Fin.append f g` of two index tuples. -/
theorem vdet_append {F : Type*} [Field F] {n r t : ℕ} (a : Fin n → F)
    (f : Fin r → Fin n) (g : Fin t → Fin n) :
    vdet a (Fin.append f g) =
      vdet a f * vdet a g * ∏ u : Fin r, ∏ v : Fin t, (a (f u) - a (g v)) := by
  classical
  simp only [vdet, det_descVandermonde, Function.comp_apply]
  -- Split `∏ p : Fin (r + t), ∏ q ∈ Ioi p, ...` into `p < r` and `p ≥ r`!
  rw [Fin.prod_univ_add]
  have hright :
      (∏ v : Fin t, ∏ q ∈ Finset.Ioi (Fin.natAdd r v),
          (a (Fin.append f g (Fin.natAdd r v)) - a (Fin.append f g q))) =
        ∏ v : Fin t, ∏ w ∈ Finset.Ioi v, (a (g v) - a (g w)) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    refine Finset.prod_bij (fun q hq => ⟨q.1 - r, by
      have hlt : r + v.1 < q.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp hq)
      omega⟩) ?_ ?_ ?_ ?_
    · intro q hq
      have hlt : r + v.1 < q.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp hq)
      exact Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp; omega))
    · intro q₁ h₁ q₂ h₂ h
      have hlt₁ : r + v.1 < q₁.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp h₁)
      have hlt₂ : r + v.1 < q₂.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp h₂)
      have hval := congrArg (Fin.val : Fin t → ℕ) h
      exact Fin.ext (by dsimp at hval; omega)
    · intro w hw
      have hlt : v.1 < w.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp hw)
      refine ⟨Fin.natAdd r w,
        Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by change r + v.1 < r + w.1; omega)),
        Fin.ext (by simp)⟩
    · intro q hq
      have hlt : r + v.1 < q.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp hq)
      have hq_eq : q = Fin.natAdd r ⟨q.1 - r, by omega⟩ := Fin.ext (by simp; omega)
      conv_lhs => rw [hq_eq]
      rw [Fin.append_right, Fin.append_right]
  have hleft :
      (∏ u : Fin r, ∏ q ∈ Finset.Ioi (Fin.castAdd t u),
          (a (Fin.append f g (Fin.castAdd t u)) - a (Fin.append f g q))) =
        (∏ u : Fin r, ∏ u' ∈ Finset.Ioi u, (a (f u) - a (f u'))) *
        (∏ u : Fin r, ∏ v : Fin t, (a (f u) - a (g v))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun q : Fin (r + t) => q.1 < r)]
    congr 1
    · refine Finset.prod_bij (fun q hq => ⟨q.1, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_ ?_
      · intro q hq
        have hlt : u.1 < q.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp (Finset.mem_filter.mp hq).1)
        exact Finset.mem_Ioi.mpr (Fin.lt_def.mpr hlt)
      · intro q₁ _ q₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
      · intro u' hu'
        have hlt : u.1 < u'.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp hu')
        refine ⟨Fin.castAdd t u',
          Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr (Fin.lt_def.mpr hlt), u'.2⟩, rfl⟩
      · intro q hq
        have hqr : q.1 < r := (Finset.mem_filter.mp hq).2
        have hq_eq : q = Fin.castAdd t ⟨q.1, hqr⟩ := Fin.ext rfl
        conv_lhs => rw [hq_eq]
        rw [Fin.append_left, Fin.append_left]
    · refine Finset.prod_bij (fun q hq => ⟨q.1 - r, by
        have hnot := (Finset.mem_filter.mp hq).2
        omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro q₁ h₁ q₂ h₂ h
        have hnot₁ : ¬ q₁.1 < r := (Finset.mem_filter.mp h₁).2
        have hnot₂ : ¬ q₂.1 < r := (Finset.mem_filter.mp h₂).2
        have hval := congrArg (Fin.val : Fin t → ℕ) h
        exact Fin.ext (by dsimp at hval; omega)
      · intro v _
        refine ⟨Fin.natAdd r v, Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr
          (Fin.lt_def.mpr (by change u.1 < r + v.1; omega)), by simp⟩, Fin.ext (by simp)⟩
      · intro q hq
        have hnot : ¬ q.1 < r := (Finset.mem_filter.mp hq).2
        have hq_eq : q = Fin.natAdd r ⟨q.1 - r, by omega⟩ := Fin.ext (by simp; omega)
        conv_lhs => rw [hq_eq]
        rw [Fin.append_left, Fin.append_right]
  rw [hleft, hright]
  ring

/-- The polynomial-ring decoder map `extSimplicialDecode a t : SimplexSpace R n t →ₗ[R] R`
(`R = MvPolynomial (Fin n) F`, `s.simplicial-repr.tex` L713-718). -/
@[expose] noncomputable def extSimplicialDecode {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (t : ℕ) :
    SimplexSpace (MvPolynomial (Fin n) F) n t →ₗ[MvPolynomial (Fin n) F]
      MvPolynomial (Fin n) F :=
  (simplexBasis (MvPolynomial (Fin n) F) n t).constr (MvPolynomial (Fin n) F) fun s =>
    C (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm s r)) *
      ∏ r : Fin t, X (Set.powersetCard.ofFinEmbEquiv.symm s r)

/-- Evaluation of `extSimplicialDecode` on a simplex basis element. -/
theorem extSimplicialDecode_basis {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (t : ℕ) (s : Set.powersetCard (Fin n) t) :
    extSimplicialDecode a t (simplexBasis (MvPolynomial (Fin n) F) n t s) =
      C (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm s r)) *
        ∏ r : Fin t, X (Set.powersetCard.ofFinEmbEquiv.symm s r) := by
  simp [extSimplicialDecode]

/-- The field-level decoder map `ρ : SimplexSpace F n t →ₗ[F] MvPolynomial (Fin n) F`
(`def.Srepr-prim`, `eq.Srepr.high-degree`). -/
@[expose] noncomputable def simplicialDecode {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (t : ℕ) :
    SimplexSpace F n t →ₗ[F] MvPolynomial (Fin n) F :=
  (simplexBasis F n t).constr F fun s =>
    C (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm s r)) *
      ∏ r : Fin t, X (Set.powersetCard.ofFinEmbEquiv.symm s r)

/-- Evaluation of `simplicialDecode` on a simplex basis element. -/
theorem simplicialDecode_basis {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (t : ℕ) (s : Set.powersetCard (Fin n) t) :
    simplicialDecode a t (simplexBasis F n t s) =
      C (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm s r)) *
        ∏ r : Fin t, X (Set.powersetCard.ofFinEmbEquiv.symm s r) := by
  simp [simplicialDecode]

/-- The encoder `ρ⁻¹ : MvPolynomial (Fin n) F →ₗ[F] SimplexSpace F n t` inverting
`simplicialDecode a t` on homogeneous degree-`t` multilinear polynomials. -/
@[expose] noncomputable def simplicialEncode {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (t : ℕ) :
    MvPolynomial (Fin n) F →ₗ[F] SimplexSpace F n t :=
  { toFun := fun p =>
      ∑ s : Set.powersetCard (Fin n) t,
        (p.coeff (monoOfFinset s.1) /
          vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm s r)) •
          simplexBasis F n t s
    map_add' := fun p q => by
      simp only [mvCoeff_add, add_div, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c p => by
      simp only [MvPolynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, mul_div_assoc,
        ← smul_smul, Finset.smul_sum] }

/-- Explicit basis expansion of `simplicialEncode`. -/
theorem simplicialEncode_apply {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (t : ℕ) (p : MvPolynomial (Fin n) F) :
    simplicialEncode a t p =
      ∑ s : Set.powersetCard (Fin n) t,
        (p.coeff (monoOfFinset s.1) /
          vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm s r)) •
          simplexBasis F n t s := rfl

/-- Action of `simplicialDecode` on any oriented simplex `i_1 ∧ ⋯ ∧ i_t`. -/
theorem simplicialDecode_orientedSimplex {F : Type*} [Field F] {n t : ℕ} (a : Fin n → F)
    (idx : Fin t → Fin n) :
    simplicialDecode a t (orientedSimplex F idx) =
      C (vdet a idx) * ∏ r : Fin t, X (idx r) := by
  classical
  by_cases hinj : Function.Injective idx
  · let S : Finset (Fin n) := Finset.univ.image idx
    have hScard : S.card = t := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let s : Set.powersetCard (Fin n) t := ⟨S, hScard⟩
    let f : Fin t → Fin n := fun r => Set.powersetCard.ofFinEmbEquiv.symm s r
    have hf_range : ∀ r : Fin t, idx r ∈ Set.range f := fun r => by
      have hmem : idx r ∈ (s : Set (Fin n)) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem idx (Finset.mem_univ r))
      exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (idx r)).mpr hmem
    choose g hg using hf_range
    have hg_inj : Function.Injective g := fun r₁ r₂ h =>
      hinj (by rw [← hg r₁, ← hg r₂, h])
    let σ : Equiv.Perm (Fin t) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hidx_eq : idx = f ∘ σ := funext fun r => (hg r).symm
    rw [hidx_eq, orientedSimplex_comp_perm, vdet_comp_perm, Units.smul_def, map_zsmul, zsmul_eq_mul,
      ← simplexBasis_apply F s, simplicialDecode, Module.Basis.constr_basis]
    have hprod : (∏ r : Fin t, (X (f (σ r)) : MvPolynomial (Fin n) F)) = ∏ r : Fin t, X (f r) :=
      Equiv.prod_comp σ (fun r => X (f r))
    dsimp only [Function.comp_apply]
    rw [hprod, map_mul, map_intCast]
    ring
  · rw [orientedSimplex_eq_zero_of_not_injective F hinj, map_zero,
      vdet_eq_zero_of_not_injective a hinj, map_zero, zero_mul]

/-- Action of `extSimplicialDecode` on any oriented simplex over `R = MvPolynomial (Fin n) F`. -/
theorem extSimplicialDecode_orientedSimplex {F : Type*} [Field F] {n t : ℕ} (a : Fin n → F)
    (idx : Fin t → Fin n) :
    extSimplicialDecode a t (orientedSimplex (MvPolynomial (Fin n) F) idx) =
      C (vdet a idx) * ∏ r : Fin t, X (idx r) := by
  classical
  by_cases hinj : Function.Injective idx
  · let S : Finset (Fin n) := Finset.univ.image idx
    have hScard : S.card = t := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let s : Set.powersetCard (Fin n) t := ⟨S, hScard⟩
    let f : Fin t → Fin n := fun r => Set.powersetCard.ofFinEmbEquiv.symm s r
    have hf_range : ∀ r : Fin t, idx r ∈ Set.range f := fun r => by
      have hmem : idx r ∈ (s : Set (Fin n)) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem idx (Finset.mem_univ r))
      exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (idx r)).mpr hmem
    choose g hg using hf_range
    have hg_inj : Function.Injective g := fun r₁ r₂ h =>
      hinj (by rw [← hg r₁, ← hg r₂, h])
    let σ : Equiv.Perm (Fin t) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hidx_eq : idx = f ∘ σ := funext fun r => (hg r).symm
    rw [hidx_eq, orientedSimplex_comp_perm, vdet_comp_perm, Units.smul_def, map_zsmul, zsmul_eq_mul,
      ← simplexBasis_apply (MvPolynomial (Fin n) F) s, extSimplicialDecode,
      Module.Basis.constr_basis]
    have hprod : (∏ r : Fin t, (X (f (σ r)) : MvPolynomial (Fin n) F)) = ∏ r : Fin t, X (f r) :=
      Equiv.prod_comp σ (fun r => X (f r))
    dsimp only [Function.comp_apply]
    rw [hprod, map_mul, map_intCast]
    ring
  · rw [orientedSimplex_eq_zero_of_not_injective (MvPolynomial (Fin n) F) hinj, map_zero,
      vdet_eq_zero_of_not_injective a hinj, map_zero, zero_mul]

/-- The product `∏ r : Fin t, X (ofFinEmbEquiv.symm s r)` equals `monomial (monoOfFinset s.1) 1`. -/
theorem prod_X_ofFinEmbEquiv {F : Type*} [Field F] {n t : ℕ}
    (s : Set.powersetCard (Fin n) t) :
    (∏ r : Fin t, (X (Set.powersetCard.ofFinEmbEquiv.symm s r) : MvPolynomial (Fin n) F)) =
      monomial (monoOfFinset s.1) 1 := by
  classical
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, monoOfFinset_support]
  refine Finset.prod_bij (fun r _ => Set.powersetCard.ofFinEmbEquiv.symm s r) ?_ ?_ ?_ ?_
  · intro r _
    have hmem : Set.powersetCard.ofFinEmbEquiv.symm s r ∈ (s : Set (Fin n)) :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨r, rfl⟩
    exact Finset.mem_coe.mp hmem
  · intro r₁ _ r₂ _ h
    exact (Set.powersetCard.ofFinEmbEquiv.symm s).injective h
  · intro i hi
    obtain ⟨r, hr⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr
      (Finset.mem_coe.mpr hi)
    exact ⟨r, Finset.mem_univ r, hr⟩
  · intro r _
    have hmem : Set.powersetCard.ofFinEmbEquiv.symm s r ∈ s.1 :=
      Finset.mem_coe.mp ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨r, rfl⟩)
    simp [hmem]

/-- `simplicialEncode` is a left inverse of `simplicialDecode` for injective `a`. -/
theorem simplicialEncode_simplicialDecode {F : Type*} [Field F] {n t : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) (η : SimplexSpace F n t) :
    simplicialEncode a t (simplicialDecode a t η) = η := by
  classical
  let b := simplexBasis F n t
  have hcomp : (simplicialEncode a t).comp (simplicialDecode a t) = LinearMap.id := by
    refine b.ext fun s => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, simplicialDecode, b,
      Module.Basis.constr_basis, prod_X_ofFinEmbEquiv, C_mul_monomial, mul_one, simplicialEncode,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single s]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl,
        div_self (vdet_ne_zero ha (Set.powersetCard.ofFinEmbEquiv.symm s).injective), one_smul]
    · intro s' _ hne
      have hm_ne : monoOfFinset s.1 ≠ monoOfFinset s'.1 := fun h => hne <| Subtype.ext <| by
        rw [← monoOfFinset_support s.1, ← monoOfFinset_support s'.1, h]
      rw [MvPolynomial.coeff_monomial, ite_eq_right hm_ne, zero_div, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ s) hnot
  exact congrArg (fun f : SimplexSpace F n t →ₗ[F] SimplexSpace F n t => f η) hcomp

/-- `simplicialDecode` is a right inverse of `simplicialEncode` on multilinear homogeneous
degree-`t` polynomials. -/
theorem simplicialDecode_simplicialEncode {F : Type*} [Field F] {n t : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) {p : MvPolynomial (Fin n) F}
    (hp_mul : IsMultilinear p) (hp_hom : p.IsHomogeneous t) :
    simplicialDecode a t (simplicialEncode a t p) = p := by
  classical
  change simplicialDecode a t
    (∑ s : Set.powersetCard (Fin n) t,
      (p.coeff (monoOfFinset s.1) /
        vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm s r)) •
        simplexBasis F n t s) = p
  rw [map_sum]
  simp_rw [map_smul, simplicialDecode, Module.Basis.constr_basis, prod_X_ofFinEmbEquiv,
    C_mul_monomial, mul_one, smul_monomial]
  ext m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.support
  · have hm_eq : m = monoOfFinset m.support := monoOfFinset_eq_of_isMultilinear hp_mul hm
    have hm_card : m.support.card = t := by
      have hdeg : m.degree = t := by
        rw [finsupp_degree_eq_weight]; exact hp_hom (MvPolynomial.mem_support_iff.mp hm)
      rw [hm_eq, monoOfFinset_degree] at hdeg
      exact hdeg
    let s0 : Set.powersetCard (Fin n) t := ⟨m.support, hm_card⟩
    rw [Finset.sum_eq_single s0]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left hm_eq.symm, smul_eq_mul,
        div_mul_cancel₀ _ (vdet_ne_zero ha (Set.powersetCard.ofFinEmbEquiv.symm s0).injective),
        ← hm_eq]
    · intro s _ hne
      have hm_ne : monoOfFinset s.1 ≠ m := fun h => hne <| Subtype.ext <| by
        rw [← monoOfFinset_support s.1, h]
      rw [MvPolynomial.coeff_monomial, ite_eq_right hm_ne]
    · intro hnot; exact absurd (Finset.mem_univ s0) hnot
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · subst heq
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_div, zero_smul]
    · rfl

/-- `simplicialDecode` is injective for injective `a`. -/
theorem simplicialDecode_injective {F : Type*} [Field F] {n t : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) :
    Function.Injective (simplicialDecode a t) :=
  Function.LeftInverse.injective (simplicialEncode_simplicialDecode ha)

end SimplicialDefs

/-! ### Polynomial-Weighted Boundary Operators (`def.polybdry`) -/

section BoundaryOperators

variable {F : Type*} [Field F] {n : ℕ}

/-- The dual functional `v ↦ ∑ i, algebraMap F R (w.eval (a i)) * v i` on `Fin n → R`. -/
@[expose] noncomputable def polyEvalDual (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) (w : F[X]) : Module.Dual R (Fin n → R) :=
  { toFun := fun v => ∑ i : Fin n, algebraMap F R (w.eval (a i)) * v i
    map_add' := fun v₁ v₂ => by simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c v => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring }

@[simp]
theorem polyEvalDual_single (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) (w : F[X]) (i : Fin n) :
    polyEvalDual R a w (Pi.single i (1 : R)) = algebraMap F R (w.eval (a i)) := by
  classical
  simp only [polyEvalDual, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- The polynomial-weighted boundary operator `∂_w` (`def.polybdry`) on
`ExteriorAlgebra R (Fin n → R)`, implemented via `CliffordAlgebra.contractLeft`. -/
@[expose] noncomputable def polyBoundary (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) (w : F[X]) :
    ExteriorAlgebra R (Fin n → R) →ₗ[R] ExteriorAlgebra R (Fin n → R) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R))) (polyEvalDual R a w)

/-- `∂_0 = 0` for the zero weight polynomial. -/
@[simp]
theorem polyBoundary_zero_weight (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) (x : ExteriorAlgebra R (Fin n → R)) :
    polyBoundary R a 0 x = 0 := by
  have h0 : polyEvalDual R a (0 : F[X]) = 0 := by ext v; simp [polyEvalDual]
  simp [polyBoundary, h0]

/-- `∂_w ∘ ∂_w = 0`. -/
theorem polyBoundary_comp_self (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) (w : F[X]) (x : ExteriorAlgebra R (Fin n → R)) :
    polyBoundary R a w (polyBoundary R a w x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ x

/-- `∂_w` and `∂_{w'}` anticommute. -/
theorem polyBoundary_comm (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) (w w' : F[X]) (x : ExteriorAlgebra R (Fin n → R)) :
    polyBoundary R a w (polyBoundary R a w' x) = -(polyBoundary R a w' (polyBoundary R a w x)) :=
  CliffordAlgebra.contractLeft_comm _ _ x

/-- Linearity of `polyBoundary` in the weight polynomial `w`. -/
theorem polyBoundary_add_weight (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) (w₁ w₂ : F[X]) (x : ExteriorAlgebra R (Fin n → R)) :
    polyBoundary R a (w₁ + w₂) x = polyBoundary R a w₁ x + polyBoundary R a w₂ x := by
  have hdual : polyEvalDual R a (w₁ + w₂) = polyEvalDual R a w₁ + polyEvalDual R a w₂ := by
    ext v; simp [polyEvalDual, Polynomial.eval_add, add_mul, Finset.sum_add_distrib]
  simp [polyBoundary, hdual]

theorem polyBoundary_smul_weight (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) (c : F) (w : F[X]) (x : ExteriorAlgebra R (Fin n → R)) :
    polyBoundary R a (c • w) x = algebraMap F R c • polyBoundary R a w x := by
  have hdual : polyEvalDual R a (c • w) = algebraMap F R c • polyEvalDual R a w := by
    apply LinearMap.ext; intro v
    simp only [polyEvalDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Polynomial.eval_smul, smul_eq_mul, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  simp [polyBoundary, hdual]

/-- Action of `∂_w` on a `(t + 1)`-vertex oriented simplex (`def.polybdry`). -/
theorem polyBoundary_orientedSimplex (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) (w : F[X]) :
    ∀ {t : ℕ} (idx : Fin (t + 1) → Fin n),
      polyBoundary R a w (orientedSimplex R idx : ExteriorAlgebra R (Fin n → R)) =
        ∑ j : Fin (t + 1),
          (((-1 : R) ^ (j : ℕ) * algebraMap F R (w.eval (a (idx j)))) •
            (orientedSimplex R (idx ∘ j.succAbove) : ExteriorAlgebra R (Fin n → R)))
  | 0, idx => by
    rw [orientedSimplex_coe, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one, polyBoundary, CliffordAlgebra.contractLeft_ι, polyEvalDual_single,
      Fin.sum_univ_one]
    simp [orientedSimplex_coe, Algebra.algebraMap_eq_smul_one]
  | t + 1, idx => by
    have hcons :
        (orientedSimplex R idx : ExteriorAlgebra R (Fin n → R)) =
          ExteriorAlgebra.ι R (Pi.single (idx 0) (1 : R)) *
            (orientedSimplex R (idx ∘ Fin.succ) : ExteriorAlgebra R (Fin n → R)) := by
      rw [orientedSimplex_coe, List.ofFn_succ, List.prod_cons, orientedSimplex_coe]
      rfl
    rw [hcons, polyBoundary, CliffordAlgebra.contractLeft_ι_mul, polyEvalDual_single]
    change algebraMap F R (w.eval (a (idx 0))) •
        (orientedSimplex R (idx ∘ Fin.succ) : ExteriorAlgebra R (Fin n → R)) -
      ExteriorAlgebra.ι R (Pi.single (idx 0) (1 : R)) *
        polyBoundary R a w (orientedSimplex R (idx ∘ Fin.succ) : ExteriorAlgebra R (Fin n → R)) = _
    rw [polyBoundary_orientedSimplex R a w (idx ∘ Fin.succ), Finset.mul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp [Fin.succAbove_zero]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, ← neg_smul]
      have hsign : -((-1 : R) ^ (j : ℕ) * algebraMap F R (w.eval (a (idx j.succ)))) =
          (-1 : R) ^ ((j.succ : Fin (t + 2)) : ℕ) * algebraMap F R (w.eval (a (idx j.succ))) := by
        simp [pow_succ]
      dsimp only [Function.comp_apply]
      rw [hsign]
      congr 1
      have hsucc :
          ExteriorAlgebra.ι R (Pi.single (idx 0) (1 : R)) *
            (orientedSimplex R ((idx ∘ Fin.succ) ∘ j.succAbove) : ExteriorAlgebra R (Fin n → R)) =
          (orientedSimplex R (idx ∘ j.succ.succAbove) : ExteriorAlgebra R (Fin n → R)) := by
        rw [orientedSimplex_coe, orientedSimplex_coe, List.ofFn_succ, List.prod_cons]
        simp
      exact hsucc

/-- Iterated polynomial boundary operator `∂_{w_1 ∧ ⋯ ∧ w_r} = ∂_{w_r} ∘ ⋯ ∘ ∂_{w_1}`
(`s.simplicial-repr.tex` L528-529). -/
@[expose] noncomputable def iterPolyBoundary (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) :
    List F[X] → (ExteriorAlgebra R (Fin n → R) →ₗ[R] ExteriorAlgebra R (Fin n → R))
  | [] => LinearMap.id
  | w :: ws => (iterPolyBoundary R a ws).comp (polyBoundary R a w)

/-- `iterPolyBoundary` on the empty list is the identity map. -/
@[simp]
theorem iterPolyBoundary_nil (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) (x : ExteriorAlgebra R (Fin n → R)) :
    iterPolyBoundary R a [] x = x := rfl

/-- `iterPolyBoundary` on `w :: ws` applies `∂_w` first, then `iterPolyBoundary ws`. -/
@[simp]
theorem iterPolyBoundary_cons (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) (w : F[X]) (ws : List F[X]) (x : ExteriorAlgebra R (Fin n → R)) :
    iterPolyBoundary R a (w :: ws) x = iterPolyBoundary R a ws (polyBoundary R a w x) := rfl

/-- `iterPolyBoundary` commutes with `polyBoundary` up to sign `(-1)^ws.length`. -/
theorem polyBoundary_iterPolyBoundary_comm (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) (w : F[X]) :
    ∀ (ws : List F[X]) (x : ExteriorAlgebra R (Fin n → R)),
      polyBoundary R a w (iterPolyBoundary R a ws x) =
        (-1 : R) ^ ws.length • iterPolyBoundary R a ws (polyBoundary R a w x)
  | [], x => by simp [iterPolyBoundary]
  | u :: us, x => by
    simp only [iterPolyBoundary_cons, List.length_cons]
    rw [polyBoundary_iterPolyBoundary_comm R a w us, polyBoundary_comm R a w u, map_neg,
      smul_neg, ← neg_smul, pow_succ, mul_neg_one]

/-- If `w` appears in `ws`, then `∂_w ∘ ∂_{ws} = 0`. -/
theorem polyBoundary_iterPolyBoundary_eq_zero_of_mem (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) {w : F[X]} :
    ∀ {ws : List F[X]}, w ∈ ws → ∀ (x : ExteriorAlgebra R (Fin n → R)),
      polyBoundary R a w (iterPolyBoundary R a ws x) = 0
  | [], h, _ => nomatch h
  | u :: us, h, x => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hus
    · rw [iterPolyBoundary_cons, polyBoundary_iterPolyBoundary_comm, polyBoundary_comp_self,
        map_zero, smul_zero]
    · rw [iterPolyBoundary_cons, polyBoundary_iterPolyBoundary_eq_zero_of_mem R a hus]

/-- The shuffle permutation `Fin (r + t) ≃ Fin (r + t)` placing the elements of a size-`r` subset
`K ⊆ Fin (r + t)` in positions `0, …, r - 1` (increasingly) and `Kᶜ` in positions `r, …, r + t - 1`
(increasingly). -/
@[expose] noncomputable def finSubsetShuffle {r t : ℕ} (K : Finset (Fin (r + t)))
    (hK : K.card = r) :
    Equiv.Perm (Fin (r + t)) :=
  let hKc : Kᶜ.card = t := by
    have := Finset.card_compl K
    rw [Fintype.card_fin, hK] at this; omega
  let f : Fin (r + t) → Fin (r + t) :=
    Fin.append (fun u => K.orderEmbOfFin hK u) (fun v => Kᶜ.orderEmbOfFin hKc v)
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ heq
    refine Fin.addCases (fun u₁ => Fin.addCases (fun u₂ h => ?_) (fun v₂ h => ?_) x₂)
      (fun v₁ => Fin.addCases (fun u₂ h => ?_) (fun v₂ h => ?_) x₂) x₁ heq
    · simp only [f, Fin.append_left] at h
      exact congrArg (Fin.castAdd t) ((K.orderEmbOfFin hK).injective h)
    · simp only [f, Fin.append_left, Fin.append_right] at h
      exfalso
      have h1 : K.orderEmbOfFin hK u₁ ∈ K := K.orderEmbOfFin_mem hK u₁
      have h2 : Kᶜ.orderEmbOfFin hKc v₂ ∈ Kᶜ := Kᶜ.orderEmbOfFin_mem hKc v₂
      exact (Finset.mem_compl.mp h2) (h ▸ h1)
    · simp only [f, Fin.append_left, Fin.append_right] at h
      exfalso
      have h1 : Kᶜ.orderEmbOfFin hKc v₁ ∈ Kᶜ := Kᶜ.orderEmbOfFin_mem hKc v₁
      have h2 : K.orderEmbOfFin hK u₂ ∈ K := K.orderEmbOfFin_mem hK u₂
      exact (Finset.mem_compl.mp h1) (h.symm ▸ h2)
    · simp only [f, Fin.append_right] at h
      exact congrArg (Fin.natAdd r) ((Kᶜ.orderEmbOfFin hKc).injective h)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

/-- Action of `finSubsetShuffle` on the first `r` positions (`Fin.castAdd`). -/
theorem finSubsetShuffle_castAdd {r t : ℕ} (K : Finset (Fin (r + t))) (hK : K.card = r)
    (u : Fin r) :
    finSubsetShuffle K hK (Fin.castAdd t u) = K.orderEmbOfFin hK u := by
  simp [finSubsetShuffle]

/-- Action of `finSubsetShuffle` on the last `t` positions (`Fin.natAdd`). -/
theorem finSubsetShuffle_natAdd {r t : ℕ} (K : Finset (Fin (r + t))) (hK : K.card = r)
    (hKc : Kᶜ.card = t) (v : Fin t) :
    finSubsetShuffle K hK (Fin.natAdd r v) = Kᶜ.orderEmbOfFin hKc v := by
  simp [finSubsetShuffle]

/-- Sign of the cycle permutation moving index `j : Fin (m + 1)` to position `0` and shifting
`0..j-1` up by `1` (i.e. `Fin.cons j j.succAbove`) equals `(-1)^j`. -/
theorem sign_cons_succAbove {m : ℕ} (j : Fin (m + 1)) :
    (Equiv.Perm.sign (Equiv.ofBijective (Fin.cons j j.succAbove)
      (Finite.injective_iff_bijective.mp (by
        intro x₁ x₂
        refine Fin.cases ?_ (fun a => ?_) x₁
        · refine Fin.cases (fun _ => rfl) (fun b h => ?_) x₂
          simp only [Fin.cons_zero, Fin.cons_succ] at h
          exact absurd h.symm (Fin.succAbove_ne j b)
        · refine Fin.cases (fun h => ?_) (fun b h => ?_) x₂
          · simp only [Fin.cons_zero, Fin.cons_succ] at h
            exact absurd h (Fin.succAbove_ne j a)
          · simp only [Fin.cons_succ] at h
            exact congrArg Fin.succ (j.succAboveEmb.injective h)))) : ℤ) = (-1 : ℤ) ^ (j : ℕ) := by
  induction m with
  | zero =>
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    have heq : ∀ hbij, Equiv.ofBijective (Fin.cons (0 : Fin 1) (0 : Fin 1).succAbove) hbij = 1 :=
      fun _ => by apply Equiv.ext; intro x; exact Subsingleton.elim _ _
    rw [heq]; simp
  | succ m ih =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · have heq : ∀ hbij,
          Equiv.ofBijective (Fin.cons (0 : Fin (m + 2)) (0 : Fin (m + 2)).succAbove) hbij = 1 :=
        fun _ => by
          apply Equiv.ext; intro x
          refine Fin.cases (by simp) (fun y => by simp [Fin.succAbove_zero]) x
      rw [heq]; simp
    · -- Factor `cons j'.succ j'.succ.succAbove = swap 0 1 * lift(cons j' j'.succAbove)`?
      -- Actually `(swap 0 1)` on the RIGHT! Let `τ` fix `0` and act as `cons j' j'.succAbove` on
      -- `Fin.succ`!
      let σ' : Equiv.Perm (Fin (m + 1)) :=
        Equiv.ofBijective (Fin.cons j' j'.succAbove) (Finite.injective_iff_bijective.mp (by
          intro x₁ x₂
          refine Fin.cases ?_ (fun a => ?_) x₁
          · refine Fin.cases (fun _ => rfl) (fun b h => ?_) x₂
            simp only [Fin.cons_zero, Fin.cons_succ] at h
            exact absurd h.symm (Fin.succAbove_ne j' b)
          · refine Fin.cases (fun h => ?_) (fun b h => ?_) x₂
            · simp only [Fin.cons_zero, Fin.cons_succ] at h
              exact absurd h (Fin.succAbove_ne j' a)
            · simp only [Fin.cons_succ] at h
              exact congrArg Fin.succ (j'.succAboveEmb.injective h)))
      let liftσ : Equiv.Perm (Fin (m + 2)) :=
        (Equiv.Perm.viaFintypeEmbedding σ' (Fin.succEmb (m + 1)))
      have hfac : Equiv.ofBijective (Fin.cons j'.succ j'.succ.succAbove)
          (Finite.injective_iff_bijective.mp (by
            intro x₁ x₂
            refine Fin.cases ?_ (fun a => ?_) x₁
            · refine Fin.cases (fun _ => rfl) (fun b h => ?_) x₂
              simp only [Fin.cons_zero, Fin.cons_succ] at h
              exact absurd h.symm (Fin.succAbove_ne j'.succ b)
            · refine Fin.cases (fun h => ?_) (fun b h => ?_) x₂
              · simp only [Fin.cons_zero, Fin.cons_succ] at h
                exact absurd h (Fin.succAbove_ne j'.succ a)
              · simp only [Fin.cons_succ] at h
                exact congrArg Fin.succ (j'.succ.succAboveEmb.injective h))) =
          liftσ * Equiv.swap (0 : Fin (m + 2)) (1 : Fin (m + 2)) := by
        apply Equiv.ext; intro x
        simp only [Equiv.Perm.mul_apply, Equiv.ofBijective_apply]
        refine Fin.cases ?_ (fun y => ?_) x
        · simp only [Fin.cons_zero, Equiv.swap_apply_left]
          have h1 : (1 : Fin (m + 2)) = Fin.succEmb (m + 1) 0 := rfl
          rw [h1, Equiv.Perm.viaFintypeEmbedding_apply_image]
          simp [σ']
        · refine Fin.cases ?_ (fun z => ?_) y
          · simp only [Fin.cons_succ, Fin.succ_succAbove_zero]
            have h0 : (0 : Fin (m + 1)).succ = 1 := rfl
            rw [h0, Equiv.swap_apply_right]
            have hnot : (0 : Fin (m + 2)) ∉ Set.range (Fin.succEmb (m + 1)) := by
              rintro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk
            exact (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ'
              (Fin.succEmb (m + 1)) hnot).symm
          · simp only [Fin.cons_succ, Fin.succ_succAbove_succ]
            have hne0 : z.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
            have hne1 : z.succ.succ ≠ (1 : Fin (m + 2)) := fun h =>
              Fin.succ_ne_zero z (Fin.succ_injective _ h)
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
            change Fin.succ (j'.succAbove z) =
              liftσ (Fin.succEmb (m + 1) z.succ)
            rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
            simp [σ']
      rw [hfac, map_mul, Equiv.Perm.viaFintypeEmbedding_sign, Equiv.Perm.sign_swap
        (Fin.zero_ne_one), Units.val_mul]
      have hih := ih j'
      simp only [Fin.val_succ, pow_succ]
      rw [hih]
      simp

/-- **Closed-form Laplace / interior-product expansion of `iterPolyBoundary`**
(`s.simplicial-repr.tex`, proof of `lem.simplicial-vangen`):
applying `∂_{w_0 ∧ ⋯ ∧ w_{r-1}}` to an `(r + t)`-simplex expands over all size-`r` subsets
`K ⊆ Fin (r + t)` with determinant `det (w_u(a_{idx (f_K v)}))` and shuffle sign `sign σ_K`. -/
theorem iterPolyBoundary_orientedSimplex (R : Type*) [CommRing R] [Algebra F R]
    (a : Fin n → F) :
    ∀ {r t : ℕ} (ws : Fin r → F[X]) (idx : Fin (r + t) → Fin n),
      iterPolyBoundary R a (List.ofFn ws)
          (orientedSimplex R idx : ExteriorAlgebra R (Fin n → R)) =
        ∑ K ∈ (Finset.univ : Finset (Fin (r + t))).powersetCard r,
          if hK : K.card = r then
            let hKc : Kᶜ.card = t := by
              have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
            ((Equiv.Perm.sign (finSubsetShuffle K hK) : R) *
              (Matrix.of fun u v : Fin r =>
                algebraMap F R ((ws u).eval (a (idx (K.orderEmbOfFin hK v))))).det) •
              (orientedSimplex R (idx ∘ Kᶜ.orderEmbOfFin hKc) : ExteriorAlgebra R (Fin n → R))
          else 0
  | 0, t, ws, idx => by
    classical
    simp only [List.ofFn_zero, iterPolyBoundary, LinearMap.id_apply, Finset.powersetCard_zero,
      Finset.sum_singleton, Finset.card_empty, ↓reduceDIte, Matrix.det_isEmpty, mul_one]
    have hKc_emb : ∀ (hKc : (∅ : Finset (Fin (0 + t)))ᶜ.card = t) (z : Fin t),
        ((∅ : Finset (Fin (0 + t)))ᶜ.orderEmbOfFin hKc z).1 = z.1 := by
      intro hKc z
      let f : Fin t → ℕ := fun u => ((∅ : Finset (Fin (0 + t)))ᶜ.orderEmbOfFin hKc u).1
      have hmono : ∀ a b : Fin t, a < b → f a < f b := fun a b h =>
        Fin.lt_def.mp ((Finset.orderEmbOfFin _ _).strictMono h)
      have hge : ∀ k (hk : k < t), k ≤ f ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro _; omega
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hmono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.lt_def.mpr (by dsimp; omega))
          omega
      have hle : ∀ d (hd : d < t), f ⟨t - 1 - d, by omega⟩ ≤ t - 1 - d := by
        intro d
        induction d with
        | zero =>
          intro hd
          have hlt := ((∅ : Finset (Fin (0 + t)))ᶜ.orderEmbOfFin hKc ⟨t - 1, by omega⟩).2
          change f ⟨t - 1 - 0, _⟩ ≤ t - 1 - 0
          dsimp only [f]
          omega
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 := hmono ⟨t - 1 - (d + 1), by omega⟩ ⟨t - 1 - d, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega))
          omega
      have h1 : z.1 ≤ f z := hge z.1 z.2
      have h2 := hle (t - 1 - z.1) (by omega)
      have hidx : (⟨t - 1 - (t - 1 - z.1), by omega⟩ : Fin t) = z := Fin.ext (by dsimp; omega)
      rw [hidx] at h2
      change f z = z.1
      omega
    have hKc_card : (∅ : Finset (Fin (0 + t)))ᶜ.card = t := by simp
    have hshuf : finSubsetShuffle (∅ : Finset (Fin (0 + t))) Finset.card_empty = 1 := by
      ext x
      have h1 : x = Fin.natAdd 0 ⟨x.1, by omega⟩ := Fin.ext (by simp)
      rw [h1]
      simp only [finSubsetShuffle, Equiv.ofBijective_apply, Fin.append_right, Equiv.Perm.one_apply]
      simpa [Fin.natAdd] using hKc_emb hKc_card ⟨x.1, by omega⟩
    rw [hshuf, map_one]
    simp only [Units.val_one, Int.cast_one, one_smul]
    rw [orientedSimplex_coe, orientedSimplex_coe]
    congr 1
    refine List.ext_get (by simp) fun k h1 h2 => ?_
    simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply]
    congr 2
    have hval := hKc_emb hKc_card ⟨k, by simpa using h2⟩
    exact congrArg idx (Fin.ext hval.symm)
  | r + 1, t, ws, idx => by
    classical
    have hadd : r + 1 + t = r + t + 1 := by omega
    let eCast : Fin (r + 1 + t) ≃o Fin (r + t + 1) := Fin.castOrderIso hadd
    -- Rewrite via `List.ofFn_succ`, `polyBoundary_orientedSimplex`, and IH!
    rw [List.ofFn_succ, iterPolyBoundary_cons]
    have hbdry :
        polyBoundary R a (ws 0) (orientedSimplex R idx : ExteriorAlgebra R (Fin n → R)) =
          ∑ j : Fin (r + 1 + t),
            (((-1 : R) ^ (j : ℕ) * algebraMap F R ((ws 0).eval (a (idx j)))) •
              (orientedSimplex R (idx ∘ (eCast.symm ∘ (eCast j).succAbove)) :
                ExteriorAlgebra R (Fin n → R))) := by
      have hidx_cast :
          (orientedSimplex R idx : ExteriorAlgebra R (Fin n → R)) =
          (orientedSimplex R (idx ∘ eCast.symm) : ExteriorAlgebra R (Fin n → R)) := by
        rw [orientedSimplex_coe, orientedSimplex_coe]
        congr 1
        refine List.ext_get (by simp [hadd]) fun k h1 h2 => ?_
        simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply, eCast]
        rfl
      have hbdry' := polyBoundary_orientedSimplex R a (ws 0) (idx ∘ eCast.symm)
      rw [← hidx_cast] at hbdry'
      rw [hbdry']
      refine Equiv.sum_comp eCast.toEquiv (fun j' : Fin (r + t + 1) =>
        ((-1 : R) ^ (j' : ℕ) * algebraMap F R ((ws 0).eval (a ((idx ∘ eCast.symm) j')))) •
          (orientedSimplex R ((idx ∘ eCast.symm) ∘ j'.succAbove) : ExteriorAlgebra R (Fin n →
            R))) |>.symm.trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [eCast, Function.comp_assoc]
    rw [hbdry, map_sum]
    simp_rw [map_smul, iterPolyBoundary_orientedSimplex R a (fun i => ws i.succ), Finset.smul_sum]
    -- Reindex the double sum `∑ j, ∑ K' (|K'| = r)` by `K = insert j (map (eCast.symm ∘ (eCast
    -- j).succAbove) K')`
    -- and `p : Fin (r + 1)` with `j = K.orderEmbOfFin hK p`, then apply `Matrix.det_succ_row_zero`!
    -- Build the bijection between `(j, K')` and `(K, p)`!
    let emb : Fin (r + 1 + t) → Fin (r + t) ↪o Fin (r + 1 + t) := fun j =>
      (Fin.succAboveOrderEmb (eCast j)).trans eCast.symm.toOrderEmbedding
    have hemb_ne : ∀ j (x : Fin (r + t)), emb j x ≠ j := fun j x h => by
      have h1 := congrArg eCast h
      simp only [emb, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
        OrderIso.apply_symm_apply, Fin.succAboveOrderEmb_apply] at h1
      exact Fin.succAbove_ne (eCast j) x h1
    have hstep_term : ∀ (j : Fin (r + 1 + t)) (K' : Finset (Fin (r + t))) (hK' : K'.card = r),
        let K := insert j (K'.map (emb j).toEmbedding)
        have hK : K.card = r + 1 := by
          rw [Finset.card_insert_of_notMem (by simp [hemb_ne]), Finset.card_map, hK']
        ∃ p : Fin (r + 1), K.orderEmbOfFin hK p = j ∧
          (∀ v : Fin r, emb j (K'.orderEmbOfFin hK' v) = K.orderEmbOfFin hK (p.succAbove v)) ∧
          (∀ (hKc : Kᶜ.card = t) (hK'c : K'ᶜ.card = t),
            (∀ v : Fin t, emb j (K'ᶜ.orderEmbOfFin hK'c v) = Kᶜ.orderEmbOfFin hKc v)) ∧
          ((-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign (finSubsetShuffle K' hK') : ℤ) =
            (-1 : ℤ) ^ (p : ℕ) * (Equiv.Perm.sign (finSubsetShuffle K hK) : ℤ)) := by
      intro j K' hK' K hK
      have hjK : j ∈ (K : Set (Fin (r + 1 + t))) :=
        Finset.mem_coe.mpr (Finset.mem_insert_self j _)
      rw [← Finset.range_orderEmbOfFin K hK] at hjK
      obtain ⟨p, hp⟩ := hjK
      have hK_img :
          ∀ v : Fin r, emb j (K'.orderEmbOfFin hK' v) = K.orderEmbOfFin hK (p.succAbove v) := by
        -- Both sides are strictly monotone maps `Fin r → Fin (r + 1 + t)` with image `K.erase j`.
        have hset : Set.range (fun v : Fin r => emb j (K'.orderEmbOfFin hK' v)) =
            Set.range (fun v : Fin r => K.orderEmbOfFin hK (p.succAbove v)) := by
          ext x
          simp only [Set.mem_range]
          constructor
          · rintro ⟨v, rfl⟩
            have hxK : emb j (K'.orderEmbOfFin hK' v) ∈ (K : Set _) :=
              Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_map_of_mem _ (K'.orderEmbOfFin_mem hK' v)))
            rw [← Finset.range_orderEmbOfFin K hK] at hxK
            obtain ⟨q, hq⟩ := hxK
            have hqp : q ≠ p := fun h => hemb_ne j _ (by rw [← hq, h, hp])
            obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hqp
            exact ⟨v', hq⟩
          · rintro ⟨v, rfl⟩
            have hmem : K.orderEmbOfFin hK (p.succAbove v) ∈ K := K.orderEmbOfFin_mem hK _
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact absurd ((K.orderEmbOfFin hK).injective (h1.trans hp.symm))
                (Fin.succAbove_ne p v)
            · obtain ⟨y, hyK', hy⟩ := Finset.mem_map.mp h2
              have hy' : y ∈ (K' : Set _) := Finset.mem_coe.mpr hyK'
              rw [← Finset.range_orderEmbOfFin K' hK'] at hy'
              obtain ⟨u, hu⟩ := hy'
              exact ⟨u, by simpa [hu] using hy⟩
        let f₁ : Fin r ↪o Fin (r + 1 + t) := (K'.orderEmbOfFin hK').trans (emb j)
        let f₂ : Fin r ↪o Fin (r + 1 + t) := (Fin.succAboveOrderEmb p).trans (K.orderEmbOfFin hK)
        have hfun := (StrictMono.range_inj_of_wellFoundedLT f₁.strictMono f₂.strictMono).mp hset
        intro v; exact congrFun hfun v
      have hKc_img : ∀ (hKc : Kᶜ.card = t) (hK'c : K'ᶜ.card = t) (v : Fin t),
          emb j (K'ᶜ.orderEmbOfFin hK'c v) = Kᶜ.orderEmbOfFin hKc v := by
        intro hKc hK'c
        let f₁ : Fin t ↪o Fin (r + 1 + t) := (K'ᶜ.orderEmbOfFin hK'c).trans (emb j)
        let f₂ : Fin t ↪o Fin (r + 1 + t) := Kᶜ.orderEmbOfFin hKc
        have hrange : Set.range f₁ = Set.range f₂ := by
          ext x
          simp only [f₁, f₂, RelEmbedding.trans_apply, Set.mem_range,
            Finset.range_orderEmbOfFin, Finset.mem_coe, Finset.mem_compl]
          constructor
          · rintro ⟨v, rfl⟩ hxK
            rcases Finset.mem_insert.mp hxK with h1 | h2
            · exact hemb_ne j _ h1
            · obtain ⟨y, hyK', hy⟩ := Finset.mem_map.mp h2
              have heq := (emb j).injective hy
              exact (Finset.mem_compl.mp (K'ᶜ.orderEmbOfFin_mem hK'c v)) (heq ▸ hyK')
          · intro hxnotK
            have hxj : x ≠ j := fun h => hxnotK (h ▸ Finset.mem_insert_self j _)
            have hexj : eCast x ≠ eCast j := fun h => hxj (eCast.injective h)
            obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hexj
            have hy_emb : emb j y = x := by
              simp only [emb, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
                Fin.succAboveOrderEmb_apply, hy, OrderIso.symm_apply_apply]
            have hyK'c : y ∈ K'ᶜ := Finset.mem_compl.mpr fun hyK' =>
              hxnotK (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨y, hyK', hy_emb⟩))
            have hyK'c' : y ∈ ((K'ᶜ : Finset _) : Set _) := Finset.mem_coe.mpr hyK'c
            rw [← Finset.range_orderEmbOfFin K'ᶜ hK'c] at hyK'c'
            obtain ⟨v, hv⟩ := hyK'c'
            exact ⟨v, hv.symm ▸ hy_emb⟩
        have hfun := (StrictMono.range_inj_of_wellFoundedLT f₁.strictMono f₂.strictMono).mp hrange
        intro v; exact congrFun hfun v
      -- Permutation sign factorization: `σ₁ * σ₂ * σ₃ = finSubsetShuffle K hK`!
      have hsign_eq :
          (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign (finSubsetShuffle K' hK') : ℤ) =
            (-1 : ℤ) ^ (p : ℕ) * (Equiv.Perm.sign (finSubsetShuffle K hK) : ℤ) := by
        let σ₁_cast : Equiv.Perm (Fin (r + t + 1)) :=
          Equiv.ofBijective (Fin.cons (eCast j) (eCast j).succAbove)
            (Finite.injective_iff_bijective.mp (by
              intro x₁ x₂
              refine Fin.cases ?_ (fun a => ?_) x₁
              · refine Fin.cases (fun _ => rfl) (fun b h => ?_) x₂
                simp only [Fin.cons_zero, Fin.cons_succ] at h
                exact absurd h.symm (Fin.succAbove_ne (eCast j) b)
              · refine Fin.cases (fun h => ?_) (fun b h => ?_) x₂
                · simp only [Fin.cons_zero, Fin.cons_succ] at h
                  exact absurd h (Fin.succAbove_ne (eCast j) a)
                · simp only [Fin.cons_succ] at h
                  exact congrArg Fin.succ ((eCast j).succAboveEmb.injective h)))
        let σ₁ : Equiv.Perm (Fin (r + 1 + t)) :=
          eCast.toEquiv.trans (σ₁_cast.trans eCast.symm.toEquiv)
        let σ₂ : Equiv.Perm (Fin (r + 1 + t)) :=
          Equiv.Perm.viaFintypeEmbedding (finSubsetShuffle K' hK')
            ((Fin.succEmb (r + t)).trans eCast.symm.toEmbedding)
        let σ₃_inner : Equiv.Perm (Fin (r + 1)) :=
          Equiv.ofBijective (Fin.cons p p.succAbove) (Finite.injective_iff_bijective.mp (by
            intro x₁ x₂
            refine Fin.cases ?_ (fun a => ?_) x₁
            · refine Fin.cases (fun _ => rfl) (fun b h => ?_) x₂
              simp only [Fin.cons_zero, Fin.cons_succ] at h
              exact absurd h.symm (Fin.succAbove_ne p b)
            · refine Fin.cases (fun h => ?_) (fun b h => ?_) x₂
              · simp only [Fin.cons_zero, Fin.cons_succ] at h
                exact absurd h (Fin.succAbove_ne p a)
              · simp only [Fin.cons_succ] at h
                exact congrArg Fin.succ (p.succAboveEmb.injective h)))
        let σ₃ : Equiv.Perm (Fin (r + 1 + t)) :=
          Equiv.Perm.viaFintypeEmbedding σ₃_inner (Fin.castAddEmb (n := r + 1) t)
        have hperm_eq : σ₁ * σ₂ = finSubsetShuffle K hK * σ₃ := by
          apply Equiv.ext; intro x
          simp only [Equiv.Perm.mul_apply]
          refine Fin.addCases (fun u => ?_) (fun v => ?_) x
          · -- `x = Fin.castAdd t u` (`u : Fin (r + 1)`)
            have hσ₃ : σ₃ (Fin.castAdd t u) = Fin.castAdd t (σ₃_inner u) :=
              Equiv.Perm.viaFintypeEmbedding_apply_image σ₃_inner (Fin.castAddEmb (n := r + 1) t) u
            rw [hσ₃]
            refine Fin.cases ?_ (fun u' => ?_) u
            · -- `u = 0`
              have h0_not : Fin.castAdd t (0 : Fin (r + 1)) ∉
                  Set.range ((Fin.succEmb (r + t)).trans eCast.symm.toEmbedding) := by
                rintro ⟨y, hy⟩
                have := congrArg Fin.val hy
                simp [eCast] at this
              rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ h0_not]
              simp only [σ₁, σ₁_cast, σ₃_inner, finSubsetShuffle, Equiv.trans_apply,
                Equiv.ofBijective_apply, Fin.cons_zero, Fin.append_left]
              have he0 : eCast.toEquiv (Fin.castAdd t (0 : Fin (r + 1))) = (0 : Fin (r + t + 1)) :=
                Fin.ext rfl
              rw [he0, Fin.cons_zero, hp]
              exact OrderIso.symm_apply_apply eCast j
            · -- `u = u'.succ` (`u' : Fin r`)
              have hcast_eq : Fin.castAdd t u'.succ =
                  ((Fin.succEmb (r + t)).trans eCast.symm.toEmbedding) (Fin.castAdd t u') :=
                Fin.ext (by simp [eCast])
              conv_lhs => rw [hcast_eq]
              rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
              simp only [σ₁, σ₁_cast, σ₃_inner, finSubsetShuffle, Equiv.trans_apply,
                Equiv.ofBijective_apply, Fin.cons_succ, Fin.append_left,
                Function.Embedding.trans_apply]
              have hinv : eCast.toEquiv (eCast.symm.toEmbedding
                  (Fin.succEmb (r + t) (K'.orderEmbOfFin hK' u'))) =
                  (K'.orderEmbOfFin hK' u').succ :=
                OrderIso.apply_symm_apply eCast _
              rw [hinv, Fin.cons_succ]
              exact hK_img u'
          · -- `x = Fin.natAdd (r + 1) v` (`v : Fin t`)
            have hv_not : Fin.natAdd (r + 1) v ∉ Set.range (Fin.castAddEmb (n := r + 1) t) := by
              rintro ⟨y, hy⟩
              have := congrArg Fin.val hy
              simp at this; omega
            rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hv_not]
            have hnat_eq : Fin.natAdd (r + 1) v =
                ((Fin.succEmb (r + t)).trans eCast.symm.toEmbedding) (Fin.natAdd r v) :=
              Fin.ext (by simp [eCast]; omega)
            conv_lhs => rw [hnat_eq]
            rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
            simp only [σ₁, σ₁_cast, finSubsetShuffle, Equiv.trans_apply, Equiv.ofBijective_apply,
              Fin.append_right, Function.Embedding.trans_apply]
            have hK'c : K'ᶜ.card = t := by
              have := Finset.card_compl K'; rw [Fintype.card_fin, hK'] at this; omega
            have hinv : eCast.toEquiv (eCast.symm.toEmbedding
                (Fin.succEmb (r + t) (K'ᶜ.orderEmbOfFin hK'c v))) =
                (K'ᶜ.orderEmbOfFin hK'c v).succ :=
              OrderIso.apply_symm_apply eCast (K'ᶜ.orderEmbOfFin hK'c v).succ
            rw [hinv, Fin.cons_succ]
            exact hKc_img _ hK'c v
        have hsign_mul := congrArg (fun g : Equiv.Perm (Fin (r + 1 + t)) => (Equiv.Perm.sign g : ℤ))
          hperm_eq
        simp only [map_mul, Units.val_mul] at hsign_mul
        have hσ₁ : (Equiv.Perm.sign σ₁ : ℤ) = (-1 : ℤ) ^ (j : ℕ) := by
          have hconj : σ₁ = eCast.symm.toEquiv.permCongr σ₁_cast := by
            ext x; simp [σ₁, Equiv.permCongr_apply]
          rw [hconj, Equiv.Perm.sign_permCongr, sign_cons_succAbove]
          rfl
        have hσ₂ : (Equiv.Perm.sign σ₂ : ℤ) = (Equiv.Perm.sign (finSubsetShuffle K' hK') : ℤ) := by
          simp [σ₂, Equiv.Perm.viaFintypeEmbedding_sign]
        have hσ₃ : (Equiv.Perm.sign σ₃ : ℤ) = (-1 : ℤ) ^ (p : ℕ) := by
          simp only [σ₃, Equiv.Perm.viaFintypeEmbedding_sign]
          exact sign_cons_succAbove p
        rw [hσ₁, hσ₂, hσ₃] at hsign_mul
        linarith
      exact ⟨p, hp, hK_img, hKc_img, hsign_eq⟩
    -- Assemble the double sum into the sum over `K ∈ powersetCard (r + 1)` via `det_succ_row_zero`.
    have hsigma_eq :
        (∑ x ∈ (Finset.univ : Finset (Fin (r + 1 + t))).sigma
            (fun _ => (Finset.univ : Finset (Fin (r + t))).powersetCard r),
          if hK' : x.2.card = r then
            let hK'c : x.2ᶜ.card = t := by
              have := Finset.card_compl x.2; rw [Fintype.card_fin, hK'] at this; omega
            (((-1 : R) ^ (x.1 : ℕ) * algebraMap F R ((ws 0).eval (a (idx x.1)))) *
              ((Equiv.Perm.sign (finSubsetShuffle x.2 hK') : R) *
                (Matrix.of fun u v : Fin r =>
                  algebraMap F R
                    ((ws u.succ).eval (a (idx (emb x.1 (x.2.orderEmbOfFin hK' v)))))).det)) •
              (orientedSimplex R (idx ∘ (emb x.1 ∘ x.2ᶜ.orderEmbOfFin hK'c)) :
                ExteriorAlgebra R (Fin n → R))
          else 0) =
        ∑ K ∈ (Finset.univ : Finset (Fin (r + 1 + t))).powersetCard (r + 1),
          if hK : K.card = r + 1 then
            let hKc : Kᶜ.card = t := by
              have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
            ((Equiv.Perm.sign (finSubsetShuffle K hK) : R) *
              (Matrix.of fun u v : Fin (r + 1) =>
                algebraMap F R ((ws u).eval (a (idx (K.orderEmbOfFin hK v))))).det) •
              (orientedSimplex R (idx ∘ Kᶜ.orderEmbOfFin hKc) : ExteriorAlgebra R (Fin n → R))
          else 0 := by
      -- Partition the sigma finset by fiber `insert x.1 (x.2.map (emb x.1).toEmbedding) = K`.
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun x : (j : Fin (r + 1 + t)) × Finset (Fin (r + t)) =>
          insert x.1 (x.2.map (emb x.1).toEmbedding))
        (t := (Finset.univ : Finset (Fin (r + 1 + t))).powersetCard (r + 1)) (by
          intro ⟨j, K'⟩ hx
          have hK' : K'.card = r := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx).2).2
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_insert_of_notMem (by simp [hemb_ne]), Finset.card_map, hK'])]
      refine Finset.sum_congr rfl fun K hKmem => ?_
      have hK : K.card = r + 1 := (Finset.mem_powersetCard.mp hKmem).2
      rw [dite_eq_left hK]
      -- The fiber over `K` is in bijection with `p : Fin (r + 1)` via `j = K.orderEmbOfFin hK p`.
      have hKc : Kᶜ.card = t := by
        have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
      rw [Matrix.det_succ_row_zero, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_bij (fun x hx =>
        let hK' : x.2.card = r :=
          (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1).2).2
        (hstep_term x.1 x.2 hK').choose) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨j₁, K'₁⟩ h₁ ⟨j₂, K'₂⟩ h₂ hp_eq
        have hK'₁ : K'₁.card = r :=
          (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h₁).1).2).2
        have hK'₂ : K'₂.card = r :=
          (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h₂).1).2).2
        have heq₁ : insert j₁ (K'₁.map (emb j₁).toEmbedding) = K := (Finset.mem_filter.mp h₁).2
        have heq₂ : insert j₂ (K'₂.map (emb j₂).toEmbedding) = K := (Finset.mem_filter.mp h₂).2
        have hj₁ := (hstep_term j₁ K'₁ hK'₁).choose_spec.1
        have hj₂ := (hstep_term j₂ K'₂ hK'₂).choose_spec.1
        have hj_eq : j₁ = j₂ := by
          have hp1 : K.orderEmbOfFin hK (hstep_term j₁ K'₁ hK'₁).choose = j₁ := by
            simpa [heq₁] using hj₁
          have hp2 : K.orderEmbOfFin hK (hstep_term j₂ K'₂ hK'₂).choose = j₂ := by
            simpa [heq₂] using hj₂
          rw [← hp1, ← hp2, Fin.ext (congrArg Fin.val hp_eq)]
        subst hj_eq
        have hK'_eq : K'₁ = K'₂ := by
          have hm : K'₁.map (emb j₁).toEmbedding = K'₂.map (emb j₁).toEmbedding := by
            have h1 : (insert j₁ (K'₁.map (emb j₁).toEmbedding)).erase j₁ =
                K'₁.map (emb j₁).toEmbedding :=
              Finset.erase_insert (by simp [hemb_ne])
            have h2 : (insert j₁ (K'₂.map (emb j₁).toEmbedding)).erase j₁ =
                K'₂.map (emb j₁).toEmbedding :=
              Finset.erase_insert (by simp [hemb_ne])
            rw [← h1, ← h2, heq₁, heq₂]
          ext y
          simpa using congrArg (fun S : Finset _ => emb j₁ y ∈ S) hm
        subst hK'_eq; rfl
      · intro p _
        let j := K.orderEmbOfFin hK p
        let K' : Finset (Fin (r + t)) := Finset.univ.filter fun y => emb j y ∈ K
        have hmapK' : K'.map (emb j).toEmbedding = K.erase j := by
          ext x
          simp only [K', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact ⟨hemb_ne j y, hy⟩
          · rintro ⟨hxj, hxK⟩
            obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (fun h => hxj (eCast.injective h))
            have hy_emb : emb j y = x := by
              simp only [emb, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
                Fin.succAboveOrderEmb_apply, hy, OrderIso.symm_apply_apply]
            exact ⟨y, hy_emb ▸ hxK, hy_emb⟩
        have hins : insert j (K'.map (emb j).toEmbedding) = K := by
          rw [hmapK', Finset.insert_erase (K.orderEmbOfFin_mem hK p)]
        have hK'card : K'.card = r := by
          have := congrArg Finset.card hmapK'
          rw [Finset.card_map, Finset.card_erase_of_mem (K.orderEmbOfFin_mem hK p), hK] at this
          omega
        refine ⟨⟨j, K'⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hK'card⟩⟩, hins⟩, ?_⟩
        have hj := (hstep_term j K' hK'card).choose_spec.1
        have hp_eq : K.orderEmbOfFin hK (hstep_term j K' hK'card).choose = j := by
          simpa only [hins] using hj
        exact (K.orderEmbOfFin hK).injective hp_eq
      · intro ⟨j, K'⟩ hx
        have hK' : K'.card = r :=
          (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1).2).2
        have heq : insert j (K'.map (emb j).toEmbedding) = K := (Finset.mem_filter.mp hx).2
        rw [dite_eq_left hK']
        dsimp only
        set p := (hstep_term j K' hK').choose
        have ⟨hp, hK_img, hKc_img, hsign_eq⟩ := (hstep_term j K' hK').choose_spec
        -- Match simplex, sign, scalar, and submatrix determinant!
        have hK_eq_emb :
            ∀ v : Fin r, emb j (K'.orderEmbOfFin hK' v) = K.orderEmbOfFin hK (p.succAbove v) := by
          intro v; simpa only [heq, p] using hK_img v
        have hKc_eq_emb : ∀ (hK'c : K'ᶜ.card = t) (v : Fin t),
            emb j (K'ᶜ.orderEmbOfFin hK'c v) = Kᶜ.orderEmbOfFin hKc v := by
          intro hK'c v; simpa only [heq] using hKc_img (by rw [heq]; exact hKc) hK'c v
        have hsign_R : (-1 : R) ^ (j : ℕ) * (Equiv.Perm.sign (finSubsetShuffle K' hK') : R) =
            (-1 : R) ^ (p : ℕ) * (Equiv.Perm.sign (finSubsetShuffle K hK) : R) := by
          have h1 :
              ((-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign (finSubsetShuffle K' hK') : ℤ) : ℤ) =
              (-1 : ℤ) ^ (p : ℕ) * (Equiv.Perm.sign (finSubsetShuffle K hK) : ℤ) := by
            simpa only [heq, p] using hsign_eq
          have h2 := congrArg (Int.cast (R := R)) h1
          simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using h2
        have hp_val : K.orderEmbOfFin hK p = j := by simpa only [heq, p] using hp
        have hsubmat :
            (Matrix.of fun u v : Fin r =>
                algebraMap F R ((ws u.succ).eval (a (idx (emb j (K'.orderEmbOfFin hK' v)))))) =
            (Matrix.of fun u v : Fin (r + 1) =>
                algebraMap F R ((ws u).eval (a (idx (K.orderEmbOfFin hK v))))).submatrix
              Fin.succ p.succAbove := by
          ext u v
          simp only [Matrix.submatrix_apply, Matrix.of_apply, hK_eq_emb]
        have hK'c : K'ᶜ.card = t := by
          have := Finset.card_compl K'; rw [Fintype.card_fin, hK'] at this; omega
        have hsimp_eq : (idx ∘ (emb j ∘ K'ᶜ.orderEmbOfFin hK'c)) = idx ∘ Kᶜ.orderEmbOfFin hKc :=
          funext fun v => congrArg idx (hKc_eq_emb hK'c v)
        rw [hsimp_eq, hsubmat]
        congr 1
        simp only [Matrix.of_apply, hp_val]
        calc ((-1 : R) ^ (j : ℕ) * algebraMap F R ((ws 0).eval (a (idx j)))) *
              ((Equiv.Perm.sign (finSubsetShuffle K' hK') : R) *
                ((Matrix.of fun u v : Fin (r + 1) =>
                  algebraMap F R ((ws u).eval (a (idx (K.orderEmbOfFin hK v))))).submatrix
                  Fin.succ p.succAbove).det)
            = ((-1 : R) ^ (j : ℕ) * (Equiv.Perm.sign (finSubsetShuffle K' hK') : R)) *
                (algebraMap F R ((ws 0).eval (a (idx j))) *
                  ((Matrix.of fun u v : Fin (r + 1) =>
                    algebraMap F R ((ws u).eval (a (idx (K.orderEmbOfFin hK v))))).submatrix
                    Fin.succ p.succAbove).det) := by ring
          _ = ((-1 : R) ^ (p : ℕ) * (Equiv.Perm.sign (finSubsetShuffle K hK) : R)) *
                (algebraMap F R ((ws 0).eval (a (idx j))) *
                  ((Matrix.of fun u v : Fin (r + 1) =>
                    algebraMap F R ((ws u).eval (a (idx (K.orderEmbOfFin hK v))))).submatrix
                    Fin.succ p.succAbove).det) := by rw [hsign_R]
          _ = (Equiv.Perm.sign (finSubsetShuffle K hK) : R) *
                ((-1 : R) ^ (p : ℕ) * algebraMap F R ((ws 0).eval (a (idx j))) *
                  ((Matrix.of fun u v : Fin (r + 1) =>
                    algebraMap F R ((ws u).eval (a (idx (K.orderEmbOfFin hK v))))).submatrix
                    Fin.succ p.succAbove).det) := by ring
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun K' hK'mem => ?_).trans
      ((Finset.sum_sigma (Finset.univ : Finset (Fin (r + 1 + t)))
        (fun _ => (Finset.univ : Finset (Fin (r + t))).powersetCard r)
        (fun x =>
          if hK' : x.2.card = r then
            let hK'c : x.2ᶜ.card = t := by
              have := Finset.card_compl x.2; rw [Fintype.card_fin, hK'] at this; omega
            (((-1 : R) ^ (x.1 : ℕ) * algebraMap F R ((ws 0).eval (a (idx x.1)))) *
              ((Equiv.Perm.sign (finSubsetShuffle x.2 hK') : R) *
                (Matrix.of fun u v : Fin r =>
                  algebraMap F R
                    ((ws u.succ).eval (a (idx (emb x.1 (x.2.orderEmbOfFin hK' v)))))).det)) •
              (orientedSimplex R (idx ∘ (emb x.1 ∘ x.2ᶜ.orderEmbOfFin hK'c)) :
                ExteriorAlgebra R (Fin n → R))
          else 0)).symm.trans hsigma_eq)
    have hK' : K'.card = r := (Finset.mem_powersetCard.mp hK'mem).2
    rw [dite_eq_left hK', dite_eq_left hK', smul_smul]
    rfl

end BoundaryOperators

end Papers.arxiv_2211_01062

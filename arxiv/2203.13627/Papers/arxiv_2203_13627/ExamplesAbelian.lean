module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "On the structure and
   classification of Bernstein algebras", arXiv:2203.13627 (v3),
   https://arxiv.org/abs/2203.13627, DOI: https://doi.org/10.1142/s0219498825501774. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13627.Classification
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Abelian Bar-Ideal and Low-Dimensional Classifications of Bernstein Algebras

This module formalizes the classification of Bernstein algebras with an abelian bar-ideal
(trivial Bernstein algebras) and the low-dimensional classifications of 2-dimensional and
3-dimensional Bernstein algebras (together with 1-dimensional and 2-dimensional commutative
4-algebras) from G. Militaru, *On the structure and classification of Bernstein algebras*
(`arXiv:2203.13627v3`).

Specifically, this module establishes:

* Equivalence of Bernstein operators on `ZeroAlg k V` coincides with similarity of linear
  endomorphisms, and similarity of idempotents on a finite-dimensional vector space is determined
  by the rank of their range.
* Canonical Jordan idempotents `jordanIdempotent b i` relative to any finite basis `b`, giving an
  explicit bijection `BernsteinOpQuotient k (ZeroAlg k V) ≃ Fin (Module.finrank k V + 1)` and,
  over an infinite field of characteristic not `2`,
  `BernsteinTypesWithBaricKer k (ZeroAlg k V) ≃ Fin (Module.finrank k V + 1)`.
* Every 1-dimensional commutative 4-algebra is abelian (isomorphic to `ZeroAlg k k`), yielding the
  classification of 2-dimensional Bernstein algebras (`bernstein_dim_two_classification` and
  `dimTwoA1_not_baricEquiv_dimTwoA2`, recovering Bernstein's classification) with explicit
  multiplication tables for the two isomorphism classes `dimTwoA1` (`A_0`) and `dimTwoA2` (`A_1`).
* Explicit multiplication tables (`abelianRep_mul_table`), automorphism group identifications
  (`abelianRepAutEquiv`, `mem_trivialAutSubgroup_jordanIdempotent`), and unique canonical
  representatives (`exists_unique_baricEquiv_abelianKer`) for finite-dimensional Bernstein algebras
  with an abelian bar-ideal.
* The explicit classification of 3-dimensional Bernstein algebras with abelian bar-ideal
  (`BernsteinTypesWithBaricKer k (ZeroAlg k (Fin 2 → k)) ≃ Fin 3`) with canonical representatives
  and multiplication tables, together with the two non-abelian 2-dimensional commutative
  4-algebras `DimTwoFourAlg1 k` (`N_1`) and `DimTwoFourAlg2 k` (`N_2`), proofs that
  `ZeroAlg k (Fin 2 → k)` (`N_0`), `DimTwoFourAlg1 k`, and `DimTwoFourAlg2 k` are pairwise
  non-isomorphic, and the full classification `dim_two_fourAlg_classification` of 2-dimensional
  commutative 4-algebras.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_13627

open NonAssocRing

/-! ### Private Helpers -/

section Helpers

private theorem idem_apply {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {Ω : Module.End k V} (hΩ : Ω * Ω = Ω) (x : V) : Ω (Ω x) = Ω x := by
  simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hΩ x

private theorem zeroAlg_conjEnd_idem {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {Ω : Module.End k V} (hΩ : Ω * Ω = Ω) :
    ZeroAlg.conjEnd Ω * ZeroAlg.conjEnd Ω = ZeroAlg.conjEnd Ω := by
  ext x
  rw [mul_apply_eq_comp, ZeroAlg.conjEnd_apply_val, ZeroAlg.conjEnd_apply_val]
  exact idem_apply hΩ x.val

private theorem isCompl_range_ker_of_idem {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {Ω : Module.End k V} (hΩ : Ω * Ω = Ω) :
    IsCompl (LinearMap.range Ω) (LinearMap.ker Ω) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨y, rfl⟩ hx
    rw [LinearMap.mem_ker] at hx
    rw [← idem_apply hΩ y, hx]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hmem : Ω x + (x - Ω x) ∈ LinearMap.range Ω ⊔ LinearMap.ker Ω := by
      refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub, idem_apply hΩ x, sub_self]
    simpa only [add_sub_cancel] using hmem

private theorem finrank_range_conjEnd {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (Ω : Module.End k V) :
    Module.finrank k (LinearMap.range (ZeroAlg.conjEnd Ω)) =
      Module.finrank k (LinearMap.range Ω) := by
  have hrange :
      LinearMap.range (ZeroAlg.conjEnd Ω) =
        (LinearMap.range Ω).map (ZeroAlg.linearEquiv k V).symm.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨Ω y.val, ⟨y.val, rfl⟩, by ext; simp⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨⟨v⟩, by ext; simp⟩
  rw [hrange]
  exact ((ZeroAlg.linearEquiv k V).symm.submoduleMap (LinearMap.range Ω)).symm.finrank_eq

private theorem finite_of_rank_eq_nat {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {n : ℕ} (hdim : Module.rank k V = n) : Module.Finite k V := by
  rw [← Module.rank_lt_aleph0_iff, hdim]
  exact Cardinal.natCast_lt_aleph0

private theorem finrank_eq_of_rank_eq_nat {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {n : ℕ} (hdim : Module.rank k V = n) : Module.finrank k V = n :=
  Module.finrank_eq_of_rank_eq (by simpa using hdim)

private def linearEquivOfAlgEquiv {k V W : Type*} [Field k] [NonUnitalNonAssocRing V] [Module k V]
    [NonUnitalNonAssocRing W] [Module k W] (f : V ≃ₙₐ[k] W) : V ≃ₗ[k] W where
  toFun := f; invFun := f.symm; left_inv := f.left_inv; right_inv := f.right_inv
  map_add' := map_add f; map_smul' c x := by simp

private def conjEndOfAlgEquivLocal {k V W : Type*} [Field k] [NonUnitalNonAssocRing V]
    [Module k V] [NonUnitalNonAssocRing W] [Module k W] (e : V ≃ₙₐ[k] W) (Ω : Module.End k V) :
    Module.End k W where
  toFun y := e (Ω (e.symm y))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' c x := by simp

private theorem conjEndOfAlgEquivLocal_idem {k V W : Type*} [Field k] [NonUnitalNonAssocRing V]
    [Module k V] [NonUnitalNonAssocRing W] [Module k W] (e : V ≃ₙₐ[k] W) {Ω : Module.End k V}
    (hΩ : Ω * Ω = Ω) :
    conjEndOfAlgEquivLocal e Ω * conjEndOfAlgEquivLocal e Ω = conjEndOfAlgEquivLocal e Ω := by
  ext y
  change e (Ω (e.symm (e (Ω (e.symm y))))) = e (Ω (e.symm y))
  rw [e.symm_apply_apply, idem_apply hΩ]

private def semidirectBaricEquivOfAlgEquivLocal {k V W : Type*} [Field k]
    [NonUnitalNonAssocCommRing V] [Module k V]
    [NonUnitalNonAssocCommRing W] [Module k W] [IsScalarTower k W W] [SMulCommClass k W W]
    [NeZero (2 : k)] (e : V ≃ₙₐ[k] W) (Ω : Module.End k V) :
    BaricEquiv (SemidirectBernstein.weightProj Ω)
      (SemidirectBernstein.weightProj (conjEndOfAlgEquivLocal e Ω)) :=
  semidirectEquivOfPair (0 : W) e
    (fun x => by
      change e (Ω x) - e (Ω (e.symm (e x))) = (2 : k) • (e x * 0)
      rw [e.symm_apply_apply, sub_self, mul_zero, smul_zero])
    (by change e (Ω (e.symm 0)) = 0 - 0 * 0; simp)

private theorem basisElem_zero_eq_zero {k V : Type*} [Field k] [NonUnitalNonAssocRing V]
    [Module k V] (Ω : Module.End k V) : SemidirectBernstein.basisElem Ω 0 = 0 := by ext <;> simp

private theorem smul_basisElem {k V : Type*} [Field k] [NonUnitalNonAssocRing V] [Module k V]
    (Ω : Module.End k V) (c : k) (x : V) :
    c • SemidirectBernstein.basisElem Ω x = SemidirectBernstein.basisElem Ω (c • x) := by
  ext <;> simp

private theorem finrank_baricKer_of_rank_eq {k A : Type*} [Field k] [NonUnitalNonAssocCommRing A]
    [Module k A] {ω : A →ₙₐ[k] k} (hω : IsBernsteinWeight ω) {n : ℕ}
    (hdim : Module.rank k A = n + 1) :
    Module.Finite k (baricKer ω) ∧ Module.finrank k (baricKer ω) = n := by
  have : Module.Finite k A := finite_of_rank_eq_nat (n := n + 1) (by simpa using hdim)
  have hfinA : Module.finrank k A = n + 1 :=
    finrank_eq_of_rank_eq_nat (n := n + 1) (by simpa using hdim)
  let ωLin : A →ₗ[k] k :=
    { toFun := ω
      map_add' := map_add ω
      map_smul' := fun c x => by simp }
  have hrange_top : LinearMap.range ωLin = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have hex : ∃ a : A, ω a ≠ 0 := by
      by_contra h
      push Not at h
      exact hω.ne_zero (by ext a; exact h a)
    obtain ⟨a, ha⟩ := hex
    refine ⟨(c * (ω a)⁻¹) • a, ?_⟩
    change ω ((c * (ω a)⁻¹) • a) = c
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ ha, mul_one]
  have hfin_ker : Module.finrank k (LinearMap.ker ωLin) = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ωLin
    rw [hrange_top, finrank_top, Module.finrank_self, hfinA] at hrn
    omega
  let kerEquiv : baricKer ω ≃ₗ[k] LinearMap.ker ωLin :=
    { toFun := fun x => ⟨x.1, mem_baricKer.mp x.2⟩
      invFun := fun x => ⟨x.1, mem_baricKer.mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨Module.Finite.equiv kerEquiv.symm, by rw [kerEquiv.finrank_eq, hfin_ker]⟩

private def nonUnitalAlgEquivOfLinearEquiv {k V W : Type*} [Field k] [NonUnitalNonAssocRing V]
    [Module k V] [NonUnitalNonAssocRing W] [Module k W] (f : V ≃ₗ[k] W)
    (hmul : ∀ x y : V, f (x * y) = f x * f y) : V ≃ₙₐ[k] W where
  toFun := f
  invFun := f.symm
  left_inv := f.left_inv
  right_inv := f.right_inv
  map_mul' := hmul
  map_add' := map_add f
  map_smul' := map_smul f

end Helpers

/-! ### Abelian Bar-Ideal Classification -/

section AbelianBarIdeal

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- On the abelian (zero) algebra `ZeroAlg k V`, equivalence of Bernstein operators coincides with
similarity of linear endomorphisms. -/
theorem bernsteinOpEquiv_zeroAlg_iff (Ω Ω' : Module.End k (ZeroAlg k V)) :
    BernsteinOpEquiv Ω Ω' ↔
      ∃ f : ZeroAlg k V ≃ₗ[k] ZeroAlg k V, Ω' = f.toLinearMap * Ω * f.symm.toLinearMap := by
  rw [bernsteinOpEquiv_iff]
  constructor
  · rintro ⟨v₀, f, h1, _⟩
    refine ⟨linearEquivOfAlgEquiv f, ?_⟩
    ext x
    have hx := h1 x
    simp only [ZeroAlg.mul_eq_zero, smul_zero, sub_zero] at hx
    exact congrArg ZeroAlg.val hx
  · rintro ⟨f, hf⟩
    refine ⟨0, nonUnitalAlgEquivOfLinearEquiv f (fun _ _ => by simp), fun x => ?_, by simp⟩
    simp only [ZeroAlg.mul_eq_zero, smul_zero, sub_zero]
    exact DFunLike.congr_fun hf x

/-- Two trivial Bernstein algebras `B_0(V, Ω)` and `B_0(V, Ω')` are barically isomorphic if and
only if the endomorphisms `Ω` and `Ω'` of `V` are similar. -/
theorem trivialBernstein_baricEquiv_iff_similar [NeZero (2 : k)] (Ω Ω' : Module.End k V) :
    Nonempty
        (BaricEquiv (SemidirectBernstein.weightProj (ZeroAlg.conjEnd Ω))
          (SemidirectBernstein.weightProj (ZeroAlg.conjEnd Ω'))) ↔
      ∃ f : V ≃ₗ[k] V, Ω' = f.toLinearMap * Ω * f.symm.toLinearMap := by
  rw [← bernsteinOpEquiv_iff_nonempty_baricEquiv, bernsteinOpEquiv_zeroAlg_iff]
  have hconj : ∀ z : ZeroAlg k V, ZeroAlg.conjEnd Ω z = ⟨Ω z.val⟩ := fun z => by
    ext
    simp
  constructor
  · rintro ⟨g, hg⟩
    let f : V ≃ₗ[k] V := (ZeroAlg.linearEquiv k V).symm.trans (g.trans (ZeroAlg.linearEquiv k V))
    refine ⟨f, ?_⟩
    ext x
    have hx := congrArg ZeroAlg.val (DFunLike.congr_fun hg ⟨x⟩)
    simpa only [ZeroAlg.conjEnd_apply_val, mul_apply_eq_comp, LinearEquiv.coe_coe,
      LinearEquiv.trans_apply, ZeroAlg.linearEquiv_apply, ZeroAlg.linearEquiv_symm_apply,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, hconj, f] using hx
  · rintro ⟨f, hf⟩
    let g : ZeroAlg k V ≃ₗ[k] ZeroAlg k V :=
      (ZeroAlg.linearEquiv k V).trans (f.trans (ZeroAlg.linearEquiv k V).symm)
    refine ⟨g, ?_⟩
    ext x
    have hx := DFunLike.congr_fun hf x.val
    simpa only [ZeroAlg.conjEnd_apply_val, mul_apply_eq_comp, LinearEquiv.coe_coe,
      LinearEquiv.trans_apply, ZeroAlg.linearEquiv_apply, ZeroAlg.linearEquiv_symm_apply,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, hconj, g] using hx

/-- Two idempotent endomorphisms on a finite-dimensional vector space are similar if and only if
their ranges have the same finite dimension. -/
theorem idempotent_similar_iff_finrank_range_eq [FiniteDimensional k V] {Ω Ω' : Module.End k V}
    (hΩ : Ω * Ω = Ω) (hΩ' : Ω' * Ω' = Ω') :
    (∃ f : V ≃ₗ[k] V, Ω' = f.toLinearMap * Ω * f.symm.toLinearMap) ↔
      Module.finrank k (LinearMap.range Ω) = Module.finrank k (LinearMap.range Ω') := by
  constructor
  · rintro ⟨f, rfl⟩
    have hrange :
        LinearMap.range (f.toLinearMap * Ω * f.symm.toLinearMap) =
          (LinearMap.range Ω).map f.toLinearMap := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨Ω (f.symm x), ⟨f.symm x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨f x, ?_⟩
        change f (Ω (f.symm (f x))) = f (Ω x)
        rw [f.symm_apply_apply]
    rw [hrange]
    exact (f.submoduleMap (LinearMap.range Ω)).finrank_eq
  · intro hrank
    have hcompl : IsCompl (LinearMap.range Ω) (LinearMap.ker Ω) :=
      isCompl_range_ker_of_idem hΩ
    have hcompl' : IsCompl (LinearMap.range Ω') (LinearMap.ker Ω') :=
      isCompl_range_ker_of_idem hΩ'
    have hker : Module.finrank k (LinearMap.ker Ω) = Module.finrank k (LinearMap.ker Ω') := by
      have h1 := LinearMap.finrank_range_add_finrank_ker Ω
      have h2 := LinearMap.finrank_range_add_finrank_ker Ω'
      omega
    let eR : LinearMap.range Ω ≃ₗ[k] LinearMap.range Ω' := LinearEquiv.ofFinrankEq _ _ hrank
    let eK : LinearMap.ker Ω ≃ₗ[k] LinearMap.ker Ω' := LinearEquiv.ofFinrankEq _ _ hker
    let p : (LinearMap.range Ω × LinearMap.ker Ω) ≃ₗ[k] V :=
      Submodule.prodEquivOfIsCompl (LinearMap.range Ω) (LinearMap.ker Ω) hcompl
    let p' : (LinearMap.range Ω' × LinearMap.ker Ω') ≃ₗ[k] V :=
      Submodule.prodEquivOfIsCompl (LinearMap.range Ω') (LinearMap.ker Ω') hcompl'
    let f : V ≃ₗ[k] V := p.symm.trans ((eR.prodCongr eK).trans p')
    have hcomm : ∀ x : V, f (Ω x) = Ω' (f x) := by
      intro x
      let r : LinearMap.range Ω := ⟨Ω x, ⟨x, rfl⟩⟩
      let z : LinearMap.ker Ω :=
        ⟨x - Ω x, by rw [LinearMap.mem_ker, map_sub, idem_apply hΩ x, sub_self]⟩
      have hpx : p (r, z) = x := by
        change (r : V) + (z : V) = x
        exact add_sub_cancel (Ω x) x
      have hpsx : p.symm x = (r, z) := by
        rw [← hpx, p.symm_apply_apply]
      have hpsΩx : p.symm (Ω x) = (r, 0) := by
        have h1 : p (r, 0) = Ω x := by
          change (r : V) + (0 : V) = Ω x
          exact add_zero (Ω x)
        rw [← h1, p.symm_apply_apply]
      have hfx : f x = (eR r : V) + (eK z : V) := by
        change p' (eR (p.symm x).1, eK (p.symm x).2) = (eR r : V) + (eK z : V)
        rw [hpsx]
        rfl
      have hfΩx : f (Ω x) = (eR r : V) := by
        change p' (eR (p.symm (Ω x)).1, eK (p.symm (Ω x)).2) = (eR r : V)
        rw [hpsΩx, map_zero]
        exact add_zero (eR r : V)
      have hΩ'r : Ω' (eR r : V) = (eR r : V) := by
        rcases (eR r).2 with ⟨u, hu⟩
        rw [← hu, idem_apply hΩ' u]
      have hΩ'z : Ω' (eK z : V) = 0 := LinearMap.mem_ker.mp (eK z).2
      rw [hfΩx, hfx, map_add, hΩ'r, hΩ'z, add_zero]
    refine ⟨f, ?_⟩
    ext y
    change Ω' y = f (Ω (f.symm y))
    rw [hcomm (f.symm y), f.apply_symm_apply]

/-- The canonical Jordan idempotent of rank `i` relative to a finite basis `b`, sending `b j` to
`b j` when `j < i` and to `0` otherwise. -/
noncomputable def jordanIdempotent {n : ℕ} (b : Module.Basis (Fin n) k V) (i : Fin (n + 1)) :
    Module.End k V :=
  b.constr k (fun j : Fin n => if j.val < i.val then b j else 0)

/-- Evaluating `jordanIdempotent b i` on a basis vector `b j`. -/
@[simp]
theorem jordanIdempotent_apply_basis {n : ℕ} (b : Module.Basis (Fin n) k V) (i : Fin (n + 1))
    (j : Fin n) :
    jordanIdempotent b i (b j) = if j.val < i.val then b j else 0 := by
  exact b.constr_basis k _ j

/-- The rank-`0` Jordan idempotent is the zero endomorphism. -/
@[simp]
theorem jordanIdempotent_zero {n : ℕ} (b : Module.Basis (Fin n) k V) :
    jordanIdempotent b 0 = 0 := by
  apply b.ext
  intro j
  simp

/-- Every canonical Jordan idempotent `jordanIdempotent b i` is idempotent. -/
theorem jordanIdempotent_idem {n : ℕ} (b : Module.Basis (Fin n) k V) (i : Fin (n + 1)) :
    jordanIdempotent b i * jordanIdempotent b i = jordanIdempotent b i := by
  apply b.ext
  intro j
  change jordanIdempotent b i (jordanIdempotent b i (b j)) = jordanIdempotent b i (b j)
  rw [jordanIdempotent_apply_basis]
  split_ifs with h
  · rw [jordanIdempotent_apply_basis]
    simp [h]
  · rw [map_zero]

/-- In the basis `b`, the matrix of `jordanIdempotent b i` is the diagonal matrix with `1` in the
first `i` diagonal entries and `0` in the remaining entries. -/
theorem jordanIdempotent_toMatrix {n : ℕ} (b : Module.Basis (Fin n) k V) (i : Fin (n + 1)) :
    LinearMap.toMatrix b b (jordanIdempotent b i) =
      Matrix.diagonal (fun j : Fin n => if j.val < i.val then (1 : k) else 0) := by
  ext r c
  rw [LinearMap.toMatrix_apply, jordanIdempotent_apply_basis, Matrix.diagonal_apply]
  by_cases hc : c.val < i.val
  · rw [ite_eq_left_iff.mpr (fun h => absurd hc h), b.repr_self, Finsupp.single_apply]
    by_cases hrc : r = c
    · subst hrc
      simp [hc]
    · have hcr : c ≠ r := Ne.symm hrc
      simp [hrc, hcr]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hc), map_zero, Finsupp.zero_apply]
    by_cases hrc : r = c
    · subst hrc
      simp [hc]
    · simp [hrc]

/-- The range of `jordanIdempotent b i` has dimension `i.val`. -/
theorem finrank_range_jordanIdempotent {n : ℕ} (b : Module.Basis (Fin n) k V) (i : Fin (n + 1)) :
    Module.finrank k (LinearMap.range (jordanIdempotent b i)) = i.val := by
  let emb : Fin i.val → Fin n := fun j =>
    ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp i.isLt)⟩
  have hemb_inj : Function.Injective emb := fun a c h =>
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hrange : LinearMap.range (jordanIdempotent b i) =
      Submodule.span k (Set.range (b ∘ emb)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [← b.sum_repr v, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, jordanIdempotent_apply_basis]
      split_ifs with hj
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨⟨j.val, hj⟩, rfl⟩
      · rw [smul_zero]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨b (emb j), ?_⟩
      rw [jordanIdempotent_apply_basis]
      simp [emb, j.isLt]
  rw [hrange, finrank_span_eq_card (b.linearIndependent.comp emb hemb_inj), Fintype.card_fin]

/-- Conjugating `jordanIdempotent b i` to `ZeroAlg k V` yields a Bernstein operator. -/
theorem jordanIdempotent_conjEnd_mem_bernsteinOperators {n : ℕ} (b : Module.Basis (Fin n) k V)
    (i : Fin (n + 1)) :
    ZeroAlg.conjEnd (jordanIdempotent b i) ∈ bernsteinOperators k (ZeroAlg k V) := by
  rw [bernsteinOperators_zeroAlg]
  exact zeroAlg_conjEnd_idem (jordanIdempotent_idem b i)

/-- The equivalence class in `BernsteinOpQuotient k (ZeroAlg k V)` of the canonical Jordan
idempotent `jordanIdempotent b i`. -/
noncomputable def jordanIdempotentClass [NeZero (2 : k)] {n : ℕ} (b : Module.Basis (Fin n) k V)
    (i : Fin (n + 1)) : BernsteinOpQuotient k (ZeroAlg k V) :=
  Quotient.mk (bernsteinOpSetoid k (ZeroAlg k V))
    ⟨ZeroAlg.conjEnd (jordanIdempotent b i), jordanIdempotent_conjEnd_mem_bernsteinOperators b i⟩

/-- Explicit bijection between `BO(V, 0) / ≈` and `Fin (Module.finrank k V + 1)` for a
finite-dimensional vector space `V`. -/
noncomputable def bernsteinOpQuotientZeroAlgEquivFin [NeZero (2 : k)] [FiniteDimensional k V] :
    BernsteinOpQuotient k (ZeroAlg k V) ≃ Fin (Module.finrank k V + 1) :=
  have : FiniteDimensional k (ZeroAlg k V) :=
    Module.Finite.equiv (ZeroAlg.linearEquiv k V).symm
  let b : Module.Basis (Fin (Module.finrank k V)) k V := Module.finBasis k V
  { toFun :=
      Quotient.lift
        (fun Ω : ↥(bernsteinOperators k (ZeroAlg k V)) =>
          ⟨Module.finrank k (LinearMap.range Ω.1),
            Nat.lt_succ_of_le (by
              rw [← (ZeroAlg.linearEquiv k V).finrank_eq]
              exact Submodule.finrank_le _)⟩)
        (fun Ω₁ Ω₂ h => by
          apply Fin.ext
          have h1 : Ω₁.1 * Ω₁.1 = Ω₁.1 := (mem_bernsteinOperators.mp Ω₁.2).idem
          have h2 : Ω₂.1 * Ω₂.1 = Ω₂.1 := (mem_bernsteinOperators.mp Ω₂.2).idem
          have heq : BernsteinOpEquiv Ω₁.1 Ω₂.1 :=
            (bernsteinOpQuotient_eq_iff k (ZeroAlg k V) Ω₁ Ω₂).mp (Quotient.sound h)
          exact (idempotent_similar_iff_finrank_range_eq h1 h2).mp
            ((bernsteinOpEquiv_zeroAlg_iff Ω₁.1 Ω₂.1).mp heq))
    invFun := jordanIdempotentClass b
    left_inv := fun q => by
      refine Quotient.inductionOn q fun Ω => ?_
      change jordanIdempotentClass b ⟨Module.finrank k (LinearMap.range Ω.1), _⟩ =
        Quotient.mk (bernsteinOpSetoid k (ZeroAlg k V)) Ω
      rw [jordanIdempotentClass, bernsteinOpQuotient_eq_iff, bernsteinOpEquiv_zeroAlg_iff]
      have hΩ : Ω.1 * Ω.1 = Ω.1 := (mem_bernsteinOperators.mp Ω.2).idem
      rw [idempotent_similar_iff_finrank_range_eq
        (zeroAlg_conjEnd_idem (jordanIdempotent_idem b _)) hΩ]
      rw [finrank_range_conjEnd, finrank_range_jordanIdempotent]
    right_inv := fun i => by
      apply Fin.ext
      change Module.finrank k (LinearMap.range (ZeroAlg.conjEnd (jordanIdempotent b i))) = i.val
      rw [finrank_range_conjEnd, finrank_range_jordanIdempotent] }

/-- For any basis `b` of a finite-dimensional vector space `V`, every equivalence class in
`BernsteinOpQuotient k (ZeroAlg k V)` is represented by `ZeroAlg.conjEnd (jordanIdempotent b i)`
for a unique `i : Fin (Module.finrank k V + 1)`. -/
theorem bernsteinOpQuotientZeroAlg_range_eq_univ [NeZero (2 : k)] [FiniteDimensional k V]
    (b : Module.Basis (Fin (Module.finrank k V)) k V) (q : BernsteinOpQuotient k (ZeroAlg k V)) :
    ∃! i : Fin (Module.finrank k V + 1), q = jordanIdempotentClass b i := by
  have : FiniteDimensional k (ZeroAlg k V) :=
    Module.Finite.equiv (ZeroAlg.linearEquiv k V).symm
  refine Quotient.inductionOn q fun Ω => ?_
  have hΩ : Ω.1 * Ω.1 = Ω.1 := (mem_bernsteinOperators.mp Ω.2).idem
  let i₀ : Fin (Module.finrank k V + 1) :=
    ⟨Module.finrank k (LinearMap.range Ω.1),
      Nat.lt_succ_of_le (by
        rw [← (ZeroAlg.linearEquiv k V).finrank_eq]
        exact Submodule.finrank_le _)⟩
  refine ⟨i₀, ?_, ?_⟩
  · dsimp only [jordanIdempotentClass]
    rw [bernsteinOpQuotient_eq_iff, bernsteinOpEquiv_zeroAlg_iff]
    rw [idempotent_similar_iff_finrank_range_eq hΩ
      (zeroAlg_conjEnd_idem (jordanIdempotent_idem b i₀))]
    rw [finrank_range_conjEnd, finrank_range_jordanIdempotent]
  · intro j hj
    rw [jordanIdempotentClass, bernsteinOpQuotient_eq_iff, bernsteinOpEquiv_zeroAlg_iff] at hj
    have hrank := (idempotent_similar_iff_finrank_range_eq hΩ
      (zeroAlg_conjEnd_idem (jordanIdempotent_idem b j))).mp hj
    apply Fin.ext
    rw [finrank_range_conjEnd, finrank_range_jordanIdempotent] at hrank
    exact hrank.symm

/-- Multiplication table for the canonical `(n + 1)`-dimensional trivial Bernstein algebra `A_t`
determined by `jordanIdempotent b t`. -/
theorem abelianRep_mul_table {n : ℕ} (b : Module.Basis (Fin n) k V) (t : Fin (n + 1)) :
    let Ω := ZeroAlg.conjEnd (jordanIdempotent b t)
    let f := SemidirectBernstein.distinguishedElem Ω
    let e := fun j : Fin n => SemidirectBernstein.basisElem Ω ⟨b j⟩
    f * f = f ∧ (∀ i j : Fin n, e i * e j = 0) ∧
      (∀ j : Fin n,
        e j * f = (2 : k)⁻¹ • (if j.val < t.val then e j else 0) ∧
        f * e j = (2 : k)⁻¹ • (if j.val < t.val then e j else 0)) := by
  dsimp only
  refine ⟨SemidirectBernstein.distinguishedElem_sq _, fun i j => ?_, fun j => ?_⟩
  · rw [SemidirectBernstein.basisElem_mul_basisElem, ZeroAlg.mul_eq_zero]
    exact basisElem_zero_eq_zero _
  · have hstep :
        SemidirectBernstein.basisElem (ZeroAlg.conjEnd (jordanIdempotent b t))
            ((2 : k)⁻¹ • ZeroAlg.conjEnd (jordanIdempotent b t) ⟨b j⟩) =
          (2 : k)⁻¹ •
            (if j.val < t.val then
              SemidirectBernstein.basisElem (ZeroAlg.conjEnd (jordanIdempotent b t)) ⟨b j⟩
            else 0) := by
      rw [← smul_basisElem]
      congr 1
      split_ifs with hj
      · congr 1
        apply ZeroAlg.ext
        simp [hj]
      · rw [← basisElem_zero_eq_zero]
        congr 1
        apply ZeroAlg.ext
        simp [hj]
    exact ⟨by rw [SemidirectBernstein.basisElem_mul_distinguishedElem]; exact hstep,
      by rw [SemidirectBernstein.distinguishedElem_mul_basisElem]; exact hstep⟩

/-- Explicit characterization of membership in `trivialAutSubgroup (jordanIdempotent b t)`
in terms of the basis `b`. -/
theorem mem_trivialAutSubgroup_jordanIdempotent {n : ℕ} (b : Module.Basis (Fin n) k V)
    (t : Fin (n + 1)) (p : AffineSemidirect k V) :
    p ∈ trivialAutSubgroup (jordanIdempotent b t) ↔
      (∀ j : Fin n, t.val ≤ j.val → b.repr p.vec j = 0) ∧
      (∀ j : Fin n,
        p.lin (jordanIdempotent b t (b j)) = jordanIdempotent b t (p.lin (b j))) := by
  rw [mem_trivialAutSubgroup]
  refine and_congr ?_ ?_
  · have hcoord : ∀ j : Fin n,
        b.repr (jordanIdempotent b t p.vec) j =
          if j.val < t.val then b.repr p.vec j else 0 := by
      intro j
      change b.equivFun (jordanIdempotent b t p.vec) j =
        if j.val < t.val then b.repr p.vec j else 0
      conv_lhs => rw [← b.sum_repr p.vec]
      rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · rw [map_smul, jordanIdempotent_apply_basis]
        split_ifs with hj
        · rw [map_smul, Pi.smul_apply, smul_eq_mul]
          change b.repr p.vec j * b.repr (b j) j = b.repr p.vec j
          rw [b.repr_self, Finsupp.single_eq_same, mul_one]
        · rw [smul_zero, map_zero, Pi.zero_apply]
      · intro i _ hij
        rw [map_smul, jordanIdempotent_apply_basis]
        split_ifs
        · rw [map_smul, Pi.smul_apply, smul_eq_mul]
          change b.repr p.vec i * b.repr (b i) j = 0
          rw [b.repr_self, Finsupp.single_apply, ite_eq_right_iff.mpr (fun heq => absurd heq hij),
            mul_zero]
        · rw [smul_zero, map_zero, Pi.zero_apply]
      · exact fun hj_mem => absurd (Finset.mem_univ j) hj_mem
    constructor
    · intro hvec j hj
      have hrepr := congrArg (fun v => b.repr v j) hvec
      rw [hcoord j, ite_eq_right_iff.mpr (fun hlt => absurd hlt (not_lt.mpr hj))] at hrepr
      exact hrepr.symm
    · intro hj
      apply b.repr.injective
      ext j
      rw [hcoord j]
      by_cases hlt : j.val < t.val
      · simp [hlt]
      · simp [hlt, hj j (not_lt.mp hlt)]
  · exact ⟨fun h j => DFunLike.congr_fun h (b j), fun h => b.ext h⟩

/-- Automorphism group of the canonical `(n + 1)`-dimensional trivial Bernstein algebra `A_t`
determined by `jordanIdempotent b t`. -/
noncomputable def abelianRepAutEquiv [NeZero (2 : k)] {n : ℕ} (b : Module.Basis (Fin n) k V)
    (t : Fin (n + 1)) :
    BaricAut (SemidirectBernstein.weightProj (ZeroAlg.conjEnd (jordanIdempotent b t))) ≃*
      trivialAutSubgroup (jordanIdempotent b t) :=
  (trivialBernsteinAutEquiv (jordanIdempotent b t)).symm

end AbelianBarIdeal

section AbelianBarIdealSameUniverse

universe u

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- Over an infinite field of characteristic not `2`, the isomorphism classes of Bernstein algebras
whose bar-ideal is isomorphic to the abelian algebra `ZeroAlg k V` (with `V` finite-dimensional)
are in bijection with `Fin (Module.finrank k V + 1)`. -/
noncomputable def bernsteinTypesWithAbelianKerEquivFin [Infinite k] [NeZero (2 : k)]
    [FiniteDimensional k V] :
    BernsteinTypesWithBaricKer k (ZeroAlg k V) ≃ Fin (Module.finrank k V + 1) :=
  (fiberClassifyingEquiv (ZeroAlg.isFourAlgebra k V)).symm.trans
    (bernsteinOpQuotientZeroAlgEquivFin (k := k) (V := V))

/-- Over an infinite field of characteristic not `2`, every `(n + 1)`-dimensional Bernstein
algebra with an abelian bar-ideal is barically isomorphic to the canonical trivial Bernstein
algebra determined by `jordanIdempotent (Pi.basisFun k (Fin n)) t` for a unique
`t : Fin (n + 1)`. -/
theorem exists_unique_baricEquiv_abelianKer [Infinite k] [NeZero (2 : k)] {n : ℕ} {A : Type u}
    [NonUnitalNonAssocCommRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {ω : A →ₙₐ[k] k} (hω : IsBernsteinWeight ω) (hdim : Module.rank k A = n + 1)
    (hzero : ∀ x y : baricKer ω, x * y = 0) :
    ∃! t : Fin (n + 1),
      Nonempty
        (BaricEquiv ω
          (SemidirectBernstein.weightProj
            (ZeroAlg.conjEnd (jordanIdempotent (Pi.basisFun k (Fin n)) t)))) := by
  obtain ⟨_, Ω₀, ψ₀, hΩ₀, _⟩ := structure_bernstein hω
  obtain ⟨_, hfin_baricKer⟩ := finrank_baricKer_of_rank_eq hω hdim
  let bK : Module.Basis (Fin n) k (baricKer ω) :=
    Module.finBasisOfFinrankEq k (baricKer ω) hfin_baricKer
  let fK : baricKer ω ≃ₗ[k] ZeroAlg k (Fin n → k) :=
    bK.equivFun.trans (ZeroAlg.linearEquiv k (Fin n → k)).symm
  let e : baricKer ω ≃ₙₐ[k] ZeroAlg k (Fin n → k) :=
    nonUnitalAlgEquivOfLinearEquiv fK fun x y => by rw [hzero x y, map_zero, ZeroAlg.mul_eq_zero]
  let Ω₁ : Module.End k (ZeroAlg k (Fin n → k)) := conjEndOfAlgEquivLocal e Ω₀
  have hΩ₁_mem : Ω₁ ∈ bernsteinOperators k (ZeroAlg k (Fin n → k)) := by
    rw [bernsteinOperators_zeroAlg]
    exact conjEndOfAlgEquivLocal_idem e hΩ₀.idem
  let ψ₁ : BaricEquiv ω (SemidirectBernstein.weightProj Ω₁) :=
    ψ₀.symm.trans (semidirectBaricEquivOfAlgEquivLocal e Ω₀)
  have hfinV : Module.finrank k (Fin n → k) = n := Module.finrank_fin_fun k
  let eFin : Fin n ≃ Fin (Module.finrank k (Fin n → k)) := finCongr hfinV.symm
  let eFin1 : Fin (n + 1) ≃ Fin (Module.finrank k (Fin n → k) + 1) :=
    finCongr (congrArg (· + 1) hfinV.symm)
  let b' : Module.Basis (Fin (Module.finrank k (Fin n → k))) k (Fin n → k) :=
    (Pi.basisFun k (Fin n)).reindex eFin
  have hjord : ∀ t : Fin (n + 1),
      jordanIdempotent b' (eFin1 t) = jordanIdempotent (Pi.basisFun k (Fin n)) t := by
    intro t
    apply (Pi.basisFun k (Fin n)).ext
    intro j
    have hbj : (Pi.basisFun k (Fin n)) j = b' (eFin j) := by simp [b']
    rw [hbj, jordanIdempotent_apply_basis, ← hbj, jordanIdempotent_apply_basis]
    rfl
  let q : BernsteinOpQuotient k (ZeroAlg k (Fin n → k)) :=
    Quotient.mk (bernsteinOpSetoid k (ZeroAlg k (Fin n → k))) ⟨Ω₁, hΩ₁_mem⟩
  have heq_iff : ∀ t : Fin (n + 1),
      Nonempty
          (BaricEquiv ω
            (SemidirectBernstein.weightProj
              (ZeroAlg.conjEnd (jordanIdempotent (Pi.basisFun k (Fin n)) t)))) ↔
        q = jordanIdempotentClass b' (eFin1 t) := by
    intro t
    rw [← hjord t, jordanIdempotentClass, bernsteinOpQuotient_eq_iff,
      bernsteinOpEquiv_iff_nonempty_baricEquiv]
    exact ⟨fun ⟨ψ⟩ => ⟨ψ₁.symm.trans ψ⟩, fun ⟨ψ⟩ => ⟨ψ₁.trans ψ⟩⟩
  obtain ⟨i₀, hi₀, huniq⟩ := bernsteinOpQuotientZeroAlg_range_eq_univ b' q
  refine ⟨eFin1.symm i₀, (heq_iff (eFin1.symm i₀)).mpr ?_, fun t ht => ?_⟩
  · simpa only [Equiv.apply_symm_apply] using hi₀
  · apply eFin1.injective
    rw [eFin1.apply_symm_apply]
    exact huniq (eFin1 t) ((heq_iff t).mp ht)

end AbelianBarIdealSameUniverse

/-! ### Low-Dimensional Classifications: 1-Dimensional 4-Algebras and 2-Dimensional Bernstein
Algebras -/

section DimOneAndTwo

variable {k : Type*} [Field k]

/-- Every 1-dimensional commutative 4-algebra over a field has identically zero multiplication. -/
theorem isFourAlgebra_finrank_one_mul_eq_zero {V : Type*} [NonUnitalNonAssocCommRing V]
    [Module k V] [IsScalarTower k V V] [SMulCommClass k V V] (hV : IsFourAlgebra V)
    (hdim : Module.rank k V = 1) (x y : V) : x * y = 0 := by
  have : Module.Finite k V := finite_of_rank_eq_nat (n := 1) (by simpa using hdim)
  have hfin : Module.finrank k V = 1 := finrank_eq_of_rank_eq_nat (n := 1) (by simpa using hdim)
  let b : Module.Basis (Fin 1) k V := Module.finBasisOfFinrankEq k V hfin
  have hspan : ∀ v : V, v = b.repr v 0 • b 0 := fun v => by
    have hv := (b.sum_repr v).symm
    simpa only [Fin.sum_univ_one] using hv
  let e : V := b 0
  have he_ne : e ≠ 0 := b.ne_zero 0
  let α : k := b.repr (e * e) 0
  have hee : e * e = α • e := hspan (e * e)
  have hcube : (α * α * α) • e = 0 := by
    have h4 := hV.sq_sq e
    rw [hee, smul_mul_assoc, mul_smul_comm, hee, smul_smul, smul_smul] at h4
    exact h4
  have hα0 : α = 0 := by
    rcases smul_eq_zero.mp hcube with hα3 | he0
    · rcases mul_eq_zero.mp hα3 with hα2 | hα
      · rcases mul_eq_zero.mp hα2 with hα | hα <;> exact hα
      · exact hα
    · exact absurd he0 he_ne
  have hee0 : e * e = 0 := by
    rw [hee, hα0, zero_smul]
  rw [hspan x, hspan y, smul_mul_assoc, mul_smul_comm, hee0, smul_zero, smul_zero]

/-- Every 1-dimensional commutative 4-algebra over `k` is algebra-isomorphic to `ZeroAlg k k`. -/
theorem nonempty_nonUnitalAlgEquiv_zeroAlg_of_rank_one {V : Type*} [NonUnitalNonAssocCommRing V]
    [Module k V] [IsScalarTower k V V] [SMulCommClass k V V] (hV : IsFourAlgebra V)
    (hdim : Module.rank k V = 1) : Nonempty (V ≃ₙₐ[k] ZeroAlg k k) := by
  have : Module.Finite k V := finite_of_rank_eq_nat (n := 1) (by simpa using hdim)
  have hfin : Module.finrank k V = 1 := finrank_eq_of_rank_eq_nat (n := 1) (by simpa using hdim)
  let b : Module.Basis (Fin 1) k V := Module.finBasisOfFinrankEq k V hfin
  let f : V ≃ₗ[k] ZeroAlg k k :=
    (b.equivFun.trans (LinearEquiv.funUnique (Fin 1) k k)).trans (ZeroAlg.linearEquiv k k).symm
  refine ⟨nonUnitalAlgEquivOfLinearEquiv f fun x y => by
    rw [isFourAlgebra_finrank_one_mul_eq_zero hV hdim x y, map_zero, ZeroAlg.mul_eq_zero]⟩

end DimOneAndTwo

section DimTwoExplicit

variable (k : Type*) [Field k]

/-- The first canonical 2-dimensional Bernstein algebra `A_0 = ConstantBernstein k k`. -/
abbrev dimTwoA1 := ConstantBernstein k k

/-- The second canonical 2-dimensional Bernstein algebra `A_1 = UnitBernstein k k`. -/
abbrev dimTwoA2 := UnitBernstein k k

/-- The basis element `e_1 = (1, 0)` of `dimTwoA1 k`. -/
def dimTwoA1BasisE1 : dimTwoA1 k :=
  SemidirectBernstein.basisElem (0 : Module.End k (ZeroAlg k k)) ⟨1⟩

/-- The distinguished idempotent `f = (0, 1)` of `dimTwoA1 k`. -/
def dimTwoA1BasisF : dimTwoA1 k :=
  SemidirectBernstein.distinguishedElem (0 : Module.End k (ZeroAlg k k))

/-- Multiplication table of `dimTwoA1 k` on `{e_1, f}`: `f^2 = f`, `e_1^2 = 0`, `e_1 f = 0`,
`f e_1 = 0`. -/
theorem dimTwoA1_mul_table :
    dimTwoA1BasisF k * dimTwoA1BasisF k = dimTwoA1BasisF k ∧
      dimTwoA1BasisE1 k * dimTwoA1BasisE1 k = 0 ∧
      dimTwoA1BasisE1 k * dimTwoA1BasisF k = 0 ∧
      dimTwoA1BasisF k * dimTwoA1BasisE1 k = 0 := by
  refine ⟨SemidirectBernstein.distinguishedElem_sq _, ?_, ?_, ?_⟩
  · change SemidirectBernstein.basisElem (0 : Module.End k (ZeroAlg k k)) ⟨1⟩ *
      SemidirectBernstein.basisElem (0 : Module.End k (ZeroAlg k k)) ⟨1⟩ = 0
    rw [SemidirectBernstein.basisElem_mul_basisElem, ZeroAlg.mul_eq_zero]
    exact basisElem_zero_eq_zero _
  · change SemidirectBernstein.basisElem (0 : Module.End k (ZeroAlg k k)) ⟨1⟩ *
      SemidirectBernstein.distinguishedElem (0 : Module.End k (ZeroAlg k k)) = 0
    rw [SemidirectBernstein.basisElem_mul_distinguishedElem, LinearMap.zero_apply, smul_zero]
    exact basisElem_zero_eq_zero _
  · change SemidirectBernstein.distinguishedElem (0 : Module.End k (ZeroAlg k k)) *
      SemidirectBernstein.basisElem (0 : Module.End k (ZeroAlg k k)) ⟨1⟩ = 0
    rw [SemidirectBernstein.distinguishedElem_mul_basisElem, LinearMap.zero_apply, smul_zero]
    exact basisElem_zero_eq_zero _

/-- The basis element `e_1 = (1, 0)` of `dimTwoA2 k`. -/
def dimTwoA2BasisE1 : dimTwoA2 k :=
  SemidirectBernstein.basisElem (LinearMap.id : Module.End k (ZeroAlg k k)) ⟨1⟩

/-- The distinguished idempotent `f = (0, 1)` of `dimTwoA2 k`. -/
def dimTwoA2BasisF : dimTwoA2 k :=
  SemidirectBernstein.distinguishedElem (LinearMap.id : Module.End k (ZeroAlg k k))

/-- Multiplication table of `dimTwoA2 k` on `{e_1, f}`: `f^2 = f`, `e_1^2 = 0`,
`e_1 f = f e_1 = (2 : k)⁻¹ • e_1`. -/
theorem dimTwoA2_mul_table :
    dimTwoA2BasisF k * dimTwoA2BasisF k = dimTwoA2BasisF k ∧
      dimTwoA2BasisE1 k * dimTwoA2BasisE1 k = 0 ∧
      dimTwoA2BasisE1 k * dimTwoA2BasisF k = (2 : k)⁻¹ • dimTwoA2BasisE1 k ∧
      dimTwoA2BasisF k * dimTwoA2BasisE1 k = (2 : k)⁻¹ • dimTwoA2BasisE1 k := by
  refine ⟨SemidirectBernstein.distinguishedElem_sq _, ?_, ?_, ?_⟩
  · change SemidirectBernstein.basisElem (LinearMap.id : Module.End k (ZeroAlg k k)) ⟨1⟩ *
      SemidirectBernstein.basisElem (LinearMap.id : Module.End k (ZeroAlg k k)) ⟨1⟩ = 0
    rw [SemidirectBernstein.basisElem_mul_basisElem, ZeroAlg.mul_eq_zero]
    exact basisElem_zero_eq_zero _
  · change SemidirectBernstein.basisElem (LinearMap.id : Module.End k (ZeroAlg k k)) ⟨1⟩ *
      SemidirectBernstein.distinguishedElem (LinearMap.id : Module.End k (ZeroAlg k k)) =
      (2 : k)⁻¹ • SemidirectBernstein.basisElem (LinearMap.id : Module.End k (ZeroAlg k k)) ⟨1⟩
    rw [SemidirectBernstein.basisElem_mul_distinguishedElem, LinearMap.id_apply]
    ext <;> simp
  · change SemidirectBernstein.distinguishedElem (LinearMap.id : Module.End k (ZeroAlg k k)) *
      SemidirectBernstein.basisElem (LinearMap.id : Module.End k (ZeroAlg k k)) ⟨1⟩ =
      (2 : k)⁻¹ • SemidirectBernstein.basisElem (LinearMap.id : Module.End k (ZeroAlg k k)) ⟨1⟩
    rw [SemidirectBernstein.distinguishedElem_mul_basisElem, LinearMap.id_apply]
    ext <;> simp

end DimTwoExplicit

section DimTwoClassification

variable {k : Type*} [Field k]

private theorem idem_zeroAlg_self_eq_zero_or_id {Ω : Module.End k (ZeroAlg k k)}
    (hΩ : Ω * Ω = Ω) : Ω = 0 ∨ Ω = LinearMap.id := by
  let c : k := (Ω ⟨1⟩).val
  have hΩ_apply : ∀ x : ZeroAlg k k, Ω x = ⟨x.val * c⟩ := by
    intro x
    have hx : x = x.val • (⟨1⟩ : ZeroAlg k k) := by
      ext
      simp
    conv_lhs => rw [hx, map_smul]
    ext
    simp [c]
  have hc : c * c = c := by
    have h1 := congrArg ZeroAlg.val (idem_apply hΩ ⟨1⟩)
    change (Ω (Ω ⟨1⟩)).val = c at h1
    rw [hΩ_apply (Ω ⟨1⟩)] at h1
    exact h1
  have hc01 : c = 0 ∨ c = 1 := by
    have hfac : c * (c - 1) = 0 := by
      rw [mul_sub, mul_one, hc, sub_self]
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hc01 with hc0 | hc1
  · left
    ext x
    rw [hΩ_apply x, hc0]
    simp
  · right
    ext x
    rw [hΩ_apply x, hc1]
    simp

/-- Bernstein's classification of 2-dimensional Bernstein algebras: over an infinite field of
characteristic not `2`, every 2-dimensional Bernstein algebra is barically isomorphic to either
`ConstantBernstein k k` or `UnitBernstein k k`. -/
theorem bernstein_dim_two_classification [Infinite k] [NeZero (2 : k)] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {ω : A →ₙₐ[k] k} (hω : IsBernsteinWeight ω) (hdim : Module.rank k A = 2) :
    Nonempty
        (BaricEquiv ω
          (SemidirectBernstein.weightProj (0 : Module.End k (ZeroAlg k k)))) ∨
      Nonempty
        (BaricEquiv ω
          (SemidirectBernstein.weightProj (LinearMap.id : Module.End k (ZeroAlg k k)))) := by
  obtain ⟨hfour, Ω₀, ψ₀, hΩ₀, _⟩ := structure_bernstein hω
  obtain ⟨_, hfin_baricKer⟩ :=
    finrank_baricKer_of_rank_eq hω (n := 1) (by rw [hdim, Nat.cast_one, one_add_one_eq_two])
  have hrank_baricKer : Module.rank k (baricKer ω) = 1 := by
    rw [← Module.finrank_eq_rank, hfin_baricKer, Nat.cast_one]
  obtain ⟨e⟩ := nonempty_nonUnitalAlgEquiv_zeroAlg_of_rank_one hfour hrank_baricKer
  let Ω : Module.End k (ZeroAlg k k) := conjEndOfAlgEquivLocal e Ω₀
  have hΩ_idem : Ω * Ω = Ω := conjEndOfAlgEquivLocal_idem e hΩ₀.idem
  have hψ : BaricEquiv ω (SemidirectBernstein.weightProj Ω) :=
    ψ₀.symm.trans (semidirectBaricEquivOfAlgEquivLocal e Ω₀)
  rcases idem_zeroAlg_self_eq_zero_or_id hΩ_idem with h0 | hid
  · left
    rw [h0] at hψ
    exact ⟨hψ⟩
  · right
    rw [hid] at hψ
    exact ⟨hψ⟩

/-- The two canonical 2-dimensional Bernstein algebras `ConstantBernstein k k` and
`UnitBernstein k k` are not barically isomorphic. -/
theorem dimTwoA1_not_baricEquiv_dimTwoA2 [NeZero (2 : k)] :
    ¬ Nonempty
        (BaricEquiv
          (SemidirectBernstein.weightProj (0 : Module.End k (ZeroAlg k k)))
          (SemidirectBernstein.weightProj (LinearMap.id : Module.End k (ZeroAlg k k)))) := by
  intro h
  rw [← bernsteinOpEquiv_iff_nonempty_baricEquiv, bernsteinOpEquiv_zeroAlg_iff] at h
  rcases h with ⟨f, hf⟩
  have h1 := congrArg ZeroAlg.val (DFunLike.congr_fun hf ⟨1⟩)
  simp only [LinearMap.id_apply, mul_apply_eq_comp, LinearEquiv.coe_coe,
    LinearMap.zero_apply, map_zero, ZeroAlg.val_zero] at h1
  exact one_ne_zero h1

end DimTwoClassification

/-! ### 3-Dimensional Bernstein Algebras with Abelian Bar-Ideal and 2-Dimensional 4-Algebras -/

section DimThreeAbelian

variable {k : Type*} [Field k]

/-- The rank-`0` canonical Bernstein operator on `ZeroAlg k (Fin 2 → k)`. -/
noncomputable def dimThreeAbelianOp0 : Module.End k (ZeroAlg k (Fin 2 → k)) :=
  ZeroAlg.conjEnd (jordanIdempotent (Pi.basisFun k (Fin 2)) 0)

/-- The rank-`1` canonical Bernstein operator on `ZeroAlg k (Fin 2 → k)`. -/
noncomputable def dimThreeAbelianOp1 : Module.End k (ZeroAlg k (Fin 2 → k)) :=
  ZeroAlg.conjEnd (jordanIdempotent (Pi.basisFun k (Fin 2)) 1)

/-- The rank-`2` canonical Bernstein operator on `ZeroAlg k (Fin 2 → k)`. -/
noncomputable def dimThreeAbelianOp2 : Module.End k (ZeroAlg k (Fin 2 → k)) :=
  ZeroAlg.conjEnd (jordanIdempotent (Pi.basisFun k (Fin 2)) 2)

/-- `dimThreeAbelianOp0` is a Bernstein operator on `ZeroAlg k (Fin 2 → k)`. -/
theorem dimThreeAbelianOp0_mem_bernsteinOperators :
    dimThreeAbelianOp0 (k := k) ∈ bernsteinOperators k (ZeroAlg k (Fin 2 → k)) :=
  jordanIdempotent_conjEnd_mem_bernsteinOperators (Pi.basisFun k (Fin 2)) 0

/-- `dimThreeAbelianOp1` is a Bernstein operator on `ZeroAlg k (Fin 2 → k)`. -/
theorem dimThreeAbelianOp1_mem_bernsteinOperators :
    dimThreeAbelianOp1 (k := k) ∈ bernsteinOperators k (ZeroAlg k (Fin 2 → k)) :=
  jordanIdempotent_conjEnd_mem_bernsteinOperators (Pi.basisFun k (Fin 2)) 1

/-- `dimThreeAbelianOp2` is a Bernstein operator on `ZeroAlg k (Fin 2 → k)`. -/
theorem dimThreeAbelianOp2_mem_bernsteinOperators :
    dimThreeAbelianOp2 (k := k) ∈ bernsteinOperators k (ZeroAlg k (Fin 2 → k)) :=
  jordanIdempotent_conjEnd_mem_bernsteinOperators (Pi.basisFun k (Fin 2)) 2

/-- Multiplication table of the first 3-dimensional Bernstein algebra with abelian bar-ideal:
`f^2 = f` and all other basis products vanish. -/
theorem dimThreeAbelianOp0_mul_table :
    let Ω := dimThreeAbelianOp0 (k := k)
    let f := SemidirectBernstein.distinguishedElem Ω
    let e₁ := SemidirectBernstein.basisElem Ω ⟨Pi.basisFun k (Fin 2) 0⟩
    let e₂ := SemidirectBernstein.basisElem Ω ⟨Pi.basisFun k (Fin 2) 1⟩
    f * f = f ∧ e₁ * f = 0 ∧ f * e₁ = 0 ∧ e₂ * f = 0 ∧ f * e₂ = 0 ∧
      e₁ * e₁ = 0 ∧ e₁ * e₂ = 0 ∧ e₂ * e₂ = 0 := by
  have ⟨hf, hee, hfe⟩ := abelianRep_mul_table (Pi.basisFun k (Fin 2)) 0
  have h0 := hfe 0
  have h1 := hfe 1
  simp only [Fin.val_zero, Fin.val_one, Nat.not_lt_zero, ↓reduceIte, smul_zero] at h0 h1
  exact ⟨hf, h0.1, h0.2, h1.1, h1.2, hee 0 0, hee 0 1, hee 1 1⟩

/-- Multiplication table of the second 3-dimensional Bernstein algebra with abelian bar-ideal:
`f^2 = f`, `e_1 f = f e_1 = (2 : k)⁻¹ • e_1`, and all other basis products vanish. -/
theorem dimThreeAbelianOp1_mul_table :
    let Ω := dimThreeAbelianOp1 (k := k)
    let f := SemidirectBernstein.distinguishedElem Ω
    let e₁ := SemidirectBernstein.basisElem Ω ⟨Pi.basisFun k (Fin 2) 0⟩
    let e₂ := SemidirectBernstein.basisElem Ω ⟨Pi.basisFun k (Fin 2) 1⟩
    f * f = f ∧ e₁ * f = (2 : k)⁻¹ • e₁ ∧ f * e₁ = (2 : k)⁻¹ • e₁ ∧
      e₂ * f = 0 ∧ f * e₂ = 0 ∧ e₁ * e₁ = 0 ∧ e₁ * e₂ = 0 ∧ e₂ * e₂ = 0 := by
  have ⟨hf, hee, hfe⟩ := abelianRep_mul_table (Pi.basisFun k (Fin 2)) 1
  have h0 := hfe 0
  have h1 := hfe 1
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_lt_one, lt_self_iff_false,
    ↓reduceIte, smul_zero] at h0 h1
  exact ⟨hf, h0.1, h0.2, h1.1, h1.2, hee 0 0, hee 0 1, hee 1 1⟩

/-- Multiplication table of the third 3-dimensional Bernstein algebra with abelian bar-ideal:
`f^2 = f`, `e_1 f = f e_1 = (2 : k)⁻¹ • e_1`, `e_2 f = f e_2 = (2 : k)⁻¹ • e_2`, and all
products in the bar-ideal vanish. -/
theorem dimThreeAbelianOp2_mul_table :
    let Ω := dimThreeAbelianOp2 (k := k)
    let f := SemidirectBernstein.distinguishedElem Ω
    let e₁ := SemidirectBernstein.basisElem Ω ⟨Pi.basisFun k (Fin 2) 0⟩
    let e₂ := SemidirectBernstein.basisElem Ω ⟨Pi.basisFun k (Fin 2) 1⟩
    f * f = f ∧ e₁ * f = (2 : k)⁻¹ • e₁ ∧ f * e₁ = (2 : k)⁻¹ • e₁ ∧
      e₂ * f = (2 : k)⁻¹ • e₂ ∧ f * e₂ = (2 : k)⁻¹ • e₂ ∧
      e₁ * e₁ = 0 ∧ e₁ * e₂ = 0 ∧ e₂ * e₂ = 0 := by
  have ⟨hf, hee, hfe⟩ := abelianRep_mul_table (Pi.basisFun k (Fin 2)) 2
  have h0 := hfe 0
  have h1 := hfe 1
  change _ = (2 : k)⁻¹ • (if (0 : ℕ) < 2 then _ else 0) ∧
    _ = (2 : k)⁻¹ • (if (0 : ℕ) < 2 then _ else 0) at h0
  change _ = (2 : k)⁻¹ • (if (1 : ℕ) < 2 then _ else 0) ∧
    _ = (2 : k)⁻¹ • (if (1 : ℕ) < 2 then _ else 0) at h1
  rw [ite_eq_left_iff.mpr (fun h => absurd Nat.zero_lt_two h)] at h0
  rw [ite_eq_left_iff.mpr (fun h => absurd Nat.one_lt_two h)] at h1
  exact ⟨hf, h0.1, h0.2, h1.1, h1.2, hee 0 0, hee 0 1, hee 1 1⟩

end DimThreeAbelian

section DimThreeAbelianSameUniverse

universe u

variable {k : Type u} [Field k]

/-- Over an infinite field of characteristic not `2`, there are precisely three isomorphism classes
of 3-dimensional Bernstein algebras whose bar-ideal is isomorphic to the 2-dimensional abelian
algebra `ZeroAlg k (Fin 2 → k)`. -/
noncomputable def bernsteinTypesDimThreeAbelianEquivFinThree [Infinite k] [NeZero (2 : k)] :
    BernsteinTypesWithBaricKer k (ZeroAlg k (Fin 2 → k)) ≃ Fin 3 :=
  (bernsteinTypesWithAbelianKerEquivFin (k := k) (V := Fin 2 → k)).trans
    (finCongr (by rw [Module.finrank_fin_fun]))

end DimThreeAbelianSameUniverse

/-! ### The Two Non-Abelian 2-Dimensional 4-Algebras -/

section DimTwoFourAlgebras

/-- The non-abelian 2-dimensional commutative 4-algebra `N_1` on `Fin 2 → k` (alongside the
abelian algebra `N_0 = ZeroAlg k (Fin 2 → k)`) with basis multiplication `e_1 * e_1 = e_2` and
`e_1 * e_2 = e_2 * e_2 = 0`, given explicitly by `(x * y) = ![0, x 0 * y 0]`. -/
structure DimTwoFourAlg1 (k : Type*) [Field k] where
  /-- The underlying coordinate vector in `Fin 2 → k`. -/
  val : Fin 2 → k

namespace DimTwoFourAlg1

variable {k : Type*} [Field k]

/-- Two elements of `DimTwoFourAlg1 k` are equal if their coordinate vectors agree. -/
@[ext]
theorem ext {x y : DimTwoFourAlg1 k} (h : x.val = y.val) : x = y := by cases x; cases y; congr

/-- Additive commutative group structure on `DimTwoFourAlg1 k`. -/
instance instAddCommGroup : AddCommGroup (DimTwoFourAlg1 k) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := by apply ext; exact add_assoc _ _ _
  zero_add a := by apply ext; exact zero_add _
  add_zero a := by apply ext; exact add_zero _
  neg_add_cancel a := by apply ext; exact neg_add_cancel _
  add_comm a b := by apply ext; exact add_comm _ _
  sub_eq_add_neg a b := by apply ext; exact sub_eq_add_neg _ _
  nsmul_zero a := by apply ext; exact zero_nsmul _
  nsmul_succ n a := by apply ext; exact succ_nsmul _ _
  zsmul_zero' a := by apply ext; exact zero_zsmul _
  zsmul_succ' n a := by apply ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by apply ext; exact SubNegMonoid.zsmul_neg' n _

/-- The underlying coordinate vector of `0 : DimTwoFourAlg1 k`. -/
@[simp, grind =]
theorem val_zero : (0 : DimTwoFourAlg1 k).val = 0 := rfl

/-- The underlying coordinate vector of a sum in `DimTwoFourAlg1 k`. -/
@[simp, grind =]
theorem val_add (x y : DimTwoFourAlg1 k) : (x + y).val = x.val + y.val := rfl

/-- The underlying coordinate vector of a negation in `DimTwoFourAlg1 k`. -/
@[simp, grind =]
theorem val_neg (x : DimTwoFourAlg1 k) : (-x).val = -x.val := rfl

/-- The underlying coordinate vector of a difference in `DimTwoFourAlg1 k`. -/
@[simp, grind =]
theorem val_sub (x y : DimTwoFourAlg1 k) : (x - y).val = x.val - y.val := rfl

/-- `k`-module structure on `DimTwoFourAlg1 k`. -/
instance instModule : Module k (DimTwoFourAlg1 k) where
  smul c x := ⟨c • x.val⟩
  one_smul x := by apply ext; exact one_smul k x.val
  mul_smul c d x := by apply ext; exact mul_smul c d x.val
  smul_zero c := by apply ext; exact smul_zero c
  smul_add c x y := by apply ext; exact smul_add c x.val y.val
  add_smul c d x := by apply ext; exact add_smul c d x.val
  zero_smul x := by apply ext; exact zero_smul k x.val

/-- The underlying coordinate vector of a scalar multiple in `DimTwoFourAlg1 k`. -/
@[simp, grind =]
theorem val_smul (c : k) (x : DimTwoFourAlg1 k) : (c • x).val = c • x.val := rfl

/-- Multiplication `(x * y) = ![0, x 0 * y 0]` on `DimTwoFourAlg1 k`. -/
instance instMul : Mul (DimTwoFourAlg1 k) where
  mul x y := ⟨![0, x.val 0 * y.val 0]⟩

/-- The underlying coordinate vector of a product in `DimTwoFourAlg1 k`. -/
@[simp, grind =]
theorem val_mul (x y : DimTwoFourAlg1 k) : (x * y).val = ![0, x.val 0 * y.val 0] := rfl

/-- `DimTwoFourAlg1 k` is a commutative non-associative ring. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (DimTwoFourAlg1 k) where
  __ := instAddCommGroup
  __ := instMul
  left_distrib a b c := by ext i; fin_cases i <;> simp [mul_add]
  right_distrib a b c := by ext i; fin_cases i <;> simp [add_mul]
  zero_mul a := by ext i; fin_cases i <;> simp
  mul_zero a := by ext i; fin_cases i <;> simp
  mul_comm a b := by ext i; fin_cases i <;> simp [mul_comm]

/-- Left scalar compatibility on `DimTwoFourAlg1 k`. -/
instance instIsScalarTower : IsScalarTower k (DimTwoFourAlg1 k) (DimTwoFourAlg1 k) where
  smul_assoc c x y := by ext i; fin_cases i <;> simp [mul_assoc]

/-- Right scalar compatibility on `DimTwoFourAlg1 k`. -/
instance instSMulCommClass : SMulCommClass k (DimTwoFourAlg1 k) (DimTwoFourAlg1 k) where
  smul_comm c x y := by ext i; fin_cases i <;> simp [mul_left_comm]

/-- Every triple product `(x * y) * z` vanishes in `DimTwoFourAlg1 k`. -/
theorem mul_mul_eq_zero (x y z : DimTwoFourAlg1 k) : (x * y) * z = 0 := by
  ext i; fin_cases i <;> simp

end DimTwoFourAlg1

section DimTwoFourAlg1Explicit

variable (k : Type*) [Field k]

/-- The canonical `k`-linear equivalence between `DimTwoFourAlg1 k` and `Fin 2 → k`. -/
def DimTwoFourAlg1.linearEquiv : DimTwoFourAlg1 k ≃ₗ[k] (Fin 2 → k) where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The first standard basis element `e_1 = ![1, 0]` of `DimTwoFourAlg1 k`. -/
def DimTwoFourAlg1.e1 : DimTwoFourAlg1 k := ⟨![1, 0]⟩

/-- The second standard basis element `e_2 = ![0, 1]` of `DimTwoFourAlg1 k`. -/
def DimTwoFourAlg1.e2 : DimTwoFourAlg1 k := ⟨![0, 1]⟩

/-- Basis multiplication table of `DimTwoFourAlg1 k`: `e_1 * e_1 = e_2`, `e_1 * e_2 = 0`,
`e_2 * e_1 = 0`, `e_2 * e_2 = 0`. -/
theorem DimTwoFourAlg1.mul_table :
    DimTwoFourAlg1.e1 k * DimTwoFourAlg1.e1 k = DimTwoFourAlg1.e2 k ∧
      DimTwoFourAlg1.e1 k * DimTwoFourAlg1.e2 k = 0 ∧
      DimTwoFourAlg1.e2 k * DimTwoFourAlg1.e1 k = 0 ∧
      DimTwoFourAlg1.e2 k * DimTwoFourAlg1.e2 k = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [DimTwoFourAlg1.e1, DimTwoFourAlg1.e2])

/-- `DimTwoFourAlg1 k` is a commutative 4-algebra. -/
theorem DimTwoFourAlg1.isFourAlgebra : IsFourAlgebra (DimTwoFourAlg1 k) :=
  (isFourAlgebra_iff _).mpr fun x => DimTwoFourAlg1.mul_mul_eq_zero x x (x * x)

end DimTwoFourAlg1Explicit

/-- The non-abelian 2-dimensional commutative 4-algebra `N_2` on `Fin 2 → k` (completing the
list `N_0, N_1, N_2`) with basis multiplication `e_1 * e_2 = e_2 * e_1 = e_2` and
`e_1 * e_1 = e_2 * e_2 = 0`, given explicitly by `(x * y) = ![0, x 0 * y 1 + x 1 * y 0]`. -/
structure DimTwoFourAlg2 (k : Type*) [Field k] where
  /-- The underlying coordinate vector in `Fin 2 → k`. -/
  val : Fin 2 → k

namespace DimTwoFourAlg2

variable {k : Type*} [Field k]

/-- Two elements of `DimTwoFourAlg2 k` are equal if their coordinate vectors agree. -/
@[ext]
theorem ext {x y : DimTwoFourAlg2 k} (h : x.val = y.val) : x = y := by cases x; cases y; congr

/-- Additive commutative group structure on `DimTwoFourAlg2 k`. -/
instance instAddCommGroup : AddCommGroup (DimTwoFourAlg2 k) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := by apply ext; exact add_assoc _ _ _
  zero_add a := by apply ext; exact zero_add _
  add_zero a := by apply ext; exact add_zero _
  neg_add_cancel a := by apply ext; exact neg_add_cancel _
  add_comm a b := by apply ext; exact add_comm _ _
  sub_eq_add_neg a b := by apply ext; exact sub_eq_add_neg _ _
  nsmul_zero a := by apply ext; exact zero_nsmul _
  nsmul_succ n a := by apply ext; exact succ_nsmul _ _
  zsmul_zero' a := by apply ext; exact zero_zsmul _
  zsmul_succ' n a := by apply ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by apply ext; exact SubNegMonoid.zsmul_neg' n _

/-- The underlying coordinate vector of `0 : DimTwoFourAlg2 k`. -/
@[simp, grind =]
theorem val_zero : (0 : DimTwoFourAlg2 k).val = 0 := rfl

/-- The underlying coordinate vector of a sum in `DimTwoFourAlg2 k`. -/
@[simp, grind =]
theorem val_add (x y : DimTwoFourAlg2 k) : (x + y).val = x.val + y.val := rfl

/-- The underlying coordinate vector of a negation in `DimTwoFourAlg2 k`. -/
@[simp, grind =]
theorem val_neg (x : DimTwoFourAlg2 k) : (-x).val = -x.val := rfl

/-- The underlying coordinate vector of a difference in `DimTwoFourAlg2 k`. -/
@[simp, grind =]
theorem val_sub (x y : DimTwoFourAlg2 k) : (x - y).val = x.val - y.val := rfl

/-- `k`-module structure on `DimTwoFourAlg2 k`. -/
instance instModule : Module k (DimTwoFourAlg2 k) where
  smul c x := ⟨c • x.val⟩
  one_smul x := by apply ext; exact one_smul k x.val
  mul_smul c d x := by apply ext; exact mul_smul c d x.val
  smul_zero c := by apply ext; exact smul_zero c
  smul_add c x y := by apply ext; exact smul_add c x.val y.val
  add_smul c d x := by apply ext; exact add_smul c d x.val
  zero_smul x := by apply ext; exact zero_smul k x.val

/-- The underlying coordinate vector of a scalar multiple in `DimTwoFourAlg2 k`. -/
@[simp, grind =]
theorem val_smul (c : k) (x : DimTwoFourAlg2 k) : (c • x).val = c • x.val := rfl

/-- Multiplication `(x * y) = ![0, x 0 * y 1 + x 1 * y 0]` on `DimTwoFourAlg2 k`. -/
instance instMul : Mul (DimTwoFourAlg2 k) where
  mul x y := ⟨![0, x.val 0 * y.val 1 + x.val 1 * y.val 0]⟩

/-- The underlying coordinate vector of a product in `DimTwoFourAlg2 k`. -/
@[simp, grind =]
theorem val_mul (x y : DimTwoFourAlg2 k) :
    (x * y).val = ![0, x.val 0 * y.val 1 + x.val 1 * y.val 0] := rfl

/-- `DimTwoFourAlg2 k` is a commutative non-associative ring. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (DimTwoFourAlg2 k) where
  __ := instAddCommGroup
  __ := instMul
  left_distrib a b c := by ext i; fin_cases i <;> simp; ring
  right_distrib a b c := by ext i; fin_cases i <;> simp; ring
  zero_mul a := by ext i; fin_cases i <;> simp
  mul_zero a := by ext i; fin_cases i <;> simp
  mul_comm a b := by ext i; fin_cases i <;> simp; ring

/-- Left scalar compatibility on `DimTwoFourAlg2 k`. -/
instance instIsScalarTower : IsScalarTower k (DimTwoFourAlg2 k) (DimTwoFourAlg2 k) where
  smul_assoc c x y := by ext i; fin_cases i <;> simp; ring

/-- Right scalar compatibility on `DimTwoFourAlg2 k`. -/
instance instSMulCommClass : SMulCommClass k (DimTwoFourAlg2 k) (DimTwoFourAlg2 k) where
  smul_comm c x y := by ext i; fin_cases i <;> simp; ring

end DimTwoFourAlg2

section DimTwoFourAlg2Explicit

variable (k : Type*) [Field k]

/-- The canonical `k`-linear equivalence between `DimTwoFourAlg2 k` and `Fin 2 → k`. -/
def DimTwoFourAlg2.linearEquiv : DimTwoFourAlg2 k ≃ₗ[k] (Fin 2 → k) where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The first standard basis element `e_1 = ![1, 0]` of `DimTwoFourAlg2 k`. -/
def DimTwoFourAlg2.e1 : DimTwoFourAlg2 k := ⟨![1, 0]⟩

/-- The second standard basis element `e_2 = ![0, 1]` of `DimTwoFourAlg2 k`. -/
def DimTwoFourAlg2.e2 : DimTwoFourAlg2 k := ⟨![0, 1]⟩

/-- Basis multiplication table of `DimTwoFourAlg2 k`: `e_1 * e_1 = 0`, `e_1 * e_2 = e_2`,
`e_2 * e_1 = e_2`, `e_2 * e_2 = 0`. -/
theorem DimTwoFourAlg2.mul_table :
    DimTwoFourAlg2.e1 k * DimTwoFourAlg2.e1 k = 0 ∧
      DimTwoFourAlg2.e1 k * DimTwoFourAlg2.e2 k = DimTwoFourAlg2.e2 k ∧
      DimTwoFourAlg2.e2 k * DimTwoFourAlg2.e1 k = DimTwoFourAlg2.e2 k ∧
      DimTwoFourAlg2.e2 k * DimTwoFourAlg2.e2 k = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [DimTwoFourAlg2.e1, DimTwoFourAlg2.e2])

/-- `DimTwoFourAlg2 k` is a commutative 4-algebra. -/
theorem DimTwoFourAlg2.isFourAlgebra : IsFourAlgebra (DimTwoFourAlg2 k) :=
  (isFourAlgebra_iff _).mpr fun x => by ext i; fin_cases i <;> simp

end DimTwoFourAlg2Explicit

section

variable (k : Type*) [Field k]

/-- The 2-dimensional abelian algebra `ZeroAlg k (Fin 2 → k)` is not isomorphic to
`DimTwoFourAlg1 k`. -/
theorem zeroAlg_not_equiv_dimTwoFourAlg1 :
    ¬ Nonempty (ZeroAlg k (Fin 2 → k) ≃ₙₐ[k] DimTwoFourAlg1 k) := by
  rintro ⟨φ⟩
  have h0 : φ (φ.symm (DimTwoFourAlg1.e1 k) * φ.symm (DimTwoFourAlg1.e1 k)) = 0 := by
    rw [ZeroAlg.mul_eq_zero, map_zero]
  rw [map_mul, φ.apply_symm_apply, (DimTwoFourAlg1.mul_table k).1] at h0
  have h1 := congrArg (fun x : DimTwoFourAlg1 k => x.val 1) h0
  simp only [DimTwoFourAlg1.e2, Matrix.cons_val_one, Matrix.cons_val_zero,
    DimTwoFourAlg1.val_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- The 2-dimensional abelian algebra `ZeroAlg k (Fin 2 → k)` is not isomorphic to
`DimTwoFourAlg2 k`. -/
theorem zeroAlg_not_equiv_dimTwoFourAlg2 :
    ¬ Nonempty (ZeroAlg k (Fin 2 → k) ≃ₙₐ[k] DimTwoFourAlg2 k) := by
  rintro ⟨φ⟩
  have h0 : φ (φ.symm (DimTwoFourAlg2.e1 k) * φ.symm (DimTwoFourAlg2.e2 k)) = 0 := by
    rw [ZeroAlg.mul_eq_zero, map_zero]
  rw [map_mul, φ.apply_symm_apply, φ.apply_symm_apply, (DimTwoFourAlg2.mul_table k).2.1] at h0
  have h1 := congrArg (fun x : DimTwoFourAlg2 k => x.val 1) h0
  simp only [DimTwoFourAlg2.e2, Matrix.cons_val_one, Matrix.cons_val_zero,
    DimTwoFourAlg2.val_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- The two non-abelian 2-dimensional commutative 4-algebras `DimTwoFourAlg1 k` and
`DimTwoFourAlg2 k` are not isomorphic. -/
theorem dimTwoFourAlg1_not_equiv_dimTwoFourAlg2 :
    ¬ Nonempty (DimTwoFourAlg1 k ≃ₙₐ[k] DimTwoFourAlg2 k) := by
  rintro ⟨φ⟩
  have h0 :
      φ ((φ.symm (DimTwoFourAlg2.e1 k) * φ.symm (DimTwoFourAlg2.e2 k)) *
        φ.symm (DimTwoFourAlg2.e1 k)) = 0 := by
    rw [DimTwoFourAlg1.mul_mul_eq_zero, map_zero]
  rw [map_mul, map_mul, φ.apply_symm_apply, φ.apply_symm_apply,
    (DimTwoFourAlg2.mul_table k).2.1, (DimTwoFourAlg2.mul_table k).2.2.1] at h0
  have h1 := congrArg (fun x : DimTwoFourAlg2 k => x.val 1) h0
  simp only [DimTwoFourAlg2.e2, Matrix.cons_val_one, Matrix.cons_val_zero,
    DimTwoFourAlg2.val_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

end

section

variable {k : Type*} [Field k]

/-- Classification of 2-dimensional commutative 4-algebras over a field of characteristic not `2`:
every such algebra is isomorphic to `ZeroAlg k (Fin 2 → k)` (`N_0`), `DimTwoFourAlg1 k` (`N_1`), or
`DimTwoFourAlg2 k` (`N_2`). -/
theorem dim_two_fourAlg_classification [NeZero (2 : k)] {V : Type*}
    [NonUnitalNonAssocCommRing V] [Module k V] [IsScalarTower k V V] [SMulCommClass k V V]
    (hV : IsFourAlgebra V) (hdim : Module.rank k V = 2) :
    Nonempty (V ≃ₙₐ[k] ZeroAlg k (Fin 2 → k)) ∨
      Nonempty (V ≃ₙₐ[k] DimTwoFourAlg1 k) ∨
      Nonempty (V ≃ₙₐ[k] DimTwoFourAlg2 k) := by
  have : Module.Finite k V := finite_of_rank_eq_nat (n := 2) (by simpa using hdim)
  have hfin : Module.finrank k V = 2 := finrank_eq_of_rank_eq_nat (n := 2) (by simpa using hdim)
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  by_cases hsq : ∀ x : V, x * x = 0
  · have hzero : ∀ x y : V, x * y = 0 := fun x y => by
      have hsum : (2 : k) • (x * y) = 0 := by
        have h := hsq (x + y)
        rw [add_mul, mul_add, mul_add, hsq x, hsq y, mul_comm y x, zero_add, add_zero] at h
        rwa [two_smul]
      rw [← one_smul k (x * y), ← inv_mul_cancel₀ h2, mul_smul, hsum, smul_zero]
    let b : Module.Basis (Fin 2) k V := Module.finBasisOfFinrankEq k V hfin
    let f : V ≃ₗ[k] ZeroAlg k (Fin 2 → k) :=
      b.equivFun.trans (ZeroAlg.linearEquiv k (Fin 2 → k)).symm
    exact Or.inl ⟨nonUnitalAlgEquivOfLinearEquiv f fun x y => by
      rw [hzero x y, map_zero, ZeroAlg.mul_eq_zero]⟩
  · push Not at hsq
    obtain ⟨u, hu⟩ := hsq
    let e₁ : V := u
    let e₂ : V := u * u
    have he₂_sq : e₂ * e₂ = 0 := hV.sq_sq u
    have hli : LinearIndependent k ![e₁, e₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_two] at hg
      have hg0 : g 0 = 0 := by
        by_contra h0
        have h1 : g 0 • e₁ = (-g 1) • e₂ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hg
        have he1_eq : e₁ = ((g 0)⁻¹ * (-g 1)) • e₂ := by
          rw [← one_smul k e₁, ← inv_mul_cancel₀ h0, mul_smul, h1, smul_smul]
        apply hu
        change e₁ * e₁ = 0
        rw [he1_eq, smul_mul_assoc, mul_smul_comm, he₂_sq, smul_zero, smul_zero]
      have hg1 : g 1 = 0 := by
        rw [hg0, zero_smul, zero_add] at hg
        exact (smul_eq_zero.mp hg).resolve_right hu
      fin_cases i <;> assumption
    let b : Module.Basis (Fin 2) k V :=
      basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hfin])
    have hb0 : b 0 = e₁ := by simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
    have hb1 : b 1 = e₂ := by simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
    have hspan : ∀ v : V, v = b.repr v 0 • e₁ + b.repr v 1 • e₂ := fun v => by
      have hv := (b.sum_repr v).symm; rwa [Fin.sum_univ_two, hb0, hb1] at hv
    let α : k := b.repr (e₁ * e₂) 0
    let β : k := b.repr (e₁ * e₂) 1
    have he₁₂ : e₁ * e₂ = α • e₁ + β • e₂ := hspan (e₁ * e₂)
    have he₂₁ : e₂ * e₁ = α • e₁ + β • e₂ := by rw [mul_comm, he₁₂]
    have hsq_comb : ∀ c d : k,
        (c • e₁ + d • e₂) * (c • e₁ + d • e₂) =
          (2 * c * d * α) • e₁ + (c * c + 2 * c * d * β) • e₂ := fun c d => by
      have hmid : (d * c) • (e₁ * e₂) + (c * d) • (e₂ * e₁) =
          (2 * c * d * α) • e₁ + (2 * c * d * β) • e₂ := by
        rw [he₁₂, he₂₁, mul_comm d c, ← two_smul k, smul_add, smul_add, smul_smul, smul_smul,
          smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> ring
      have he₁₁ : e₁ * e₁ = e₂ := rfl
      rw [add_mul, mul_add, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, he₁₁, he₂_sq, smul_zero, add_zero]
      rw [add_assoc, hmid, add_left_comm, ← add_smul]
    have hrepr0 : ∀ x y : k, b.repr (x • e₁ + y • e₂) 0 = x := fun x y => by
      rw [← hb0, ← hb1, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, b.repr_self, b.repr_self]
      simp
    have hcoord0 : ∀ s : k, 2 * (2 * 1 * s * α) * (1 * 1 + 2 * 1 * s * β) * α = 0 := fun s => by
      have h4 := hV.sq_sq ((1 : k) • e₁ + s • e₂)
      rw [hsq_comb 1 s, hsq_comb] at h4
      have h0 := congrArg (fun v => b.repr v 0) h4
      rw [hrepr0, LinearEquiv.map_zero, Finsupp.zero_apply] at h0; exact h0
    have h8 : (8 : k) * α ^ 2 = 0 := by
      have hdiff : (8 : k) * α ^ 2 =
          2 * (2 * 1 * 1 * α) * (1 * 1 + 2 * 1 * 1 * β) * α -
            2 * (2 * 1 * (-1) * α) * (1 * 1 + 2 * 1 * (-1) * β) * α := by ring
      rw [hdiff, hcoord0 1, hcoord0 (-1), sub_self]
    have h8ne : (8 : k) ≠ 0 := by
      rw [show (8 : k) = 2 * 2 * 2 by ring]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
    have hα : α = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h8).resolve_left h8ne)
    by_cases hβ : β = 0
    · have he₁₂' : e₁ * e₂ = 0 := by rw [he₁₂, hα, hβ, zero_smul, zero_smul, add_zero]
      have he₂₁' : e₂ * e₁ = 0 := by rw [mul_comm, he₁₂']
      let φ : V ≃ₗ[k] DimTwoFourAlg1 k := b.equivFun.trans (DimTwoFourAlg1.linearEquiv k).symm
      refine Or.inr (Or.inl ⟨nonUnitalAlgEquivOfLinearEquiv φ fun x y => by
        have hxy : x * y = (b.repr x 0 * b.repr y 0) • e₂ := by
          conv_lhs => rw [hspan x, hspan y]
          have he₁₁ : e₁ * e₁ = e₂ := rfl
          rw [add_mul, mul_add, mul_add]
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, he₁₁, he₁₂', he₂₁', he₂_sq,
            smul_zero, add_zero]
          rw [mul_comm (b.repr y 0)]
        ext i
        change b.repr (x * y) i = (![0, b.repr x 0 * b.repr y 0]) i
        rw [hxy, ← hb1, map_smul, Finsupp.smul_apply, b.repr_self, smul_eq_mul]
        fin_cases i <;> simp⟩)
    · let f₁ : V := β⁻¹ • e₁ - (2 * β * β)⁻¹ • e₂
      let f₂ : V := e₂
      have hf₁₁ : f₁ * f₁ = 0 := by
        rw [show f₁ = β⁻¹ • e₁ + (-(2 * β * β)⁻¹) • e₂ by simp only [f₁, sub_eq_add_neg, neg_smul],
          hsq_comb, hα, mul_zero, zero_smul, zero_add]
        have h2β : 2 * β * β ≠ 0 := mul_ne_zero (mul_ne_zero h2 hβ) hβ
        have hid : (2 * β * β) * (β⁻¹ * β⁻¹ + 2 * β⁻¹ * (-(2 * β * β)⁻¹) * β) =
            2 * (β * β⁻¹) * (β * β⁻¹) - 2 * (β * β⁻¹) * ((2 * β * β) * (2 * β * β)⁻¹) := by ring
        have hprod : (2 * β * β) * (β⁻¹ * β⁻¹ + 2 * β⁻¹ * (-(2 * β * β)⁻¹) * β) = 0 := by
          rw [hid, mul_inv_cancel₀ hβ, mul_inv_cancel₀ h2β]; ring
        rw [(mul_eq_zero.mp hprod).resolve_left h2β, zero_smul]
      have hf₁₂ : f₁ * f₂ = f₂ := by
        have he₁₂' : e₁ * e₂ = β • e₂ := by rw [he₁₂, hα, zero_smul, zero_add]
        rw [sub_mul, smul_mul_assoc, smul_mul_assoc, he₁₂', he₂_sq, smul_zero, sub_zero,
          smul_smul, inv_mul_cancel₀ hβ, one_smul]
      have hf₂₁ : f₂ * f₁ = f₂ := by rw [mul_comm, hf₁₂]
      have hf₂₂ : f₂ * f₂ = 0 := he₂_sq
      have hli' : LinearIndependent k ![f₁, f₂] := by
        rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.sum_univ_two] at hg
        have hg' : (g 0 * β⁻¹) • e₁ + (g 1 - g 0 * (2 * β * β)⁻¹) • e₂ = 0 := by
          change g 0 • f₁ + g 1 • e₂ = 0 at hg
          rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, add_assoc] at hg
          rw [sub_smul, sub_eq_add_neg, add_comm (g 1 • e₂)]; exact hg
        have h0 := congrArg (fun v => b.repr v 0) hg'
        rw [hrepr0, LinearEquiv.map_zero, Finsupp.zero_apply] at h0
        have hg0 : g 0 = 0 := (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hβ)
        rw [hg0, zero_mul, zero_smul, zero_add, zero_mul, sub_zero] at hg'
        have hg1 : g 1 = 0 := (smul_eq_zero.mp hg').resolve_right hu
        fin_cases i <;> assumption
      let b' : Module.Basis (Fin 2) k V :=
        basisOfLinearIndependentOfCardEqFinrank hli' (by rw [Fintype.card_fin, hfin])
      have hb'0 : b' 0 = f₁ := by simp only [b', coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
      have hb'1 : b' 1 = f₂ := by simp only [b', coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
      have hspan' : ∀ v : V, v = b'.repr v 0 • f₁ + b'.repr v 1 • f₂ := fun v => by
        have hv := (b'.sum_repr v).symm; rwa [Fin.sum_univ_two, hb'0, hb'1] at hv
      let φ : V ≃ₗ[k] DimTwoFourAlg2 k := b'.equivFun.trans (DimTwoFourAlg2.linearEquiv k).symm
      refine Or.inr (Or.inr ⟨nonUnitalAlgEquivOfLinearEquiv φ fun x y => by
        have hxy : x * y = (b'.repr x 0 * b'.repr y 1 + b'.repr x 1 * b'.repr y 0) • f₂ := by
          conv_lhs => rw [hspan' x, hspan' y]
          rw [add_mul, mul_add, mul_add]
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hf₁₁, hf₁₂, hf₂₁, hf₂₂,
            smul_zero, add_zero, zero_add, ← add_smul]
          congr 1; ring
        ext i
        change b'.repr (x * y) i = (![0, b'.repr x 0 * b'.repr y 1 + b'.repr x 1 * b'.repr y 0]) i
        rw [hxy, ← hb'1, map_smul, Finsupp.smul_apply, b'.repr_self, smul_eq_mul]
        fin_cases i <;> simp⟩)

end

end DimTwoFourAlgebras

end Papers.arxiv_2203_13627

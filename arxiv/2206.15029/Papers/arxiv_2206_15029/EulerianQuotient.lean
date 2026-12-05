module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praise Adeyemo, Balazs Szendroi, "Refined
   Ehrhart series and bigraded rings", arXiv:2206.15029, https://arxiv.org/abs/2206.15029.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Regular.RegularSequence
public import Papers.arxiv_2206_15029.Defs
public import Papers.arxiv_2206_15029.HypercubeRefined
public import Papers.arxiv_2206_15029.HypercubeSegre
public import Papers.arxiv_2206_15029.HypercubeSeries
public import Papers.arxiv_2206_15029.RefinedEhrhart
public import Papers.arxiv_2206_15029.Simplex
public import TauCeti.RingTheory.CohenMacaulay.Ring

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.RingTheory.CohenMacaulay.Flat

/-!
# Garsia–Stanton Basis, Cohen–Macaulayness of $R_{C_d}$, and the Eulerian Quotient Ring $T_{C_d}$

Garsia–Stanton descent basis for the hypercube toric coordinate ring $R_{C_d}$ as a free module of
rank $d!$ over the polynomial subalgebra $k[y_0, \dots, y_d]$, Cohen–Macaulayness of $R_{C_d}$ over
any field, regularity of the symmetric linear-form sequence $[y_0], \dots, [y_d]$, and the
bigraded Hilbert series of the quotient ring $T_{C_d} = R_{C_d} / \langle [y_0], \dots, [y_d]
\rangle$ equal to the MacMahon–Carlitz refined Eulerian polynomial $\tilde{A}_d(t, q)$ for Adeyemo
and Szendrői, *Refined Ehrhart series and bigraded rings* (`arXiv:2206.15029v1`), formalized in
Lean with standard Lean axioms.

## Main declarations

- Garsia–Stanton descent basis and free module structure over $k[X_0, \dots, X_d]$:
  - `Papers.arxiv_2206_15029.gsDescentConeElem`, `Papers.arxiv_2206_15029.gsBasisMonomial`,
    `Papers.arxiv_2206_15029.gsBasisMonomial_mem_polytopeBigrading`,
    `Papers.arxiv_2206_15029.symmCubeParamHom`, `Papers.arxiv_2206_15029.cubeFreeModuleMap`,
    `Papers.arxiv_2206_15029.cubeFreeModuleMap_injective`,
    `Papers.arxiv_2206_15029.cubeFreeModuleMap_surjective`,
    `Papers.arxiv_2206_15029.cubeFreeModuleEquiv`,
    `Papers.arxiv_2206_15029.symmCubeParamHom_injective`.
- Cohen–Macaulayness of $R_{C_d}$:
  - `Papers.arxiv_2206_15029.isCohenMacaulay_polytopeRing_unitHypercube`.
- Regular sequence and bigraded Eulerian quotient ring $T_{C_d}$ (Proposition 2.7):
  - `Papers.arxiv_2206_15029.isRegular_symmCubeImage`,
    `Papers.arxiv_2206_15029.symmCubeIdeal`, `Papers.arxiv_2206_15029.symmCubeIdeal_eq_ofList`,
    `Papers.arxiv_2206_15029.CubeQuotientRing`, `Papers.arxiv_2206_15029.cubeQuotientBigrading`,
    `Papers.arxiv_2206_15029.cubeQuotientEquivPermFun`,
    `Papers.arxiv_2206_15029.moduleFinite_cubeQuotientRing`,
    `Papers.arxiv_2206_15029.finrank_cubeQuotientRing`,
    `Papers.arxiv_2206_15029.finrank_cubeQuotientBigrading`,
    `Papers.arxiv_2206_15029.bigradedHilbertSeries_cubeQuotientBigrading`,
    `Papers.arxiv_2206_15029.instGradedAlgebraCubeQuotientBigrading`.

## Source correspondence

- `main.tex` (`arXiv:2206.15029v1`, §2.4, lines 384–418):
  - Free-module structure over $k[y_0, \dots, y_d]$ (lines 389–396): `symmCubeParamHom`,
    `symmCubeParamHom_injective`, `cubeFreeModuleEquiv`.
  - Cohen–Macaulayness of $R_{C_d}$ (line 406): `isCohenMacaulay_polytopeRing_unitHypercube`.
  - Proposition 2.7 (`\label{conj:P1P1}`, lines 398–418): `isRegular_symmCubeImage`,
    `CubeQuotientRing`, `cubeQuotientBigrading`, `moduleFinite_cubeQuotientRing`,
    `finrank_cubeQuotientRing`, `finrank_cubeQuotientBigrading`,
    `bigradedHilbertSeries_cubeQuotientBigrading`, `instGradedAlgebraCubeQuotientBigrading`.
-/

public section

open scoped Pointwise Polynomial PowerSeries LaurentPolynomial TensorProduct
open LaurentPolynomial (T)

namespace Papers.arxiv_2206_15029

private abbrev CubeCone (d : ℕ) :=
  polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)

private abbrev CubeRing (k : Type*) [CommRing k] (d : ℕ) :=
  PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)

/-! ### 1. Garsia–Stanton Descent Monomials and the Parameter Subalgebra -/

section GarsiaStantonModule

/-- The cone-monoid element $(\mathrm{desc}(\sigma), \mathrm{descentWeight}(\sigma))$ attached to
a permutation $\sigma \in S_d$. -/
def gsDescentConeElem {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) :=
  (cubeConeMonoidEquiv d).symm
    ⟨(σ.descentCount, descentWeight σ), fun i ↦ descentWeight_le_descentCount σ i⟩

/-- Definitional unfolding of `gsDescentConeElem`. -/
theorem gsDescentConeElem_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    gsDescentConeElem σ =
      (cubeConeMonoidEquiv d).symm
        ⟨(σ.descentCount, descentWeight σ), fun i ↦ descentWeight_le_descentCount σ i⟩ := by rfl

/-- First coordinate (dilation degree) of `gsDescentConeElem σ`. -/
@[simp, grind =]
theorem gsDescentConeElem_fst {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (gsDescentConeElem σ).1.1 = σ.descentCount := by
  rw [gsDescentConeElem_def, cubeConeMonoidEquiv_symm_apply]

/-- Second coordinate (lattice point) of `gsDescentConeElem σ`. -/
@[simp, grind =]
theorem gsDescentConeElem_snd {d : ℕ} (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    (gsDescentConeElem σ).1.2 i = (descentWeight σ i : ℤ) := by
  rw [gsDescentConeElem_def, cubeConeMonoidEquiv_symm_apply]

/-- The identity permutation corresponds to the origin `0` of `polytopeConeMonoid`. -/
@[simp, grind =]
theorem gsDescentConeElem_one (d : ℕ) :
    gsDescentConeElem (1 : Equiv.Perm (Fin d)) = 0 := by
  apply Subtype.ext; apply Prod.ext
  · simp
  · funext i
    rw [gsDescentConeElem_snd]
    have h0 : descentWeight (1 : Equiv.Perm (Fin d)) i = 0 :=
      Nat.eq_zero_of_le_zero ((descentWeight_le_descentCount (1 : Equiv.Perm (Fin d)) i).trans
        (by simp))
    rw [h0]; rfl

/-- The Garsia–Stanton descent basis monomial $x_{\mathrm{descentWeight}(\sigma),
\mathrm{desc}(\sigma)} \in R_{C_d}$. -/
noncomputable def gsBasisMonomial (k : Type*) [CommRing k] {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) :=
  coneMonomial k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
    (gsDescentConeElem σ).1.1 (gsDescentConeElem σ).1.2 (gsDescentConeElem σ).2

/-- Definitional unfolding of `gsBasisMonomial`. -/
theorem gsBasisMonomial_def (k : Type*) [CommRing k] {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    gsBasisMonomial k σ =
      coneMonomial k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
        (gsDescentConeElem σ).1.1 (gsDescentConeElem σ).1.2 (gsDescentConeElem σ).2 := by rfl

/-- Expression of `gsBasisMonomial k σ` as `AddMonoidAlgebra.single (gsDescentConeElem σ) 1`. -/
theorem gsBasisMonomial_eq_single (k : Type*) [CommRing k] {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    gsBasisMonomial k σ = AddMonoidAlgebra.single (gsDescentConeElem σ) (1 : k) := by rfl

/-- For the identity permutation, `gsBasisMonomial k 1 = 1`. -/
@[simp, grind =]
theorem gsBasisMonomial_one (k : Type*) [CommRing k] (d : ℕ) :
    gsBasisMonomial k (1 : Equiv.Perm (Fin d)) = 1 := by
  rw [gsBasisMonomial_eq_single, gsDescentConeElem_one]; rfl

/-- The Garsia–Stanton basis monomial `gsBasisMonomial k σ` is bihomogeneous of bidegree
$(\mathrm{desc}(\sigma), \mathrm{maj}(\sigma))$ for the symmetric bigrading `onesWeight d`. -/
theorem gsBasisMonomial_mem_polytopeBigrading (k : Type*) [CommRing k] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) :
    gsBasisMonomial k σ ∈
      polytopeBigrading k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
        (onesWeight d) (σ.descentCount, (σ.majorIndex : ℤ)) := by
  have hdot : intDot (gsDescentConeElem σ).1.2 (onesWeight d) = (σ.majorIndex : ℤ) := by
    rw [intDot_onesWeight]; simp_rw [gsDescentConeElem_snd]
    rw [← Nat.cast_sum, sum_descentWeight_eq_majorIndex]
  rw [gsBasisMonomial_def, ← hdot, ← gsDescentConeElem_fst σ]
  exact coneMonomial_mem_polytopeBigrading k (unitHypercube d) (unitHypercube_nonempty d)
    (convex_unitHypercube d) (onesWeight d) _ _ _

/-- The $k$-algebra homomorphism $k[X_0, \dots, X_d] \to R_{C_d}$ sending $X_m \mapsto [y_m]$. -/
noncomputable def symmCubeParamHom (k : Type*) [CommRing k] (d : ℕ) :
    MvPolynomial (Fin (d + 1)) k →ₐ[k]
      PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) :=
  MvPolynomial.aeval (symmCubeImage k d)

/-- Definitional unfolding of `symmCubeParamHom`. -/
theorem symmCubeParamHom_def (k : Type*) [CommRing k] (d : ℕ) :
    symmCubeParamHom k d = MvPolynomial.aeval (symmCubeImage k d) := by rfl

/-- Evaluation of `symmCubeParamHom` on a generator `MvPolynomial.X m`. -/
@[simp, grind =]
theorem symmCubeParamHom_X (k : Type*) [CommRing k] (d : ℕ) (m : Fin (d + 1)) :
    symmCubeParamHom k d (MvPolynomial.X m) = symmCubeImage k d m := by
  rw [symmCubeParamHom_def, MvPolynomial.aeval_X]

/-- Evaluation of `symmCubeParamHom` on a monomial `MvPolynomial.monomial c a`. -/
theorem symmCubeParamHom_monomial (k : Type*) [CommRing k] (d : ℕ)
    (c : Fin (d + 1) →₀ ℕ) (a : k) :
    symmCubeParamHom k d (MvPolynomial.monomial c a) =
      a • ∏ m : Fin (d + 1), symmCubeImage k d m ^ c m := by
  rw [symmCubeParamHom_def, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod_fintype]
  exact fun _ ↦ pow_zero _

/-- The $k$-linear map $(S_d \to k[X_0, \dots, X_d]) \to R_{C_d}$ sending
$f \mapsto \sum_{\sigma \in S_d} \mathrm{symmCubeParamHom}(f(\sigma)) \cdot
\mathrm{gsBasisMonomial}(\sigma)$. -/
noncomputable def cubeFreeModuleMap (k : Type*) [CommRing k] (d : ℕ) :
    (Equiv.Perm (Fin d) → MvPolynomial (Fin (d + 1)) k) →ₗ[k]
      PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) where
  toFun f := ∑ σ : Equiv.Perm (Fin d), symmCubeParamHom k d (f σ) * gsBasisMonomial k σ
  map_add' f g := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply]

/-- Definitional unfolding of `cubeFreeModuleMap`. -/
theorem cubeFreeModuleMap_def (k : Type*) [CommRing k] (d : ℕ) :
    (cubeFreeModuleMap k d :
        (Equiv.Perm (Fin d) → MvPolynomial (Fin (d + 1)) k) →
          PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)) =
      fun f ↦ ∑ σ : Equiv.Perm (Fin d), symmCubeParamHom k d (f σ) * gsBasisMonomial k σ := by
  rfl

/-- Pointwise evaluation of `cubeFreeModuleMap`. -/
@[simp, grind =]
theorem cubeFreeModuleMap_apply (k : Type*) [CommRing k] (d : ℕ)
    (f : Equiv.Perm (Fin d) → MvPolynomial (Fin (d + 1)) k) :
    cubeFreeModuleMap k d f =
      ∑ σ : Equiv.Perm (Fin d), symmCubeParamHom k d (f σ) * gsBasisMonomial k σ := by rfl

/-- `cubeFreeModuleMap` is $k[X_0, \dots, X_d]$-linear for scalar multiplication via
`symmCubeParamHom`. -/
theorem cubeFreeModuleMap_smul_poly (k : Type*) [CommRing k] (d : ℕ)
    (p : MvPolynomial (Fin (d + 1)) k) (f : Equiv.Perm (Fin d) → MvPolynomial (Fin (d + 1)) k) :
    cubeFreeModuleMap k d (p • f) = symmCubeParamHom k d p * cubeFreeModuleMap k d f := by
  simp only [cubeFreeModuleMap_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
    Finset.mul_sum]

/-- Evaluation of `cubeFreeModuleMap` on a single-coordinate function `Pi.single σ p`. -/
@[grind =]
theorem cubeFreeModuleMap_single (k : Type*) [CommRing k] (d : ℕ) (σ : Equiv.Perm (Fin d))
    (p : MvPolynomial (Fin (d + 1)) k) :
    cubeFreeModuleMap k d (Pi.single σ p) =
      symmCubeParamHom k d p * gsBasisMonomial k σ := by
  classical
  rw [cubeFreeModuleMap_apply, Finset.sum_eq_single σ]
  · simp
  · intro τ _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ σ)).elim

end GarsiaStantonModule

/-! ### 2. Unitriangularity and Bijectivity of `cubeFreeModuleMap` -/

section Unitriangularity

private def permPrefixSet {d : ℕ} (σ : Equiv.Perm (Fin d)) (m : Fin (d + 1)) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ (σ.symm i : ℕ) < (m : ℕ)

private lemma mem_permPrefixSet {d : ℕ} (σ : Equiv.Perm (Fin d)) (m : Fin (d + 1)) (i : Fin d) :
    i ∈ permPrefixSet σ m ↔ (σ.symm i : ℕ) < (m : ℕ) := by simp [permPrefixSet]

private lemma card_permPrefixSet {d : ℕ} (σ : Equiv.Perm (Fin d)) (m : Fin (d + 1)) :
    (permPrefixSet σ m).card = (m : ℕ) := by
  have hsum := sum_permPrefixVec σ m
  have heq : ∑ i : Fin d, permPrefixVec σ m i = (permPrefixSet σ m).card := by
    rw [permPrefixSet, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ ↦ permPrefixVec_apply σ m i
  omega

private lemma permPrefixVec_eq_ite_mem {d : ℕ} (σ : Equiv.Perm (Fin d)) (m : Fin (d + 1))
    (i : Fin d) :
    permPrefixVec σ m i = if i ∈ permPrefixSet σ m then 1 else 0 := by
  simp [permPrefixVec_apply, mem_permPrefixSet]

private lemma card_inter_permPrefixSet {d : ℕ} (σ : Equiv.Perm (Fin d)) (m₁ m₂ : Fin (d + 1)) :
    (permPrefixSet σ m₁ ∩ permPrefixSet σ m₂).card = min (m₁ : ℕ) (m₂ : ℕ) := by
  rcases le_total (m₁ : ℕ) (m₂ : ℕ) with h | h
  · have hsub : permPrefixSet σ m₁ ⊆ permPrefixSet σ m₂ := fun i hi ↦ by
      rw [mem_permPrefixSet] at hi ⊢; omega
    rw [Finset.inter_eq_left.mpr hsub, card_permPrefixSet, Nat.min_eq_left h]
  · have hsub : permPrefixSet σ m₂ ⊆ permPrefixSet σ m₁ := fun i hi ↦ by
      rw [mem_permPrefixSet] at hi ⊢; omega
    rw [Finset.inter_eq_right.mpr hsub, card_permPrefixSet, Nat.min_eq_right h]

private lemma sum_sdiff_add_sum_inter {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℕ) :
    ∑ x ∈ A \ B, f x + ∑ x ∈ A ∩ B, f x = ∑ x ∈ A, f x := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]

private lemma perm_lt_of_descentWeight_eq {d : ℕ} (σ : Equiv.Perm (Fin d)) {j₁ j₂ : Fin d}
    (hlt : j₁ < j₂) (heq : descentWeight σ (σ j₁) = descentWeight σ (σ j₂)) :
    σ j₁ < σ j₂ := by
  cases d with
  | zero => exact Fin.elim0 j₁
  | succ d =>
    induction j₂ using Fin.induction with
    | zero => exact (Nat.not_lt_zero _ hlt).elim
    | succ j ih =>
      have hle : j₁ ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt
      have h1 : descentWeight σ (σ j.succ) ≤ descentWeight σ (σ j.castSucc) :=
        descentWeight_antitone σ Fin.castSucc_lt_succ.le
      have h2 := descentWeight_antitone σ hle
      have hnotdes : j.castSucc ∉ σ.descentSet := fun hdes ↦ by
        have hstep := descentWeight_castSucc σ j
        rw [ite_eq_left_iff.mpr fun h ↦ (h hdes).elim] at hstep; omega
      have hstep_lt : σ j.castSucc < σ j.succ :=
        lt_of_le_of_ne (not_lt.mp fun h ↦ hnotdes ((σ.castSucc_mem_descentSet_iff j).mpr h))
          fun h ↦ Fin.castSucc_lt_succ.ne (σ.injective h)
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact hstep_lt
      · exact (ih hlt' (by omega)).trans hstep_lt

private lemma permPrefixSet_sum_spec {d : ℕ} (σ : Equiv.Perm (Fin d)) (m : Fin (d + 1))
    (T : Finset (Fin d)) (hT : T.card = (m : ℕ)) :
    (∑ i ∈ T, descentWeight σ i ≤ ∑ i ∈ permPrefixSet σ m, descentWeight σ i) ∧
      (∑ i ∈ T, descentWeight σ i = ∑ i ∈ permPrefixSet σ m, descentWeight σ i →
        T ≠ permPrefixSet σ m → ∑ i ∈ permPrefixSet σ m, (i : ℕ) < ∑ i ∈ T, (i : ℕ)) := by
  classical
  set S := permPrefixSet σ m
  have hScard : S.card = T.card := (card_permPrefixSet σ m).trans hT.symm
  have hdiff_card : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2; omega
  by_cases hST : S \ T = ∅
  · have heq := Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hST) hScard.ge
    exact ⟨by rw [heq], fun _ hne ↦ (hne heq.symm).elim⟩
  · have hST_ne : (S \ T).Nonempty := Finset.nonempty_iff_ne_empty.mpr hST
    have ⟨i₀, hi₀⟩ := hST_ne
    have hmpos : 0 < (m : ℕ) := by
      have := (mem_permPrefixSet σ m i₀).mp (Finset.mem_sdiff.mp hi₀).1; omega
    let k : Fin d := ⟨(m : ℕ) - 1, by omega⟩; let w₀ : ℕ := descentWeight σ (σ k)
    have hge : ∀ i ∈ S \ T, w₀ ≤ descentWeight σ i := fun i hi ↦ by
      have hiS := (mem_permPrefixSet σ m i).mp (Finset.mem_sdiff.mp hi).1
      simpa [w₀] using descentWeight_antitone σ (Fin.le_def.mpr (by dsimp [k]; omega))
    have hle : ∀ j ∈ T \ S, descentWeight σ j ≤ w₀ := fun j hj ↦ by
      have hjS : ¬ (σ.symm j : ℕ) < (m : ℕ) := fun h ↦
        (Finset.mem_sdiff.mp hj).2 ((mem_permPrefixSet σ m j).mpr h)
      simpa [w₀] using descentWeight_antitone σ (Fin.le_def.mpr (by dsimp [k]; omega))
    have hsum_T_le : ∑ j ∈ T \ S, descentWeight σ j ≤ (T \ S).card * w₀ := by
      simpa using Finset.sum_le_sum hle
    have hsum_S_ge : (S \ T).card * w₀ ≤ ∑ i ∈ S \ T, descentWeight σ i := by
      simpa using Finset.sum_le_sum hge
    have hTsplit := sum_sdiff_add_sum_inter T S (descentWeight σ)
    have hSsplit := sum_sdiff_add_sum_inter S T (descentWeight σ)
    rw [Finset.inter_comm] at hTsplit
    refine ⟨by rw [hdiff_card] at hsum_S_ge; omega, fun hmain_eq _ ↦ ?_⟩
    have hS_const : ∀ i ∈ S \ T, descentWeight σ i = w₀ := fun i hi ↦
      ((Finset.sum_eq_sum_iff_of_le hge).mp
        (by simp only [Finset.sum_const, smul_eq_mul]; rw [hdiff_card] at hsum_S_ge ⊢; omega)
        i hi).symm
    have hT_const : ∀ j ∈ T \ S, descentWeight σ j = w₀ := fun j hj ↦
      (Finset.sum_eq_sum_iff_of_le hle).mp
        (by simp only [Finset.sum_const, smul_eq_mul]; rw [hdiff_card] at hsum_S_ge; omega) j hj
    let M : Fin d := (S \ T).max' hST_ne
    have hM_mem : M ∈ S \ T := Finset.max'_mem (S \ T) hST_ne
    have hM_lt_T : ∀ j ∈ T \ S, (M : ℕ) + 1 ≤ (j : ℕ) := fun j hj ↦ by
      have hMS := (mem_permPrefixSet σ m M).mp (Finset.mem_sdiff.mp hM_mem).1
      have hjS : ¬ (σ.symm j : ℕ) < (m : ℕ) := fun h ↦
        (Finset.mem_sdiff.mp hj).2 ((mem_permPrefixSet σ m j).mpr h)
      have hw_eq : descentWeight σ (σ (σ.symm M)) = descentWeight σ (σ (σ.symm j)) := by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hS_const M hM_mem, hT_const j hj]
      have hlt := perm_lt_of_descentWeight_eq σ (Fin.lt_def.mpr (by omega)) hw_eq
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hlt; exact Fin.lt_def.mp hlt
    have hlt_diff : ∑ i ∈ S \ T, (i : ℕ) < ∑ j ∈ T \ S, (j : ℕ) := by
      calc ∑ i ∈ S \ T, (i : ℕ)
          ≤ ∑ _i ∈ S \ T, (M : ℕ) := Finset.sum_le_sum fun i hi ↦
            Fin.le_def.mp (Finset.le_max' (S \ T) i hi)
        _ = (S \ T).card * (M : ℕ) := by simp
        _ < (S \ T).card * ((M : ℕ) + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Finset.card_pos.mpr hST_ne)
        _ = (T \ S).card * ((M : ℕ) + 1) := by rw [hdiff_card]
        _ = ∑ _j ∈ T \ S, ((M : ℕ) + 1) := by simp
        _ ≤ ∑ j ∈ T \ S, (j : ℕ) := Finset.sum_le_sum hM_lt_T
    have hSval := sum_sdiff_add_sum_inter S T (fun i : Fin d ↦ (i : ℕ))
    have hTval := sum_sdiff_add_sum_inter T S (fun i : Fin d ↦ (i : ℕ))
    rw [Finset.inter_comm] at hTval; omega

private def setConeElem {d : ℕ} (T : Finset (Fin d)) : CubeCone d :=
  (cubeConeMonoidEquiv d).symm ⟨(1, fun i ↦ if i ∈ T then 1 else 0), fun i ↦ by
    dsimp only; split_ifs <;> omega⟩

private lemma setConeElem_fst {d : ℕ} (T : Finset (Fin d)) : (setConeElem T).1.1 = 1 := by
  rw [setConeElem, cubeConeMonoidEquiv_symm_apply]

private lemma setConeElem_snd {d : ℕ} (T : Finset (Fin d)) (i : Fin d) :
    (setConeElem T).1.2 i = ((if i ∈ T then 1 else 0 : ℕ) : ℤ) := by
  rw [setConeElem, cubeConeMonoidEquiv_symm_apply]

private lemma symmCubeImage_eq_sum_setConeElem (k : Type*) [CommRing k] (d : ℕ)
    (m : Fin (d + 1)) :
    symmCubeImage k d m =
      ∑ T : {T : Finset (Fin d) // T.card = (m : ℕ)},
        AddMonoidAlgebra.single (setConeElem T.1) (1 : k) := by
  classical
  rw [symmCubeImage_def, symmCubeForm_def, map_sum]
  let e : Finset (Fin d) ≃ LatticePolytope.latticeSet (unitHypercube d) 1 :=
    { toFun := fun T ↦ ⟨fun i ↦ if i ∈ T then 1 else 0, by
        rw [latticeSet_unitHypercube_one]; intro i; dsimp only; split_ifs <;> simp⟩
      invFun := fun v ↦ Finset.univ.filter fun i : Fin d ↦ v.1 i = 1
      left_inv := fun T ↦ by ext i; simp
      right_inv := fun v ↦ by
        apply Subtype.ext; funext i
        rcases (Set.ext_iff.mp (latticeSet_unitHypercube_one d) v.1).mp v.2 i with h | h <;>
          simp [h] }
  have hdot : ∀ T : Finset (Fin d), intDot (e T).1 (onesWeight d) = (T.card : ℤ) := fun T ↦ by
    rw [intDot_onesWeight]; simp [e]
  refine Finset.sum_bij (fun v hv ↦ ⟨e.symm v, by
      have hd := hdot (e.symm v); rw [e.apply_symm_apply v, (Finset.mem_filter.mp hv).2] at hd
      exact Int.ofNat.inj hd.symm⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun v₁ _ v₂ _ h ↦ e.symm.injective (congrArg Subtype.val h))
    (fun T _ ↦ ⟨e T.1, Finset.mem_filter.mpr ⟨mem_unitHypercubeOneFinset _, by rw [hdot, T.2]⟩,
      Subtype.ext (e.symm_apply_apply T.1)⟩)
    (fun v _ ↦ ?_)
  rw [polytopeEvalHom_X, coneMonomial_def]; congr 1
  apply Subtype.ext; apply Prod.ext
  · exact (setConeElem_fst _).symm
  · funext i; rw [setConeElem_snd]
    change v.1 i = ((if i ∈ e.symm v then 1 else 0 : ℕ) : ℤ)
    have hv := congrFun (congrArg Subtype.val (e.apply_symm_apply v)) i
    dsimp [e] at hv ⊢; rw [← hv]; split_ifs <;> rfl

private abbrev GSIdx {d : ℕ} (c : Fin (d + 1) →₀ ℕ) := (m : Fin (d + 1)) × Fin (c m)

private abbrev GSChoice {d : ℕ} (c : Fin (d + 1) →₀ ℕ) :=
  ∀ e : GSIdx c, {T : Finset (Fin d) // T.card = (e.1 : ℕ)}

private def gsChoiceConeElem {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ)
    (τ : GSChoice c) : CubeCone d :=
  gsDescentConeElem σ + ∑ e : GSIdx c, setConeElem (τ e).1

private def gsCanonicalChoice {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ) :
    GSChoice c :=
  fun e ↦ ⟨permPrefixSet σ e.1, card_permPrefixSet σ e.1⟩

private def gsConeTarget {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ) : CubeCone d :=
  (cubeConeMonoidEquiv d).symm (cubeConeGarsiaStantonEquiv d (σ, c))

private lemma gsChoiceConeElem_fst {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ)
    (τ : GSChoice c) :
    (gsChoiceConeElem σ c τ).1.1 = σ.descentCount + ∑ m : Fin (d + 1), c m := by
  have hval : ∀ s : Finset (GSIdx c), (∑ e ∈ s, setConeElem (τ e).1).1.1 = s.card := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      change (setConeElem (τ a).1).1.1 + (∑ e ∈ s, setConeElem (τ e).1).1.1 = s.card + 1
      rw [setConeElem_fst, ih]; omega
  change (gsDescentConeElem σ).1.1 + (∑ e : GSIdx c, setConeElem (τ e).1).1.1 = _
  rw [gsDescentConeElem_fst, hval Finset.univ, Finset.card_univ, Fintype.card_sigma]; simp

private lemma gsChoiceConeElem_snd {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ)
    (τ : GSChoice c) (i : Fin d) :
    (cubeConeMonoidEquiv d (gsChoiceConeElem σ c τ)).1.2 i =
      descentWeight σ i + ∑ e : GSIdx c, if i ∈ (τ e).1 then 1 else 0 := by
  have hval : ∀ s : Finset (GSIdx c),
      (∑ e ∈ s, setConeElem (τ e).1).1.2 i =
        ∑ e ∈ s, ((if i ∈ (τ e).1 then 1 else 0 : ℕ) : ℤ) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (setConeElem (τ a).1).1.2 i + (∑ e ∈ s, setConeElem (τ e).1).1.2 i = _
      rw [setConeElem_snd, ih]
  rw [cubeConeMonoidEquiv_apply]
  change ((gsDescentConeElem σ).1.2 i + (∑ e : GSIdx c, setConeElem (τ e).1).1.2 i).toNat = _
  rw [gsDescentConeElem_snd, hval Finset.univ, ← Nat.cast_sum, ← Nat.cast_add, Int.toNat_natCast]

private lemma gsCanonicalChoice_val {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ)
    (e : GSIdx c) : (gsCanonicalChoice σ c e).1 = permPrefixSet σ e.1 := rfl

private lemma gsChoiceConeElem_canonical {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ) :
    gsChoiceConeElem σ c (gsCanonicalChoice σ c) = gsConeTarget σ c := by
  apply (cubeConeMonoidEquiv d).injective; apply Subtype.ext
  rw [gsConeTarget, (cubeConeMonoidEquiv d).apply_symm_apply]
  apply Prod.ext
  · rw [cubeConeMonoidEquiv_apply, gsChoiceConeElem_fst, cubeConeGarsiaStantonEquiv_apply_fst]
  · funext i
    rw [gsChoiceConeElem_snd, cubeConeGarsiaStantonEquiv_apply_snd]; congr 1
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hconst : (∑ y : Fin (c m), if i ∈ (gsCanonicalChoice σ c ⟨m, y⟩).1 then 1 else 0) =
        ∑ _y : Fin (c m), permPrefixVec σ m i :=
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [gsCanonicalChoice_val, permPrefixVec_eq_ite_mem]
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma prod_symmCubeImage_mul_gsBasisMonomial (k : Type*) [CommRing k] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ) :
    (∏ m : Fin (d + 1), symmCubeImage k d m ^ c m) * gsBasisMonomial k σ =
      ∑ τ : GSChoice c, AddMonoidAlgebra.single (gsChoiceConeElem σ c τ) (1 : k) := by
  have hprod : (∏ m : Fin (d + 1), symmCubeImage k d m ^ c m) =
      ∏ e : GSIdx c, symmCubeImage k d e.1 := by
    rw [Fintype.prod_sigma]; exact Finset.prod_congr rfl fun m _ ↦ by simp
  rw [hprod]; simp_rw [symmCubeImage_eq_sum_setConeElem k d]
  rw [Fintype.prod_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hsingle : ∀ s : Finset (GSIdx c),
      ∏ e ∈ s, AddMonoidAlgebra.single (setConeElem (τ e).1) (1 : k) =
        AddMonoidAlgebra.single (∑ e ∈ s, setConeElem (τ e).1) (1 : k) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single,
        one_mul]
  rw [hsingle Finset.univ, gsBasisMonomial_eq_single, AddMonoidAlgebra.single_mul_single, one_mul,
    add_comm]; rfl

private def coneOrderKey {d : ℕ} (m : CubeCone d) : Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (m.1.1, toLex (∑ i : Fin d, (cubeConeMonoidEquiv d m).1.2 i ^ 2,
    m.1.1 * (∑ i : Fin d, (i : ℕ)) - ∑ i : Fin d, (i : ℕ) * (cubeConeMonoidEquiv d m).1.2 i))

private lemma sum_idx_mul_le {d : ℕ} (m : CubeCone d) :
    ∑ i : Fin d, (i : ℕ) * (cubeConeMonoidEquiv d m).1.2 i ≤ m.1.1 * ∑ i : Fin d, (i : ℕ) := by
  have hle : ∀ i : Fin d, (cubeConeMonoidEquiv d m).1.2 i ≤ m.1.1 := fun i ↦ by
    simpa [cubeConeMonoidEquiv_apply] using (cubeConeMonoidEquiv d m).2 i
  calc ∑ i : Fin d, (i : ℕ) * (cubeConeMonoidEquiv d m).1.2 i
      ≤ ∑ i : Fin d, (i : ℕ) * m.1.1 := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hle i)
    _ = m.1.1 * ∑ i : Fin d, (i : ℕ) := by rw [← Finset.sum_mul, mul_comm]

private lemma coneOrderKey_lt_of_fst_eq {d : ℕ} {m₁ m₂ : CubeCone d} (hr : m₁.1.1 = m₂.1.1)
    (hcmp : ∑ i : Fin d, (cubeConeMonoidEquiv d m₁).1.2 i ^ 2 <
        ∑ i : Fin d, (cubeConeMonoidEquiv d m₂).1.2 i ^ 2 ∨
      (∑ i : Fin d, (cubeConeMonoidEquiv d m₁).1.2 i ^ 2 =
          ∑ i : Fin d, (cubeConeMonoidEquiv d m₂).1.2 i ^ 2 ∧
        ∑ i : Fin d, (i : ℕ) * (cubeConeMonoidEquiv d m₂).1.2 i <
          ∑ i : Fin d, (i : ℕ) * (cubeConeMonoidEquiv d m₁).1.2 i)) :
    coneOrderKey m₁ < coneOrderKey m₂ := by
  have hle₁ := sum_idx_mul_le m₁
  have hle₂ := sum_idx_mul_le m₂
  rw [coneOrderKey, coneOrderKey, Prod.Lex.toLex_lt_toLex]
  right; refine ⟨hr, ?_⟩
  rw [Prod.Lex.toLex_lt_toLex]
  rcases hcmp with hlt | ⟨heq, hidx⟩
  · exact Or.inl hlt
  · right; exact ⟨heq, by rw [hr] at hle₁ ⊢; omega⟩

private lemma sum_sq_expand {d : ℕ} {ι : Type*} [Fintype ι] (w : Fin d → ℕ)
    (T : ι → Finset (Fin d)) :
    ∑ i : Fin d, (w i + ∑ e : ι, if i ∈ T e then 1 else 0) ^ 2 =
      (∑ i : Fin d, w i ^ 2) + 2 * (∑ e : ι, ∑ i ∈ T e, w i) +
        ∑ e₁ : ι, ∑ e₂ : ι, (T e₁ ∩ T e₂).card := by
  classical
  have hterm : ∀ i : Fin d, (w i + ∑ e : ι, if i ∈ T e then 1 else 0) ^ 2 =
      w i ^ 2 + 2 * (w i * ∑ e : ι, if i ∈ T e then 1 else 0) +
        (∑ e : ι, if i ∈ T e then 1 else 0) ^ 2 := fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · congr 2
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ by simp [Finset.sum_ite_mem]
  · simp_rw [sq, Finset.sum_mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    rw [show (T e₁ ∩ T e₂).card = ∑ i : Fin d, if i ∈ T e₁ ∧ i ∈ T e₂ then 1 else 0 by
      rw [← Finset.card_filter]; congr 1; ext i; simp]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases h1 : i ∈ T e₁ <;> by_cases h2 : i ∈ T e₂ <;> simp [h1, h2]

private lemma sum_sq_gsChoiceConeElem {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ)
    (τ : GSChoice c) :
    ∑ i : Fin d, (cubeConeMonoidEquiv d (gsChoiceConeElem σ c τ)).1.2 i ^ 2 =
      (∑ i : Fin d, descentWeight σ i ^ 2) +
        2 * (∑ e : GSIdx c, ∑ i ∈ (τ e).1, descentWeight σ i) +
        ∑ e₁ : GSIdx c, ∑ e₂ : GSIdx c, ((τ e₁).1 ∩ (τ e₂).1).card := by
  simp_rw [gsChoiceConeElem_snd]; exact sum_sq_expand (descentWeight σ) (fun e ↦ (τ e).1)

private lemma coneOrderKey_gsChoice_lt {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ)
    (τ : GSChoice c) (hne : τ ≠ gsCanonicalChoice σ c) :
    coneOrderKey (gsChoiceConeElem σ c τ) < coneOrderKey (gsConeTarget σ c) := by
  rw [← gsChoiceConeElem_canonical σ c]
  have hlin_le : ∀ e : GSIdx c,
      ∑ i ∈ (τ e).1, descentWeight σ i ≤ ∑ i ∈ permPrefixSet σ e.1, descentWeight σ i :=
    fun e ↦ (permPrefixSet_sum_spec σ e.1 (τ e).1 (τ e).2).1
  have hinter_le : ∀ e₁ e₂ : GSIdx c,
      ((τ e₁).1 ∩ (τ e₂).1).card ≤ (permPrefixSet σ e₁.1 ∩ permPrefixSet σ e₂.1).card :=
    fun e₁ e₂ ↦ by
      rw [card_inter_permPrefixSet]
      exact le_min ((Finset.card_le_card Finset.inter_subset_left).trans_eq (τ e₁).2)
        ((Finset.card_le_card Finset.inter_subset_right).trans_eq (τ e₂).2)
  have hsq' := sum_sq_gsChoiceConeElem σ c τ
  have hsq := sum_sq_gsChoiceConeElem σ c (gsCanonicalChoice σ c)
  simp_rw [gsCanonicalChoice_val] at hsq
  have hsum1 : ∑ e : GSIdx c, ∑ i ∈ (τ e).1, descentWeight σ i ≤
      ∑ e : GSIdx c, ∑ i ∈ permPrefixSet σ e.1, descentWeight σ i :=
    Finset.sum_le_sum fun e _ ↦ hlin_le e
  have hsum2 : ∑ e₁ : GSIdx c, ∑ e₂ : GSIdx c, ((τ e₁).1 ∩ (τ e₂).1).card ≤
      ∑ e₁ : GSIdx c, ∑ e₂ : GSIdx c, (permPrefixSet σ e₁.1 ∩ permPrefixSet σ e₂.1).card :=
    Finset.sum_le_sum fun e₁ _ ↦ Finset.sum_le_sum fun e₂ _ ↦ hinter_le e₁ e₂
  refine coneOrderKey_lt_of_fst_eq (by rw [gsChoiceConeElem_fst, gsChoiceConeElem_fst]) ?_
  rcases lt_or_eq_of_le (show ∑ i : Fin d,
        (cubeConeMonoidEquiv d (gsChoiceConeElem σ c τ)).1.2 i ^ 2 ≤
      ∑ i : Fin d, (cubeConeMonoidEquiv d
        (gsChoiceConeElem σ c (gsCanonicalChoice σ c))).1.2 i ^ 2 by omega) with hlt | hsq_eq
  · exact Or.inl hlt
  · right; refine ⟨hsq_eq, ?_⟩
    have hlin_eq : ∀ e : GSIdx c,
        ∑ i ∈ (τ e).1, descentWeight σ i = ∑ i ∈ permPrefixSet σ e.1, descentWeight σ i :=
      fun e ↦ (Finset.sum_eq_sum_iff_of_le fun e' _ ↦ hlin_le e').mp
        (by omega) e (Finset.mem_univ e)
    obtain ⟨e₀, he₀⟩ : ∃ e : GSIdx c, (τ e).1 ≠ permPrefixSet σ e.1 := by
      by_contra hall; push Not at hall; exact hne (funext fun e ↦ Subtype.ext (hall e))
    have hval_sum_lt : ∑ e : GSIdx c, ∑ i ∈ permPrefixSet σ e.1, (i : ℕ) <
        ∑ e : GSIdx c, ∑ i ∈ (τ e).1, (i : ℕ) :=
      Finset.sum_lt_sum (fun e _ ↦ by
          by_cases h : (τ e).1 = permPrefixSet σ e.1
          · rw [h]
          · exact ((permPrefixSet_sum_spec σ e.1 (τ e).1 (τ e).2).2 (hlin_eq e) h).le)
        ⟨e₀, Finset.mem_univ e₀, (permPrefixSet_sum_spec σ e₀.1 (τ e₀).1 (τ e₀).2).2
          (hlin_eq e₀) he₀⟩
    have hlin_exp : ∀ τ' : GSChoice c,
        ∑ i : Fin d, (i : ℕ) * (cubeConeMonoidEquiv d (gsChoiceConeElem σ c τ')).1.2 i =
          (∑ i : Fin d, (i : ℕ) * descentWeight σ i) + ∑ e : GSIdx c, ∑ i ∈ (τ' e).1, (i : ℕ) := by
      intro τ'
      simp_rw [gsChoiceConeElem_snd, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [Finset.sum_ite_mem]
    rw [hlin_exp τ, hlin_exp (gsCanonicalChoice σ c)]
    simp_rw [gsCanonicalChoice_val]
    exact Nat.add_lt_add_left hval_sum_lt _

private lemma coeff_prod_symmCubeImage_mul_gsBasisMonomial_self (k : Type*) [CommRing k] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ) :
    ((∏ m : Fin (d + 1), symmCubeImage k d m ^ c m) * gsBasisMonomial k σ).coeff
        (gsConeTarget σ c) = 1 := by
  classical
  rw [prod_symmCubeImage_mul_gsBasisMonomial, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    Finset.sum_eq_single (gsCanonicalChoice σ c)]
  · rw [gsChoiceConeElem_canonical]; simp
  · intro τ _ hne
    have hne_cone : gsChoiceConeElem σ c τ ≠ gsConeTarget σ c := fun h ↦
      (coneOrderKey_gsChoice_lt σ c τ hne).ne (congrArg coneOrderKey h)
    simp [AddMonoidAlgebra.coeff_single, hne_cone]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma coeff_prod_symmCubeImage_mul_gsBasisMonomial_eq_zero_of_ne_target (k : Type*)
    [CommRing k] {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ) (q : CubeCone d)
    (hle : coneOrderKey (gsConeTarget σ c) ≤ coneOrderKey q) (hne : gsConeTarget σ c ≠ q) :
    ((∏ m : Fin (d + 1), symmCubeImage k d m ^ c m) * gsBasisMonomial k σ).coeff q = 0 := by
  classical
  rw [prod_symmCubeImage_mul_gsBasisMonomial, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  have hne_cone : gsChoiceConeElem σ c τ ≠ q := by
    by_cases h : τ = gsCanonicalChoice σ c
    · subst h; rwa [gsChoiceConeElem_canonical]
    · intro heq
      exact (lt_of_lt_of_le (coneOrderKey_gsChoice_lt σ c τ h) hle).ne (congrArg coneOrderKey heq)
  simp [AddMonoidAlgebra.coeff_single, hne_cone]

private lemma gsConeTarget_injective {d : ℕ} :
    Function.Injective (fun p : Equiv.Perm (Fin d) × (Fin (d + 1) →₀ ℕ) ↦
      gsConeTarget p.1 p.2) := by
  rintro ⟨σ₁, c₁⟩ ⟨σ₂, c₂⟩ h
  rcases Prod.mk.inj ((cubeConeGarsiaStantonEquiv d).injective
    ((cubeConeMonoidEquiv d).symm.injective h)) with ⟨rfl, hc⟩
  exact Prod.ext rfl (DFunLike.coe_injective hc)

private lemma cubeFreeModuleMap_expand (k : Type*) [CommRing k] (d : ℕ)
    (f : Equiv.Perm (Fin d) → MvPolynomial (Fin (d + 1)) k) :
    cubeFreeModuleMap k d f =
      ∑ σ : Equiv.Perm (Fin d), ∑ c ∈ (f σ).support,
        (f σ).coeff c • ((∏ m : Fin (d + 1), symmCubeImage k d m ^ c m) * gsBasisMonomial k σ) := by
  rw [cubeFreeModuleMap_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  conv_lhs => rw [(f σ).as_sum]
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [symmCubeParamHom_monomial, smul_mul_assoc]

/-- `cubeFreeModuleMap k d` is injective over any commutative ring $k$. -/
theorem cubeFreeModuleMap_injective (k : Type*) [CommRing k] (d : ℕ) :
    Function.Injective (cubeFreeModuleMap k d) := by
  classical
  rw [injective_iff_map_eq_zero]; intro f hf; by_contra hne
  obtain ⟨σ, hσ⟩ : ∃ σ, f σ ≠ 0 := Function.ne_iff.mp hne
  obtain ⟨c, hc⟩ := MvPolynomial.support_nonempty.mpr hσ
  let S : Finset (Equiv.Perm (Fin d) × (Fin (d + 1) →₀ ℕ)) :=
    Finset.univ.biUnion fun τ ↦ (f τ).support.image fun e ↦ (τ, e)
  have hmemS : ∀ τ e, e ∈ (f τ).support → (τ, e) ∈ S := fun τ e he ↦
    Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
  obtain ⟨⟨σ₀, c₀⟩, hmem₀, hmax⟩ :=
    S.exists_max_image (fun p ↦ coneOrderKey (gsConeTarget p.1 p.2)) ⟨(σ, c), hmemS σ c hc⟩
  have hc₀_supp : c₀ ∈ (f σ₀).support := by
    rcases Finset.mem_biUnion.mp hmem₀ with ⟨τ, _, himg⟩
    rcases Finset.mem_image.mp himg with ⟨e, he, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact he
  have hcoeff := congrArg (fun x ↦ x.coeff (gsConeTarget σ₀ c₀)) hf
  rw [cubeFreeModuleMap_expand, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    AddMonoidAlgebra.coeff_zero] at hcoeff
  have hsum_eq :
      ∑ τ : Equiv.Perm (Fin d),
        (∑ e ∈ (f τ).support, (f τ).coeff e •
          ((∏ m : Fin (d + 1), symmCubeImage k d m ^ e m) * gsBasisMonomial k τ)).coeff
          (gsConeTarget σ₀ c₀) = (f σ₀).coeff c₀ := by
    rw [Finset.sum_eq_single σ₀]
    · rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single c₀]
      · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          coeff_prod_symmCubeImage_mul_gsBasisMonomial_self, smul_eq_mul, mul_one]
      · intro e he hne_e
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          coeff_prod_symmCubeImage_mul_gsBasisMonomial_eq_zero_of_ne_target k σ₀ e _
            (hmax (σ₀, e) (hmemS σ₀ e he))
            (fun h ↦ hne_e (Prod.mk.inj (gsConeTarget_injective h)).2), smul_zero]
      · intro h; exact (h hc₀_supp).elim
    · intro τ _ hne_τ
      rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        coeff_prod_symmCubeImage_mul_gsBasisMonomial_eq_zero_of_ne_target k τ e _
          (hmax (τ, e) (hmemS τ e he))
          (fun h ↦ hne_τ (Prod.mk.inj (gsConeTarget_injective h)).1), smul_zero]
    · intro h; exact (h (Finset.mem_univ σ₀)).elim
  rw [hsum_eq] at hcoeff; exact MvPolynomial.mem_support_iff.mp hc₀_supp hcoeff

/-- `cubeFreeModuleMap k d` is surjective over any commutative ring $k$. -/
theorem cubeFreeModuleMap_surjective (k : Type*) [CommRing k] (d : ℕ) :
    Function.Surjective (cubeFreeModuleMap k d) := by
  classical
  have hsingle : ∀ m : CubeCone d,
      AddMonoidAlgebra.single m (1 : k) ∈ LinearMap.range (cubeFreeModuleMap k d) := by
    intro m
    induction hkey : coneOrderKey m using WellFoundedLT.induction generalizing m with
    | ind key ih =>
      subst hkey
      let pair := (cubeConeGarsiaStantonEquiv d).symm (cubeConeMonoidEquiv d m)
      let σ := pair.1; let c : Fin (d + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm pair.2
      have htarget : gsConeTarget σ c = m := by
        rw [gsConeTarget, show (c : Fin (d + 1) → ℕ) = pair.2 from funext fun j ↦ by simp [c]]
        change (cubeConeMonoidEquiv d).symm (cubeConeGarsiaStantonEquiv d
          ((cubeConeGarsiaStantonEquiv d).symm (cubeConeMonoidEquiv d m))) = m
        rw [(cubeConeGarsiaStantonEquiv d).apply_symm_apply,
          (cubeConeMonoidEquiv d).symm_apply_apply]
      have hlead : cubeFreeModuleMap k d (Pi.single σ (MvPolynomial.monomial c 1)) =
          AddMonoidAlgebra.single m (1 : k) +
            ∑ τ ∈ Finset.univ.erase (gsCanonicalChoice σ c),
              AddMonoidAlgebra.single (gsChoiceConeElem σ c τ) (1 : k) := by
        rw [cubeFreeModuleMap_single, symmCubeParamHom_monomial, one_smul,
          prod_symmCubeImage_mul_gsBasisMonomial,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (gsCanonicalChoice σ c)),
          gsChoiceConeElem_canonical, htarget]
      have htail := Submodule.sum_mem (LinearMap.range (cubeFreeModuleMap k d))
        (t := Finset.univ.erase (gsCanonicalChoice σ c)) fun τ hτ ↦
        ih _ (htarget ▸ coneOrderKey_gsChoice_lt σ c τ (Finset.mem_erase.mp hτ).1) _ rfl
      have hdiff := Submodule.sub_mem _ (LinearMap.mem_range_self (cubeFreeModuleMap k d)
        (Pi.single σ (MvPolynomial.monomial c 1))) htail
      rwa [hlead, add_sub_cancel_right] at hdiff
  intro x; change x ∈ LinearMap.range (cubeFreeModuleMap k d); rw [← x.sum_coeff_single]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [show AddMonoidAlgebra.single m (x.coeff m) = x.coeff m • AddMonoidAlgebra.single m (1 : k) by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ _ (hsingle m)

/-- `cubeFreeModuleMap k d` is bijective over any commutative ring $k$. -/
theorem cubeFreeModuleMap_bijective (k : Type*) [CommRing k] (d : ℕ) :
    Function.Bijective (cubeFreeModuleMap k d) :=
  ⟨cubeFreeModuleMap_injective k d, cubeFreeModuleMap_surjective k d⟩

/-- The $k$-linear isomorphism $(S_d \to k[X_0, \dots, X_d]) \simeq_k R_{C_d}$ exhibiting $R_{C_d}$
as a free module of rank $d!$ over the parameter polynomial subalgebra $k[y_0, \dots, y_d]$ with
Garsia–Stanton descent basis `gsBasisMonomial k σ`. -/
noncomputable def cubeFreeModuleEquiv (k : Type*) [CommRing k] (d : ℕ) :
    (Equiv.Perm (Fin d) → MvPolynomial (Fin (d + 1)) k) ≃ₗ[k]
      PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) :=
  LinearEquiv.ofBijective (cubeFreeModuleMap k d) (cubeFreeModuleMap_bijective k d)

/-- Definitional unfolding of `cubeFreeModuleEquiv`. -/
theorem cubeFreeModuleEquiv_def (k : Type*) [CommRing k] (d : ℕ) :
    (cubeFreeModuleEquiv k d).toLinearMap = cubeFreeModuleMap k d := by rfl

/-- Pointwise evaluation of `cubeFreeModuleEquiv`. -/
@[simp, grind =]
theorem cubeFreeModuleEquiv_apply (k : Type*) [CommRing k] (d : ℕ)
    (f : Equiv.Perm (Fin d) → MvPolynomial (Fin (d + 1)) k) :
    cubeFreeModuleEquiv k d f = cubeFreeModuleMap k d f := by rfl

/-- The parameter algebra homomorphism $k[X_0, \dots, X_d] \to R_{C_d}$, $X_m \mapsto [y_m]$, is
injective, so $[y_0], \dots, [y_d]$ generate a free polynomial subalgebra of $R_{C_d}$. -/
theorem symmCubeParamHom_injective (k : Type*) [CommRing k] (d : ℕ) :
    Function.Injective (symmCubeParamHom k d) := by
  intro p q hpq
  have hmap : cubeFreeModuleMap k d (Pi.single (1 : Equiv.Perm (Fin d)) p) =
      cubeFreeModuleMap k d (Pi.single (1 : Equiv.Perm (Fin d)) q) := by
    rw [cubeFreeModuleMap_single, cubeFreeModuleMap_single, hpq]
  simpa using congrFun (cubeFreeModuleMap_injective k d hmap) (1 : Equiv.Perm (Fin d))

end Unitriangularity

/-! ### 3. Cohen–Macaulayness of $R_{C_d}$ -/

section CohenMacaulay

/-- Over any field $k$, the hypercube toric coordinate ring $R_{C_d}$ is Cohen–Macaulay. -/
theorem isCohenMacaulay_polytopeRing_unitHypercube (k : Type*) [Field k] (d : ℕ) :
    TauCeti.Ring.IsCohenMacaulay
      (PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)) := by
  let R := MvPolynomial (Fin (d + 1)) k
  let S := CubeRing k d
  let _ : Algebra R S := (symmCubeParamHom k d).toRingHom.toAlgebra
  let e : (Equiv.Perm (Fin d) → R) ≃ₗ[R] S :=
    { toFun := cubeFreeModuleEquiv k d
      map_add' := (cubeFreeModuleEquiv k d).map_add
      map_smul' := fun r f ↦ by
        change cubeFreeModuleMap k d (r • f) = symmCubeParamHom k d r * cubeFreeModuleMap k d f
        exact cubeFreeModuleMap_smul_poly k d r f
      invFun := (cubeFreeModuleEquiv k d).symm
      left_inv := (cubeFreeModuleEquiv k d).left_inv
      right_inv := (cubeFreeModuleEquiv k d).right_inv }
  have _ : Module.Free R S := Module.Free.of_equiv e; have _ : Module.Flat R S := inferInstance
  have _ : Module.Finite R S := Module.Finite.equiv e; have _ : IsNoetherianRing R := inferInstance
  have _ : Algebra.FiniteType R S := inferInstance
  have _ : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have hk : TauCeti.Ring.IsCohenMacaulay k := TauCeti.Ring.IsCohenMacaulay.of_isRegularRing
  have _ : TauCeti.Ring.IsCohenMacaulay R :=
    TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr fun q _ ↦
      MvPolynomial.isCohenMacaulay_localization_atPrime
        (fun p _ ↦ hk.isCohenMacaulay_localization p) q
  refine TauCeti.Ring.IsCohenMacaulay.of_flat (R := R) (S := S) fun p hp ↦ ?_
  have _ : Module.Finite p.ResidueField (p.Fiber S) := inferInstance
  have _ : IsArtinian p.ResidueField (p.Fiber S) := inferInstance
  have _ : IsArtinianRing (p.Fiber S) := isArtinian_of_tower p.ResidueField inferInstance
  have _ : IsNoetherianRing (p.Fiber S) := inferInstance
  have _ : Ring.KrullDimLE 0 (p.Fiber S) := inferInstance
  exact TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero

end CohenMacaulay

/-! ### 4. Regular Sequence and Bigraded Eulerian Quotient Ring $T_{C_d}$ (Proposition 2.7) -/

section EulerianQuotientRing

private lemma isSMulRegular_mvPolynomial_X (k : Type*) [CommRing k] (n : ℕ) :
    IsSMulRegular (MvPolynomial (Fin (n + 1)) k)
      (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) k) := by
  intro p q hpq; ext e
  have h := congrArg (fun f : MvPolynomial (Fin (n + 1)) k ↦
    f.coeff (Finsupp.single (0 : Fin (n + 1)) 1 + e)) hpq
  simpa [smul_eq_mul, MvPolynomial.coeff_X_mul] using h

private lemma isRegular_mvPolynomial_X (k : Type*) [CommRing k] [Nontrivial k] :
    ∀ n : ℕ, RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) k)
      (List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))
  | 0 => by rw [List.ofFn_zero]; exact RingTheory.Sequence.IsRegular.nil _ _
  | n + 1 => by
    rw [List.ofFn_succ, RingTheory.Sequence.isRegular_cons_iff]
    refine ⟨isSMulRegular_mvPolynomial_X k n, ?_⟩
    let φ : MvPolynomial (Fin (n + 1)) k →+* MvPolynomial (Fin n) k :=
      MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 MvPolynomial.X)
    let ψ : MvPolynomial (Fin n) k →+* MvPolynomial (Fin (n + 1)) k :=
      (MvPolynomial.rename Fin.succ).toRingHom
    let I : Ideal (MvPolynomial (Fin (n + 1)) k) := Ideal.span {(MvPolynomial.X 0)}
    have hker : I ≤ RingHom.ker φ := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]; simp [φ]
    let eFun := Ideal.Quotient.lift I φ hker
    let gFun := (Ideal.Quotient.mk I).comp ψ
    have hleft : ∀ x, gFun (eFun x) = x := fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk I (ψ (φ p)) = Ideal.Quotient.mk I p; rw [Ideal.Quotient.eq]
      have hsub : p - ψ (φ p) ∈ I := by
        induction p using MvPolynomial.induction_on with
        | C a => simp [φ, ψ]
        | add p₁ p₂ hp₁ hp₂ =>
          rw [show p₁ + p₂ - ψ (φ (p₁ + p₂)) = (p₁ - ψ (φ p₁)) + (p₂ - ψ (φ p₂)) by
            simp only [map_add]; ring]
          exact Ideal.add_mem _ hp₁ hp₂
        | mul_X p i hp =>
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · rw [show φ (p * MvPolynomial.X 0) = 0 by simp [φ], map_zero, sub_zero]
            exact Ideal.mul_mem_left _ p (Ideal.subset_span rfl)
          · rw [show p * MvPolynomial.X j.succ - ψ (φ (p * MvPolynomial.X j.succ)) =
                (p - ψ (φ p)) * MvPolynomial.X j.succ by simp [φ, ψ, sub_mul]]
            exact Ideal.mul_mem_right _ _ hp
      simpa using I.neg_mem hsub
    have hright : ∀ y, eFun (gFun y) = y := fun y ↦ by
      change φ (ψ y) = y
      induction y using MvPolynomial.induction_on with
      | C a => simp [φ, ψ]
      | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
      | mul_X p j hp => rw [map_mul, map_mul, hp]; simp [φ, ψ]
    let eQuot : QuotSMulTop (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) k)
        (MvPolynomial (Fin (n + 1)) k) ≃+ MvPolynomial (Fin n) k :=
      (Submodule.quotEquivOfEq _ (I : Submodule (MvPolynomial (Fin (n + 1)) k)
        (MvPolynomial (Fin (n + 1)) k)) (by
        ext p; change p ∈ (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) k) • ⊤ ↔ p ∈ I
        rw [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton]
        exact ⟨fun ⟨b, _, hb⟩ ↦ ⟨b, by rw [← hb, smul_eq_mul]⟩,
          fun ⟨b, hb⟩ ↦ ⟨b, trivial, by rw [hb, smul_eq_mul]⟩⟩)).toAddEquiv.trans
        { toFun := eFun, invFun := gFun, left_inv := hleft, right_inv := hright,
          map_add' := eFun.map_add }
    have hcompat : List.Forall₂
        (fun (r : MvPolynomial (Fin (n + 1)) k) (s : MvPolynomial (Fin n) k) ↦
          ∀ x, eQuot (r • x) = s • eQuot x)
        (List.ofFn fun i : Fin n ↦ MvPolynomial.X i.succ)
        (List.ofFn fun i : Fin n ↦ MvPolynomial.X i) := by
      rw [List.forall₂_iff_get]; refine ⟨by simp, fun j hj₁ hj₂ x ↦ ?_⟩
      refine Submodule.Quotient.induction_on _ x fun p ↦ ?_
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      have hj : j < n := by simpa using hj₁
      change φ (MvPolynomial.X (⟨j, hj⟩ : Fin n).succ * p) = MvPolynomial.X ⟨j, hj⟩ * φ p
      simp [φ]
    exact (AddEquiv.isRegular_congr hcompat).mpr (isRegular_mvPolynomial_X k n)

private lemma isRegular_pi_of_isRegular {R : Type*} [CommRing R] {ι : Type*} [Finite ι]
    [Nonempty ι] {rs : List R} (h : RingTheory.Sequence.IsRegular R rs) :
    RingTheory.Sequence.IsRegular (ι → R) rs := by
  have hweak : RingTheory.Sequence.IsWeaklyRegular (ι → R) rs :=
    (LinearEquiv.isWeaklyRegular_congr (TensorProduct.rid R (ι → R)) rs).mp
      (h.toIsWeaklyRegular.isWeaklyRegular_lTensor (M₂ := ι → R))
  refine ⟨hweak, fun htop ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmap := congrArg (Submodule.map (LinearMap.proj (R := R) (φ := fun _ : ι ↦ R) i₀)) htop
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr (Function.surjective_eval i₀),
    Submodule.map_smul'', Submodule.map_top,
    LinearMap.range_eq_top.mpr (Function.surjective_eval i₀)] at hmap
  exact h.top_ne_smul hmap

/-- Proposition 2.7 (regular sequence part): over any nontrivial commutative ring $k$, the images
$[y_0], \dots, [y_d] \in R_{C_d}$ of the symmetric linear forms form a regular sequence in
$R_{C_d}$. -/
theorem isRegular_symmCubeImage (k : Type*) [CommRing k] [Nontrivial k] (d : ℕ) :
    RingTheory.Sequence.IsRegular
      (PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d))
      (List.ofFn (symmCubeImage k d)) := by
  have hpi : RingTheory.Sequence.IsRegular (Equiv.Perm (Fin d) → MvPolynomial (Fin (d + 1)) k)
      (List.ofFn (MvPolynomial.X : Fin (d + 1) → MvPolynomial (Fin (d + 1)) k)) :=
    isRegular_pi_of_isRegular (isRegular_mvPolynomial_X k (d + 1))
  have hcoe : ∀ f, (cubeFreeModuleEquiv k d).toAddEquiv f = cubeFreeModuleMap k d f :=
    fun f ↦ cubeFreeModuleEquiv_apply k d f
  have hcompat : List.Forall₂
      (fun (r : MvPolynomial (Fin (d + 1)) k) (s : CubeRing k d) ↦
        ∀ f, (cubeFreeModuleEquiv k d).toAddEquiv (r • f) =
          s • (cubeFreeModuleEquiv k d).toAddEquiv f)
      (List.ofFn (MvPolynomial.X : Fin (d + 1) → MvPolynomial (Fin (d + 1)) k))
      (List.ofFn (symmCubeImage k d)) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun j hj₁ hj₂ f ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn, hcoe, smul_eq_mul]
    rw [cubeFreeModuleMap_smul_poly, symmCubeParamHom_X]
  exact (AddEquiv.isRegular_congr hcompat).mp hpi

/-- The ideal $\langle [y_0], \dots, [y_d] \rangle \subseteq R_{C_d}$ generated by the images of
the symmetric linear forms. -/
noncomputable def symmCubeIdeal (k : Type*) [CommRing k] (d : ℕ) :
    Ideal (PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)) :=
  Ideal.span (Set.range (symmCubeImage k d))

/-- Definitional unfolding of `symmCubeIdeal`. -/
theorem symmCubeIdeal_def (k : Type*) [CommRing k] (d : ℕ) :
    symmCubeIdeal k d = Ideal.span (Set.range (symmCubeImage k d)) := by rfl

/-- `symmCubeIdeal k d` coincides with `Ideal.ofList (List.ofFn (symmCubeImage k d))`. -/
theorem symmCubeIdeal_eq_ofList (k : Type*) [CommRing k] (d : ℕ) :
    symmCubeIdeal k d = Ideal.ofList (List.ofFn (symmCubeImage k d)) := by
  rw [symmCubeIdeal_def, Ideal.ofList]; congr 1
  ext x; exact List.mem_ofFn.symm

/-- The Eulerian quotient ring $T_{C_d} = R_{C_d} / \langle [y_0], \dots, [y_d] \rangle$ of
Proposition 2.7. -/
abbrev CubeQuotientRing (k : Type*) [CommRing k] (d : ℕ) :=
  PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) ⧸
    symmCubeIdeal k d

/-- The induced $(\mathbb{N} \times \mathbb{Z})$-bigrading on $T_{C_d} = R_{C_d} / \langle [y_0],
\dots, [y_d] \rangle$ coming from the symmetric bigrading `onesWeight d` on $R_{C_d}$. -/
noncomputable def cubeQuotientBigrading (k : Type*) [CommRing k] (d : ℕ) (p : ℕ × ℤ) :
    Submodule k (CubeQuotientRing k d) :=
  (polytopeBigrading k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
    (onesWeight d) p).map (Ideal.Quotient.mkₐ k (symmCubeIdeal k d)).toLinearMap

/-- Definitional unfolding of `cubeQuotientBigrading`. -/
theorem cubeQuotientBigrading_def (k : Type*) [CommRing k] (d : ℕ) (p : ℕ × ℤ) :
    cubeQuotientBigrading k d p =
      (polytopeBigrading k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
        (onesWeight d) p).map (Ideal.Quotient.mkₐ k (symmCubeIdeal k d)).toLinearMap := by rfl

/-- Membership characterization for `cubeQuotientBigrading`. -/
@[simp, grind =]
theorem mem_cubeQuotientBigrading_iff {k : Type*} [CommRing k] {d : ℕ} {p : ℕ × ℤ}
    {y : CubeQuotientRing k d} :
    y ∈ cubeQuotientBigrading k d p ↔
      ∃ x ∈ polytopeBigrading k (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d) (onesWeight d) p,
        Ideal.Quotient.mk (symmCubeIdeal k d) x = y := by
  rw [cubeQuotientBigrading_def, Submodule.mem_map]; rfl

private lemma mvPolynomial_constantCoeff_eq_zero_iff {k : Type*} [CommRing k] {n : ℕ}
    {p : MvPolynomial (Fin n) k} :
    MvPolynomial.constantCoeff p = 0 ↔
      p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)) := by
  constructor
  · intro hp0
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun c hc ↦ ?_
    have hc0 : c ≠ 0 := fun h0 ↦
      MvPolynomial.mem_support_iff.mp hc (by simpa [h0, MvPolynomial.constantCoeff_eq] using hp0)
    obtain ⟨j, hj⟩ : ∃ j : Fin n, c j ≠ 0 := by
      by_contra hall; push Not at hall; exact hc0 (Finsupp.ext hall)
    have hc_eq : Finsupp.single j 1 + (c - Finsupp.single j 1) = c := by
      ext i; by_cases hi : i = j
      · subst hi; simp; omega
      · simp [hi]
    have hsplit : MvPolynomial.monomial c (p.coeff c) =
        MvPolynomial.X j * MvPolynomial.monomial (c - Finsupp.single j 1) (p.coeff c) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hc_eq]
    rw [hsplit]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · intro hp
    have hle : Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)) ≤
        RingHom.ker (MvPolynomial.constantCoeff (σ := Fin n) (R := k)) :=
      Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; simp [RingHom.mem_ker])
    exact hle hp

/-- An element `cubeFreeModuleMap k d f` lies in `symmCubeIdeal k d` if and only if every
coordinate polynomial `f σ` has zero constant term. -/
theorem cubeFreeModuleMap_mem_symmCubeIdeal_iff (k : Type*) [CommRing k] (d : ℕ)
    (f : Equiv.Perm (Fin d) → MvPolynomial (Fin (d + 1)) k) :
    cubeFreeModuleMap k d f ∈ symmCubeIdeal k d ↔
      ∀ σ : Equiv.Perm (Fin d), MvPolynomial.constantCoeff (f σ) = 0 := by
  constructor
  · intro hf
    rw [symmCubeIdeal_def, Ideal.mem_span_range_iff_exists_fun] at hf
    obtain ⟨a, ha⟩ := hf
    let g : Fin (d + 1) → Equiv.Perm (Fin d) → MvPolynomial (Fin (d + 1)) k :=
      fun j ↦ (cubeFreeModuleEquiv k d).symm (a j)
    have hsum : cubeFreeModuleMap k d
        (∑ j : Fin (d + 1), (MvPolynomial.X j : MvPolynomial (Fin (d + 1)) k) • g j) =
        cubeFreeModuleMap k d f := by
      rw [← ha, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cubeFreeModuleMap_smul_poly, symmCubeParamHom_X,
        show cubeFreeModuleMap k d (g j) = a j from (cubeFreeModuleEquiv k d).apply_symm_apply _,
        mul_comm]
    have hfeq := cubeFreeModuleMap_injective k d hsum
    intro σ; rw [← congrFun hfeq σ]; simp
  · intro h0
    rw [cubeFreeModuleMap_apply]
    refine Ideal.sum_mem _ fun σ _ ↦ Ideal.mul_mem_right _ _ ?_
    have hmap : Ideal.map (symmCubeParamHom k d).toRingHom
        (Ideal.span (Set.range (MvPolynomial.X : Fin (d + 1) → MvPolynomial (Fin (d + 1)) k))) =
        symmCubeIdeal k d := by
      rw [Ideal.map_span, symmCubeIdeal_def, ← Set.range_comp,
        show (symmCubeParamHom k d).toRingHom ∘ MvPolynomial.X = symmCubeImage k d from
          funext fun j ↦ by simp]
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ (mvPolynomial_constantCoeff_eq_zero_iff.mp (h0 σ))

private lemma sum_smul_gsBasisMonomial_eq (k : Type*) [CommRing k] (d : ℕ)
    (g : Equiv.Perm (Fin d) → k) :
    (∑ σ : Equiv.Perm (Fin d), g σ • gsBasisMonomial k σ) =
      cubeFreeModuleMap k d (fun σ ↦ MvPolynomial.C (g σ)) := by
  rw [cubeFreeModuleMap_apply]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [symmCubeParamHom_def, MvPolynomial.aeval_C, Algebra.smul_def]

/-- The $k$-linear isomorphism $(S_d \to k) \simeq_k T_{C_d}$ mapping the standard basis vector
`Pi.single σ 1` to the class of `gsBasisMonomial k σ` modulo $\langle [y_0], \dots, [y_d] \rangle$.
-/
noncomputable def cubeQuotientEquivPermFun (k : Type*) [CommRing k] (d : ℕ) :
    (Equiv.Perm (Fin d) → k) ≃ₗ[k] CubeQuotientRing k d :=
  let rawInv : CubeRing k d →ₗ[k] (Equiv.Perm (Fin d) → k) :=
    { toFun := fun x σ ↦ MvPolynomial.constantCoeff ((cubeFreeModuleEquiv k d).symm x σ)
      map_add' := fun x y ↦ by funext σ; simp
      map_smul' := fun a x ↦ by funext σ; simp [MvPolynomial.constantCoeff_smul] }
  let inv : CubeQuotientRing k d →ₗ[k] (Equiv.Perm (Fin d) → k) :=
    Submodule.liftQ ((symmCubeIdeal k d).restrictScalars k) rawInv (fun x hx ↦ by
      rw [LinearMap.mem_ker]; funext σ
      have hx' : cubeFreeModuleMap k d ((cubeFreeModuleEquiv k d).symm x) ∈ symmCubeIdeal k d := by
        rw [← cubeFreeModuleEquiv_apply, (cubeFreeModuleEquiv k d).apply_symm_apply]; exact hx
      exact (cubeFreeModuleMap_mem_symmCubeIdeal_iff k d _).mp hx' σ)
  { toFun := fun g ↦ Ideal.Quotient.mk (symmCubeIdeal k d)
      (∑ σ : Equiv.Perm (Fin d), g σ • gsBasisMonomial k σ)
    map_add' := fun g₁ g₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
    map_smul' := fun a g ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]
      exact map_smul (Ideal.Quotient.mkₐ k (symmCubeIdeal k d)) a _
    invFun := inv
    left_inv := fun g ↦ by
      funext σ
      change MvPolynomial.constantCoeff
        ((cubeFreeModuleEquiv k d).symm (∑ τ, g τ • gsBasisMonomial k τ) σ) = g σ
      rw [sum_smul_gsBasisMonomial_eq, ← cubeFreeModuleEquiv_apply,
        (cubeFreeModuleEquiv k d).symm_apply_apply]; simp
    right_inv := fun y ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      set f := (cubeFreeModuleEquiv k d).symm x
      have hf : cubeFreeModuleMap k d f = x := (cubeFreeModuleEquiv k d).apply_symm_apply x
      change Ideal.Quotient.mk (symmCubeIdeal k d)
        (∑ σ, MvPolynomial.constantCoeff (f σ) • gsBasisMonomial k σ) =
        Ideal.Quotient.mk (symmCubeIdeal k d) x
      rw [Ideal.Quotient.eq, sum_smul_gsBasisMonomial_eq, ← hf, ← map_sub,
        cubeFreeModuleMap_mem_symmCubeIdeal_iff]
      intro σ; simp }

/-- Pointwise evaluation of `cubeQuotientEquivPermFun`. -/
@[simp, grind =]
theorem cubeQuotientEquivPermFun_apply (k : Type*) [CommRing k] (d : ℕ)
    (g : Equiv.Perm (Fin d) → k) :
    cubeQuotientEquivPermFun k d g =
      Ideal.Quotient.mk (symmCubeIdeal k d)
        (∑ σ : Equiv.Perm (Fin d), g σ • gsBasisMonomial k σ) := by rfl

/-- Evaluation of `cubeQuotientEquivPermFun` on `Pi.single σ 1`. -/
@[grind =]
theorem cubeQuotientEquivPermFun_single (k : Type*) [CommRing k] (d : ℕ)
    (σ : Equiv.Perm (Fin d)) :
    cubeQuotientEquivPermFun k d (Pi.single σ 1) =
      Ideal.Quotient.mk (symmCubeIdeal k d) (gsBasisMonomial k σ) := by
  classical
  rw [cubeQuotientEquivPermFun_apply, Finset.sum_eq_single σ]
  · simp
  · intro τ _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ σ)).elim

/-- Inverse evaluation of `cubeQuotientEquivPermFun` on a quotient class. -/
theorem cubeQuotientEquivPermFun_symm_mk (k : Type*) [CommRing k] (d : ℕ)
    (x : PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d))
    (σ : Equiv.Perm (Fin d)) :
    (cubeQuotientEquivPermFun k d).symm (Ideal.Quotient.mk (symmCubeIdeal k d) x) σ =
      MvPolynomial.constantCoeff ((cubeFreeModuleEquiv k d).symm x σ) := by rfl

/-- Proposition 2.7 (finiteness): $T_{C_d}$ is a finite $k$-module. -/
theorem moduleFinite_cubeQuotientRing (k : Type*) [CommRing k] (d : ℕ) :
    Module.Finite k (CubeQuotientRing k d) :=
  Module.Finite.equiv (cubeQuotientEquivPermFun k d)

/-- The $k$-rank of $T_{C_d}$ equals $d!$. -/
theorem finrank_cubeQuotientRing (k : Type*) [CommRing k] [StrongRankCondition k] (d : ℕ) :
    Module.finrank k (CubeQuotientRing k d) = d.factorial := by
  rw [← (cubeQuotientEquivPermFun k d).finrank_eq, Module.finrank_pi, Fintype.card_perm,
    Fintype.card_fin]

private def permBidegSubmodule (k : Type*) [CommRing k] (d : ℕ) (p : ℕ × ℤ) :
    Submodule k (Equiv.Perm (Fin d) → k) where
  carrier := {g | ∀ σ : Equiv.Perm (Fin d), g σ ≠ 0 → (σ.descentCount, (σ.majorIndex : ℤ)) = p}
  add_mem' {g₁ g₂} h₁ h₂ σ hne := by
    by_cases hg₁ : g₁ σ = 0
    · exact h₂ σ (by simpa [hg₁] using hne)
    · exact h₁ σ hg₁
  zero_mem' _ hne := (hne rfl).elim
  smul_mem' _ _ hg σ hne := hg σ fun h0 ↦ hne (by simp [h0])

private def gsTermBideg {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ) : ℕ × ℤ :=
  (σ.descentCount + ∑ m : Fin (d + 1), c m,
    (σ.majorIndex : ℤ) + ∑ m : Fin (d + 1), (m : ℤ) * (c m : ℤ))

private lemma prod_symmCubeImage_mul_gsBasisMonomial_mem_polytopeBigrading (k : Type*) [CommRing k]
    {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) →₀ ℕ) :
    (∏ m : Fin (d + 1), symmCubeImage k d m ^ c m) * gsBasisMonomial k σ ∈
      polytopeBigrading k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
        (onesWeight d) (gsTermBideg σ c) := by
  have hfin : ∀ s : Finset (Fin (d + 1)),
      (∏ m ∈ s, symmCubeImage k d m ^ c m) ∈
        polytopeBigrading k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
          (onesWeight d) (∑ m ∈ s, c m, ∑ m ∈ s, (m : ℤ) * (c m : ℤ)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using SetLike.one_mem_graded (polytopeBigrading k (unitHypercube d)
        (unitHypercube_nonempty d) (convex_unitHypercube d) (onesWeight d))
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      have hpow : symmCubeImage k d a ^ c a ∈
          polytopeBigrading k (unitHypercube d) (unitHypercube_nonempty d)
            (convex_unitHypercube d) (onesWeight d) (c a, (a : ℤ) * (c a : ℤ)) := by
        simpa [Prod.smul_mk, mul_comm] using
          SetLike.pow_mem_graded (c a) (symmCubeImage_mem_polytopeBigrading k d a)
      exact SetLike.mul_mem_graded hpow ih
  have hmul := SetLike.mul_mem_graded (hfin Finset.univ) (gsBasisMonomial_mem_polytopeBigrading k σ)
  convert hmul using 2; ext <;> dsimp [gsTermBideg] <;> ring

private lemma cubeQuotientBigrading_eq_map (k : Type*) [CommRing k] (d : ℕ) (p : ℕ × ℤ) :
    cubeQuotientBigrading k d p =
      (permBidegSubmodule k d p).map (cubeQuotientEquivPermFun k d).toLinearMap := by
  classical
  apply le_antisymm
  · rintro y hy
    rcases (mem_cubeQuotientBigrading_iff (k := k)).mp hy with ⟨x, hx, rfl⟩
    refine Submodule.mem_map.mpr ⟨(cubeQuotientEquivPermFun k d).symm
      (Ideal.Quotient.mk (symmCubeIdeal k d) x), ?_,
      (cubeQuotientEquivPermFun k d).apply_symm_apply _⟩
    intro σ hne
    let f := (cubeFreeModuleEquiv k d).symm x
    have hf_eq : cubeFreeModuleMap k d f = x := (cubeFreeModuleEquiv k d).apply_symm_apply x
    let fEq : Equiv.Perm (Fin d) → MvPolynomial (Fin (d + 1)) k := fun τ ↦
      ∑ c ∈ (f τ).support.filter (fun c ↦ gsTermBideg τ c = p),
        MvPolynomial.monomial c ((f τ).coeff c)
    let fNe : Equiv.Perm (Fin d) → MvPolynomial (Fin (d + 1)) k := fun τ ↦
      ∑ c ∈ (f τ).support.filter (fun c ↦ gsTermBideg τ c ≠ p),
        MvPolynomial.monomial c ((f τ).coeff c)
    have hf_split : f = fEq + fNe := funext fun τ ↦ by
      change f τ = fEq τ + fNe τ; conv_lhs => rw [(f τ).as_sum]
      exact (Finset.sum_filter_add_sum_filter_not (f τ).support _ _).symm
    have hEq_mem : cubeFreeModuleMap k d fEq ∈
        polytopeBigrading k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
          (onesWeight d) p := by
      rw [cubeFreeModuleMap_apply]
      refine Submodule.sum_mem _ fun τ _ ↦ ?_
      dsimp only [fEq]; rw [map_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun c hc ↦ ?_
      rw [symmCubeParamHom_monomial, smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      rw [← (Finset.mem_filter.mp hc).2]
      exact prod_symmCubeImage_mul_gsBasisMonomial_mem_polytopeBigrading k τ c
    have hNe_in_p : cubeFreeModuleMap k d fNe ∈
        polytopeBigrading k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
          (onesWeight d) p := by
      rw [show cubeFreeModuleMap k d fNe = x - cubeFreeModuleMap k d fEq by
        rw [← hf_eq, hf_split, map_add, add_sub_cancel_left]]
      exact Submodule.sub_mem _ hx hEq_mem
    have hsupp : ∀ {α : Type} (s : Finset α) (t : α → CubeRing k d),
        (∀ a ∈ s, ∀ m ∈ (t a).coeff.support, (m.1.1, intDot m.1.2 (onesWeight d)) ≠ p) →
        ∀ m ∈ (∑ a ∈ s, t a).coeff.support, (m.1.1, intDot m.1.2 (onesWeight d)) ≠ p := by
      intro α s t ht m hm
      have hnz := Finsupp.mem_support_iff.mp hm
      rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at hnz
      obtain ⟨a, ha, ham⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      exact ht a ha m (Finsupp.mem_support_iff.mpr ham)
    have hNe_out : ∀ m ∈ (cubeFreeModuleMap k d fNe).coeff.support,
        (m.1.1, intDot m.1.2 (onesWeight d)) ≠ p := by
      rw [cubeFreeModuleMap_apply]
      refine hsupp (Finset.univ : Finset (Equiv.Perm (Fin d))) _ fun τ _ ↦ ?_
      dsimp only [fNe]; rw [map_sum, Finset.sum_mul]
      refine hsupp _ _ fun c hc m hm ↦ ?_
      have hterm : symmCubeParamHom k d (MvPolynomial.monomial c ((f τ).coeff c)) *
          gsBasisMonomial k τ ∈
          polytopeBigrading k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
            (onesWeight d) (gsTermBideg τ c) := by
        rw [symmCubeParamHom_monomial, smul_mul_assoc]
        exact Submodule.smul_mem _ _
          (prod_symmCubeImage_mul_gsBasisMonomial_mem_polytopeBigrading k τ c)
      rw [mem_polytopeBigrading_iff.mp hterm m hm]; exact (Finset.mem_filter.mp hc).2
    have hNe_zero : fNe = 0 := cubeFreeModuleMap_injective k d <| by
      rw [map_zero]; apply AddMonoidAlgebra.coeff_injective
      rw [AddMonoidAlgebra.coeff_zero, ← Finsupp.support_eq_empty,
        Finset.eq_empty_iff_forall_notMem]
      exact fun m hm ↦ hNe_out m hm (mem_polytopeBigrading_iff.mp hNe_in_p m hm)
    by_contra hbp
    have hcoeff0 : (f σ).coeff 0 ≠ 0 := by
      simpa [cubeQuotientEquivPermFun_symm_mk, f, MvPolynomial.constantCoeff_eq] using hne
    have hmem0 : (0 : Fin (d + 1) →₀ ℕ) ∈ (f σ).support.filter (fun c ↦ gsTermBideg σ c ≠ p) :=
      Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hcoeff0,
        by simpa [gsTermBideg] using hbp⟩
    have hne0 : (fNe σ).coeff 0 = (f σ).coeff 0 := by
      dsimp only [fNe]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (0 : Fin (d + 1) →₀ ℕ)]
      · simp
      · intro c _ hc0; simp [MvPolynomial.coeff_monomial, hc0]
      · intro h; exact (h hmem0).elim
    exact hcoeff0 (hne0.symm.trans (by rw [hNe_zero]; simp))
  · rintro y hy
    rcases Submodule.mem_map.mp hy with ⟨g, hg, rfl⟩
    rw [mem_cubeQuotientBigrading_iff]
    refine ⟨∑ σ : Equiv.Perm (Fin d), g σ • gsBasisMonomial k σ, ?_, rfl⟩
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    by_cases hgσ : g σ = 0
    · simp [hgσ]
    · rw [← hg σ hgσ]; exact Submodule.smul_mem _ _ (gsBasisMonomial_mem_polytopeBigrading k σ)

/-- The $k$-rank of the $(r, m)$-bigraded piece of $T_{C_d}$ equals the number of permutations in
$S_d$ with $\mathrm{desc}(\sigma) = r$ and $\mathrm{maj}(\sigma) = m$. -/
theorem finrank_cubeQuotientBigrading (k : Type*) [CommRing k] [StrongRankCondition k] (d : ℕ)
    (r : ℕ) (m : ℤ) :
    Module.finrank k (cubeQuotientBigrading k d (r, m)) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦
        σ.descentCount = r ∧ (σ.majorIndex : ℤ) = m).card := by
  classical
  rw [cubeQuotientBigrading_eq_map]
  let P := {σ : Equiv.Perm (Fin d) // σ.descentCount = r ∧ (σ.majorIndex : ℤ) = m}
  let e₁ : (P → k) ≃ₗ[k] permBidegSubmodule k d (r, m) :=
    { toFun := fun f ↦
        ⟨fun σ ↦ if h : σ.descentCount = r ∧ (σ.majorIndex : ℤ) = m then f ⟨σ, h⟩ else 0,
          fun σ hne ↦ by
            by_cases h : σ.descentCount = r ∧ (σ.majorIndex : ℤ) = m
            · exact Prod.ext h.1 h.2
            · exact (hne (dite_eq_right_iff.mpr fun h' ↦ (h h').elim)).elim⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun σ ↦ by
        by_cases h : σ.descentCount = r ∧ (σ.majorIndex : ℤ) = m <;> simp [h]
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun σ ↦ by
        by_cases h : σ.descentCount = r ∧ (σ.majorIndex : ℤ) = m <;> simp [h]
      invFun := fun g σ ↦ g.1 σ.1
      left_inv := fun _ ↦ funext fun ⟨_, h⟩ ↦ by simp [h]
      right_inv := fun g ↦ Subtype.ext <| funext fun σ ↦ by
        dsimp only
        by_cases h : σ.descentCount = r ∧ (σ.majorIndex : ℤ) = m
        · simp [h]
        · rw [dite_eq_right_iff.mpr fun h' ↦ (h h').elim]
          by_contra hne; exact h (Prod.mk.inj (g.2 σ (Ne.symm hne))) }
  let e₂ : permBidegSubmodule k d (r, m) ≃ₗ[k]
      (permBidegSubmodule k d (r, m)).map (cubeQuotientEquivPermFun k d).toLinearMap :=
    (LinearEquiv.ofInjective
      ((cubeQuotientEquivPermFun k d).toLinearMap.comp (permBidegSubmodule k d (r, m)).subtype)
      ((cubeQuotientEquivPermFun k d).injective.comp Subtype.val_injective)).trans
      (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype]))
  rw [← (e₁.trans e₂).finrank_eq, Module.finrank_pi, Fintype.card_subtype]

/-- The degree-$r$ Laurent Hilbert polynomial of $T_{C_d}$ equals the $r$-th $t$-coefficient of
`refinedEulerianPoly d`. -/
theorem bigradedHilbertLaurent_cubeQuotientBigrading (k : Type*) [CommRing k]
    [StrongRankCondition k] (d r : ℕ) :
    bigradedHilbertLaurent k (cubeQuotientBigrading k d) r = (refinedEulerianPoly d).coeff r := by
  classical
  have hfin : {m : ℤ | Module.finrank k (cubeQuotientBigrading k d (r, m)) ≠ 0}.Finite := by
    refine (Set.finite_range fun σ : Equiv.Perm (Fin d) ↦ (σ.majorIndex : ℤ)).subset fun m hm ↦ ?_
    rw [Set.mem_ofPred_eq, finrank_cubeQuotientBigrading] at hm
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm)
    exact ⟨σ, (Finset.mem_filter.mp hσ).2.2⟩
  ext m
  rw [coeff_bigradedHilbertLaurent k hfin m, finrank_cubeQuotientBigrading, refinedEulerianPoly_def,
    ← Polynomial.lcoeff_apply, map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      (if r = σ.descentCount then (T (σ.majorIndex : ℤ) : LaurentPolynomial ℤ) else 0).coeff m =
        if σ.descentCount = r ∧ (σ.majorIndex : ℤ) = m then (1 : ℤ) else 0 := fun σ ↦ by
    by_cases h1 : σ.descentCount = r
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1.symm).elim, ← one_mul (T (σ.majorIndex : ℤ)),
        ← map_one LaurentPolynomial.C, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases h2 : (σ.majorIndex : ℤ) = m <;> simp [h1, h2]
    · rw [ite_eq_right_iff.mpr fun h ↦ (Ne.symm h1 h).elim]; simp [h1]
  simp_rw [hterm]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Proposition 2.7 (bigraded Hilbert series): the bigraded Hilbert series of
$T_{C_d} = R_{C_d} / \langle [y_0], \dots, [y_d] \rangle$ equals the MacMahon–Carlitz refined
Eulerian polynomial $\tilde{A}_d(t, q)$. -/
theorem bigradedHilbertSeries_cubeQuotientBigrading (k : Type*) [CommRing k]
    [StrongRankCondition k] (d : ℕ) :
    bigradedHilbertSeries k (cubeQuotientBigrading k d) =
      (refinedEulerianPoly d : PowerSeries (LaurentPolynomial ℤ)) := by
  ext r; rw [coeff_bigradedHilbertSeries, Polynomial.coeff_coe,
    bigradedHilbertLaurent_cubeQuotientBigrading]

/-- Multiplicative graded-monoid instance for `cubeQuotientBigrading`. -/
instance instSetLikeGradedMonoidCubeQuotientBigrading (k : Type*) [CommRing k] (d : ℕ) :
    SetLike.GradedMonoid (cubeQuotientBigrading k d) where
  one_mem := (mem_cubeQuotientBigrading_iff (k := k)).mpr
    ⟨1, SetLike.one_mem_graded _, map_one _⟩
  mul_mem {_ _ x y} hx hy := by
    rcases (mem_cubeQuotientBigrading_iff (k := k)).mp hx with ⟨a, ha, rfl⟩
    rcases (mem_cubeQuotientBigrading_iff (k := k)).mp hy with ⟨b, hb, rfl⟩
    exact (mem_cubeQuotientBigrading_iff (k := k)).mpr
      ⟨a * b, SetLike.mul_mem_graded ha hb, map_mul _ a b⟩

/-- The image of a single-coordinate vector `Pi.single σ a` under `cubeQuotientEquivPermFun` lies
in the $(\mathrm{desc}(\sigma), \mathrm{maj}(\sigma))$-bigraded piece of $T_{C_d}$. -/
theorem cubeQuotientEquivPermFun_single_mem_bigrading {k : Type*} [CommRing k] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (a : k) :
    cubeQuotientEquivPermFun k d (Pi.single σ a) ∈
      cubeQuotientBigrading k d (σ.descentCount, (σ.majorIndex : ℤ)) := by
  classical
  rw [cubeQuotientBigrading_eq_map]
  refine Submodule.mem_map.mpr ⟨Pi.single σ a, fun τ hne ↦ ?_, rfl⟩
  have hτσ : τ = σ := by by_contra h; exact hne (Pi.single_eq_of_ne h _)
  subst hτσ; rfl

private lemma sum_pi_single_eq {k : Type*} [CommRing k] {d : ℕ} (g : Equiv.Perm (Fin d) → k) :
    (∑ σ : Equiv.Perm (Fin d), Pi.single σ (g σ)) = g := by
  classical
  funext τ; rw [Finset.sum_apply, Finset.sum_eq_single τ]
  · simp
  · intro σ _ hne; exact Pi.single_eq_of_ne (Ne.symm hne) _
  · intro h; exact (h (Finset.mem_univ τ)).elim

/-- Direct-sum decomposition of $T_{C_d}$ into its $(\mathbb{N} \times \mathbb{Z})$-bigraded pieces
`cubeQuotientBigrading k d`. -/
noncomputable instance instDirectSumDecompositionCubeQuotientBigrading (k : Type*) [CommRing k]
    (d : ℕ) : DirectSum.Decomposition (cubeQuotientBigrading k d) where
  decompose' y :=
    ∑ σ : Equiv.Perm (Fin d),
      DirectSum.of (fun p ↦ cubeQuotientBigrading k d p) (σ.descentCount, (σ.majorIndex : ℤ))
        ⟨cubeQuotientEquivPermFun k d (Pi.single σ ((cubeQuotientEquivPermFun k d).symm y σ)),
          cubeQuotientEquivPermFun_single_mem_bigrading σ _⟩
  left_inv y := by
    dsimp only; rw [map_sum]; simp_rw [DirectSum.coeAddMonoidHom_of]
    change ∑ σ : Equiv.Perm (Fin d),
        cubeQuotientEquivPermFun k d (Pi.single σ ((cubeQuotientEquivPermFun k d).symm y σ)) = y
    rw [← map_sum, sum_pi_single_eq, (cubeQuotientEquivPermFun k d).apply_symm_apply]
  right_inv z := by
    classical
    induction z using DirectSum.induction_on with
    | zero =>
      simp only [map_zero, Pi.zero_apply]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have h0 : (⟨cubeQuotientEquivPermFun k d (Pi.single σ (0 : k)),
          cubeQuotientEquivPermFun_single_mem_bigrading σ 0⟩ :
          cubeQuotientBigrading k d (σ.descentCount, (σ.majorIndex : ℤ))) = 0 :=
        Subtype.ext (by simp)
      rw [h0, map_zero]
    | of p y =>
      dsimp only
      rw [DirectSum.coeAddMonoidHom_of]
      set g := (cubeQuotientEquivPermFun k d).symm y.1
      have hg : ∀ σ : Equiv.Perm (Fin d), g σ ≠ 0 →
          (σ.descentCount, (σ.majorIndex : ℤ)) = p := by
        have hy := (SetLike.ext_iff.mp (cubeQuotientBigrading_eq_map k d p) y.1).mp y.2
        rcases Submodule.mem_map.mp hy with ⟨g', hg', heq⟩
        have hgg' : g = g' := by
          dsimp [g]; rw [← heq]; exact (cubeQuotientEquivPermFun k d).symm_apply_apply g'
        rw [hgg']; exact hg'
      have hterm : ∀ σ : Equiv.Perm (Fin d),
          DirectSum.of (fun q ↦ cubeQuotientBigrading k d q)
            (σ.descentCount, (σ.majorIndex : ℤ))
            ⟨cubeQuotientEquivPermFun k d (Pi.single σ (g σ)),
              cubeQuotientEquivPermFun_single_mem_bigrading σ _⟩ =
          DirectSum.of (fun q ↦ cubeQuotientBigrading k d q) p
            ⟨cubeQuotientEquivPermFun k d (Pi.single σ (g σ)), by
              by_cases h0 : g σ = 0
              · rw [h0, Pi.single_zero, map_zero]; exact zero_mem _
              · rw [← hg σ h0]; exact cubeQuotientEquivPermFun_single_mem_bigrading σ _⟩ :=
        fun σ ↦ by
          by_cases h0 : g σ = 0
          · have hzero : cubeQuotientEquivPermFun k d (Pi.single σ (g σ)) = 0 := by
              rw [h0, Pi.single_zero, map_zero]
            rw [show (⟨cubeQuotientEquivPermFun k d (Pi.single σ (g σ)),
                cubeQuotientEquivPermFun_single_mem_bigrading σ _⟩ :
                cubeQuotientBigrading k d (σ.descentCount, (σ.majorIndex : ℤ))) = 0 from
              Subtype.ext hzero,
              show (⟨cubeQuotientEquivPermFun k d (Pi.single σ (g σ)), _⟩ :
                cubeQuotientBigrading k d p) = 0 from Subtype.ext hzero, map_zero, map_zero]
          · have hp : (σ.descentCount, (σ.majorIndex : ℤ)) = p := hg σ h0
            subst hp; rfl
      simp_rw [hterm, ← map_sum]; congr 1; apply Subtype.ext
      rw [Submodule.coe_sum]
      change ∑ σ : Equiv.Perm (Fin d), cubeQuotientEquivPermFun k d (Pi.single σ (g σ)) = y.1
      rw [← map_sum, sum_pi_single_eq]; exact (cubeQuotientEquivPermFun k d).apply_symm_apply y.1
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, Pi.add_apply]
      have hadd : ∀ (σ : Equiv.Perm (Fin d)) (a b : k),
          (⟨cubeQuotientEquivPermFun k d (Pi.single σ (a + b)),
              cubeQuotientEquivPermFun_single_mem_bigrading σ _⟩ :
            cubeQuotientBigrading k d (σ.descentCount, (σ.majorIndex : ℤ))) =
          ⟨cubeQuotientEquivPermFun k d (Pi.single σ a),
              cubeQuotientEquivPermFun_single_mem_bigrading σ _⟩ +
          ⟨cubeQuotientEquivPermFun k d (Pi.single σ b),
              cubeQuotientEquivPermFun_single_mem_bigrading σ _⟩ :=
        fun σ a b ↦ Subtype.ext (by simp [Pi.single_add, map_add])
      simp_rw [hadd, map_add, Finset.sum_add_distrib]; exact congrArg₂ (· + ·) hx₁ hx₂

/-- Graded-algebra instance on $T_{C_d}$ with respect to `cubeQuotientBigrading k d`. -/
noncomputable instance instGradedAlgebraCubeQuotientBigrading (k : Type*) [CommRing k] (d : ℕ) :
    GradedAlgebra (cubeQuotientBigrading k d) where

end EulerianQuotientRing

end Papers.arxiv_2206_15029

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

public import Papers.arxiv_2211_01062.Zoom

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Set-Multilinear Polynomials in the Vanishing Ideal of RFE

This module formalizes Section 6 (`s.set-multiaffine.tex`):

- `IsSetMultilinear`: polynomials whose monomials pick exactly one variable from each disjoint
  partition class `X_1, …, X_d`.
- `esmvcInnerMatrix`, `esmvcMatrix`, `esmvc` (`def.smvan1`): Elementary Set-Multilinear
  Vandermonde Circulations `ESMVC^k_l`.
- `esmvc_isHomogeneous`, `esmvc_isSetMultilinear`, `esmvc_coeff_first`, `esmvc_coeff_tuple_ne_zero`,
  `esmvc_ne_zero`, `esmvc_perm_blocks`, `esmvc_perm_within` (`property.smvan1-basic`).
- `esmvc_mem_rfeSymbolicIdeal`, `esmvc_mem_rfeVanishingIdeal` (`claim.smvanone-vanishes`).
- `IsMultiCored` (`def.smcored`).
- `exists_multicored_mod_esmvcSpan` (`claim.smvanone-multicoredform`).
- `rfe_hits_multicored_symbolic`, `rfe_hits_multicored` (`claim.rfe-hits-multicored`).
- `setMultilinear_vanishing_eq_span_esmvc` (`thm.smvan1`) and the tight minimum partition class
  size corollary `rfe_hits_setMultilinear_small_class`.
-/

public section

open scoped Polynomial BigOperators Matrix

namespace Papers.arxiv_2211_01062

open Finset MvPolynomial

private theorem finsupp_degree_eq_weight {σ : Type*} (m : σ →₀ ℕ) :
    m.degree = Finsupp.weight 1 m := by
  simp [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]

private theorem finsupp_degree_sum {ι σ : Type*} (s : Finset ι) (f : ι → σ →₀ ℕ) :
    (∑ i ∈ s, f i).degree = ∑ i ∈ s, (f i).degree := by
  simp [finsupp_degree_eq_weight, map_sum]

private theorem det_updateRow_finset_sum {ι α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) (r : α) (s : Finset ι) (f : ι → α → R) :
    (M.updateRow r (∑ i ∈ s, f i)).det = ∑ i ∈ s, (M.updateRow r (f i)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    simpa using Matrix.det_updateRow_smul M r 0 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.det_updateRow_add, Finset.sum_insert ha, ih]

/-! ### Set-multilinearity and Elementary Set-Multilinear Vandermonde Circulations -/

section SetMultilinearDefs

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A monomial `m : Fin n →₀ ℕ` is *set-multilinear* with respect to a family of pairwise disjoint
variable sets `X : Fin d → Finset (Fin n)` if `m = ∑ i, single (j i) 1` for some choice
`j : Fin d → Fin n` with `∀ i, j i ∈ X i`. -/
@[expose] def IsSetMultilinearMonomial {d : ℕ} (X : Fin d → Finset (Fin n)) (m : Fin n →₀ ℕ) :
    Prop :=
  ∃ j : Fin d → Fin n, (∀ i : Fin d, j i ∈ X i) ∧ m = ∑ i : Fin d, Finsupp.single (j i) 1

/-- A polynomial `p` is *set-multilinear* with respect to disjoint sets `X : Fin d → Finset (Fin n)`
if every monomial in its support is set-multilinear with respect to `X`. -/
@[expose] def IsSetMultilinear {d : ℕ} (X : Fin d → Finset (Fin n))
    (p : MvPolynomial (Fin n) R) : Prop :=
  ∀ m ∈ p.support, IsSetMultilinearMonomial X m

/-- Every set-multilinear polynomial with respect to pairwise disjoint sets
`X : Fin d → Finset (Fin n)` is multilinear. -/
theorem IsSetMultilinear.isMultilinear {d : ℕ} {X : Fin d → Finset (Fin n)}
    (hdisj : Pairwise fun i j => Disjoint (X i) (X j)) {p : MvPolynomial (Fin n) R}
    (hsm : IsSetMultilinear X p) : IsMultilinear p := by
  rw [isMultilinear_iff_support]
  intro m hm x
  obtain ⟨j, hj, rfl⟩ := hsm m hm
  rw [finsupp_finset_sum_apply]
  by_cases hex : ∃ i : Fin d, j i = x
  · obtain ⟨i0, rfl⟩ := hex
    rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ hne
      have hjne : j i ≠ j i0 := fun h =>
        Finset.disjoint_left.mp (hdisj hne) (hj i) (h ▸ hj i0)
      simp [hjne]
    · intro hn; exact absurd (Finset.mem_univ i0) hn
  · push Not at hex
    rw [Finset.sum_eq_zero fun i _ => by simp [hex i]]
    exact Nat.zero_le 1

/-- Every set-multilinear polynomial with respect to `d` disjoint sets is homogeneous of
degree `d`. -/
theorem IsSetMultilinear.isHomogeneous {d : ℕ} {X : Fin d → Finset (Fin n)}
    {p : MvPolynomial (Fin n) R} (hsm : IsSetMultilinear X p) : p.IsHomogeneous d := by
  intro m hm
  obtain ⟨j, _, rfl⟩ := hsm m (MvPolynomial.mem_support_iff.mpr hm)
  rw [← finsupp_degree_eq_weight, finsupp_degree_sum]
  simp [Finsupp.degree_single]

/-- The `(k + 2) × (k + 2)` inner matrix at outer entry `(i, col)` of `ESMVC^k_l` (`def.smvan1`):
row `r` has entry `a_{B i r}^{l - col} x_{B i r}` in column `0`, and `a_{B i r}^{k - (c - 1)}`
in column `c ≥ 1`. -/
@[expose] noncomputable def esmvcInnerMatrix (a : Fin n → R) (k l : ℕ)
    (B : Fin (l + 1) → Fin (k + 2) → Fin n) (i col : Fin (l + 1)) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) (MvPolynomial (Fin n) R) :=
  Matrix.of fun r c =>
    if (c : ℕ) = 0 then
      C (a (B i r) ^ (l - (col : ℕ))) * X (B i r)
    else
      C (a (B i r) ^ (k - ((c : ℕ) - 1)))

/-- The `(l + 1) × (l + 1)` outer matrix defining `ESMVC^k_l[B]` (`def.smvan1`). -/
@[expose] noncomputable def esmvcMatrix (a : Fin n → R) (k l : ℕ)
    (B : Fin (l + 1) → Fin (k + 2) → Fin n) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i col => (esmvcInnerMatrix a k l B i col).det

/-- The Elementary Set-Multilinear Vandermonde Circulation `ESMVC^k_l[B]` (`def.smvan1`). -/
@[expose] noncomputable def esmvc (a : Fin n → R) (k l : ℕ)
    (B : Fin (l + 1) → Fin (k + 2) → Fin n) : MvPolynomial (Fin n) R :=
  (esmvcMatrix a k l B).det

/-- Skew-symmetry of `ESMVC^k_l` under permuting the `l + 1` blocks (`property.smvan1-basic`). -/
theorem esmvc_perm_blocks (a : Fin n → R) (k l : ℕ) (B : Fin (l + 1) → Fin (k + 2) → Fin n)
    (σ : Equiv.Perm (Fin (l + 1))) :
    esmvc a k l (B ∘ σ) = Equiv.Perm.sign σ • esmvc a k l B := by
  have hsub : esmvcMatrix a k l (B ∘ σ) = (esmvcMatrix a k l B).submatrix σ id := by
    ext i col; simp [esmvcMatrix, esmvcInnerMatrix]
  rw [esmvc, esmvc, hsub, Matrix.det_permute, Units.smul_def, zsmul_eq_mul]

/-- Skew-symmetry of `ESMVC^k_l` under permuting variables within a single block `i₀`
(`property.smvan1-basic`). -/
theorem esmvc_perm_within (a : Fin n → R) (k l : ℕ) (B : Fin (l + 1) → Fin (k + 2) → Fin n)
    (i₀ : Fin (l + 1)) (τ : Equiv.Perm (Fin (k + 2))) :
    esmvc a k l (Function.update B i₀ (B i₀ ∘ τ)) = Equiv.Perm.sign τ • esmvc a k l B := by
  classical
  have hrow : esmvcMatrix a k l (Function.update B i₀ (B i₀ ∘ τ)) =
      (esmvcMatrix a k l B).updateRow i₀
        (((Equiv.Perm.sign τ : ℤ) : MvPolynomial (Fin n) R) • esmvcMatrix a k l B i₀) := by
    ext i col
    by_cases hi : i = i₀
    · subst hi
      simp only [esmvcMatrix, Matrix.of_apply, Matrix.updateRow_self, Pi.smul_apply]
      have hsub : esmvcInnerMatrix a k l (Function.update B i (B i ∘ τ)) i col =
          (esmvcInnerMatrix a k l B i col).submatrix τ id := by
        ext r c; simp [esmvcInnerMatrix]
      rw [hsub, Matrix.det_permute, smul_eq_mul]
    · simp only [esmvcMatrix, Matrix.of_apply, Matrix.updateRow_ne hi, esmvcInnerMatrix,
        Function.update_of_ne hi]
  rw [esmvc, esmvc, hrow, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
    Units.smul_def, zsmul_eq_mul]

/-- The `(i, col)` inner determinant is a linear combination of `X (B i r)` (`r : Fin (k + 2)`). -/
theorem esmvcInnerMatrix_det_eq_sum (a : Fin n → R) (k l : ℕ)
    (B : Fin (l + 1) → Fin (k + 2) → Fin n) (i col : Fin (l + 1)) :
    ∃ coeff : Fin (k + 2) → R,
      (esmvcInnerMatrix a k l B i col).det = ∑ r : Fin (k + 2), C (coeff r) * X (B i r) := by
  classical
  let M := esmvcInnerMatrix a k l B i col
  let cof : Fin (k + 2) → R := fun r =>
    (-1 : R) ^ (r : ℕ) * a (B i r) ^ (l - (col : ℕ)) *
      (Matrix.of fun (r' c' : Fin (k + 1)) =>
        a (B i (r.succAbove r')) ^ (k - (c' : ℕ))).det
  refine ⟨cof, ?_⟩
  change M.det = _
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsub : M.submatrix r.succAbove Fin.succ =
      (C : R →+* MvPolynomial (Fin n) R).mapMatrix
        (Matrix.of fun (r' c' : Fin (k + 1)) =>
          a (B i (r.succAbove r')) ^ (k - (c' : ℕ))) := by
    ext r' c'
    simp [M, esmvcInnerMatrix, Fin.val_succ]
  rw [hsub, ← RingHom.map_det]
  have h0 : M r 0 = C (a (B i r) ^ (l - (col : ℕ))) * X (B i r) := by
    simp [M, esmvcInnerMatrix]
  rw [h0]
  simp only [cof, map_mul, map_pow, map_neg, map_one]
  ring

/-- `ESMVC^k_l[B]` is set-multilinear with respect to the blocks `X i = univ.image (B i)`
(`property.smvan1-basic`). -/
theorem esmvc_isSetMultilinear (a : Fin n → R) (k l : ℕ)
    (B : Fin (l + 1) → Fin (k + 2) → Fin n) :
    IsSetMultilinear (fun i => Finset.univ.image (B i)) (esmvc a k l B) := by
  classical
  intro m hm
  rw [esmvc, Matrix.det_apply] at hm
  obtain ⟨σ, _, hmσ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hmσ' : m ∈ (∏ i : Fin (l + 1), esmvcMatrix a k l B (σ i) i).support :=
    MvPolynomial.support_smul hmσ
  -- Rewrite each factor via esmvcInnerMatrix_det_eq_sum!
  choose c hc using fun (i : Fin (l + 1)) => esmvcInnerMatrix_det_eq_sum a k l B (σ i) i
  have hprod :
      (∏ i : Fin (l + 1), esmvcMatrix a k l B (σ i) i) =
        ∑ r : Fin (l + 1) → Fin (k + 2),
          C (∏ i : Fin (l + 1), c i (r i)) * ∏ i : Fin (l + 1), X (B (σ i) (r i)) := by
    have h1 : ∀ i : Fin (l + 1), esmvcMatrix a k l B (σ i) i =
        ∑ r : Fin (k + 2), C (c i r) * X (B (σ i) r) := fun i => hc i
    simp_rw [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.prod_mul_distrib, map_prod]
  rw [hprod] at hmσ'
  obtain ⟨r, _, hmr⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hmσ')
  have hmon :
      C (∏ i : Fin (l + 1), c i (r i)) *
          (∏ i : Fin (l + 1), (X (B (σ i) (r i)) : MvPolynomial (Fin n) R)) =
        monomial (∑ i : Fin (l + 1), Finsupp.single (B (σ i) (r i)) 1)
          (∏ i : Fin (l + 1), c i (r i)) := by
    have hX : (∏ i : Fin (l + 1), (X (B (σ i) (r i)) : MvPolynomial (Fin n) R)) =
        monomial (∑ i : Fin (l + 1), Finsupp.single (B (σ i) (r i)) 1) 1 := by
      have : ∀ i : Fin (l + 1), (X (B (σ i) (r i)) : MvPolynomial (Fin n) R) =
          monomial (Finsupp.single (B (σ i) (r i)) 1) 1 := fun i => by
        simpa using (MvPolynomial.X_pow_eq_monomial (R := R) (n := B (σ i) (r i)) (e := 1))
      simp_rw [this]
      clear this
      induction (Finset.univ : Finset (Fin (l + 1))) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hX, C_mul_monomial, mul_one]
  rw [hmon] at hmr
  have hmeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmr)
  refine ⟨fun i => B i (r (σ.symm i)), fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  rw [hmeq]
  refine Finset.sum_equiv σ (fun _ => by simp) fun i _ => ?_
  simp

/-- `ESMVC^k_l[B]` is homogeneous of degree `l + 1` (`property.smvan1-basic`). -/
theorem esmvc_isHomogeneous (a : Fin n → R) (k l : ℕ)
    (B : Fin (l + 1) → Fin (k + 2) → Fin n) :
    (esmvc a k l B).IsHomogeneous (l + 1) :=
  (esmvc_isSetMultilinear a k l B).isHomogeneous

/-- **Leading monomial coefficient of `ESMVC^k_l[B]`** (`property.smvan1-basic`):
when all `(l + 1) * (k + 2)` variable indices `B i r` are distinct, the coefficient of
`x_{B 0 0} · ⋯ · x_{B l 0}` equals
`det(descVandermonde (i ↦ a_{B i 0})) * ∏ i, det(descVandermonde (r ↦ a_{B i (r + 1)}))`. -/
theorem esmvc_coeff_first (a : Fin n → R) (k l : ℕ)
    {B : Fin (l + 1) → Fin (k + 2) → Fin n}
    (hB : Function.Injective (Function.uncurry B)) :
    (esmvc a k l B).coeff (∑ i : Fin (l + 1), Finsupp.single (B i 0) 1) =
      (descVandermonde (fun i : Fin (l + 1) => a (B i 0))).det *
        ∏ i : Fin (l + 1),
          (descVandermonde (fun r : Fin (k + 1) => a (B i r.succ))).det := by
  classical
  let m0 : Fin n →₀ ℕ := ∑ i : Fin (l + 1), Finsupp.single (B i 0) 1
  let L0 : Finset (Fin n) := Finset.univ.image (fun i : Fin (l + 1) => B i 0)
  let pt : Fin n → R := fun x => if x ∈ L0 then 1 else 0
  have hdisj : Pairwise fun i₁ i₂ : Fin (l + 1) =>
      Disjoint (Finset.univ.image (B i₁)) (Finset.univ.image (B i₂)) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hx₂
    have := hB (show Function.uncurry B (i₂, r₂) = Function.uncurry B (i₁, r₁) from heq)
    exact hne (congrArg Prod.fst this).symm
  -- Step 1: Evaluating esmvc at pt extracts coeff m0.
  have heval_eq : eval pt (esmvc a k l B) = (esmvc a k l B).coeff m0 := by
    have hsm := esmvc_isSetMultilinear a k l B
    have hpt_m0 : (∏ x : Fin n, pt x ^ m0 x) = 1 :=
      Finset.prod_eq_one fun x _ => by
        by_cases hxL : x ∈ L0
        · simp [pt, hxL]
        · have h0 : m0 x = 0 := by
            rw [finsupp_finset_sum_apply]
            refine Finset.sum_eq_zero fun i _ => ?_
            have : B i 0 ≠ x := fun h => hxL (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
            simp [this]
          simp [h0]
    have hother_zero : ∀ m ∈ (esmvc a k l B).support, m ≠ m0 →
        (∏ x : Fin n, pt x ^ m x) = 0 := by
      intro m hm hne
      obtain ⟨j, hj, rfl⟩ := hsm m hm
      have hex : ∃ i : Fin (l + 1), j i ≠ B i 0 := by
        by_contra hall
        push Not at hall
        exact hne (Finset.sum_congr rfl fun i _ => by rw [hall i])
      obtain ⟨i0, hi0⟩ := hex
      have hj_notin : j i0 ∉ L0 := by
        intro hmem
        obtain ⟨i1, _, heq⟩ := Finset.mem_image.mp hmem
        obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp (hj i0)
        have heq' : Function.uncurry B (i1, 0) = Function.uncurry B (i0, r0) := heq.trans hr0.symm
        have hpair := hB heq'
        have hi_eq : i1 = i0 := congrArg Prod.fst hpair
        subst hi_eq
        exact hi0 (heq.symm)
      have hj_supp : j i0 ∈ (∑ i : Fin (l + 1), Finsupp.single (j i) 1).support := by
        rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply, Finset.sum_eq_single i0]
        · simp
        · intro i _ hne'
          have : j i ≠ j i0 := fun h =>
            Finset.disjoint_left.mp (hdisj hne') (hj i) (h ▸ hj i0)
          simp [this]
        · intro hn; exact absurd (Finset.mem_univ i0) hn
      have hpos : (∑ i : Fin (l + 1), Finsupp.single (j i) 1) (j i0) ≠ 0 :=
        Finsupp.mem_support_iff.mp hj_supp
      exact Finset.prod_eq_zero (Finset.mem_univ (j i0))
        (by rw [show pt (j i0) = 0 by simp [pt, hj_notin], zero_pow hpos])
    rw [MvPolynomial.eval_eq']
    by_cases hm0_mem : m0 ∈ (esmvc a k l B).support
    · rw [Finset.sum_eq_single m0]
      · rw [hpt_m0, mul_one]
      · intro m hm hne; rw [hother_zero m hm hne, mul_zero]
      · intro hn; exact absurd hm0_mem hn
    · rw [MvPolynomial.notMem_support_iff.mp hm0_mem]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hne : m ≠ m0 := fun h => hm0_mem (h ▸ hm)
      rw [hother_zero m hm hne, mul_zero]
  -- Step 2: Evaluate the outer determinant at pt!
  rw [← heval_eq, esmvc, RingHom.map_det]
  have hmat :
      (eval pt).mapMatrix (esmvcMatrix a k l B) =
        Matrix.of fun (i col : Fin (l + 1)) =>
          (descVandermonde (fun r : Fin (k + 1) => a (B i r.succ))).det *
            descVandermonde (fun j : Fin (l + 1) => a (B j 0)) i col := by
    ext i col
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, esmvcMatrix, Matrix.of_apply,
      RingHom.map_det]
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin (k + 2))]
    · have h0 : ((esmvcInnerMatrix a k l B i col).map (eval pt)) 0 0 =
          a (B i 0) ^ (l - (col : ℕ)) := by
        have hmem : B i 0 ∈ L0 := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        simp [esmvcInnerMatrix, pt, hmem]
      have hsub :
          (((esmvcInnerMatrix a k l B i col).map (eval pt)).submatrix
            (0 : Fin (k + 2)).succAbove Fin.succ) =
          descVandermonde (fun r : Fin (k + 1) => a (B i r.succ)) := by
        ext r c
        simp [esmvcInnerMatrix, descVandermonde_apply, Fin.val_rev, Fin.val_succ]
      rw [h0, hsub, Fin.val_zero, pow_zero, one_mul, mul_comm, descVandermonde_apply, Fin.val_rev,
        Nat.add_sub_add_right]
    · intro r _ hr0
      have hnot : B i r ∉ L0 := by
        intro hmem
        obtain ⟨i1, _, heq⟩ := Finset.mem_image.mp hmem
        have hpair := hB (show Function.uncurry B (i1, 0) = Function.uncurry B (i, r) from heq)
        exact hr0 (congrArg Prod.snd hpair).symm
      have h0 : ((esmvcInnerMatrix a k l B i col).map (eval pt)) r 0 = 0 := by
        simp [esmvcInnerMatrix, pt, hnot]
      rw [h0, mul_zero, zero_mul]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [hmat]
  -- Factor out row scalar (descVandermonde ...).det from each row i of the (l+1)×(l+1) determinant!
  have hdiag_mul :
      (Matrix.of fun (i col : Fin (l + 1)) =>
          (descVandermonde (fun r : Fin (k + 1) => a (B i r.succ))).det *
            descVandermonde (fun j : Fin (l + 1) => a (B j 0)) i col) =
        Matrix.diagonal (fun i : Fin (l + 1) =>
          (descVandermonde (fun r : Fin (k + 1) => a (B i r.succ))).det) *
        descVandermonde (fun j : Fin (l + 1) => a (B j 0)) := by
    ext i col; simp [Matrix.diagonal_mul]
  rw [hdiag_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

/-- Over an integral domain, for injective `a` and disjoint `(k + 2)`-blocks `B`, every
set-multilinear monomial `∏_i x_{B i (r i)}` appears in `ESMVC^k_l[B]` with nonzero coefficient
(`property.smvan1-basic`). -/
theorem esmvc_coeff_tuple_ne_zero [IsDomain R] {a : Fin n → R} (ha : Function.Injective a)
    {k l : ℕ} {B : Fin (l + 1) → Fin (k + 2) → Fin n}
    (hB : Function.Injective (Function.uncurry B)) (r : Fin (l + 1) → Fin (k + 2)) :
    (esmvc a k l B).coeff (∑ i : Fin (l + 1), Finsupp.single (B i (r i)) 1) ≠ 0 := by
  classical
  -- Apply transpositions τ_i = Equiv.swap 0 (r i) within each block i!
  let B' : Fin (l + 1) → Fin (k + 2) → Fin n := fun i => B i ∘ Equiv.swap (0 : Fin (k + 2)) (r i)
  have hB'_inj : Function.Injective (Function.uncurry B') := by
    rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
    have hp := hB (show Function.uncurry B (i₁, Equiv.swap 0 (r i₁) c₁) =
      Function.uncurry B (i₂, Equiv.swap 0 (r i₂) c₂) from h)
    have hi : i₁ = i₂ := congrArg Prod.fst hp
    subst hi
    have hc : Equiv.swap (0 : Fin (k + 2)) (r i₁) c₁ = Equiv.swap 0 (r i₁) c₂ :=
      congrArg Prod.snd hp
    exact Prod.ext rfl ((Equiv.swap _ _).injective hc)
  -- Relate esmvc B' to (±1) • esmvc B by folding esmvc_perm_within across Fin (l + 1)!
  have hB'_eq : ∃ u : ℤˣ, esmvc a k l B' = u • esmvc a k l B := by
    suffices h : ∀ (s : Finset (Fin (l + 1))),
        ∃ u : ℤˣ, esmvc a k l (fun i => if i ∈ s then B' i else B i) = u • esmvc a k l B by
      obtain ⟨u, hu⟩ := h Finset.univ
      exact ⟨u, by simpa using hu⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert i0 s hi0 ih =>
      obtain ⟨u, hu⟩ := ih
      let Bcur : Fin (l + 1) → Fin (k + 2) → Fin n := fun i => if i ∈ s then B' i else B i
      have hupd : (fun i => if i ∈ insert i0 s then B' i else B i) =
          Function.update Bcur i0 (Bcur i0 ∘ Equiv.swap 0 (r i0)) := by
        ext i c
        by_cases hi : i = i0
        · subst hi; simp [Bcur, hi0, B']
        · simp [Bcur, hi]
      refine ⟨Equiv.Perm.sign (Equiv.swap 0 (r i0)) * u, ?_⟩
      rw [hupd, esmvc_perm_within, hu, mul_smul]
  obtain ⟨u, hu⟩ := hB'_eq
  have hfirst := esmvc_coeff_first a k l hB'_inj
  have hB'0 : ∀ i, B' i 0 = B i (r i) := fun i => by simp [B']
  simp_rw [hB'0] at hfirst
  have hdet1 : (descVandermonde (fun i : Fin (l + 1) => a (B i (r i)))).det ≠ 0 := by
    rw [det_descVandermonde_ne_zero_iff]
    intro i₁ i₂ h
    exact congrArg Prod.fst
      (hB (show Function.uncurry B (i₁, r i₁) = Function.uncurry B (i₂, r i₂) from ha h))
  have hdet2 : ∀ i : Fin (l + 1),
      (descVandermonde (fun c : Fin (k + 1) => a (B' i c.succ))).det ≠ 0 := fun i => by
    rw [det_descVandermonde_ne_zero_iff]
    intro c₁ c₂ h
    have hp := hB'_inj
      (show Function.uncurry B' (i, c₁.succ) = Function.uncurry B' (i, c₂.succ) from ha h)
    exact Fin.succ_injective _ (congrArg Prod.snd hp)
  have hne : (esmvc a k l B').coeff (∑ i : Fin (l + 1), Finsupp.single (B i (r i)) 1) ≠ 0 := by
    rw [hfirst]
    exact mul_ne_zero hdet1 (Finset.prod_ne_zero_iff.mpr fun i _ => hdet2 i)
  intro h0
  apply hne
  rw [hu, MvPolynomial.coeff_smul, h0, smul_zero]

/-- `ESMVC^k_l[B]` is nonzero for injective `a` and disjoint `(k + 2)`-blocks `B`
(`property.smvan1-basic`). -/
theorem esmvc_ne_zero [IsDomain R] {a : Fin n → R} (ha : Function.Injective a)
    {k l : ℕ} {B : Fin (l + 1) → Fin (k + 2) → Fin n}
    (hB : Function.Injective (Function.uncurry B)) :
    esmvc a k l B ≠ 0 := by
  have hne := esmvc_coeff_tuple_ne_zero ha hB (fun _ => 0)
  intro h0; rw [h0, mvCoeff_zero] at hne; exact hne rfl

end SetMultilinearDefs

/-! ### Vanishing, multi-cored form, and span characterization (`thm.smvan1`) -/

section SetMultilinearTheorem

variable {F : Type*} [Field F] {n : ℕ}

/-- **`ESMVC^k_l[B]` vanishes on `RFE^k_l` (symbolic form)** (`s.set-multiaffine.tex`, Claim
`claim.smvanone-vanishes`). -/
theorem esmvc_mem_rfeSymbolicIdeal (a : Fin n → F) (k l : ℕ)
    (B : Fin (l + 1) → Fin (k + 2) → Fin n) :
    esmvc a k l B ∈ rfeSymbolicIdeal a k l := by
  rw [mem_rfeSymbolicIdeal_iff, esmvc]
  let R := MvPolynomial (RFEParam k l) F
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  let φ : MvPolynomial (Fin n) F →+* K := MvPolynomial.eval₂Hom (algebraMap F K) (genericRFE a k l)
  change φ (esmvcMatrix a k l B).det = 0
  rw [RingHom.map_det]
  let A : Matrix (Fin (l + 1)) (Fin (l + 1)) K := φ.mapMatrix (esmvcMatrix a k l B)
  -- Kernel vector hVec: col c has power l - c, so hVec c = h_{l - c} = ι (X (Sum.inr c.rev)).
  let hVec : Fin (l + 1) → K := fun c => ι (X (Sum.inr c.rev))
  have hhVec_ne : hVec ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp only [hVec, Pi.zero_apply] at this
    exact (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr (X_ne_zero _) this
  have hAh : A *ᵥ hVec = 0 := by
    ext i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    -- Each entry A i col is the det of M_col := φ.mapMatrix (esmvcInnerMatrix a k l B i col),
    -- which differs ONLY in column 0 as col varies!
    -- By multilinearity in column 0, ∑ col, hVec col * det(M_col) = det(M_sum),
    -- whose column 0 is r ↦ genericDen(a_{B i r}) * genericRFE(B i r) = genericNum(a_{B i r}),
    -- which is a linear combination of columns 1 .. k+1!
    let baseMat : Matrix (Fin (k + 2)) (Fin (k + 2)) K :=
      Matrix.of fun r c =>
        if (c : ℕ) = 0 then 0 else algebraMap F K (a (B i r) ^ (k - ((c : ℕ) - 1)))
    have hA_col : ∀ col : Fin (l + 1),
        A i col = (baseMat.updateCol 0 (fun r =>
          algebraMap F K (a (B i r) ^ (l - (col : ℕ))) * genericRFE a k l (B i r))).det :=
      fun col => by
      simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply, esmvcMatrix, Matrix.of_apply,
        RingHom.map_det]
      congr 1
      ext r c
      by_cases hc : c = 0
      · subst hc; simp [esmvcInnerMatrix, φ]
      · simp [esmvcInnerMatrix, baseMat, hc, φ]
    have hsum_det :
        (∑ col : Fin (l + 1), A i col * hVec col) =
          (baseMat.updateCol 0 (fun r =>
            ∑ col : Fin (l + 1), hVec col *
              (algebraMap F K (a (B i r) ^ (l - (col : ℕ))) * genericRFE a k l (B i r)))).det := by
      rw [← Matrix.det_transpose]
      have hupdT :
          (baseMat.updateCol 0 (fun r =>
            ∑ col : Fin (l + 1), hVec col *
              (algebraMap F K (a (B i r) ^ (l - (col : ℕ))) * genericRFE a k l (B i r))))ᵀ =
          baseMatᵀ.updateRow 0 (∑ col : Fin (l + 1), hVec col • fun r =>
            algebraMap F K (a (B i r) ^ (l - (col : ℕ))) * genericRFE a k l (B i r)) := by
        ext c r
        by_cases hc : c = 0
        · subst hc; simp
        · simp [Matrix.updateRow_ne hc, Matrix.updateCol_ne hc]
      rw [hupdT, det_updateRow_finset_sum]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [Matrix.det_updateRow_smul, hA_col col, ← Matrix.det_transpose, mul_comm]
      congr 2
      ext c r
      by_cases hc : c = 0
      · subst hc; simp
      · simp [Matrix.updateRow_ne hc, Matrix.updateCol_ne hc]
    rw [hsum_det]
    -- Column 0 of the summed matrix equals r ↦ ι (genericNum a k l (B i r))!
    have hcol0 : ∀ r : Fin (k + 2),
        (∑ col : Fin (l + 1), hVec col *
          (algebraMap F K (a (B i r) ^ (l - (col : ℕ))) * genericRFE a k l (B i r))) =
        ∑ s : Fin (k + 1), ι (X (Sum.inl s.rev)) *
          algebraMap F K (a (B i r) ^ (k - (s : ℕ))) := fun r => by
      have h1 :
          (∑ col : Fin (l + 1), hVec col *
            (algebraMap F K (a (B i r) ^ (l - (col : ℕ))) * genericRFE a k l (B i r))) =
          ι (genericDen a k l (B i r)) * genericRFE a k l (B i r) := by
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        congr 1
        rw [genericDen_eq_sum, map_sum]
        refine Finset.sum_equiv Fin.revPerm (fun _ => by simp) fun col _ => ?_
        have hrev : (col.rev : ℕ) = l - col.1 := by simp [Fin.val_rev]
        have hC : algebraMap F K (a (B i r) ^ (l - col.1)) =
            ι (C (a (B i r) ^ (col.rev : ℕ))) := by rw [hrev]; rfl
        simp only [hVec, Fin.revPerm_apply, map_mul]
        rw [hC, mul_comm]
      have hden_ne : ι (genericDen a k l (B i r)) ≠ 0 :=
        (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr (genericDen_ne_zero a k l (B i r))
      rw [h1, genericRFE_apply, mul_div_cancel₀ _ hden_ne, genericNum_eq_sum, map_sum]
      symm
      refine Finset.sum_equiv Fin.revPerm (fun _ => by simp) fun s _ => ?_
      have hrev : (s.rev : ℕ) = k - s.1 := by simp [Fin.val_rev]
      have hC : algebraMap F K (a (B i r) ^ (k - s.1)) =
          ι (C (a (B i r) ^ (s.rev : ℕ))) := by rw [hrev]; rfl
      simp only [Fin.revPerm_apply, map_mul]
      rw [hC, mul_comm]
    -- Now column 0 is a linear combination of columns 1 .. k+1, so det = 0!
    rw [← Matrix.det_transpose]
    have hupdT2 :
        (baseMat.updateCol 0 (fun r =>
          ∑ col : Fin (l + 1), hVec col *
            (algebraMap F K (a (B i r) ^ (l - (col : ℕ))) * genericRFE a k l (B i r))))ᵀ =
        baseMatᵀ.updateRow 0 (∑ s : Fin (k + 1), ι (X (Sum.inl s.rev)) • baseMatᵀ s.succ) := by
      ext c r
      by_cases hc : c = 0
      · subst hc
        simp only [Matrix.transpose_apply, Matrix.updateCol_self, Matrix.updateRow_self,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, baseMat, Matrix.of_apply,
          Fin.val_succ, Nat.add_sub_cancel]
        rw [hcol0 r]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp
      · simp [Matrix.updateCol_ne hc, Matrix.updateRow_ne hc]
    rw [hupdT2, det_updateRow_finset_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Matrix.det_updateRow_smul]
    have hzero : (baseMatᵀ.updateRow 0 (baseMatᵀ s.succ)).det = 0 := by
      apply Matrix.det_zero_of_row_eq (i := 0) (j := s.succ) (Fin.succ_ne_zero s).symm
      ext r
      simp [Matrix.updateRow_self]
    rw [hzero, mul_zero]
  have hdetv : A.det • hVec = 0 := by
    calc A.det • hVec = (A.det • (1 : Matrix _ _ K)) *ᵥ hVec := by
          ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
      _ = (A.adjugate * A) *ᵥ hVec := by rw [Matrix.adjugate_mul]
      _ = A.adjugate *ᵥ (A *ᵥ hVec) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hAh, Matrix.mulVec_zero]
  exact (smul_eq_zero.mp hdetv).resolve_right hhVec_ne

/-- **`ESMVC^k_l[B]` vanishes on `RFE^k_l` (pointwise form)** (`s.set-multiaffine.tex`, Claim
`claim.smvanone-vanishes`). -/
theorem esmvc_mem_rfeVanishingIdeal (a : Fin n → F) (k l : ℕ)
    (B : Fin (l + 1) → Fin (k + 2) → Fin n) :
    esmvc a k l B ∈ rfeVanishingIdeal a k l :=
  rfeSymbolicIdeal_le_rfeVanishingIdeal a k l (esmvc_mem_rfeSymbolicIdeal a k l B)

/-- A polynomial `p` set-multilinear on `X_1, …, X_d` is `(c, t)`-multi-cored (`def.smcored`) if
there exist subsets `C_i ⊆ X_i` with `|C_i| ≤ c` such that every monomial of `p` depends on at
most `t` variables outside `⋃_i C_i`. -/
@[expose] def IsMultiCored {d : ℕ} (X : Fin d → Finset (Fin n)) (c t : ℕ)
    (p : MvPolynomial (Fin n) F) : Prop :=
  IsSetMultilinear X p ∧
  ∃ C : Fin d → Finset (Fin n),
    (∀ i : Fin d, C i ⊆ X i ∧ (C i).card ≤ c) ∧
    ∀ m ∈ p.support, (m.support \ Finset.univ.biUnion C).card ≤ t

/-- The set of `ESMVC^k_l` instantiations formed by choosing `(k + 2)`-subsets from each of
`X_1, …, X_{l+1}` (`thm.smvan1`). -/
@[expose] def esmvcFamily (a : Fin n → F) (k l : ℕ) (X : Fin (l + 1) → Finset (Fin n)) :
    Set (MvPolynomial (Fin n) F) :=
  {q | ∃ B : Fin (l + 1) → Fin (k + 2) → Fin n,
    (∀ i r, B i r ∈ X i) ∧ (∀ i, Function.Injective (B i)) ∧ q = esmvc a k l B}

/-- **Multi-cored reduction modulo `span(ESMVC^k_l(X))`** (`s.set-multiaffine.tex`, Claim
`claim.smvanone-multicoredform`):
every set-multilinear polynomial with partition `X_1, …, X_{l+1}` is congruent modulo the
`F`-linear span of `esmvcFamily a k l X` to a `(k + 1, l)`-multi-cored polynomial. -/
theorem exists_multicored_mod_esmvcSpan {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {X : Fin (l + 1) → Finset (Fin n)} (hdisj : Pairwise fun i j => Disjoint (X i) (X j))
    {p : MvPolynomial (Fin n) F} (hsm : IsSetMultilinear X p) :
    ∃ (q r : MvPolynomial (Fin n) F),
      p = q + r ∧ q ∈ Submodule.span F (esmvcFamily a k l X) ∧ IsMultiCored X (k + 1) l r := by
  classical
  -- Case 1: Some block X i₀ has card ≤ k + 1. Then p is ALREADY (k+1, l)-multi-cored!
  by_cases hsmall : ∃ i0 : Fin (l + 1), (X i0).card ≤ k + 1
  · obtain ⟨i0, hi0⟩ := hsmall
    refine ⟨0, p, by simp, Submodule.zero_mem _, hsm,
      fun i => if i = i0 then X i0 else ∅,
      fun i => by by_cases h : i = i0 <;> simp [h, hi0], ?_⟩
    intro m hm
    obtain ⟨j, hj, rfl⟩ := hsm m hm
    have hj0_in : j i0 ∈ Finset.univ.biUnion (fun i => if i = i0 then X i0 else ∅) :=
      Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, by simp [hj i0]⟩
    have hsub : (∑ i : Fin (l + 1), Finsupp.single (j i) 1).support \
        Finset.univ.biUnion (fun i => if i = i0 then X i0 else ∅) ⊆
        (Finset.univ.erase i0).image j := by
      intro x hx
      have ⟨hx_supp, hx_not⟩ := Finset.mem_sdiff.mp hx
      rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hx_supp
      have hex : ∃ i : Fin (l + 1), j i = x := by
        by_contra hno; push Not at hno
        exact hx_supp (Finset.sum_eq_zero fun i _ => by simp [hno i])
      obtain ⟨i, rfl⟩ := hex
      have hne : i ≠ i0 := fun h => hx_not (h ▸ hj0_in)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  -- Case 2: Every block X i has card ≥ k + 2. Pick C i ⊆ X i of size k + 1 for every i!
  push Not at hsmall
  have hge : ∀ i : Fin (l + 1), k + 1 ≤ (X i).card := fun i => by have := hsmall i; omega
  choose C hCsub hCcard using fun i => Finset.exists_subset_card_eq (hge i)
  let U : Finset (Fin n) := Finset.univ.biUnion C
  -- Violating monomials have all l + 1 variables outside U (j i ∈ X i \ C i for all i).
  -- Each such tuple j defines B_j by inserting j i at 0 before an enumeration of C i.
  let bad : Finset (Fin n →₀ ℕ) := p.support.filter fun m => l < (m.support \ U).card
  -- For each m ∈ bad, extract the unique j : Fin (l+1) → Fin n with j i ∈ X i \ C i.
  have hbad_tuple : ∀ m ∈ bad, ∃ j : Fin (l + 1) → Fin n,
      (∀ i, j i ∈ X i \ C i) ∧ m = ∑ i : Fin (l + 1), Finsupp.single (j i) 1 := by
    intro m hm
    have ⟨hm_supp, hm_gt⟩ := Finset.mem_filter.mp hm
    obtain ⟨j, hj, rfl⟩ := hsm m hm_supp
    refine ⟨j, fun i => Finset.mem_sdiff.mpr ⟨hj i, fun hiC => ?_⟩, rfl⟩
    -- If j i ∈ C i ⊆ U, then (m.support \ U).card ≤ l, contradiction!
    have hji_U : j i ∈ U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hiC⟩
    have hsub : (∑ t : Fin (l + 1), Finsupp.single (j t) 1).support \ U ⊆
        (Finset.univ.erase i).image j := by
      intro x hx
      have ⟨hx_supp, hx_not⟩ := Finset.mem_sdiff.mp hx
      rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hx_supp
      have hex : ∃ t : Fin (l + 1), j t = x := by
        by_contra hno; push Not at hno
        exact hx_supp (Finset.sum_eq_zero fun t _ => by simp [hno t])
      obtain ⟨t, rfl⟩ := hex
      exact Finset.mem_image.mpr
        ⟨t, Finset.mem_erase.mpr ⟨fun h => hx_not (h ▸ hji_U), Finset.mem_univ _⟩, rfl⟩
    have hle : ((∑ t : Fin (l + 1), Finsupp.single (j t) 1).support \ U).card ≤ l := by
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    omega
  choose jOf hjOf_mem hjOf_eq using fun (m : ↥bad) => hbad_tuple m.1 m.2
  -- For each m : ↥bad, build B m : Fin (l+1) → Fin (k+2) → Fin n with B m i 0 = jOf m i
  -- and B m i (r.succ) enumerating C i.
  let eC : ∀ i : Fin (l + 1), Fin (k + 1) ≃ ↥(C i) :=
    fun i => (Fintype.equivFinOfCardEq ((Fintype.card_coe (C i)).trans (hCcard i))).symm
  let BOf : ↥bad → Fin (l + 1) → Fin (k + 2) → Fin n := fun m i =>
    Fin.cons (jOf m i) (fun r : Fin (k + 1) => (eC i r).1)
  have hBOf_mem : ∀ m i r, BOf m i r ∈ X i := fun m i r =>
    Fin.cases (Finset.mem_sdiff.mp (hjOf_mem m i)).1 (fun r' => hCsub i (eC i r').2) r
  have hBOf_inj : ∀ m, Function.Injective (Function.uncurry (BOf m)) := by
    intro m ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
    dsimp only [Function.uncurry] at heq
    have hi : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) (hBOf_mem m i₁ r₁) (heq ▸ hBOf_mem m i₂ r₂)
    subst hi
    refine Prod.ext rfl ?_
    rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨r₁', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨r₂', rfl⟩
      · rfl
      · exfalso
        have h1 : jOf m i₁ = (eC i₁ r₂').1 := by simpa [BOf] using heq
        exact (Finset.mem_sdiff.mp (hjOf_mem m i₁)).2 (h1 ▸ (eC i₁ r₂').2)
    · rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨r₂', rfl⟩
      · exfalso
        have h1 : (eC i₁ r₁').1 = jOf m i₁ := by simpa [BOf] using heq
        exact (Finset.mem_sdiff.mp (hjOf_mem m i₁)).2 (h1 ▸ (eC i₁ r₁').2)
      · have h1 : (eC i₁ r₁').1 = (eC i₁ r₂').1 := by simpa [BOf] using heq
        exact congrArg Fin.succ ((eC i₁).injective (Subtype.ext h1))
  let qOf : ↥bad → MvPolynomial (Fin n) F := fun m => esmvc a k l (BOf m)
  have hqOf_mem : ∀ m : ↥bad, qOf m ∈ esmvcFamily a k l X := fun m =>
    ⟨BOf m, hBOf_mem m, fun i r₁ r₂ h => congrArg Prod.snd
      (hBOf_inj m
        (show Function.uncurry (BOf m) (i, r₁) = Function.uncurry (BOf m) (i, r₂) from h)),
      rfl⟩
  have hqOf_coeff_ne : ∀ m : ↥bad, (qOf m).coeff m.1 ≠ 0 := fun m => by
    have h1 := esmvc_coeff_tuple_ne_zero ha (hBOf_inj m) (fun _ => 0)
    have hm_eq : (∑ i : Fin (l + 1), Finsupp.single (BOf m i 0) 1) = m.1 := by
      rw [hjOf_eq m]; rfl
    rwa [hm_eq] at h1
  -- Crucial property: the ONLY monomial in qOf m with > l variables outside U is m.1 itself!
  have hqOf_only_bad : ∀ (m : ↥bad) (m' : Fin n →₀ ℕ),
      m' ∈ (qOf m).support → l < (m'.support \ U).card → m' = m.1 := by
    intro m m' hm' hgt
    obtain ⟨j', hj', rfl⟩ := esmvc_isSetMultilinear a k l (BOf m) m' hm'
    rw [hjOf_eq m]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (hj' i)
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · simp [BOf, ← hr]
    · exfalso
      have hj'_U : j' i ∈ U :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [BOf, ← hr]⟩
      have hsub : (∑ t : Fin (l + 1), Finsupp.single (j' t) 1).support \ U ⊆
          (Finset.univ.erase i).image j' := by
        intro x hx
        have ⟨hx_supp, hx_not⟩ := Finset.mem_sdiff.mp hx
        rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hx_supp
        have hex : ∃ t : Fin (l + 1), j' t = x := by
          by_contra hno; push Not at hno
          exact hx_supp (Finset.sum_eq_zero fun t _ => by simp [hno t])
        obtain ⟨t, rfl⟩ := hex
        exact Finset.mem_image.mpr
          ⟨t, Finset.mem_erase.mpr ⟨fun h => hx_not (h ▸ hj'_U), Finset.mem_univ _⟩, rfl⟩
      have hle : ((∑ t : Fin (l + 1), Finsupp.single (j' t) 1).support \ U).card ≤ l := by
        refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      omega
  -- Subtract ∑ m : ↥bad, (p.coeff m / (qOf m).coeff m) • qOf m from p!
  let q : MvPolynomial (Fin n) F := ∑ m : ↥bad, (p.coeff m.1 / (qOf m).coeff m.1) • qOf m
  let r : MvPolynomial (Fin n) F := p - q
  have hq_span : q ∈ Submodule.span F (esmvcFamily a k l X) :=
    Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span (hqOf_mem m))
  have hq_sm : IsSetMultilinear X q := by
    intro m' hm'
    obtain ⟨m, _, hmm'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
    have hm'_q := MvPolynomial.support_smul hmm'
    obtain ⟨j, hj, rfl⟩ := esmvc_isSetMultilinear a k l (BOf m) m' hm'_q
    exact ⟨j, fun i => by
      obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp (hj i)
      exact hidx ▸ hBOf_mem m i idx, rfl⟩
  have hr_sm : IsSetMultilinear X r := by
    intro m' hm'
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hm'
    by_cases hp0 : p.coeff m' = 0
    · have hq0 : q.coeff m' ≠ 0 := by intro h; simp [hp0, h] at hm'
      exact hq_sm m' (MvPolynomial.mem_support_iff.mpr hq0)
    · exact hsm m' (MvPolynomial.mem_support_iff.mpr hp0)
  refine ⟨q, r, by simp [r], hq_span, hr_sm, C, fun i => ⟨hCsub i, le_of_eq (hCcard i)⟩, ?_⟩
  intro m' hm'
  by_contra hgt
  push Not at hgt
  have hr_coeff : r.coeff m' =
      p.coeff m' - ∑ m : ↥bad, (p.coeff m.1 / (qOf m).coeff m.1) * (qOf m).coeff m' := by
    simp [r, q]
  have hne : r.coeff m' ≠ 0 := MvPolynomial.mem_support_iff.mp hm'
  rw [hr_coeff] at hne
  by_cases hm'_bad : m' ∈ bad
  · rw [Finset.sum_eq_single ⟨m', hm'_bad⟩] at hne
    · rw [div_mul_cancel₀ _ (hqOf_coeff_ne ⟨m', hm'_bad⟩), sub_self] at hne
      exact hne rfl
    · intro m _ hne_m
      have h0 : (qOf m).coeff m' = 0 := by
        by_contra hnz
        have heq := hqOf_only_bad m m' (MvPolynomial.mem_support_iff.mpr hnz) hgt
        exact hne_m (Subtype.ext heq.symm)
      rw [h0, mul_zero]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · have hp0 : p.coeff m' = 0 := by
      by_contra hnz
      exact hm'_bad (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hnz, hgt⟩)
    have hsum0 : (∑ m : ↥bad, (p.coeff m.1 / (qOf m).coeff m.1) * (qOf m).coeff m') = 0 :=
      Finset.sum_eq_zero fun m _ => by
        have h0 : (qOf m).coeff m' = 0 := by
          by_contra hnz
          have heq := hqOf_only_bad m m' (MvPolynomial.mem_support_iff.mpr hnz) hgt
          exact hm'_bad (heq ▸ m.2)
        rw [h0, mul_zero]
    rw [hp0, hsum0, sub_self] at hne
    exact hne rfl

/-- **RFE hits multi-cored set-multilinear polynomials (symbolic form)** (`s.set-multiaffine.tex`,
Claim `claim.rfe-hits-multicored`):
every nonzero `(k + 1, l)`-multi-cored polynomial set-multilinear on `X_1, …, X_{l+1}` is
symbolically hit by `RFE^k_l`. -/
theorem rfe_hits_multicored_symbolic {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {X : Fin (l + 1) → Finset (Fin n)} (hdisj : Pairwise fun i j => Disjoint (X i) (X j))
    {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) (hmc : IsMultiCored X (k + 1) l p) :
    RFESymbolicHits a k l p := by
  classical
  obtain ⟨hsm, C, hC, hCmon⟩ := hmc
  let U : Finset (Fin n) := Finset.univ.biUnion C
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  -- Pick m ∈ p.support maximizing (m.support \ U).card.
  obtain ⟨m, hm, hm_max⟩ :=
    p.support.exists_max_image (fun m : Fin n →₀ ℕ => (m.support \ U).card) hne
  obtain ⟨j, hj, hmeq⟩ := hsm m hm
  have hm_supp_eq : m.support = Finset.univ.image j := by
    ext x
    rw [hmeq, Finsupp.mem_support_iff, finsupp_finset_sum_apply, Finset.mem_image]
    constructor
    · intro hx
      by_contra hno; push Not at hno
      exact hx (Finset.sum_eq_zero fun i _ => by simp [hno i (Finset.mem_univ i)])
    · rintro ⟨i, _, rfl⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne'
        have : j i' ≠ j i := fun h => Finset.disjoint_left.mp (hdisj hne') (hj i') (h ▸ hj i)
        simp [this]
      · intro hn; exact absurd (Finset.mem_univ i) hn
  -- Since (m.support \ U).card ≤ l < l + 1 = (univ.image j).card, some j i0 lies in U, hence C i0.
  have hex_in : ∃ i0 : Fin (l + 1), j i0 ∈ C i0 := by
    by_contra hno; push Not at hno
    have hsub : Finset.univ.image j ⊆ m.support \ U := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_sdiff.mpr ⟨hm_supp_eq ▸ hx, fun hU => ?_⟩
      obtain ⟨i', _, hi'⟩ := Finset.mem_biUnion.mp hU
      have hieq : i' = i := by
        by_contra hne'
        exact Finset.disjoint_left.mp (hdisj hne') ((hC i').1 hi') (hj i)
      exact hno i (hieq ▸ hi')
    have hj_inj : Function.Injective j := fun i₁ i₂ h => by
      by_contra hne'
      exact Finset.disjoint_left.mp (hdisj hne') (hj i₁) (h ▸ hj i₂)
    have hcard := (Finset.card_le_card hsub).trans (hCmon m hm)
    rw [Finset.card_image_of_injective _ hj_inj, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨i0, hi0C⟩ := hex_in
  let L : Finset (Fin n) := (Finset.univ.erase i0).image j
  let K : Finset (Fin n) := (C i0).erase (j i0)
  have hKL : Disjoint K L := by
    rw [Finset.disjoint_left]
    intro x hxK hxL
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxL
    have hi_ne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    exact Finset.disjoint_left.mp (hdisj hi_ne) (hj i) ((hC i0).1 (Finset.mem_erase.mp hxK).2)
  have hKcard : K.card ≤ k := by
    rw [Finset.card_erase_of_mem hi0C]
    have := (hC i0).2; omega
  have hLcard : L.card ≤ l := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hmul : IsMultilinear p := IsSetMultilinear.isMultilinear hdisj hsm
  -- Show patternCoeff dStar p = C (p.coeff m) * X (j i0) (a single nonzero monomial).
  let dStar : DegreePattern (K ∪ L) := fun x => if x.1 ∈ L then 1 else 0
  have hext : IsExtremal K L p dStar := by
    rintro d ⟨m', hm', hmatch'⟩ hle hge
    ext ⟨x, hx⟩
    by_cases hxL : x ∈ L
    · have h1 := hge x hxL
      have h2 : m' x ≤ 1 := isMultilinear_iff_support.mp hmul m' hm' x
      have h3 : m' x = d ⟨x, hx⟩ := hmatch' ⟨x, hx⟩
      simp only [dStar, ite_eq_left hxL] at h1 ⊢
      omega
    · have hxK : x ∈ K := (Finset.mem_union.mp hx).resolve_right hxL
      have h1 := hle x hxK
      simp only [dStar, ite_eq_right hxL] at h1 ⊢
      omega
  have hpat : patternCoeff dStar p = monomial (Finsupp.single (j i0) 1) (p.coeff m) := by
    have hmatch_m : matchesPattern dStar m := fun ⟨x, hx⟩ => by
      by_cases hxL : x ∈ L
      · simp only [dStar, ite_eq_left hxL]
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxL
        rw [hmeq, finsupp_finset_sum_apply, Finset.sum_eq_single i]
        · simp
        · intro i' _ hne'
          have : j i' ≠ j i := fun h => Finset.disjoint_left.mp (hdisj hne') (hj i') (h ▸ hj i)
          simp [this]
        · intro hn; exact absurd (Finset.mem_univ i) hn
      · simp only [dStar, ite_eq_right hxL]
        have hxK : x ∈ K := (Finset.mem_union.mp hx).resolve_right hxL
        have ⟨hxne, hxC⟩ := Finset.mem_erase.mp hxK
        rw [hmeq, finsupp_finset_sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hjne : j i ≠ x := by
          by_cases hi : i = i0
          · subst hi; exact Ne.symm hxne
          · intro heq; exact Finset.disjoint_left.mp (hdisj hi) (hj i) (heq ▸ (hC i0).1 hxC)
        simp [hjne]
    have hunique : ∀ m' ∈ p.support, matchesPattern dStar m' → m' = m := by
      intro m' hm' hmatch'
      obtain ⟨j', hj', hmeq'⟩ := hsm m' hm'
      -- For every i ≠ i0, j i ∈ L so j i appears in m', hence j' i = j i!
      have hj'_ne : ∀ i : Fin (l + 1), i ≠ i0 → j' i = j i := fun i hi => by
        have hjiL : j i ∈ L :=
          Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩
        have hm'1 := hmatch' ⟨j i, Finset.mem_union_right K hjiL⟩
        simp only [dStar, ite_eq_left hjiL] at hm'1
        have hji_supp : j i ∈ m'.support := Finsupp.mem_support_iff.mpr (by omega)
        rw [hmeq', Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hji_supp
        have hex : ∃ t : Fin (l + 1), j' t = j i := by
          by_contra hno; push Not at hno
          exact hji_supp (Finset.sum_eq_zero fun t _ => by simp [hno t])
        obtain ⟨t, ht⟩ := hex
        have hti : t = i := by
          by_contra hne'
          exact Finset.disjoint_left.mp (hdisj hne') (hj' t) (ht ▸ hj i)
        exact hti ▸ ht
      -- Now j' i0 must lie in C i0 (otherwise m'.support \ U strictly contains m.support \ U).
      have hj'0_C : j' i0 ∈ C i0 := by
        by_contra hnotC
        have hj'0_notU : j' i0 ∉ U := by
          intro hU
          obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hU
          have hti : t = i0 := by
            by_contra hne'
            exact Finset.disjoint_left.mp (hdisj hne') ((hC t).1 ht) (hj' i0)
          exact hnotC (hti ▸ ht)
        have hsub : m.support \ U ⊂ m'.support \ U := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨j' i0, Finset.mem_sdiff.mpr ⟨?_, hj'0_notU⟩, ?_⟩
            · rw [hmeq', Finsupp.mem_support_iff, finsupp_finset_sum_apply,
                Finset.sum_eq_single i0]
              · simp
              · intro t _ hne'
                have : j' t ≠ j' i0 :=
                  fun h => Finset.disjoint_left.mp (hdisj hne') (hj' t) (h ▸ hj' i0)
                simp [this]
              · intro hn; exact absurd (Finset.mem_univ i0) hn
            · intro hmem
              have hx := (Finset.mem_sdiff.mp hmem).1
              rw [hm_supp_eq] at hx
              obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hx
              have hti : t = i0 := by
                by_contra hne'
                exact Finset.disjoint_left.mp (hdisj hne') (hj t) (ht ▸ hj' i0)
              subst hti
              exact hnotC (ht ▸ hi0C)
          · intro x hx
            have ⟨hxm, hxnotU⟩ := Finset.mem_sdiff.mp hx
            rw [hm_supp_eq] at hxm
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxm
            have htne : t ≠ i0 :=
              fun h => hxnotU (Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, h ▸ hi0C⟩)
            refine Finset.mem_sdiff.mpr ⟨?_, hxnotU⟩
            rw [hmeq', Finsupp.mem_support_iff, finsupp_finset_sum_apply,
              Finset.sum_eq_single t]
            · simp [hj'_ne t htne]
            · intro s _ hne'
              have : j' s ≠ j t :=
                fun h => Finset.disjoint_left.mp (hdisj hne') (hj' s) (h ▸ hj t)
              simp [this]
            · intro hn; exact absurd (Finset.mem_univ t) hn
        have hlt := Finset.card_lt_card hsub
        have hle := hm_max m' hm'
        omega
      -- Since j' i0 ∈ C i0 and m' vanishes on K = (C i0).erase (j i0), j' i0 = j i0.
      have hj'0_eq : j' i0 = j i0 := by
        by_contra hne0
        have hj'K : j' i0 ∈ K := Finset.mem_erase.mpr ⟨hne0, hj'0_C⟩
        have hj'notL : j' i0 ∉ L := Finset.disjoint_left.mp hKL hj'K
        have h0 := hmatch' ⟨j' i0, Finset.mem_union_left L hj'K⟩
        simp only [dStar, ite_eq_right hj'notL] at h0
        rw [hmeq', finsupp_finset_sum_apply, Finset.sum_eq_single i0] at h0
        · simp at h0
        · intro t _ hne'
          have : j' t ≠ j' i0 :=
            fun h => Finset.disjoint_left.mp (hdisj hne') (hj' t) (h ▸ hj' i0)
          simp [this]
        · intro hn; exact absurd (Finset.mem_univ i0) hn
      rw [hmeq', hmeq]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = i0
      · subst hi; rw [hj'0_eq]
      · rw [hj'_ne i hi]
    rw [patternCoeff_eq_sum, Finset.sum_eq_single m]
    · refine congrArg (fun e => monomial e (p.coeff m)) ?_
      ext x
      rw [Finsupp.filter_apply, hmeq, finsupp_finset_sum_apply]
      by_cases hx : x = j i0
      · subst hx
        have hnotKL : j i0 ∉ K ∪ L := by
          intro hmem
          rcases Finset.mem_union.mp hmem with hK | hL
          · exact (Finset.mem_erase.mp hK).1 rfl
          · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hL
            exact Finset.disjoint_left.mp (hdisj (Finset.mem_erase.mp ht).1) (hj t) (heq ▸ hj i0)
        rw [ite_eq_left hnotKL, Finset.sum_eq_single i0]
        · intro t _ hne'
          have : j t ≠ j i0 := fun h => Finset.disjoint_left.mp (hdisj hne') (hj t) (h ▸ hj i0)
          simp [this]
        · intro hn; exact absurd (Finset.mem_univ i0) hn
      · rw [Finsupp.single_eq_of_ne hx]
        by_cases hnot : x ∉ K ∪ L
        · rw [ite_eq_left hnot]
          refine Finset.sum_eq_zero fun t _ => ?_
          have hjne : j t ≠ x := by
            intro heq
            have htne : t ≠ i0 := fun h => hx (heq.symm.trans (congrArg j h))
            exact hnot (Finset.mem_union_right K (Finset.mem_image.mpr
              ⟨t, Finset.mem_erase.mpr ⟨htne, Finset.mem_univ _⟩, heq⟩))
          simp [hjne]
        · rw [ite_eq_right hnot]
    · intro m' hm' hne'
      exfalso; rw [Finset.mem_filter] at hm'; exact hne' (hunique m' hm'.1 hm'.2)
    · intro hn; exfalso; exact hn (Finset.mem_filter.mpr ⟨hm, hmatch_m⟩)
  have hj0_notKL : j i0 ∉ K ∪ L := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hK | hL
    · exact (Finset.mem_erase.mp hK).1 rfl
    · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hL
      exact Finset.disjoint_left.mp (hdisj (Finset.mem_erase.mp ht).1) (hj t) (heq ▸ hj i0)
  have heval_ne : eval (fun i => (1 : F) * rfeTestPoint a K L i) (patternCoeff dStar p) ≠ 0 := by
    rw [hpat, MvPolynomial.eval_monomial, Finsupp.prod_single_index (by simp), pow_one, one_mul]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (rfeTestPoint_ne_zero ha K L hj0_notKL)
  have hhit := zoom_lemma_symbolic ha K L hext heval_ne
  intro hmem
  exact hhit (rfeSymbolicIdeal_antitone hKcard hLcard hmem)

/-- **RFE hits multi-cored set-multilinear polynomials (pointwise form over infinite fields)**
(`s.set-multiaffine.tex`, Claim `claim.rfe-hits-multicored`). -/
theorem rfe_hits_multicored [Infinite F] {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {X : Fin (l + 1) → Finset (Fin n)} (hdisj : Pairwise fun i j => Disjoint (X i) (X j))
    {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) (hmc : IsMultiCored X (k + 1) l p) :
    RFEHits a k l p :=
  rfeHits_iff_rfeSymbolicHits.mpr (rfe_hits_multicored_symbolic ha hdisj hp hmc)

/-- **Characterization of degree-`(l + 1)` set-multilinear polynomials in `Van[RFE^k_l]`
(symbolic form)** (`s.set-multiaffine.tex`, Theorem `thm.smvan1`):
the set-multilinear polynomials with partition `X_1 ⊔ ⋯ ⊔ X_{l+1}` in `rfeSymbolicIdeal a k l`
equal the `F`-linear span of `esmvcFamily a k l X`. -/
theorem setMultilinear_vanishing_eq_span_esmvc_symbolic {a : Fin n → F}
    (ha : Function.Injective a) {k l : ℕ}
    {X : Fin (l + 1) → Finset (Fin n)} (hdisj : Pairwise fun i j => Disjoint (X i) (X j))
    (p : MvPolynomial (Fin n) F) :
    (IsSetMultilinear X p ∧ p ∈ rfeSymbolicIdeal a k l) ↔
      p ∈ Submodule.span F (esmvcFamily a k l X) := by
  constructor
  · rintro ⟨hsm, hp_ideal⟩
    obtain ⟨q, r, rfl, hq_span, hr_mc⟩ := exists_multicored_mod_esmvcSpan ha hdisj hsm
    have hq_ideal : q ∈ rfeSymbolicIdeal a k l := by
      refine Submodule.span_induction (p := fun x _ => x ∈ rfeSymbolicIdeal a k l)
        ?_ (Submodule.zero_mem _) (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hx)
        hq_span
      rintro _ ⟨B, _, _, rfl⟩
      exact esmvc_mem_rfeSymbolicIdeal a k l B
    have hr_ideal : r ∈ rfeSymbolicIdeal a k l := by
      have : r = (q + r) - q := by ring
      rw [this]
      exact Submodule.sub_mem _ hp_ideal hq_ideal
    have hr0 : r = 0 := by
      by_contra hne
      exact rfe_hits_multicored_symbolic ha hdisj hne hr_mc hr_ideal
    simpa [hr0] using hq_span
  · intro hp_span
    refine ⟨?_, ?_⟩
    · refine Submodule.span_induction (p := fun q _ => IsSetMultilinear X q) ?_ ?_ ?_ ?_ hp_span
      · rintro _ ⟨B, hBmem, _, rfl⟩ m hm
        obtain ⟨j, hj, rfl⟩ := esmvc_isSetMultilinear a k l B m hm
        exact ⟨j, fun i => by
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (hj i)
          exact hr ▸ hBmem i r, rfl⟩
      · intro m hm; simp at hm
      · intro x y _ _ hx hy m hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · exact hx m h1
        · exact hy m h2
      · intro c x _ hx m hm
        exact hx m (MvPolynomial.support_smul hm)
    · refine Submodule.span_induction (p := fun x _ => x ∈ rfeSymbolicIdeal a k l)
        ?_ (Submodule.zero_mem _) (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hx)
        hp_span
      rintro _ ⟨B, _, _, rfl⟩
      exact esmvc_mem_rfeSymbolicIdeal a k l B

/-- **Characterization of degree-`(l + 1)` set-multilinear polynomials in `Van[RFE^k_l]`
(pointwise form over infinite fields)** (`s.set-multiaffine.tex`, Theorem `thm.smvan1`). -/
theorem setMultilinear_vanishing_eq_span_esmvc [Infinite F] {a : Fin n → F}
    (ha : Function.Injective a) {k l : ℕ}
    {X : Fin (l + 1) → Finset (Fin n)} (hdisj : Pairwise fun i j => Disjoint (X i) (X j))
    (p : MvPolynomial (Fin n) F) :
    (IsSetMultilinear X p ∧ p ∈ rfeVanishingIdeal a k l) ↔
      p ∈ Submodule.span F (esmvcFamily a k l X) := by
  rw [rfeVanishingIdeal_eq_rfeSymbolicIdeal]
  exact setMultilinear_vanishing_eq_span_esmvc_symbolic ha hdisj p

/-- **Tight minimum partition-class size corollary** (`s.set-multiaffine.tex` L174-176):
no nonzero set-multilinear polynomial of degree `l + 1` in `Van[RFE^k_l]` can have any partition
class of size strictly less than `k + 2`. -/
theorem rfe_hits_setMultilinear_small_class_symbolic {a : Fin n → F} (ha : Function.Injective a)
    {k l : ℕ} {X : Fin (l + 1) → Finset (Fin n)}
    (hdisj : Pairwise fun i j => Disjoint (X i) (X j))
    {i0 : Fin (l + 1)} (hsmall : (X i0).card < k + 2)
    {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) (hsm : IsSetMultilinear X p) :
    RFESymbolicHits a k l p := by
  intro hp_ideal
  have hspan := (setMultilinear_vanishing_eq_span_esmvc_symbolic ha hdisj p).mp ⟨hsm, hp_ideal⟩
  have hempty : esmvcFamily a k l X = ∅ := by
    ext q
    simp only [esmvcFamily, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨B, hBmem, hBinj, _⟩
    have hcard : k + 2 ≤ (X i0).card := by
      have hsub : Finset.univ.image (B i0) ⊆ X i0 := fun x hx => by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact hBmem i0 r
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (hBinj i0), Finset.card_univ, Fintype.card_fin] at this
      exact this
    omega
  rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hspan
  exact hp hspan

end SetMultilinearTheorem

end Papers.arxiv_2211_01062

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

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Generating Set for the Vanishing Ideal of RFE

This module formalizes Section 2 (`s.gens.tex`) and Theorem 2 (`thm.ideal.generators` in
`s.intro.tex`):

- `evc_mem_rfeSymbolicIdeal`, `evc_mem_rfeVanishingIdeal` (`claim.vangen-vanishes`): every
  Elementary Vandermonde Circulation `EVC^k_l[idx]` belongs to the vanishing ideal of `RFE^k_l`.
- `evc_eq_zero_of_not_injective`, `evc_perm`, `evc_isMultilinear`, `evc_isHomogeneous`,
  `evc_coeff_first`, `evc_coeff_subset_ne_zero`, `evc_ne_zero`, `evc_support_card`
  (`property.vangen.basic`): skew-symmetry, multilinearity, homogeneity of degree `l + 1`,
  exact Vandermonde product coefficient formula, nonvanishing of every multilinear monomial, and
  exact sparseness `C(k + l + 2, l + 1)`.
- `evc_example_zero_one` (`s.intro.tex` Example 3) and `evc_linear_dependency`
  (`eq.generator.dependencies`).
- `exists_cored_mod_evcCoreIdeal` (`lem.vangen-coredform`, `lem.vangen-coredform.claim`):
  reduction modulo the core-based EVC ideal to a `(k + 1, l)`-cored polynomial.
- `rfeSymbolicIdeal_eq_span_evc`, `rfeVanishingIdeal_eq_span_evc`,
  `rfeSymbolicIdeal_eq_evcCoreIdeal`, `evcCoreFinset_min_size` (`thm.ideal.generators`):
  the EVC polynomials generate `Van[RFE^k_l]`, and fixing a `(k + 1)`-element core yields a
  generating set of minimum cardinality `C(n - (k + 1), l + 1)`.
- `rfe_hits_low_support_symbolic`, `rfe_hits_low_degree_symbolic`: minimum degree and support
  bounds (`l + 1`).
-/

public section

open scoped Polynomial BigOperators Matrix

namespace Papers.arxiv_2211_01062

open Finset MvPolynomial

private theorem finsupp_degree_eq_weight {σ : Type*} (m : σ →₀ ℕ) :
    m.degree = Finsupp.weight 1 m := by
  simp [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]

private theorem finsupp_degree_add {σ : Type*} (m₁ m₂ : σ →₀ ℕ) :
    (m₁ + m₂).degree = m₁.degree + m₂.degree := by
  simp [finsupp_degree_eq_weight, map_add]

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

/-! ### Vanishing of Elementary Vandermonde Circulations (`claim.vangen-vanishes`) -/

section EVCVanishing

variable {F : Type*} [Field F] {n : ℕ}

/-- **EVC polynomials vanish on RFE (symbolic form)** (`s.gens.tex`, Proposition
`claim.vangen-vanishes`): every `EVC^k_l[idx]` belongs to `rfeSymbolicIdeal a k l`. -/
theorem evc_mem_rfeSymbolicIdeal (a : Fin n → F) (k l : ℕ) (idx : Fin (k + l + 2) → Fin n) :
    evc a k l idx ∈ rfeSymbolicIdeal a k l := by
  rw [mem_rfeSymbolicIdeal_iff, evc_eq_det]
  let R := MvPolynomial (RFEParam k l) F
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  let φ : MvPolynomial (Fin n) F →+* K := MvPolynomial.eval₂Hom (algebraMap F K) (genericRFE a k l)
  change φ (evcMatrix a k l idx).det = 0
  rw [RingHom.map_det]
  let M : Matrix (Fin (k + l + 2)) (Fin (k + l + 2)) K := φ.mapMatrix (evcMatrix a k l idx)
  let v : Fin (k + l + 2) → K := fun c =>
    if h : (c : ℕ) < l + 1 then
      ι (X (Sum.inr ⟨l - (c : ℕ), by omega⟩))
    else
      - ι (X (Sum.inl ⟨k - ((c : ℕ) - (l + 1)), by omega⟩))
  have hv_ne : v ≠ 0 := by
    intro h0
    have hv0 := congrFun h0 ⟨0, by omega⟩
    simp only [v, Pi.zero_apply, Nat.zero_lt_succ, ↓reduceDIte] at hv0
    have hX : (X (Sum.inr ⟨l - 0, by omega⟩) : R) ≠ 0 := X_ne_zero _
    exact (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr hX hv0
  have hMv : M *ᵥ v = 0 := by
    ext r
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    let e : Fin (l + 1) ⊕ Fin (k + 1) ≃ Fin (k + l + 2) :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hleft :
        (∑ c : Fin (l + 1), M r (e (Sum.inl c)) * v (e (Sum.inl c))) =
          ι (genericNum a k l (idx r)) := by
      have hterm : ∀ c : Fin (l + 1),
          M r (e (Sum.inl c)) * v (e (Sum.inl c)) =
            genericRFE a k l (idx r) *
              ι (C (a (idx r) ^ (l - c.1)) * X (Sum.inr ⟨l - c.1, by omega⟩)) := fun c => by
        have hc : ((e (Sum.inl c) : Fin (k + l + 2)) : ℕ) = c.1 := by simp [e]
        have hlt : ((e (Sum.inl c) : Fin (k + l + 2)) : ℕ) < l + 1 := by omega
        have hlt' : (c : ℕ) < l + 1 := c.2
        simp only [M, v, RingHom.mapMatrix_apply, Matrix.map_apply, evcMatrix_apply,
          dite_eq_left hlt, hc, ite_eq_left hlt', φ, map_mul, eval₂Hom_C, eval₂Hom_X']
        have hC : ι (C (a (idx r) ^ (l - c.1))) = algebraMap F K (a (idx r) ^ (l - c.1)) := rfl
        rw [hC]; ring
      simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
      have hsum :
          (∑ c : Fin (l + 1),
              (C (a (idx r) ^ (l - c.1)) * X (Sum.inr ⟨l - c.1, by omega⟩) : R)) =
            genericDen a k l (idx r) := by
        rw [genericDen_eq_sum]
        refine Finset.sum_equiv Fin.revPerm (fun _ => by simp) fun c _ => ?_
        have hrev : (c.rev : ℕ) = l - c.1 := by simp [Fin.val_rev]
        have hfin : (⟨l - c.1, by omega⟩ : Fin (l + 1)) = c.rev := Fin.ext hrev.symm
        simp [Fin.revPerm_apply, hfin]
      rw [hsum, genericRFE_apply]
      have hden_ne : ι (genericDen a k l (idx r)) ≠ 0 :=
        (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr (genericDen_ne_zero a k l (idx r))
      exact div_mul_cancel₀ _ hden_ne
    have hright :
        (∑ c : Fin (k + 1), M r (e (Sum.inr c)) * v (e (Sum.inr c))) =
          - ι (genericNum a k l (idx r)) := by
      have hterm : ∀ c : Fin (k + 1),
          M r (e (Sum.inr c)) * v (e (Sum.inr c)) =
            - ι (C (a (idx r) ^ (k - c.1)) * X (Sum.inl ⟨k - c.1, by omega⟩)) := fun c => by
        have hc : ((e (Sum.inr c) : Fin (k + l + 2)) : ℕ) = l + 1 + c.1 := by simp [e]
        have hnot : ¬ (((e (Sum.inr c) : Fin (k + l + 2)) : ℕ) < l + 1) := by omega
        have hnot' : ¬ (l + 1 + (c : ℕ) < l + 1) := by omega
        simp only [M, v, RingHom.mapMatrix_apply, Matrix.map_apply, evcMatrix_apply,
          dite_eq_right hnot, hc, ite_eq_right hnot', Nat.add_sub_cancel_left, φ, eval₂Hom_C,
          map_mul]
        have hC : ι (C (a (idx r) ^ (k - c.1))) = algebraMap F K (a (idx r) ^ (k - c.1)) := rfl
        rw [hC, mul_neg]
      simp_rw [hterm, Finset.sum_neg_distrib, ← map_sum]
      congr 2
      rw [genericNum_eq_sum]
      refine Finset.sum_equiv Fin.revPerm (fun _ => by simp) fun c _ => ?_
      have hrev : (c.rev : ℕ) = k - c.1 := by simp [Fin.val_rev]
      have hfin : (⟨k - c.1, by omega⟩ : Fin (k + 1)) = c.rev := Fin.ext hrev.symm
      simp [Fin.revPerm_apply, hfin]
    rw [hleft, hright, add_neg_cancel]
  have hdetv : M.det • v = 0 := by
    calc M.det • v = (M.det • (1 : Matrix _ _ K)) *ᵥ v := by
          ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
      _ = (M.adjugate * M) *ᵥ v := by rw [Matrix.adjugate_mul]
      _ = M.adjugate *ᵥ (M *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  exact (smul_eq_zero.mp hdetv).resolve_right hv_ne

/-- **EVC polynomials vanish on RFE (pointwise form)** (`s.gens.tex`, Proposition
`claim.vangen-vanishes`). -/
theorem evc_mem_rfeVanishingIdeal (a : Fin n → F) (k l : ℕ) (idx : Fin (k + l + 2) → Fin n) :
    evc a k l idx ∈ rfeVanishingIdeal a k l :=
  rfeSymbolicIdeal_le_rfeVanishingIdeal a k l (evc_mem_rfeSymbolicIdeal a k l idx)

end EVCVanishing

/-! ### Basic properties of EVC polynomials (`property.vangen.basic`) -/

section EVCProperties

variable {R : Type*} [CommRing R] {n : ℕ}

/-- If any two indices coincide, `EVC^k_l[idx] = 0` (`property.vangen.basic`). -/
theorem evc_eq_zero_of_not_injective (a : Fin n → R) (k l : ℕ) {idx : Fin (k + l + 2) → Fin n}
    (hnot : ¬ Function.Injective idx) :
    evc a k l idx = 0 := by
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨r₁, r₂, heq, hne⟩ := hnot
  apply Matrix.det_zero_of_row_eq hne
  ext c
  simp only [evcMatrix_apply, heq]

/-- Skew-symmetry of `EVC^k_l` under row permutations (`property.vangen.basic`). -/
theorem evc_perm (a : Fin n → R) (k l : ℕ) (idx : Fin (k + l + 2) → Fin n)
    (σ : Equiv.Perm (Fin (k + l + 2))) :
    evc a k l (idx ∘ σ) = Equiv.Perm.sign σ • evc a k l idx := by
  have hsub : evcMatrix a k l (idx ∘ σ) = (evcMatrix a k l idx).submatrix σ id := by
    ext r c; simp [evcMatrix_apply]
  rw [evc_eq_det, evc_eq_det, hsub, Matrix.det_permute, Units.smul_def, zsmul_eq_mul]

/-- Every monomial in the support of `EVC^k_l[idx]` is a multilinear monomial of degree `l + 1`
supported inside `image idx`. -/
theorem evc_support_props (a : Fin n → R) (k l : ℕ) (idx : Fin (k + l + 2) → Fin n) :
    ∀ m ∈ (evc a k l idx).support,
      (∀ i : Fin n, m i ≤ 1) ∧ m.degree = l + 1 ∧
        ∀ i ∈ m.support, i ∈ Finset.univ.image idx := by
  classical
  by_cases hinj : Function.Injective idx
  · have hdet : evc a k l idx =
        ∑ σ : Equiv.Perm (Fin (k + l + 2)),
          Equiv.Perm.sign σ • ∏ r : Fin (k + l + 2), evcMatrix a k l idx (σ r) r := by
      rw [evc_eq_det, Matrix.det_apply]
    intro m hm
    rw [hdet] at hm
    have hmem_sum := MvPolynomial.support_sum (s := Finset.univ)
      (f := fun σ : Equiv.Perm (Fin (k + l + 2)) =>
        Equiv.Perm.sign σ • ∏ r : Fin (k + l + 2), evcMatrix a k l idx (σ r) r) hm
    rw [Finset.mem_biUnion] at hmem_sum
    obtain ⟨σ, _, hmσ⟩ := hmem_sum
    have hprod_eq :
        (∏ r : Fin (k + l + 2), evcMatrix a k l idx (σ r) r) =
          monomial (∑ r ∈ Finset.univ.filter (fun r : Fin (k + l + 2) => (r : ℕ) < l + 1),
            Finsupp.single (idx (σ r)) 1)
            (∏ r : Fin (k + l + 2),
              if (r : ℕ) < l + 1 then a (idx (σ r)) ^ (l - (r : ℕ))
              else a (idx (σ r)) ^ (k - ((r : ℕ) - (l + 1)))) := by
      have hsplit : ∀ r : Fin (k + l + 2),
          evcMatrix a k l idx (σ r) r =
            C (if (r : ℕ) < l + 1 then a (idx (σ r)) ^ (l - (r : ℕ))
              else a (idx (σ r)) ^ (k - ((r : ℕ) - (l + 1)))) *
            (if (r : ℕ) < l + 1 then X (idx (σ r)) else 1) := fun r => by
        by_cases hr : (r : ℕ) < l + 1
        · rw [evcMatrix_apply, ite_eq_left hr, ite_eq_left hr, ite_eq_left hr]
        · rw [evcMatrix_apply, ite_eq_right hr, ite_eq_right hr, ite_eq_right hr,
            mul_one]
      simp_rw [hsplit, Finset.prod_mul_distrib, ← map_prod]
      have hXprod :
          (∏ r : Fin (k + l + 2),
              (if (r : ℕ) < l + 1 then (X (idx (σ r)) : MvPolynomial (Fin n) R) else 1)) =
            monomial (∑ r ∈ Finset.univ.filter (fun r : Fin (k + l + 2) => (r : ℕ) < l + 1),
              Finsupp.single (idx (σ r)) 1) 1 := by
        rw [← Finset.prod_filter]
        have hmon : ∀ r : Fin (k + l + 2),
            (X (idx (σ r)) : MvPolynomial (Fin n) R) =
              monomial (Finsupp.single (idx (σ r)) 1) 1 :=
          fun r => by
            simpa using (MvPolynomial.X_pow_eq_monomial (R := R) (n := idx (σ r)) (e := 1))
        simp_rw [hmon]
        clear hmon
        induction (Finset.univ.filter (fun r : Fin (k + l + 2) => (r : ℕ) < l + 1)) using
          Finset.induction_on with
        | empty => simp
        | insert r s hr ih =>
          rw [Finset.prod_insert hr, Finset.sum_insert hr, ih,
            MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hXprod, C_mul_monomial, mul_one]
    rw [hprod_eq] at hmσ
    have hsmul :
        Equiv.Perm.sign σ • monomial
            (∑ r ∈ Finset.univ.filter (fun r : Fin (k + l + 2) => (r : ℕ) < l + 1),
              Finsupp.single (idx (σ r)) 1)
            (∏ r : Fin (k + l + 2),
              if (r : ℕ) < l + 1 then a (idx (σ r)) ^ (l - (r : ℕ))
              else a (idx (σ r)) ^ (k - ((r : ℕ) - (l + 1)))) =
          monomial (∑ r ∈ Finset.univ.filter (fun r : Fin (k + l + 2) => (r : ℕ) < l + 1),
            Finsupp.single (idx (σ r)) 1)
            (Equiv.Perm.sign σ • ∏ r : Fin (k + l + 2),
              if (r : ℕ) < l + 1 then a (idx (σ r)) ^ (l - (r : ℕ))
              else a (idx (σ r)) ^ (k - ((r : ℕ) - (l + 1)))) := by
      rw [MvPolynomial.smul_monomial]
    rw [hsmul] at hmσ
    have hmeq : m = ∑ r ∈ Finset.univ.filter (fun r : Fin (k + l + 2) => (r : ℕ) < l + 1),
        Finsupp.single (idx (σ r)) 1 := by
      have := MvPolynomial.support_monomial_subset hmσ
      exact Finset.mem_singleton.mp this
    subst hmeq
    let S := Finset.univ.filter (fun r : Fin (k + l + 2) => (r : ℕ) < l + 1)
    have hScard : S.card = l + 1 := by
      have hbij : S = Finset.univ.image
          (fun j : Fin (l + 1) => Fin.castAdd (k + 1) j |>.cast (by omega)) := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hr
          exact ⟨⟨r.1, hr⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩
          exact j.2
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ h
        exact Fin.ext (by simpa [Fin.ext_iff] using h)
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · rw [finsupp_finset_sum_apply]
      by_cases hex : ∃ r ∈ S, idx (σ r) = i
      · obtain ⟨r0, hr0, rfl⟩ := hex
        rw [Finset.sum_eq_single r0]
        · simp
        · intro r _ hr
          have hne : idx (σ r) ≠ idx (σ r0) := fun h => hr (σ.injective (hinj h))
          simp [hne]
        · intro hnot; exact absurd hr0 hnot
      · push Not at hex
        rw [Finset.sum_eq_zero fun r hr => by simp [hex r hr]]
        exact Nat.zero_le 1
    · change (∑ r ∈ S, Finsupp.single (idx (σ r)) 1).degree = l + 1
      rw [finsupp_degree_sum]
      simp [Finsupp.degree_single, hScard]
    · rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hi
      by_contra hnot
      apply hi
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : idx (σ r) ≠ i :=
        fun h => hnot (Finset.mem_image.mpr ⟨σ r, Finset.mem_univ _, h⟩)
      simp [hne]
  · rw [evc_eq_zero_of_not_injective a k l hinj]
    intro m hm
    simp at hm

/-- `EVC^k_l[idx]` is multilinear (`property.vangen.basic`). -/
theorem evc_isMultilinear (a : Fin n → R) (k l : ℕ) (idx : Fin (k + l + 2) → Fin n) :
    IsMultilinear (evc a k l idx) :=
  isMultilinear_iff_support.mpr fun m hm => (evc_support_props a k l idx m hm).1

/-- `EVC^k_l[idx]` is homogeneous of degree `l + 1` (`property.vangen.basic`). -/
theorem evc_isHomogeneous (a : Fin n → R) (k l : ℕ) (idx : Fin (k + l + 2) → Fin n) :
    (evc a k l idx).IsHomogeneous (l + 1) := by
  intro m hm
  rw [← finsupp_degree_eq_weight]
  exact (evc_support_props a k l idx m (MvPolynomial.mem_support_iff.mpr hm)).2.1

/-- **Leading monomial coefficient of `EVC^k_l[idx]`** (`property.vangen.basic`):
for injective `idx`, the coefficient of `x_{idx 0} · ⋯ · x_{idx l}` in `EVC^k_l[idx]` is the
product of the `(l + 1) × (l + 1)` descending Vandermonde determinant on the first `l + 1`
abscissas and the `(k + 1) × (k + 1)` descending Vandermonde determinant on the last `k + 1`
abscissas. -/
theorem evc_coeff_first (a : Fin n → R) (k l : ℕ) {idx : Fin (k + l + 2) → Fin n}
    (hinj : Function.Injective idx) :
    let e : Fin (l + 1) ⊕ Fin (k + 1) ≃ Fin (k + l + 2) :=
      finSumFinEquiv.trans (finCongr (by omega))
    (evc a k l idx).coeff (∑ j : Fin (l + 1), Finsupp.single (idx (e (Sum.inl j))) 1) =
      (descVandermonde (fun j : Fin (l + 1) => a (idx (e (Sum.inl j))))).det *
        (descVandermonde (fun j : Fin (k + 1) => a (idx (e (Sum.inr j))))).det := by
  classical
  intro e
  let m0 : Fin n →₀ ℕ := ∑ j : Fin (l + 1), Finsupp.single (idx (e (Sum.inl j))) 1
  let Lset : Finset (Fin n) := Finset.univ.image (fun j : Fin (l + 1) => idx (e (Sum.inl j)))
  let pt : Fin n → R := fun i => if i ∈ Lset then 1 else 0
  have hLcard : Lset.card = l + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      have h1 := e.injective (hinj h)
      exact Sum.inl.inj h1
  -- Step 1: Evaluating evc at pt extracts coeff m0.
  have heval_eq : eval pt (evc a k l idx) = (evc a k l idx).coeff m0 := by
    rw [MvPolynomial.eval_eq']
    have hprod_m0 : (∏ i : Fin n, pt i ^ m0 i) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hiL : i ∈ Lset
      · simp [pt, hiL]
      · have h0 : m0 i = 0 := by
          rw [finsupp_finset_sum_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : idx (e (Sum.inl j)) ≠ i :=
            fun h => hiL (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
          simp [hne]
        simp [h0]
    by_cases hm0_mem : m0 ∈ (evc a k l idx).support
    · rw [Finset.sum_eq_single m0]
      · rw [hprod_m0, mul_one]
      · intro m hm hne
        have ⟨hmul, hdeg, _⟩ := evc_support_props a k l idx m hm
        have hnot_sub : ¬ (m.support ⊆ Lset) := by
          intro hsub
          apply hne
          have hmcard : m.support.card = l + 1 := by
            have : m.degree = ∑ i ∈ m.support, 1 := by
              rw [Finsupp.degree]
              refine Finset.sum_congr rfl fun i hi => ?_
              have h1 := hmul i
              have h2 := Finsupp.mem_support_iff.mp hi
              omega
            simpa using this.symm.trans hdeg
          have hsupp_eq : m.support = Lset := Finset.eq_of_subset_of_card_le hsub (by omega)
          ext i
          rw [finsupp_finset_sum_apply]
          by_cases hi : i ∈ Lset
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
            rw [Finset.sum_eq_single j]
            · simp only [Finsupp.single_eq_same]
              have h1 := hmul (idx (e (Sum.inl j)))
              have h2 : idx (e (Sum.inl j)) ∈ m.support := hsupp_eq ▸ hi
              have h3 := Finsupp.mem_support_iff.mp h2
              omega
            · intro j' _ hj'
              have hne' : idx (e (Sum.inl j')) ≠ idx (e (Sum.inl j)) :=
                fun h => hj' (Sum.inl.inj (e.injective (hinj h)))
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ j) h
          · have hmi : m i = 0 := by
              by_contra h
              exact hi (hsupp_eq ▸ Finsupp.mem_support_iff.mpr h)
            rw [hmi]
            symm
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne' : idx (e (Sum.inl j)) ≠ i :=
              fun h => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
            simp [hne']
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨i, hi_supp, hi_notL⟩ := hnot_sub
        have hpos : m i ≠ 0 := Finsupp.mem_support_iff.mp hi_supp
        rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [pt, hi_notL, zero_pow hpos]), mul_zero]
      · intro hnot; exact absurd hm0_mem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm0_mem]
      refine Finset.sum_eq_zero fun m hm => ?_
      have ⟨hmul, hdeg, _⟩ := evc_support_props a k l idx m hm
      have hnot_sub : ¬ (m.support ⊆ Lset) := by
        intro hsub
        apply hm0_mem
        have hmcard : m.support.card = l + 1 := by
          have : m.degree = ∑ i ∈ m.support, 1 := by
            rw [Finsupp.degree]
            refine Finset.sum_congr rfl fun i hi => ?_
            have h1 := hmul i
            have h2 := Finsupp.mem_support_iff.mp hi
            omega
          simpa using this.symm.trans hdeg
        have hsupp_eq : m.support = Lset := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hmeq : m = m0 := by
          ext i
          rw [finsupp_finset_sum_apply]
          by_cases hi : i ∈ Lset
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
            rw [Finset.sum_eq_single j]
            · simp only [Finsupp.single_eq_same]
              have h1 := hmul (idx (e (Sum.inl j)))
              have h2 : idx (e (Sum.inl j)) ∈ m.support := hsupp_eq ▸ hi
              have h3 := Finsupp.mem_support_iff.mp h2
              omega
            · intro j' _ hj'
              have hne' : idx (e (Sum.inl j')) ≠ idx (e (Sum.inl j)) :=
                fun h => hj' (Sum.inl.inj (e.injective (hinj h)))
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ j) h
          · have hmi : m i = 0 := by
              by_contra h
              exact hi (hsupp_eq ▸ Finsupp.mem_support_iff.mpr h)
            rw [hmi]
            symm
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne' : idx (e (Sum.inl j)) ≠ i :=
              fun h => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
            simp [hne']
        exact hmeq ▸ hm
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨i, hi_supp, hi_notL⟩ := hnot_sub
      have hpos : m i ≠ 0 := Finsupp.mem_support_iff.mp hi_supp
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [pt, hi_notL, zero_pow hpos]), mul_zero]
  -- Step 2: Compute eval pt (evc a k l idx) as a block-upper-triangular determinant.
  rw [← heval_eq, evc_eq_det, RingHom.map_det]
  rw [← Matrix.det_reindex_self e.symm ((eval pt).mapMatrix (evcMatrix a k l idx))]
  have hblock :
      ((eval pt).mapMatrix (evcMatrix a k l idx)).reindex e.symm e.symm =
        Matrix.fromBlocks
          (descVandermonde (fun j : Fin (l + 1) => a (idx (e (Sum.inl j)))))
          (Matrix.of fun (r : Fin (l + 1)) (c : Fin (k + 1)) =>
            a (idx (e (Sum.inl r))) ^ (k - (c : ℕ)))
          0
          (descVandermonde (fun j : Fin (k + 1) => a (idx (e (Sum.inr j))))) := by
    ext (r | r) (c | c)
    · have hc : ((e (Sum.inl c) : Fin (k + l + 2)) : ℕ) = c.1 := by simp [e]
      have hlt : (c : ℕ) < l + 1 := c.2
      have hmem : idx (e (Sum.inl r)) ∈ Lset := Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        RingHom.mapMatrix_apply, Matrix.map_apply, evcMatrix_apply,
        Matrix.fromBlocks_apply₁₁, descVandermonde_apply, Fin.val_rev, hc]
      rw [ite_eq_left hlt]
      simp [pt, hmem]
    · have hc : ((e (Sum.inr c) : Fin (k + l + 2)) : ℕ) = l + 1 + c.1 := by simp [e]
      have hnot : ¬ (l + 1 + (c : ℕ) < l + 1) := by omega
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        RingHom.mapMatrix_apply, Matrix.map_apply, evcMatrix_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply, hc]
      rw [ite_eq_right hnot, Nat.add_sub_cancel_left]
      simp
    · have hc : ((e (Sum.inl c) : Fin (k + l + 2)) : ℕ) = c.1 := by simp [e]
      have hlt : (c : ℕ) < l + 1 := c.2
      have hnotmem : idx (e (Sum.inr r)) ∉ Lset := by
        intro hmem
        obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hmem
        have hsum := e.injective (hinj heq)
        cases hsum
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        RingHom.mapMatrix_apply, Matrix.map_apply, evcMatrix_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hc]
      rw [ite_eq_left hlt]
      simp [pt, hnotmem]
    · have hc : ((e (Sum.inr c) : Fin (k + l + 2)) : ℕ) = l + 1 + c.1 := by simp [e]
      have hnot : ¬ (l + 1 + (c : ℕ) < l + 1) := by omega
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        RingHom.mapMatrix_apply, Matrix.map_apply, evcMatrix_apply,
        Matrix.fromBlocks_apply₂₂, descVandermonde_apply, Fin.val_rev, hc]
      rw [ite_eq_right hnot, Nat.add_sub_cancel_left]
      simp
  rw [hblock, Matrix.det_fromBlocks_zero₂₁]

/-- Over an integral domain, for injective `a` and `idx`, every `(l + 1)`-subset of `image idx`
appears as a multilinear monomial with nonzero coefficient in `EVC^k_l[idx]`
(`property.vangen.basic`). -/
theorem evc_coeff_subset_ne_zero [IsDomain R] {a : Fin n → R} (ha : Function.Injective a)
    {k l : ℕ} {idx : Fin (k + l + 2) → Fin n} (hinj : Function.Injective idx)
    {S : Finset (Fin n)} (hSsub : S ⊆ Finset.univ.image idx) (hScard : S.card = l + 1) :
    (evc a k l idx).coeff (∑ i ∈ S, Finsupp.single i 1) ≠ 0 := by
  classical
  let e : Fin (l + 1) ⊕ Fin (k + 1) ≃ Fin (k + l + 2) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let T : Finset (Fin (k + l + 2)) := Finset.univ.filter fun r => idx r ∈ S
  have hTcard : T.card = l + 1 := by
    have himg : T.image idx = S := by
      ext x
      simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro hx
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hSsub hx)
        exact ⟨r, hx, rfl⟩
    rw [← himg, Finset.card_image_of_injective T hinj] at hScard
    exact hScard
  have hTc_card : Tᶜ.card = k + 1 := by
    have := Finset.card_compl T
    rw [Fintype.card_fin] at this
    omega
  let eT : Fin (l + 1) ≃ ↥T :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hTcard)).symm
  let eTc : Fin (k + 1) ≃ ↥Tᶜ :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe Tᶜ).trans hTc_card)).symm
  let σfun : Fin (k + l + 2) → Fin (k + l + 2) := fun r =>
    match e.symm r with
    | Sum.inl j => (eT j).1
    | Sum.inr j => (eTc j).1
  have hσ_inj : Function.Injective σfun := by
    intro r₁ r₂ heq
    apply e.symm.injective
    cases h1 : e.symm r₁ with
    | inl j₁ =>
      cases h2 : e.symm r₂ with
      | inl j₂ =>
        simp only [σfun, h1, h2] at heq
        exact congrArg Sum.inl (eT.injective (Subtype.ext heq))
      | inr j₂ =>
        simp only [σfun, h1, h2] at heq
        exfalso
        exact (Finset.mem_compl.mp (eTc j₂).2) (heq ▸ (eT j₁).2)
    | inr j₁ =>
      cases h2 : e.symm r₂ with
      | inl j₂ =>
        simp only [σfun, h1, h2] at heq
        exfalso
        exact (Finset.mem_compl.mp (eTc j₁).2) (heq.symm ▸ (eT j₂).2)
      | inr j₂ =>
        simp only [σfun, h1, h2] at heq
        exact congrArg Sum.inr (eTc.injective (Subtype.ext heq))
  let σ : Equiv.Perm (Fin (k + l + 2)) :=
    Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
  have hmon_eq :
      (∑ j : Fin (l + 1), Finsupp.single (idx (σ (e (Sum.inl j)))) 1) =
        ∑ i ∈ S, Finsupp.single i 1 := by
    refine Finset.sum_bij (fun j _ => idx (σ (e (Sum.inl j)))) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j _
      have hmem : σ (e (Sum.inl j)) ∈ T := by
        change σfun (e (Sum.inl j)) ∈ T
        simp [σfun]
      exact (Finset.mem_filter.mp hmem).2
    · intro j₁ _ j₂ _ h
      exact Sum.inl.inj (e.injective (σ.injective (hinj h)))
    · intro i hi
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hSsub hi)
      have hrT : r ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      refine ⟨eT.symm ⟨r, hrT⟩, Finset.mem_univ _, ?_⟩
      change idx (σfun (e (Sum.inl (eT.symm ⟨r, hrT⟩)))) = idx r
      simp [σfun]
  have hperm := congrArg (fun q => q.coeff (∑ i ∈ S, Finsupp.single i 1)) (evc_perm a k l idx σ)
  rw [← hmon_eq] at hperm
  have hfirst := evc_coeff_first a k l (hinj.comp σ.injective)
  have hdet1 :
      (descVandermonde (fun j : Fin (l + 1) => a ((idx ∘ σ) (e (Sum.inl j))))).det ≠ 0 := by
    rw [det_descVandermonde_ne_zero_iff]
    intro j₁ j₂ h
    exact Sum.inl.inj (e.injective (σ.injective (hinj (ha h))))
  have hdet2 :
      (descVandermonde (fun j : Fin (k + 1) => a ((idx ∘ σ) (e (Sum.inr j))))).det ≠ 0 := by
    rw [det_descVandermonde_ne_zero_iff]
    intro j₁ j₂ h
    exact Sum.inr.inj (e.injective (σ.injective (hinj (ha h))))
  have hne : (evc a k l (idx ∘ σ)).coeff
      (∑ j : Fin (l + 1), Finsupp.single ((idx ∘ σ) (e (Sum.inl j))) 1) ≠ 0 := by
    rw [hfirst]
    exact mul_ne_zero hdet1 hdet2
  intro h0
  apply hne
  change (evc a k l (idx ∘ σ)).coeff
      (∑ j : Fin (l + 1), Finsupp.single (idx (σ (e (Sum.inl j)))) 1) = 0
  rw [hperm, MvPolynomial.coeff_smul, hmon_eq, h0, smul_zero]

/-- For injective `a` and `idx`, `EVC^k_l[idx]` is nonzero (`property.vangen.basic`). -/
theorem evc_ne_zero [IsDomain R] {a : Fin n → R} (ha : Function.Injective a)
    {k l : ℕ} {idx : Fin (k + l + 2) → Fin n} (hinj : Function.Injective idx) :
    evc a k l idx ≠ 0 := by
  classical
  let e : Fin (l + 1) ⊕ Fin (k + 1) ≃ Fin (k + l + 2) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let S : Finset (Fin n) := Finset.univ.image (fun j : Fin (l + 1) => idx (e (Sum.inl j)))
  have hSsub : S ⊆ Finset.univ.image idx := fun x hx => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem idx (Finset.mem_univ _)
  have hScard : S.card = l + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h; exact Sum.inl.inj (e.injective (hinj h))
  have hne := evc_coeff_subset_ne_zero ha hinj hSsub hScard
  intro h0
  rw [h0, mvCoeff_zero] at hne
  exact hne rfl

/-- Exact sparseness of `EVC^k_l[idx]`: it has exactly `C(k + l + 2, l + 1)` monomials
(`s.intro.tex`, `s.sparse.tex`). -/
theorem evc_support_card [IsDomain R] {a : Fin n → R} (ha : Function.Injective a)
    {k l : ℕ} {idx : Fin (k + l + 2) → Fin n} (hinj : Function.Injective idx) :
    (evc a k l idx).support.card = (k + l + 2).choose (l + 1) := by
  classical
  let img := Finset.univ.image idx
  have himg_card : img.card = k + l + 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsupp_eq :
      (evc a k l idx).support =
        (img.powersetCard (l + 1)).image (fun S => ∑ i ∈ S, Finsupp.single i 1) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_powersetCard]
    constructor
    · intro hm
      have ⟨hmul, hdeg, hsub⟩ := evc_support_props a k l idx m hm
      refine ⟨m.support, ⟨fun i hi => hsub i hi, ?_⟩, ?_⟩
      · have : m.degree = ∑ i ∈ m.support, 1 := by
          rw [Finsupp.degree]
          refine Finset.sum_congr rfl fun i hi => ?_
          have h1 := hmul i; have h2 := Finsupp.mem_support_iff.mp hi; omega
        simpa using this.symm.trans hdeg
      · ext i
        rw [finsupp_finset_sum_apply]
        by_cases hi : i ∈ m.support
        · rw [Finset.sum_eq_single i]
          · simp only [Finsupp.single_eq_same]
            have h1 := hmul i; have h2 := Finsupp.mem_support_iff.mp hi; omega
          · intro j _ hji; simp [hji]
          · intro h; exact absurd hi h
        · rw [Finset.sum_eq_zero fun j hj => by
            have : j ≠ i := fun h => hi (h ▸ hj)
            simp [this]]
          exact (Finsupp.notMem_support_iff.mp hi).symm
    · rintro ⟨S, ⟨hSsub, hScard⟩, rfl⟩
      exact MvPolynomial.mem_support_iff.mpr (evc_coeff_subset_ne_zero ha hinj hSsub hScard)
  rw [hsupp_eq, Finset.card_image_of_injective, Finset.card_powersetCard, himg_card]
  intro S₁ S₂ h
  ext i
  have hi := congrArg (fun f : Fin n →₀ ℕ => f i) h
  simp only [finsupp_finset_sum_apply, Finsupp.single_apply] at hi
  have h1 : (∑ x ∈ S₁, if x = i then (1 : ℕ) else 0) = if i ∈ S₁ then 1 else 0 := by
    by_cases hmem : i ∈ S₁
    · rw [ite_eq_left hmem, Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [hx]
      · intro hn; exact absurd hmem hn
    · rw [ite_eq_right hmem]
      exact Finset.sum_eq_zero fun x hx => ite_eq_right fun (heq : x = i) => hmem (heq ▸ hx)
  have h2 : (∑ x ∈ S₂, if x = i then (1 : ℕ) else 0) = if i ∈ S₂ then 1 else 0 := by
    by_cases hmem : i ∈ S₂
    · rw [ite_eq_left hmem, Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [hx]
      · intro hn; exact absurd hmem hn
    · rw [ite_eq_right hmem]
      exact Finset.sum_eq_zero fun x hx => ite_eq_right fun (heq : x = i) => hmem (heq ▸ hx)
  rw [h1, h2] at hi
  by_cases hS1 : i ∈ S₁ <;> by_cases hS2 : i ∈ S₂ <;> simp [hS1, hS2] at hi ⊢

/-- Worked example (`s.intro.tex` Example 3): for `k = 0, l = 1` on three variables,
`EVC^0_1[i_1, i_2, i_3] = (a_1 - a_2) x_1 x_2 + (a_2 - a_3) x_2 x_3 + (a_3 - a_1) x_3 x_1`. -/
theorem evc_example_zero_one (a : Fin n → R) (idx : Fin 3 → Fin n) :
    evc a 0 1 idx =
      C (a (idx 0) - a (idx 1)) * X (idx 0) * X (idx 1) +
      C (a (idx 1) - a (idx 2)) * X (idx 1) * X (idx 2) +
      C (a (idx 2) - a (idx 0)) * X (idx 2) * X (idx 0) := by
  rw [evc_eq_det, Matrix.det_fin_three]
  simp only [evcMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- Linear dependencies among `EVC^k_l` (`s.intro.tex`, equation `eq.generator.dependencies`):
for any `k + l + 3` indices and any univariate polynomial `w` of degree at most `k`, the
`(k + l + 3) × (k + l + 3)` matrix with first column `w(a_{idx r})` followed by the `EVC^k_l`
columns has determinant `0`. -/
theorem evc_linear_dependency (a : Fin n → R) (k l : ℕ) (idx : Fin (k + l + 3) → Fin n)
    (w : R[X]) (hw : w.natDegree ≤ k) :
    (Matrix.of fun (r c : Fin (k + l + 3)) =>
      if (c : ℕ) = 0 then
        C (w.eval (a (idx r)))
      else if (c : ℕ) < l + 2 then
        C (a (idx r) ^ (l - ((c : ℕ) - 1))) * X (idx r)
      else
        C (a (idx r) ^ (k - ((c : ℕ) - (l + 2))))).det = 0 := by
  let M := Matrix.of fun (r c : Fin (k + l + 3)) =>
    if (c : ℕ) = 0 then
      C (w.eval (a (idx r)))
    else if (c : ℕ) < l + 2 then
      C (a (idx r) ^ (l - ((c : ℕ) - 1))) * X (idx r)
    else
      C (a (idx r) ^ (k - ((c : ℕ) - (l + 2))))
  -- Subtract ∑_{s=0}^k C(w.coeff (k - s)) * col(l + 2 + s) from col 0 to clear column 0.
  have hcol0 : ∀ r : Fin (k + l + 3),
      M r ⟨0, by omega⟩ =
        ∑ s : Fin (k + 1), C (w.coeff (k - s.1)) * M r ⟨l + 2 + s.1, by omega⟩ := fun r => by
    have h0 : M r ⟨0, by omega⟩ = C (w.eval (a (idx r))) := by simp [M]
    rw [h0, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hw), map_sum,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_equiv Fin.revPerm (fun _ => by simp) fun s _ => ?_
    have hnot0 : ¬ (l + 2 + (s.rev : ℕ) = 0) := by omega
    have hnot1 : ¬ (l + 2 + (s.rev : ℕ) < l + 2) := by omega
    have hsub : k - (s.rev : ℕ) = s.1 := by rw [Fin.val_rev]; omega
    simp only [M, Matrix.of_apply, Fin.revPerm_apply, ite_eq_right hnot0, ite_eq_right hnot1,
      Nat.add_sub_cancel_left, hsub, map_mul, map_pow]
  -- Expand the transposed determinant along row 0 as a linear combination of rows l + 2 + s.
  change M.det = 0
  rw [← Matrix.det_transpose]
  let c0 : Fin (k + l + 3) := ⟨0, by omega⟩
  have hrow0 : Mᵀ c0 =
      ∑ s : Fin (k + 1),
        (C (w.coeff (k - s.1)) : MvPolynomial (Fin n) R) • Mᵀ ⟨l + 2 + s.1, by omega⟩ := by
    funext r
    simp only [Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c0]
    exact hcol0 r
  have hupd : Mᵀ.updateRow c0 (Mᵀ c0) = Mᵀ := Matrix.updateRow_eq_self _ _
  rw [← hupd, hrow0, det_updateRow_finset_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Matrix.det_updateRow_smul]
  have hzero : (Mᵀ.updateRow c0 (Mᵀ ⟨l + 2 + s.1, by omega⟩)).det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := c0) (j := ⟨l + 2 + s.1, by omega⟩)
    · intro h; have := congrArg Fin.val h; dsimp [c0] at this; omega
    · funext r
      have hne : (⟨l + 2 + s.1, by omega⟩ : Fin (k + l + 3)) ≠ c0 := by
        intro h; have := congrArg Fin.val h; dsimp [c0] at this; omega
      simp [Matrix.updateRow_self, Matrix.updateRow_ne hne]
  rw [hzero, mul_zero]

end EVCProperties

/-! ### Core-based generating set and reduction to cored form -/

section GeneratingSet

variable {F : Type*} [Field F] {n : ℕ}

/-- The finite set of ordered `EVC^k_l` generators containing a fixed core `C`
(`thm.ideal.generators`, `lem.vangen-coredform`). -/
@[expose] noncomputable def evcCoreFinset (a : Fin n → F) (k l : ℕ) (C : Finset (Fin n)) :
    Finset (MvPolynomial (Fin n) F) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard (k + l + 2) |>.filter (fun S => C ⊆ S)).image
    fun S =>
      if h : S.card = k + l + 2 then
        evc a k l (S.orderEmbOfFin h)
      else 0

/-- The ideal generated by `evcCoreFinset a k l C`. -/
@[expose] noncomputable def evcCoreIdeal (a : Fin n → F) (k l : ℕ) (C : Finset (Fin n)) :
    Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span (evcCoreFinset a k l C : Set (MvPolynomial (Fin n) F))

/-- Every polynomial in `evcCoreIdeal a k l C` belongs to `Ideal.span (Set.range (evc a k l))`. -/
theorem evcCoreIdeal_le_span_evc (a : Fin n → F) (k l : ℕ) (C : Finset (Fin n)) :
    evcCoreIdeal a k l C ≤ Ideal.span (Set.range (evc a k l)) := by
  classical
  rw [evcCoreIdeal, Ideal.span_le]
  intro p hp
  simp only [Finset.mem_coe, evcCoreFinset, Finset.mem_image, Finset.mem_filter,
    Finset.mem_powersetCard] at hp
  obtain ⟨S, ⟨⟨_, hScard⟩, _⟩, rfl⟩ := hp
  rw [dite_eq_left hScard]
  exact Ideal.subset_span ⟨S.orderEmbOfFin hScard, rfl⟩

/-- **Single-monomial elimination claim** (`s.gens.tex`, Claim `lem.vangen-coredform.claim`):
modulo `evcCoreIdeal a k l C` (where `|C| = k + 1`), any monomial `m` with more than `l` variables
outside `C` is equivalent to a polynomial whose monomials all have strictly smaller non-core
degree `(m'.filter (· ∉ C)).degree < (m.filter (· ∉ C)).degree`. -/
theorem exists_lower_noncore_mod_evcCoreIdeal {a : Fin n → F} (ha : Function.Injective a)
    {k l : ℕ} {C : Finset (Fin n)} (hCcard : C.card = k + 1)
    (m : Fin n →₀ ℕ) (hm : l < (m.support \ C).card) :
    ∃ r : MvPolynomial (Fin n) F,
      monomial m (1 : F) - r ∈ evcCoreIdeal a k l C ∧
      ∀ m' ∈ r.support, (m'.filter (· ∉ C)).degree < (m.filter (· ∉ C)).degree := by
  classical
  obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hm)
  have hdisj : Disjoint L C := by
    rw [Finset.disjoint_left]
    intro i hiL
    exact (Finset.mem_sdiff.mp (hLsub hiL)).2
  let S : Finset (Fin n) := L ∪ C
  have hScard : S.card = k + l + 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hLcard, hCcard]; omega
  let idx : Fin (k + l + 2) → Fin n := S.orderEmbOfFin hScard
  have hinj : Function.Injective idx := (S.orderEmbOfFin hScard).injective
  have himg : Finset.univ.image idx = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, idx]
    constructor
    · rintro ⟨j, rfl⟩; exact S.orderEmbOfFin_mem hScard j
    · intro hx
      have hrange : Set.range (S.orderEmbOfFin hScard) = (S : Set (Fin n)) :=
        Finset.range_orderEmbOfFin S hScard
      have : x ∈ Set.range (S.orderEmbOfFin hScard) := hrange ▸ hx
      exact this
  let q : MvPolynomial (Fin n) F := evc a k l idx
  have hq_mem : q ∈ evcCoreIdeal a k l C := by
    apply Ideal.subset_span
    simp only [Finset.mem_coe, evcCoreFinset, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powersetCard]
    exact ⟨S, ⟨⟨Finset.subset_univ _, hScard⟩, Finset.subset_union_right⟩,
      by simp [dite_eq_left hScard, q, idx]⟩
  let mL : Fin n →₀ ℕ := ∑ i ∈ L, Finsupp.single i 1
  have hmL_le : mL ≤ m := by
    intro i
    rw [finsupp_finset_sum_apply]
    by_cases hi : i ∈ L
    · rw [Finset.sum_eq_single i]
      · simp only [Finsupp.single_eq_same]
        have hsupp : i ∈ m.support := (Finset.mem_sdiff.mp (hLsub hi)).1
        have hpos := Finsupp.mem_support_iff.mp hsupp
        omega
      · intro j _ hji; simp [hji]
      · intro h; exact absurd hi h
    · rw [Finset.sum_eq_zero fun j hj => by
        have : j ≠ i := fun h => hi (h ▸ hj)
        simp [this]]
      exact Nat.zero_le _
  let m'' : Fin n →₀ ℕ := m - mL
  have hm_split : m'' + mL = m := tsub_add_cancel_of_le hmL_le
  have hLsub_img : L ⊆ Finset.univ.image idx := himg.symm ▸ Finset.subset_union_left
  have hc_ne : q.coeff mL ≠ 0 := evc_coeff_subset_ne_zero ha hinj hLsub_img hLcard
  let u : MvPolynomial (Fin n) F := monomial m'' (q.coeff mL)⁻¹ * q
  have hu_mem : u ∈ evcCoreIdeal a k l C := Ideal.mul_mem_left _ _ hq_mem
  let r : MvPolynomial (Fin n) F := monomial m (1 : F) - u
  refine ⟨r, by simpa [r] using hu_mem, ?_⟩
  -- Every monomial in r = monomial m 1 - monomial m'' c⁻¹ * q has lower non-core degree.
  have hu_coeff_m : u.coeff m = 1 := by
    simp only [u, MvPolynomial.coeff_monomial_mul']
    have hle : m'' ≤ m := tsub_le_self
    have hsub : m - m'' = mL := by
      ext i
      have h1 := congrArg (fun f : Fin n →₀ ℕ => f i) hm_split
      simp only [Finsupp.tsub_apply, Finsupp.add_apply] at h1 ⊢
      omega
    rw [ite_eq_left hle, hsub, inv_mul_cancel₀ hc_ne]
  intro m' hm'
  have hne : m' ≠ m := by
    intro hmeq
    subst hmeq
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
      ite_eq_left rfl, hu_coeff_m, sub_self] at hm'
    exact hm' rfl
  have hm'_u : m' ∈ u.support := by
    rw [MvPolynomial.mem_support_iff] at hm' ⊢
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
      ite_eq_right hne.symm, zero_sub] at hm'
    exact neg_ne_zero.mp hm'
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul'] at hm'_u
  split_ifs at hm'_u with hle
  · have hm1_supp : m' - m'' ∈ q.support :=
      MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm'_u)
    have ⟨hmul1, hdeg1, hsub1⟩ := evc_support_props a k l idx (m' - m'') hm1_supp
    have hm1_ne : m' - m'' ≠ mL := by
      intro heq
      apply hne
      rw [← hm_split, ← heq, add_tsub_cancel_of_le hle]
    have hm'_eq : m' = m'' + (m' - m'') := (add_tsub_cancel_of_le hle).symm
    have hfilt_add : ∀ x y : Fin n →₀ ℕ,
        ((x + y).filter (· ∉ C)).degree =
          (x.filter (· ∉ C)).degree + (y.filter (· ∉ C)).degree := fun x y => by
      have hfeq : (x + y).filter (· ∉ C) = x.filter (· ∉ C) + y.filter (· ∉ C) := by
        ext i; simp only [Finsupp.filter_apply, Finsupp.add_apply]; split_ifs <;> simp
      rw [hfeq, finsupp_degree_add]
    rw [hm'_eq, hfilt_add, ← hm_split, hfilt_add]
    refine Nat.add_lt_add_left ?_ _
    -- Show ((m' - m'').filter (· ∉ C)).degree < (mL.filter (· ∉ C)).degree = l + 1.
    have hmL_filt : mL.filter (· ∉ C) = mL := by
      ext i
      rw [Finsupp.filter_apply]
      by_cases hi : i ∈ C
      · rw [ite_eq_right (by simp [hi])]
        symm
        rw [finsupp_finset_sum_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        have : j ≠ i := fun h => (Finset.disjoint_left.mp hdisj hj) (h ▸ hi)
        simp [this]
      · rw [ite_eq_left hi]
    have hmL_deg : (mL.filter (· ∉ C)).degree = l + 1 := by
      rw [hmL_filt, finsupp_degree_sum]
      simp [Finsupp.degree_single, hLcard]
    rw [hmL_deg]
    -- Since m' - m'' has degree l + 1, is multilinear, supported in L ∪ C, and ≠ mL,
    -- its support cannot be contained in L, so it must intersect C!
    have hexC : ∃ c ∈ (m' - m'').support, c ∈ C := by
      by_contra hnoC
      push Not at hnoC
      have hsubL : (m' - m'').support ⊆ L := by
        intro i hi
        have hiS : i ∈ S := himg ▸ hsub1 i hi
        exact (Finset.mem_union.mp hiS).resolve_right (hnoC i hi)
      have hcard1 : (m' - m'').support.card = l + 1 := by
        have : (m' - m'').degree = ∑ i ∈ (m' - m'').support, 1 := by
          rw [Finsupp.degree]
          refine Finset.sum_congr rfl fun i hi => ?_
          have h1 := hmul1 i; have h2 := Finsupp.mem_support_iff.mp hi; omega
        simpa using this.symm.trans hdeg1
      have hsupp_eq : (m' - m'').support = L := Finset.eq_of_subset_of_card_le hsubL (by omega)
      apply hm1_ne
      ext i
      rw [finsupp_finset_sum_apply]
      by_cases hi : i ∈ L
      · rw [Finset.sum_eq_single i]
        · simp only [Finsupp.single_eq_same]
          have h1 := hmul1 i; have h2 : i ∈ (m' - m'').support := hsupp_eq ▸ hi
          have h3 := Finsupp.mem_support_iff.mp h2; omega
        · intro j _ hji; simp [hji]
        · intro h; exact absurd hi h
      · have h0 : (m' - m'') i = 0 := by
          by_contra h; exact hi (hsupp_eq ▸ Finsupp.mem_support_iff.mpr h)
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        have : j ≠ i := fun h => hi (h ▸ hj)
        simp [this]
    obtain ⟨c, hc_supp, hcC⟩ := hexC
    have hlt_deg : ((m' - m'').filter (· ∉ C)).degree < (m' - m'').degree := by
      rw [Finsupp.degree_apply, Finsupp.degree_apply]
      have hsub : ((m' - m'').filter (· ∉ C)).support ⊆ (m' - m'').support := by
        intro i hi
        rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
        by_cases h : i ∉ C
        · rw [ite_eq_left h] at hi
          exact Finsupp.mem_support_iff.mpr hi
        · rw [ite_eq_right h] at hi
          exact absurd rfl hi
      have hsplit_sum := Finset.sum_sdiff hsub (f := fun i => (m' - m'') i)
      have hleft_eq :
          ∑ i ∈ ((m' - m'').filter (· ∉ C)).support, ((m' - m'').filter (· ∉ C)) i =
            ∑ i ∈ ((m' - m'').filter (· ∉ C)).support, (m' - m'') i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
        by_cases h : i ∉ C
        · rw [Finsupp.filter_apply, ite_eq_left h]
        · rw [ite_eq_right h] at hi
          exact absurd rfl hi
      rw [hleft_eq, ← hsplit_sum]
      have hc_in_sdiff : c ∈ (m' - m'').support \ ((m' - m'').filter (· ∉ C)).support := by
        rw [Finset.mem_sdiff]
        refine ⟨hc_supp, ?_⟩
        rw [Finsupp.mem_support_iff, Finsupp.filter_apply, ite_eq_right (by simp [hcC])]
        simp
      have hpos : 0 < (m' - m'') c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc_supp)
      have hsum_pos : 0 < ∑ i ∈ (m' - m'').support \ ((m' - m'').filter (· ∉ C)).support,
          (m' - m'') i :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc_in_sdiff)
      omega
    omega
  · exact absurd rfl hm'_u

/-- **Reduction to cored form** (`s.gens.tex`, Lemma `lem.vangen-coredform`):
modulo `evcCoreIdeal a k l C` (for any `(k + 1)`-subset `C`), every polynomial `p` is congruent to
a `(k + 1, l)`-cored polynomial with core `C`. -/
theorem exists_cored_mod_evcCoreIdeal {a : Fin n → F} (ha : Function.Injective a)
    {k l : ℕ} {C : Finset (Fin n)} (hCcard : C.card = k + 1) (p : MvPolynomial (Fin n) F) :
    ∃ r : MvPolynomial (Fin n) F,
      p - r ∈ evcCoreIdeal a k l C ∧ IsCoredWith C (k + 1) l r := by
  classical
  -- Induct on N bounding the non-core degree of every violating monomial in p.
  suffices h : ∀ N : ℕ, ∀ p : MvPolynomial (Fin n) F,
      (∀ m ∈ p.support, l < (m.support \ C).card → (m.filter (· ∉ C)).degree ≤ N) →
      ∃ r : MvPolynomial (Fin n) F,
        p - r ∈ evcCoreIdeal a k l C ∧ IsCoredWith C (k + 1) l r by
    refine h (p.support.sup fun m => (m.filter (· ∉ C)).degree) p fun m hm _ => ?_
    exact Finset.le_sup (f := fun m : Fin n →₀ ℕ => (m.filter (· ∉ C)).degree) hm
  intro N
  induction N with
  | zero =>
    intro p hp
    refine ⟨p, by simp, le_of_eq hCcard, fun m hm => ?_⟩
    by_contra hnot
    push Not at hnot
    have h0 := hp m hm hnot
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le l) hnot)
    have ⟨hi_supp, hiC⟩ := Finset.mem_sdiff.mp hi
    have hpos : 0 < (m.filter (· ∉ C)) i := by
      rw [Finsupp.filter_apply, ite_eq_left hiC]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_supp)
    have hle : (m.filter (· ∉ C)) i ≤ (m.filter (· ∉ C)).degree :=
      finsupp_le_degree _ _
    omega
  | succ N ih =>
    intro p hp
    let bad : Finset (Fin n →₀ ℕ) :=
      p.support.filter fun m => l < (m.support \ C).card ∧ (m.filter (· ∉ C)).degree = N + 1
    choose repl hrepl_mem hrepl_deg using fun (m : ↥bad) =>
      exists_lower_noncore_mod_evcCoreIdeal ha hCcard m.1 (Finset.mem_filter.mp m.2).2.1
    let p1 : MvPolynomial (Fin n) F :=
      (∑ m ∈ p.support \ bad, monomial m (p.coeff m)) +
      ∑ m : ↥bad, MvPolynomial.C (p.coeff m.1) * repl m
    have hdiff : p - p1 ∈ evcCoreIdeal a k l C := by
      have hp_split :
          p = (∑ m ∈ p.support \ bad, monomial m (p.coeff m)) +
            ∑ m ∈ bad, monomial m (p.coeff m) := by
        conv_lhs => rw [p.as_sum]
        rw [← Finset.sum_union Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
      have hsub_eq :
          p - p1 = ∑ m : ↥bad, MvPolynomial.C (p.coeff m.1) * (monomial m.1 (1 : F) - repl m) := by
        conv_lhs => rw [hp_split, ← Finset.sum_coe_sort bad (fun m => monomial m (p.coeff m))]
        simp only [p1, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_sub, C_mul_monomial, mul_one]
      rw [hsub_eq]
      exact Submodule.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (hrepl_mem m)
    have hp1_bound : ∀ m ∈ p1.support, l < (m.support \ C).card →
        (m.filter (· ∉ C)).degree ≤ N := by
      intro m hm hviol
      have hmem := MvPolynomial.support_add hm
      rcases Finset.mem_union.mp hmem with h1 | h2
      · have h1' := MvPolynomial.support_sum h1
        rw [Finset.mem_biUnion] at h1'
        obtain ⟨m0, hm0, hmm0⟩ := h1'
        have hmeq : m = m0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmm0)
        subst hmeq
        have ⟨hm_supp, hm_notbad⟩ := Finset.mem_sdiff.mp hm0
        have hle := hp m hm_supp hviol
        have hne : (m.filter (· ∉ C)).degree ≠ N + 1 := fun heq =>
          hm_notbad (Finset.mem_filter.mpr ⟨hm_supp, hviol, heq⟩)
        omega
      · have h2' := MvPolynomial.support_sum h2
        rw [Finset.mem_biUnion] at h2'
        obtain ⟨m0, _, hmm0⟩ := h2'
        rw [← smul_eq_C_mul] at hmm0
        have hm_repl := MvPolynomial.support_smul hmm0
        have hlt := hrepl_deg m0 m hm_repl
        have hdeg0 := (Finset.mem_filter.mp m0.2).2.2
        omega
    obtain ⟨r, hr_mem, hr_cored⟩ := ih p1 hp1_bound
    refine ⟨r, ?_, hr_cored⟩
    have : p - r = (p - p1) + (p1 - r) := by ring
    rw [this]
    exact Submodule.add_mem _ hdiff hr_mem

/-- **Core-based generating set theorem (symbolic form)** (`s.intro.tex`, `thm.ideal.generators`):
for any `(k + 1)`-subset `C ⊆ Fin n`, `evcCoreIdeal a k l C = rfeSymbolicIdeal a k l`. -/
theorem rfeSymbolicIdeal_eq_evcCoreIdeal {a : Fin n → F} (ha : Function.Injective a)
    {k l : ℕ} {C : Finset (Fin n)} (hCcard : C.card = k + 1) :
    rfeSymbolicIdeal a k l = evcCoreIdeal a k l C := by
  refine le_antisymm ?_ ((evcCoreIdeal_le_span_evc a k l C).trans ?_)
  · intro p hp
    obtain ⟨r, hpr, hrcored⟩ := exists_cored_mod_evcCoreIdeal ha hCcard p
    have hr_ideal : r ∈ rfeSymbolicIdeal a k l := by
      have hpr_sym : p - r ∈ rfeSymbolicIdeal a k l :=
        (evcCoreIdeal_le_span_evc a k l C hpr) |> fun h =>
          Ideal.span_le.mpr (by rintro _ ⟨idx, rfl⟩; exact evc_mem_rfeSymbolicIdeal a k l idx) h
      have : r = p - (p - r) := by ring
      rw [this]
      exact Submodule.sub_mem _ hp hpr_sym
    have hr0 : r = 0 := by
      by_contra hne
      exact rfe_hits_cored_symbolic ha hne ⟨C, hrcored⟩ hr_ideal
    simpa [hr0] using hpr
  · rw [Ideal.span_le]
    rintro _ ⟨idx, rfl⟩
    exact evc_mem_rfeSymbolicIdeal a k l idx

/-- **Generating set theorem (symbolic form)** (`s.intro.tex`, Theorem `thm.ideal.generators`):
over any field `F` with injective abscissas `a`, the symbolic vanishing ideal of `RFE^k_l` is
generated by all `EVC^k_l[idx]`. -/
theorem rfeSymbolicIdeal_eq_span_evc {a : Fin n → F} (ha : Function.Injective a) (k l : ℕ) :
    rfeSymbolicIdeal a k l = Ideal.span (Set.range (evc a k l)) := by
  refine le_antisymm ?_ ?_
  · by_cases hnk : k + 1 ≤ n
    · obtain ⟨C, _, hCcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
        (n := k + 1) (by rw [Finset.card_univ, Fintype.card_fin]; exact hnk)
      rw [rfeSymbolicIdeal_eq_evcCoreIdeal ha hCcard]
      exact evcCoreIdeal_le_span_evc a k l C
    · intro p hp
      have hp0 : p = 0 := by
        by_contra hne
        have hcored : IsCored (k + 1) l p :=
          ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; omega,
            fun m _ => by
              rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)]
              simp⟩
        exact rfe_hits_cored_symbolic ha hne hcored hp
      rw [hp0]
      exact Submodule.zero_mem _
  · rw [Ideal.span_le]
    rintro _ ⟨idx, rfl⟩
    exact evc_mem_rfeSymbolicIdeal a k l idx

/-- **Generating set theorem (pointwise form over infinite fields)** (`s.intro.tex`, Theorem
`thm.ideal.generators`). -/
theorem rfeVanishingIdeal_eq_span_evc [Infinite F] {a : Fin n → F} (ha : Function.Injective a)
    (k l : ℕ) :
    rfeVanishingIdeal a k l = Ideal.span (Set.range (evc a k l)) := by
  rw [rfeVanishingIdeal_eq_rfeSymbolicIdeal]
  exact rfeSymbolicIdeal_eq_span_evc ha k l

/-- **Core-based generating set theorem (pointwise form over infinite fields)** (`s.intro.tex`,
Theorem `thm.ideal.generators`). -/
theorem rfeVanishingIdeal_eq_evcCoreIdeal [Infinite F] {a : Fin n → F} (ha : Function.Injective a)
    {k l : ℕ} {C : Finset (Fin n)} (hCcard : C.card = k + 1) :
    rfeVanishingIdeal a k l = evcCoreIdeal a k l C := by
  rw [rfeVanishingIdeal_eq_rfeSymbolicIdeal]
  exact rfeSymbolicIdeal_eq_evcCoreIdeal ha hCcard

/-- `RFE^k_l` symbolically hits every polynomial containing a monomial of support at most `l`
(`s.intro.tex` L367-371). -/
theorem rfe_hits_low_support_symbolic {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {p : MvPolynomial (Fin n) F} {m : Fin n →₀ ℕ} (hm : m ∈ p.support)
    (hsupp : m.support.card ≤ l) :
    RFESymbolicHits a k l p := by
  intro hp
  have hp_homog : MvPolynomial.homogeneousComponent m.degree p ∈ rfeSymbolicIdeal a k l :=
    rfe_homog_iff_symbolic.mp hp m.degree
  let L := m.support
  let dStar : DegreePattern (∅ ∪ L) := fun j => m j.1
  have hext : IsExtremal ∅ L (MvPolynomial.homogeneousComponent m.degree p) dStar := by
    rintro d ⟨m', hm', hmatch⟩ _ hge
    rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hm'
    have hdeg_eq : m'.degree = m.degree := hm'.2
    have hle_all : ∀ i ∈ L, m i ≤ m' i := fun i hi => by
      have h1 := hge i hi
      rw [← hmatch ⟨i, Finset.mem_union_right ∅ hi⟩] at h1
      exact h1
    have hsum_le : ∑ i ∈ L, m i ≤ ∑ i ∈ L, m' i := Finset.sum_le_sum hle_all
    have hm_deg : m.degree = ∑ i ∈ L, m i := rfl
    have hm'_ge : ∑ i ∈ L, m' i ≤ m'.degree := by
      rw [Finsupp.degree]
      have : ∑ i ∈ L, m' i = ∑ i ∈ L ∩ m'.support, m' i := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun i hi hnot => ?_
        have : i ∉ m'.support := fun h => hnot (Finset.mem_inter.mpr ⟨hi, h⟩)
        exact Finsupp.notMem_support_iff.mp this
      rw [this]
      exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
    have hsum_eq : ∑ i ∈ L, m i = ∑ i ∈ L, m' i := by omega
    ext ⟨i, hi⟩
    have hiL : i ∈ L := by simpa using hi
    rw [← hmatch ⟨i, hi⟩]
    by_contra hne
    have hlt : m i < m' i := lt_of_le_of_ne (hle_all i hiL) (Ne.symm hne)
    have hstrict : ∑ j ∈ L, m j < ∑ j ∈ L, m' j :=
      Finset.sum_lt_sum hle_all ⟨i, hiL, hlt⟩
    omega
  have hpat_eq :
      patternCoeff dStar (MvPolynomial.homogeneousComponent m.degree p) = C (p.coeff m) := by
    ext m'
    rw [coeff_patternCoeff, MvPolynomial.coeff_C]
    by_cases hm'0 : m' = 0
    · subst hm'0
      rw [ite_eq_left
        (show ∀ j ∈ (∅ : Finset (Fin n)) ∪ L, (0 : Fin n →₀ ℕ) j = 0 from fun _ _ => rfl),
        ite_eq_left rfl, zero_add]
      have hsum : (∑ j : ↥(∅ ∪ L), Finsupp.single j.1 (dStar j)) = m := by
        ext i
        rw [finsupp_finset_sum_apply]
        by_cases hi : i ∈ L
        · have hi' : i ∈ ∅ ∪ L := Finset.mem_union_right ∅ hi
          rw [Finset.sum_eq_single ⟨i, hi'⟩]
          · simp [dStar]
          · intro j _ hj
            have hne : j.1 ≠ i := fun h => hj (Subtype.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero fun j _ => by
            have : j.1 ≠ i := fun h => hi (by simpa [h] using j.2)
            simp [this]]
          exact (Finsupp.notMem_support_iff.mp hi).symm
      rw [hsum, MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm hm'0)]
      split_ifs with hzero
      · rw [MvPolynomial.coeff_homogeneousComponent]
        have hsum : (∑ j : ↥(∅ ∪ L), Finsupp.single j.1 (dStar j)) = m := by
          ext i
          rw [finsupp_finset_sum_apply]
          by_cases hi : i ∈ L
          · have hi' : i ∈ ∅ ∪ L := Finset.mem_union_right ∅ hi
            rw [Finset.sum_eq_single ⟨i, hi'⟩]
            · simp [dStar]
            · intro j _ hj
              have hne : j.1 ≠ i := fun h => hj (Subtype.ext h)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero fun j _ => by
              have : j.1 ≠ i := fun h => hi (by simpa [h] using j.2)
              simp [this]]
            exact (Finsupp.notMem_support_iff.mp hi).symm
        rw [hsum, finsupp_degree_add]
        have hpos : 0 < m'.degree := by
          obtain ⟨i, hi⟩ : ∃ i, m' i ≠ 0 := by
            by_contra hall; push Not at hall; exact hm'0 (Finsupp.ext hall)
          have h1 : 0 < m' i := Nat.pos_of_ne_zero hi
          have h2 : m' i ≤ m'.degree := finsupp_le_degree _ _
          omega
        rw [ite_eq_right (by omega)]
      · rfl
  have heval_ne :
      eval (fun i => (1 : F) * rfeTestPoint a ∅ L i)
        (patternCoeff dStar (MvPolynomial.homogeneousComponent m.degree p)) ≠ 0 := by
    rw [hpat_eq, eval_C]
    exact MvPolynomial.mem_support_iff.mp hm
  have hhit := zoom_lemma_symbolic ha ∅ L hext heval_ne
  exact hhit (rfeSymbolicIdeal_antitone (Nat.zero_le k) hsupp hp_homog)

/-- No nonzero polynomial of degree at most `l` belongs to `rfeSymbolicIdeal a k l`
(`s.intro.tex` L358). -/
theorem rfe_hits_low_degree_symbolic {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) (hdeg : p.totalDegree ≤ l) :
    RFESymbolicHits a k l p := by
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
  have hsupp : m.support.card ≤ l := by
    have h1 : m.support.card ≤ m.degree := by
      rw [Finsupp.degree]
      calc m.support.card = ∑ _i ∈ m.support, 1 := by simp
        _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    exact h1.trans ((MvPolynomial.le_totalDegree hm).trans hdeg)
  exact rfe_hits_low_support_symbolic ha hm hsupp

/-- **Minimum size of the core-based generating set** (`s.intro.tex`, Theorem
`thm.ideal.generators` "moreover" part):
1. `(evcCoreFinset a k l C).card = (n - (k + 1)).choose (l + 1)`, and
2. any finite generating set `G` of `rfeSymbolicIdeal a k l` has cardinality at least
`(n - (k + 1)).choose (l + 1)` (hence at least `(evcCoreFinset a k l C).card`). -/
theorem evcCoreFinset_card_and_min_size {a : Fin n → F} (ha : Function.Injective a)
    {k l : ℕ} {C : Finset (Fin n)} (hCcard : C.card = k + 1) :
    (evcCoreFinset a k l C).card = (n - (k + 1)).choose (l + 1) ∧
    ∀ G : Finset (MvPolynomial (Fin n) F),
      Ideal.span (G : Set (MvPolynomial (Fin n) F)) = rfeSymbolicIdeal a k l →
      (evcCoreFinset a k l C).card ≤ G.card := by
  classical
  -- Step 1: Index the generators by (l + 1)-subsets L of Cᶜ via S = L ∪ C.
  let P : Finset (Finset (Fin n)) := Cᶜ.powersetCard (l + 1)
  have hPcard : P.card = (n - (k + 1)).choose (l + 1) := by
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hCcard]
  let genOf : Finset (Fin n) → MvPolynomial (Fin n) F := fun L =>
    if h : (L ∪ C).card = k + l + 2 then evc a k l ((L ∪ C).orderEmbOfFin h) else 0
  have hgenOf_mem : ∀ L ∈ P, (L ∪ C).card = k + l + 2 := fun L hL => by
    have ⟨hLsub, hLcard⟩ := Finset.mem_powersetCard.mp hL
    have hdisj : Disjoint L C := Finset.disjoint_left.mpr fun x hx =>
      Finset.mem_compl.mp (hLsub hx)
    rw [Finset.card_union_of_disjoint hdisj, hLcard, hCcard]; omega
  -- Unique-monomial property: for L, L' ∈ P, (genOf L).coeff (mon L') ≠ 0 iff L = L'!
  let monOf : Finset (Fin n) → (Fin n →₀ ℕ) := fun L => ∑ i ∈ L, Finsupp.single i 1
  have hdiag : ∀ L ∈ P, (genOf L).coeff (monOf L) ≠ 0 := fun L hL => by
    have hScard := hgenOf_mem L hL
    dsimp only [genOf]
    rw [dite_eq_left hScard]
    have hLcard := (Finset.mem_powersetCard.mp hL).2
    have hLsub_img : L ⊆ Finset.univ.image ((L ∪ C).orderEmbOfFin hScard) := by
      intro x hx
      have hxS : x ∈ ((L ∪ C : Finset (Fin n)) : Set (Fin n)) :=
        Finset.mem_coe.mpr (Finset.mem_union_left C hx)
      rw [← Finset.range_orderEmbOfFin (L ∪ C) hScard] at hxS
      obtain ⟨j, rfl⟩ := hxS
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact evc_coeff_subset_ne_zero ha ((L ∪ C).orderEmbOfFin hScard).injective hLsub_img hLcard
  have hoffdiag : ∀ L ∈ P, ∀ L' ∈ P, L ≠ L' → (genOf L).coeff (monOf L') = 0 := by
    intro L hL L' hL' hne
    have hScard := hgenOf_mem L hL
    dsimp only [genOf]
    rw [dite_eq_left hScard]
    by_contra hnz
    have hprops := evc_support_props a k l ((L ∪ C).orderEmbOfFin hScard) (monOf L')
      (MvPolynomial.mem_support_iff.mpr hnz)
    have hsub : L' ⊆ L ∪ C := by
      intro i hiL'
      have him : i ∈ (monOf L').support := by
        rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro h; exact absurd hiL' h
      have himg := hprops.2.2 i him
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp himg
      exact (L ∪ C).orderEmbOfFin_mem hScard j
    have hsubL : L' ⊆ L := fun i hi =>
      (Finset.mem_union.mp (hsub hi)).resolve_right
        (Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hL').1 hi))
    have hLcard := (Finset.mem_powersetCard.mp hL).2
    have hL'card := (Finset.mem_powersetCard.mp hL').2
    exact hne (Finset.eq_of_subset_of_card_le hsubL (by omega)).symm
  -- Consequently genOf is injective on P, and P.image genOf = evcCoreFinset a k l C.
  have himg_eq : P.image genOf = evcCoreFinset a k l C := by
    ext p
    simp only [Finset.mem_image, evcCoreFinset, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨L, hL, rfl⟩
      have hScard := hgenOf_mem L hL
      exact ⟨L ∪ C, ⟨⟨Finset.subset_univ _, hScard⟩, Finset.subset_union_right⟩,
        by simp [genOf, dite_eq_left hScard]⟩
    · rintro ⟨S, ⟨⟨_, hScard⟩, hCS⟩, rfl⟩
      refine ⟨S \ C, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2, ?_⟩
        rw [Finset.card_sdiff_of_subset hCS, hScard, hCcard]; omega
      · have hunion : S \ C ∪ C = S := Finset.sdiff_union_of_subset hCS
        simp only [genOf, hunion, dite_eq_left hScard]
  have hgenOf_inj : Set.InjOn genOf P := fun L₁ hL₁ L₂ hL₂ heq => by
    by_contra hne
    have h1 := hdiag L₁ hL₁
    rw [heq, hoffdiag L₂ hL₂ L₁ hL₁ (Ne.symm hne)] at h1
    exact h1 rfl
  have hcard_eq : (evcCoreFinset a k l C).card = (n - (k + 1)).choose (l + 1) := by
    rw [← himg_eq, Finset.card_image_of_injOn hgenOf_inj, hPcard]
  refine ⟨hcard_eq, ?_⟩
  -- Step 2: Any finite generating set G of rfeSymbolicIdeal has card ≥ P.card!
  intro G hGspan
  -- Every genOf L (L ∈ P) lies in the F-linear span of {homogeneousComponent (l + 1) g | g ∈ G}.
  let homG : Finset (MvPolynomial (Fin n) F) := G.image (MvPolynomial.homogeneousComponent (l + 1))
  have hmem_span : ∀ L ∈ P, genOf L ∈ Submodule.span F (homG : Set (MvPolynomial (Fin n) F)) := by
    intro L hL
    have hLmem : genOf L ∈ Ideal.span (G : Set (MvPolynomial (Fin n) F)) := by
      rw [hGspan, rfeSymbolicIdeal_eq_evcCoreIdeal ha hCcard]
      apply Ideal.subset_span
      rw [Finset.mem_coe, ← himg_eq]
      exact Finset.mem_image_of_mem genOf hL
    rw [Submodule.mem_span_finset] at hLmem
    obtain ⟨f, _, hf_eq⟩ := hLmem
    have hhom_L : (genOf L).IsHomogeneous (l + 1) := by
      dsimp only [genOf]
      rw [dite_eq_left (hgenOf_mem L hL)]
      exact evc_isHomogeneous a k l _
    -- Take the degree-(l+1) homogeneous component of both sides of hf_eq!
    have hcomp := congrArg (MvPolynomial.homogeneousComponent (l + 1)) hf_eq
    have hcomp_self : MvPolynomial.homogeneousComponent (l + 1) (genOf L) = genOf L := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hm0 : (genOf L).coeff m = 0
      · simp [hm0]
      · rw [ite_eq_left (by rw [finsupp_degree_eq_weight]; exact hhom_L hm0)]
    rw [hcomp_self, map_sum] at hcomp
    -- For each g ∈ G, g ∈ rfeSymbolicIdeal has no homogeneous parts of degree ≤ l!
    have hterm : ∀ g ∈ G,
        MvPolynomial.homogeneousComponent (l + 1) (f g • g) =
          (f g).coeff 0 • MvPolynomial.homogeneousComponent (l + 1) g := by
      intro g hg
      have hg_ideal : g ∈ rfeSymbolicIdeal a k l := by
        rw [← hGspan]; exact Ideal.subset_span hg
      ext m
      rw [smul_eq_mul, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hdeg
      · rw [MvPolynomial.coeff_mul]
        rw [Finset.sum_eq_single (0, m)]
        · rfl
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          have hdeg_sum : x.1.degree + x.2.degree = l + 1 := by
            rw [← finsupp_degree_add, hx, hdeg]
          have hx1_ne : x.1 ≠ 0 := by
            intro h0
            apply hne
            exact Prod.ext h0 (by simpa [h0] using hx)
          have hx1_pos : 0 < x.1.degree := by
            obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ 0 := by
              by_contra hall; push Not at hall; exact hx1_ne (Finsupp.ext hall)
            exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
              (finsupp_le_degree _ _)
          have hx2_le : x.2.degree ≤ l := by omega
          have hgx2 : g.coeff x.2 = 0 := by
            by_contra hnz
            have hcomp_g := rfe_homog_iff_symbolic.mp hg_ideal x.2.degree
            have hcomp_ne : MvPolynomial.homogeneousComponent x.2.degree g ≠ 0 := by
              intro h0
              have := congrArg (fun q => q.coeff x.2) h0
              rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl,
                mvCoeff_zero] at this
              exact hnz this
            have hdeg_le : (MvPolynomial.homogeneousComponent x.2.degree g).totalDegree ≤ l := by
              rw [MvPolynomial.totalDegree]
              refine (Finset.sup_le fun m' hm' => ?_).trans hx2_le
              rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hm'
              rw [Finsupp.sum, ← Finsupp.degree_apply]
              exact le_of_eq hm'.2
            exact rfe_hits_low_degree_symbolic ha hcomp_ne hdeg_le hcomp_g
          rw [hgx2, mul_zero]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_antidiagonal.mpr (zero_add m))
      · simp
    rw [← hcomp]
    refine Submodule.sum_mem _ fun g hg => ?_
    rw [hterm g hg]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hg))
  -- Linear independence of {genOf L | L ∈ P} over F!
  have hli : LinearIndependent F (fun L : ↥P => genOf L.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc L
    have hcoeff := congrArg (fun q => q.coeff (monOf L.1)) hc
    rw [mvCoeff_zero, MvPolynomial.coeff_sum] at hcoeff
    rw [Finset.sum_eq_single L] at hcoeff
    · rw [MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_right (hdiag L.1 L.2)
    · intro L' _ hne
      rw [MvPolynomial.coeff_smul, smul_eq_mul,
        hoffdiag L'.1 L'.2 L.1 L.2 (fun h => hne (Subtype.ext h)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ L) hnot
  -- Compare dimensions: P.card ≤ finrank (span F homG) ≤ homG.card ≤ G.card.
  have hle_rank :
      P.card ≤ Module.finrank F (Submodule.span F (homG : Set (MvPolynomial (Fin n) F))) := by
    let f : ↥P → Submodule.span F (homG : Set (MvPolynomial (Fin n) F)) :=
      fun L => ⟨genOf L.1, hmem_span L.1 L.2⟩
    have hli_sub : LinearIndependent F f :=
      LinearIndependent.of_comp (Submodule.subtype _) hli
    have hcard_le := hli_sub.fintype_card_le_finrank
    simpa [Fintype.card_coe] using hcard_le
  have hfin_le : Module.finrank F (Submodule.span F (homG : Set (MvPolynomial (Fin n) F))) ≤
      homG.card := (finrank_span_le_card (homG : Set (MvPolynomial (Fin n) F))).trans (by simp)
  calc (evcCoreFinset a k l C).card = P.card := by rw [hcard_eq, hPcard]
    _ ≤ homG.card := hle_rank.trans hfin_le
    _ ≤ G.card := Finset.card_image_le

end GeneratingSet

end Papers.arxiv_2211_01062

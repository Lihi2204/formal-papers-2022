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

public import Papers.arxiv_2211_01062.Defs

import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zoom Lemma, Cored Polynomials, and Homogeneity of RFE Vanishing Ideals

This module formalizes Section 3 (`s.zoom.tex`) together with Proposition 15 (`fact.rfe-homog`
from `s.test.tex`) and Lemma 7 (`lem.rfe-hits-cored` from `s.gens.tex`):

- `InLocalRingAtZero` and `evalAtZero`: rational functions in `F(ζ_1, …, ζ_r)` whose denominator
  has nonzero constant term, and their evaluation at `0`.
- `laurent_minimal_nonzero` (`lem.multi-zsub-deriv.helper`): a finite Laurent combination with a
  minimal exponent `δ*` whose local-ring coefficient evaluates nonzero at `0` is nonzero.
- `zoom_lemma_poly`, `zoom_lemma_symbolic`, `zoom_lemma` (`lem.multi-zsub-deriv`): the Zoom Lemma,
  in both symbolic form (over arbitrary fields `F`) and pointwise form (over infinite fields).
- `rfe_hits_cored_symbolic`, `rfe_hits_cored` (`lem.rfe-hits-cored`): every nonzero `(k+1, l)`-
  cored polynomial is hit by `RFE^k_l`.
- `rfe_homog_iff_symbolic`, `rfe_homog_iff` (`fact.rfe-homog`): membership in the RFE vanishing
  ideal is equivalent to membership of every homogeneous component.
-/

public section

open scoped Polynomial BigOperators

universe u

namespace Papers.arxiv_2211_01062

open Finset MvPolynomial

/-! ### Local ring at zero and Laurent nonvanishing (`lem.multi-zsub-deriv.helper`) -/

section LocalRingAtZero

variable {F : Type*} [Field F] {r : ℕ}

/-- A rational function `q ∈ F(ζ_1, …, ζ_r)` lies in the local ring `V` at the origin if it can
be written as `num / den` where `den` has nonzero constant term `den(0) ≠ 0`
(`lem.multi-zsub-deriv.helper`). -/
@[expose] def InLocalRingAtZero (q : FractionRing (MvPolynomial (Fin r) F)) : Prop :=
  ∃ num den : MvPolynomial (Fin r) F,
    eval 0 den ≠ 0 ∧ q = algebraMap (MvPolynomial (Fin r) F) _ num /
      algebraMap (MvPolynomial (Fin r) F) _ den

/-- The evaluation map `Φ : V → F` substituting `ζ_j ↦ 0` for all `j`
(`lem.multi-zsub-deriv.helper`). Returns `0` outside `V`. -/
noncomputable def evalAtZero (q : FractionRing (MvPolynomial (Fin r) F)) : F := by
  classical
  exact if h : InLocalRingAtZero q then
    eval 0 h.choose / eval 0 h.choose_spec.choose
  else 0

/-- `evalAtZero` on `num / den` with `eval 0 den ≠ 0` equals `eval 0 num / eval 0 den`. -/
theorem evalAtZero_div_eq {num den : MvPolynomial (Fin r) F} (hden : eval 0 den ≠ 0) :
    evalAtZero
        (algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) num /
          algebraMap (MvPolynomial (Fin r) F) _ den) =
      eval 0 num / eval 0 den := by
  classical
  have hmem : InLocalRingAtZero
      (algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) num /
        algebraMap (MvPolynomial (Fin r) F) _ den) :=
    ⟨num, den, hden, rfl⟩
  simp only [evalAtZero, dite_eq_left hmem]
  set num' := hmem.choose
  set den' := hmem.choose_spec.choose
  have hden' : eval 0 den' ≠ 0 := hmem.choose_spec.choose_spec.1
  have heq : algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) num /
      algebraMap _ _ den = algebraMap _ _ num' / algebraMap _ _ den' :=
    hmem.choose_spec.choose_spec.2
  have hden_ne : den ≠ 0 := fun h => hden (by simp [h])
  have hden'_ne : den' ≠ 0 := fun h => hden' (by simp [h])
  have hinj := IsFractionRing.injective (MvPolynomial (Fin r) F)
    (FractionRing (MvPolynomial (Fin r) F))
  have hden_a :
      algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) den ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hden_ne
  have hden'_a :
      algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) den' ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hden'_ne
  rw [div_eq_div_iff hden_a hden'_a, ← map_mul, ← map_mul] at heq
  have hpoly : num * den' = num' * den := hinj heq
  have hev := congrArg (eval (0 : Fin r → F)) hpoly
  simp only [map_mul] at hev
  rw [div_eq_div_iff hden' hden]
  exact hev.symm

/-- Every polynomial lies in `InLocalRingAtZero`. -/
theorem inLocalRingAtZero_algebraMap (p : MvPolynomial (Fin r) F) :
    InLocalRingAtZero
      (algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) p) :=
  ⟨p, 1, by simp, by simp⟩

/-- `evalAtZero` of a polynomial equals `eval 0`. -/
theorem evalAtZero_algebraMap (p : MvPolynomial (Fin r) F) :
    evalAtZero (algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) p) =
      eval 0 p := by
  have h := evalAtZero_div_eq (num := p) (den := 1) (by simp)
  simpa using h

/-- `InLocalRingAtZero` is closed under addition. -/
theorem InLocalRingAtZero.add {x y : FractionRing (MvPolynomial (Fin r) F)}
    (hx : InLocalRingAtZero x) (hy : InLocalRingAtZero y) :
    InLocalRingAtZero (x + y) := by
  obtain ⟨n₁, d₁, hd₁, rfl⟩ := hx
  obtain ⟨n₂, d₂, hd₂, rfl⟩ := hy
  have hinj := IsFractionRing.injective (MvPolynomial (Fin r) F)
    (FractionRing (MvPolynomial (Fin r) F))
  have hd₁_a : algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) d₁ ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr fun h => hd₁ (by simp [h])
  have hd₂_a : algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) d₂ ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr fun h => hd₂ (by simp [h])
  refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hd₁_a hd₂_a]
  ring

/-- `evalAtZero` is additive on `InLocalRingAtZero`. -/
theorem evalAtZero_add {x y : FractionRing (MvPolynomial (Fin r) F)}
    (hx : InLocalRingAtZero x) (hy : InLocalRingAtZero y) :
    evalAtZero (x + y) = evalAtZero x + evalAtZero y := by
  obtain ⟨n₁, d₁, hd₁, rfl⟩ := hx
  obtain ⟨n₂, d₂, hd₂, rfl⟩ := hy
  have hinj := IsFractionRing.injective (MvPolynomial (Fin r) F)
    (FractionRing (MvPolynomial (Fin r) F))
  have hd₁_a : algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) d₁ ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr fun h => hd₁ (by simp [h])
  have hd₂_a : algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) d₂ ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr fun h => hd₂ (by simp [h])
  rw [evalAtZero_div_eq hd₁, evalAtZero_div_eq hd₂, div_add_div _ _ hd₁_a hd₂_a,
    ← map_mul, ← map_mul, ← map_add, ← map_mul,
    evalAtZero_div_eq (by rw [map_mul]; exact mul_ne_zero hd₁ hd₂)]
  simp only [map_add, map_mul]
  rw [div_add_div _ _ hd₁ hd₂]

/-- `InLocalRingAtZero` is closed under multiplication. -/
theorem InLocalRingAtZero.mul {x y : FractionRing (MvPolynomial (Fin r) F)}
    (hx : InLocalRingAtZero x) (hy : InLocalRingAtZero y) :
    InLocalRingAtZero (x * y) := by
  obtain ⟨n₁, d₁, hd₁, rfl⟩ := hx
  obtain ⟨n₂, d₂, hd₂, rfl⟩ := hy
  refine ⟨n₁ * n₂, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_⟩
  rw [map_mul, map_mul, div_mul_div_comm]

/-- `evalAtZero` is multiplicative on `InLocalRingAtZero`. -/
theorem evalAtZero_mul {x y : FractionRing (MvPolynomial (Fin r) F)}
    (hx : InLocalRingAtZero x) (hy : InLocalRingAtZero y) :
    evalAtZero (x * y) = evalAtZero x * evalAtZero y := by
  obtain ⟨n₁, d₁, hd₁, rfl⟩ := hx
  obtain ⟨n₂, d₂, hd₂, rfl⟩ := hy
  rw [evalAtZero_div_eq hd₁, evalAtZero_div_eq hd₂, div_mul_div_comm, ← map_mul, ← map_mul,
    evalAtZero_div_eq (by rw [map_mul]; exact mul_ne_zero hd₁ hd₂)]
  simp [div_mul_div_comm]

/-- `InLocalRingAtZero` is closed under natural powers. -/
theorem InLocalRingAtZero.pow {x : FractionRing (MvPolynomial (Fin r) F)}
    (hx : InLocalRingAtZero x) (k : ℕ) :
    InLocalRingAtZero (x ^ k) := by
  induction k with
  | zero => simpa using inLocalRingAtZero_algebraMap (r := r) (1 : MvPolynomial (Fin r) F)
  | succ k ih => rw [pow_succ]; exact ih.mul hx

/-- `evalAtZero` preserves natural powers on `InLocalRingAtZero`. -/
theorem evalAtZero_pow {x : FractionRing (MvPolynomial (Fin r) F)}
    (hx : InLocalRingAtZero x) (k : ℕ) :
    evalAtZero (x ^ k) = evalAtZero x ^ k := by
  induction k with
  | zero =>
    have h1 : (1 : FractionRing (MvPolynomial (Fin r) F)) =
        algebraMap (MvPolynomial (Fin r) F) _ 1 := (map_one _).symm
    rw [pow_zero, pow_zero, h1, evalAtZero_algebraMap, map_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, evalAtZero_mul (hx.pow k) hx, ih]

/-- `InLocalRingAtZero` is closed under finite products. -/
theorem inLocalRingAtZero_prod {ι : Type*} (s : Finset ι)
    {f : ι → FractionRing (MvPolynomial (Fin r) F)}
    (hf : ∀ i ∈ s, InLocalRingAtZero (f i)) :
    InLocalRingAtZero (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inLocalRingAtZero_algebraMap (r := r) (1 : MvPolynomial (Fin r) F)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `evalAtZero` preserves finite products on `InLocalRingAtZero`. -/
theorem evalAtZero_prod {ι : Type*} (s : Finset ι)
    {f : ι → FractionRing (MvPolynomial (Fin r) F)}
    (hf : ∀ i ∈ s, InLocalRingAtZero (f i)) :
    evalAtZero (∏ i ∈ s, f i) = ∏ i ∈ s, evalAtZero (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : FractionRing (MvPolynomial (Fin r) F)) =
        algebraMap (MvPolynomial (Fin r) F) _ 1 := (map_one _).symm
    rw [Finset.prod_empty, Finset.prod_empty, h1, evalAtZero_algebraMap, map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      evalAtZero_mul (hf a (Finset.mem_insert_self a s))
        (inLocalRingAtZero_prod s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- `InLocalRingAtZero` is closed under finite sums. -/
theorem inLocalRingAtZero_sum {ι : Type*} (s : Finset ι)
    {f : ι → FractionRing (MvPolynomial (Fin r) F)}
    (hf : ∀ i ∈ s, InLocalRingAtZero (f i)) :
    InLocalRingAtZero (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inLocalRingAtZero_algebraMap (r := r) (0 : MvPolynomial (Fin r) F)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `evalAtZero` preserves finite sums on `InLocalRingAtZero`. -/
theorem evalAtZero_sum {ι : Type*} (s : Finset ι)
    {f : ι → FractionRing (MvPolynomial (Fin r) F)}
    (hf : ∀ i ∈ s, InLocalRingAtZero (f i)) :
    evalAtZero (∑ i ∈ s, f i) = ∑ i ∈ s, evalAtZero (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (0 : FractionRing (MvPolynomial (Fin r) F)) =
        algebraMap (MvPolynomial (Fin r) F) _ 0 := (map_zero _).symm
    rw [Finset.sum_empty, Finset.sum_empty, h0, evalAtZero_algebraMap, map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evalAtZero_add (hf a (Finset.mem_insert_self a s))
        (inLocalRingAtZero_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Laurent minimal-exponent nonvanishing** (`s.zoom.tex`,
Proposition `lem.multi-zsub-deriv.helper`): a finite Laurent sum `∑_{δ ∈ Δ} c_δ ∏_j ζ_j^{δ_j}`
with `c_δ ∈ V` and a minimal exponent `δ* ∈ Δ` satisfying `Φ(c_{δ*}) ≠ 0` is nonzero in
`F(ζ_1, …, ζ_r)`. -/
theorem laurent_minimal_nonzero {Δ : Finset (Fin r → ℤ)}
    {c : (Fin r → ℤ) → FractionRing (MvPolynomial (Fin r) F)}
    (hc : ∀ δ ∈ Δ, InLocalRingAtZero (c δ))
    {δStar : Fin r → ℤ} (hmem : δStar ∈ Δ)
    (hmin : ∀ δ ∈ Δ, (∀ j : Fin r, δ j ≤ δStar j) → δ = δStar)
    (hnonzero : evalAtZero (c δStar) ≠ 0) :
    (∑ δ ∈ Δ, c δ * ∏ j : Fin r,
      (algebraMap (MvPolynomial (Fin r) F) (FractionRing (MvPolynomial (Fin r) F)) (X j)) ^
        (δ j)) ≠ 0 := by
  classical
  let R := MvPolynomial (Fin r) F
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  choose num den hden hceq using fun (δ : ↥Δ) => hc δ.1 δ.2
  let D : R := ∏ δ : ↥Δ, den δ
  have hD0 : eval 0 D ≠ 0 := by
    simp only [D, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun δ _ => hden δ
  have hD_ne : D ≠ 0 := fun h => hD0 (by simp [h])
  let M : Fin r → ℕ := fun j => Δ.sup fun δ => (-δ j).toNat
  have hM : ∀ δ ∈ Δ, ∀ j : Fin r, 0 ≤ δ j + (M j : ℤ) := fun δ hδ j => by
    have hle : (-δ j).toNat ≤ M j := Finset.le_sup (f := fun δ : Fin r → ℤ => (-δ j).toNat) hδ
    omega
  let e : (Fin r → ℤ) → (Fin r →₀ ℕ) :=
    fun δ => Finsupp.equivFunOnFinite.symm fun j => (δ j + (M j : ℤ)).toNat
  have he_apply : ∀ δ j, (e δ) j = (δ j + (M j : ℤ)).toNat := fun δ j => rfl
  let coeffPoly : ↥Δ → R := fun δ =>
    num δ * ∏ δ' ∈ (Finset.univ : Finset ↥Δ).erase δ, den δ'
  let P : R := ∑ δ : ↥Δ, coeffPoly δ * monomial (e δ.1) (1 : F)
  have hP_eq :
      ι P = ι D * (∏ j : Fin r, (ι (X j)) ^ M j) *
        ∑ δ ∈ Δ, c δ * ∏ j : Fin r, (ι (X j)) ^ (δ j) := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort Δ, map_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    have hD_split : D = den δ * ∏ δ' ∈ (Finset.univ : Finset ↥Δ).erase δ, den δ' :=
      (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ δ)).symm
    have hden_ne : ι (den δ) ≠ 0 := (map_ne_zero_iff ι hinj).mpr fun h => hden δ (by simp [h])
    have hcoeff : ι (coeffPoly δ) = ι D * c δ := by
      simp only [coeffPoly, hceq δ, hD_split, map_mul]
      change ι (num δ) * ι (∏ δ' ∈ (Finset.univ : Finset ↥Δ).erase δ, den δ') =
        ι (den δ) * ι (∏ δ' ∈ (Finset.univ : Finset ↥Δ).erase δ, den δ') * (ι (num δ) / ι (den δ))
      field_simp [hden_ne]
    have hmon : ι (monomial (e δ.1) (1 : F)) =
        (∏ j : Fin r, (ι (X j)) ^ M j) * ∏ j : Fin r, (ι (X j)) ^ (δ.1 j) := by
      rw [← Finset.prod_mul_distrib]
      have hmon_eq : (monomial (e δ.1) (1 : F) : R) = ∏ j : Fin r, X j ^ (e δ.1 j) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rw [hmon_eq, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hXj : ι (X j) ≠ 0 := (map_ne_zero_iff ι hinj).mpr (X_ne_zero j)
      rw [map_pow, ← zpow_natCast (ι (X j)) (M j), ← zpow_add₀ hXj, ← zpow_natCast, he_apply]
      congr 1
      have := hM δ.1 δ.2 j
      omega
    rw [map_mul, hcoeff, hmon]
    ring
  intro hsum0
  rw [hsum0, mul_zero] at hP_eq
  have hP0 : P = 0 := hinj (hP_eq.trans (map_zero ι).symm)
  have hcoeffStar := congrArg (fun q => q.coeff (e δStar)) hP0
  rw [mvCoeff_zero] at hcoeffStar
  simp only [P, R, MvPolynomial.coeff_sum] at hcoeffStar
  have hsingle :
      (∑ δ : ↥Δ, (coeffPoly δ * monomial (e δ.1) (1 : F)).coeff (e δStar)) =
        (coeffPoly ⟨δStar, hmem⟩ * monomial (e δStar) (1 : F)).coeff (e δStar) := by
    refine Finset.sum_eq_single (⟨δStar, hmem⟩ : ↥Δ) ?_ (fun h => absurd (Finset.mem_univ _) h)
    intro δ _ hne
    rw [MvPolynomial.coeff_mul_monomial']
    have hnotle : ¬ (e δ.1 ≤ e δStar) := by
      intro hle
      apply hne
      apply Subtype.ext
      apply hmin δ.1 δ.2
      intro j
      have hj : (e δ.1) j ≤ (e δStar) j := hle j
      rw [he_apply, he_apply] at hj
      have h1 := hM δ.1 δ.2 j
      have h2 := hM δStar hmem j
      omega
    simp [hnotle]
  rw [hsingle, MvPolynomial.coeff_mul_monomial',
    ite_eq_left le_rfl, tsub_self, mul_one] at hcoeffStar
  have hzero_coeff : (coeffPoly ⟨δStar, hmem⟩).coeff 0 = eval 0 (coeffPoly ⟨δStar, hmem⟩) := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  rw [hzero_coeff] at hcoeffStar
  simp only [coeffPoly, map_mul, map_prod] at hcoeffStar
  have hnumStar : eval 0 (num ⟨δStar, hmem⟩) ≠ 0 := by
    intro h0
    apply hnonzero
    rw [hceq ⟨δStar, hmem⟩, evalAtZero_div_eq (hden ⟨δStar, hmem⟩), h0, zero_div]
  have hprod_ne : (∏ δ' ∈ (Finset.univ : Finset ↥Δ).erase ⟨δStar, hmem⟩, eval 0 (den δ')) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun δ' _ => hden δ'
  exact mul_ne_zero hnumStar hprod_ne hcoeffStar

end LocalRingAtZero

/-! ### The Zoom Lemma (`lem.multi-zsub-deriv`) -/

section ZoomLemma

variable {F : Type u} [Field F] {n : ℕ}

/-- **Zoom Lemma (root-factored denominator form)**: if `a` is injective, `d*` is `(K, L)`-extremal
in `p`, and `p_{d*}(ζ · rfeTestPoint a K L) ≠ 0`, then `p` cannot vanish at all root-factored
rational evaluations `g(a_i) / ∏_{t : Fin |L|} (a_i - ρ_t)` over field extensions `E` of `F`
with `deg g ≤ |K|` and injective `ρ` avoiding `{a_i}`. -/
theorem zoom_lemma_root_factored {a : Fin n → F} (ha : Function.Injective a)
    (K L : Finset (Fin n)) {p : MvPolynomial (Fin n) F}
    {dStar : DegreePattern (K ∪ L)} (hext : IsExtremal K L p dStar)
    (heval : MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.X * Polynomial.C (rfeTestPoint a K L i)) (patternCoeff dStar p) ≠ 0)
    (hvan : ∀ {E : Type u} [Field E] [Algebra F E]
      (ρ : Fin L.card → E), Function.Injective ρ →
      (∀ t i, ρ t ≠ algebraMap F E (a i)) →
      ∀ (g : E[X]), g.natDegree ≤ K.card →
      MvPolynomial.eval₂ (algebraMap F E)
        (fun i => g.eval (algebraMap F E (a i)) /
          ∏ t : Fin L.card, (algebraMap F E (a i) - ρ t)) p = 0) :
    False := by
  classical
  -- Step 1: Adjoin a fresh scalar indeterminate ζ in F' = F(ζ), so ζ ≠ 0 and p_{d*}(ζ · λ) ≠ 0.
  let F' := FractionRing F[X]
  let ζ : F' := algebraMap F[X] F' Polynomial.X
  have hζ_ne : ζ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] F')).mpr Polynomial.X_ne_zero
  let r : ℕ := K.card + L.card
  let eK : ↥K ≃ Fin K.card := Fintype.equivFinOfCardEq (Fintype.card_coe K)
  let eL : ↥L ≃ Fin L.card := Fintype.equivFinOfCardEq (Fintype.card_coe L)
  let idxK : ↥K → Fin r := fun j => Fin.castAdd L.card (eK j)
  let idxL : ↥L → Fin r := fun j => Fin.natAdd K.card (eL j)
  let R := MvPolynomial (Fin r) F'
  let E := FractionRing R
  let ι : R →+* E := algebraMap R E
  have hinjE : Function.Injective ι := IsFractionRing.injective R E
  let toF' : F →+* F' := algebraMap F F'
  let toR : F →+* R := MvPolynomial.C.comp toF'
  let toE : F →+* E := algebraMap F E
  have htoE : toE = ι.comp toR := by
    ext x
    change algebraMap F E x = ι (MvPolynomial.C (algebraMap F F' x))
    rw [IsScalarTower.algebraMap_apply F F' E, IsScalarTower.algebraMap_apply F' R E]
    rfl
  -- Step 2: Construct the seed polynomials gHat, hHat ∈ E[α].
  let gHat : E[X] := Polynomial.C (algebraMap F' E ζ) *
    ∏ j : ↥K, (Polynomial.X - Polynomial.C (toE (a j.1)) + Polynomial.C (ι (X (idxK j))))
  let hHat : E[X] :=
    ∏ j : ↥L, (Polynomial.X - Polynomial.C (toE (a j.1)) + Polynomial.C (ι (X (idxL j))))
  have hg_deg : gHat.natDegree ≤ K.card := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans (by simp)
    rw [sub_eq_add_neg, add_assoc, ← map_neg, ← map_add]
    exact (Polynomial.natDegree_X_add_C _).le
  have hh_deg : hHat.natDegree ≤ L.card := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans (by simp)
    rw [sub_eq_add_neg, add_assoc, ← map_neg, ← map_add]
    exact (Polynomial.natDegree_X_add_C _).le
  -- Step 3: Evaluate gHat and hHat at a_i, and factor into cHat_i * ξ_i / η_i.
  have hlin_ne : ∀ (c : F') (u : Fin r), (MvPolynomial.C c + X u : R) ≠ 0 := fun c u h0 => by
    have := congrArg (fun q => q.coeff (Finsupp.single u 1)) h0
    have h0ne : (0 : Fin r →₀ ℕ) ≠ Finsupp.single u 1 :=
      Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
    rw [mvCoeff_add, mvCoeff_zero, MvPolynomial.coeff_C, MvPolynomial.coeff_X,
      ite_eq_right h0ne, zero_add] at this
    simp at this
  have hh_eval : ∀ i : Fin n,
      hHat.eval (toE (a i)) =
        ∏ j : ↥L, ι (MvPolynomial.C (toF' (a i - a j.1)) + X (idxL j)) := fun i => by
    simp only [hHat, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [htoE, toR, RingHom.comp_apply, map_add, map_sub]
  have hg_eval : ∀ i : Fin n,
      gHat.eval (toE (a i)) =
        algebraMap F' E ζ *
          ∏ j : ↥K, ι (MvPolynomial.C (toF' (a i - a j.1)) + X (idxK j)) := fun i => by
    simp only [gHat, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [htoE, toR, RingHom.comp_apply, map_add, map_sub]
  have hh_ne : ∀ i : Fin n, hHat.eval (toE (a i)) ≠ 0 := fun i => by
    rw [hh_eval i]
    exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      (map_ne_zero_iff ι hinjE).mpr (hlin_ne _ _)
  -- Define cHat_i = ζ * ∏_{j ∈ K, j ≠ i} (a_i - a_j + ξ_j) / ∏_{j ∈ L, j ≠ i} (a_i - a_j + η_j).
  let numC : Fin n → R := fun i =>
    MvPolynomial.C ζ *
      ∏ j ∈ (Finset.univ : Finset ↥K) with j.1 ≠ i,
        (MvPolynomial.C (toF' (a i - a j.1)) + X (idxK j))
  let denC : Fin n → R := fun i =>
    ∏ j ∈ (Finset.univ : Finset ↥L) with j.1 ≠ i,
      (MvPolynomial.C (toF' (a i - a j.1)) + X (idxL j))
  let cHat : Fin n → E := fun i => ι (numC i) / ι (denC i)
  have hdenC_zero : ∀ i : Fin n, eval 0 (denC i) ≠ 0 := fun i => by
    simp only [denC, map_prod, map_add, eval_C, eval_X, Pi.zero_apply, add_zero]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hji : j.1 ≠ i := (Finset.mem_filter.mp hj).2
    exact (map_ne_zero_iff toF' toF'.injective).mpr (sub_ne_zero.mpr fun heq => hji (ha heq).symm)
  have hnumC_zero : ∀ i : Fin n, eval 0 (numC i) ≠ 0 := fun i => by
    simp only [numC, map_mul, eval_C, map_prod, map_add, eval_X, Pi.zero_apply, add_zero]
    refine mul_ne_zero hζ_ne (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    have hji : j.1 ≠ i := (Finset.mem_filter.mp hj).2
    exact (map_ne_zero_iff toF' toF'.injective).mpr (sub_ne_zero.mpr fun heq => hji (ha heq).symm)
  have hcHat_mem : ∀ i : Fin n, InLocalRingAtZero (cHat i) := fun i =>
    ⟨numC i, denC i, hdenC_zero i, rfl⟩
  have hcHat_zero_ne : ∀ i : Fin n, evalAtZero (cHat i) ≠ 0 := fun i => by
    rw [evalAtZero_div_eq (hdenC_zero i)]
    exact div_ne_zero (hnumC_zero i) (hdenC_zero i)
  have hcHat_zero_outside : ∀ i : Fin n, i ∉ K ∪ L →
      evalAtZero (cHat i) = ζ * toF' (rfeTestPoint a K L i) := fun i hi => by
    have hiK : i ∉ K := fun h => hi (Finset.mem_union_left L h)
    have hiL : i ∉ L := fun h => hi (Finset.mem_union_right K h)
    rw [evalAtZero_div_eq (hdenC_zero i)]
    simp only [numC, denC, map_mul, eval_C, map_prod, map_add, eval_X, Pi.zero_apply, add_zero]
    have hfiltK : (Finset.univ.filter fun j : ↥K => j.1 ≠ i) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ h => hiK (h ▸ j.2)
    have hfiltL : (Finset.univ.filter fun j : ↥L => j.1 ≠ i) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ h => hiL (h ▸ j.2)
    rw [hfiltK, hfiltL, mul_div_assoc]
    congr 1
    rw [rfeTestPoint_apply, map_div₀, map_prod, map_prod]
    have hprodK : (∏ j : ↥K, toF' (a i - a j.1)) = ∏ j ∈ K, toF' (a i - a j) :=
      Finset.prod_coe_sort K (fun j => toF' (a i - a j))
    have hprodL : (∏ j : ↥L, toF' (a i - a j.1)) = ∏ j ∈ L, toF' (a i - a j) :=
      Finset.prod_coe_sort L (fun j => toF' (a i - a j))
    rw [hprodK, hprodL]
    have hKsplit : K = (K \ L) ∪ (K ∩ L) := (Finset.sdiff_union_inter K L).symm
    have hLsplit : L = (L \ K) ∪ (K ∩ L) := by
      rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter L K).symm
    have hdisjK : Disjoint (K \ L) (K ∩ L) := disjoint_sdiff_inter K L
    have hdisjL : Disjoint (L \ K) (K ∩ L) := by
      rw [Finset.inter_comm]; exact disjoint_sdiff_inter L K
    have hinter_ne : (∏ j ∈ K ∩ L, toF' (a i - a j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        (map_ne_zero_iff toF' toF'.injective).mpr
          (sub_ne_zero.mpr fun heq => hiK (ha heq ▸ (Finset.mem_inter.mp hj).1))
    have hKprod_split : (∏ j ∈ K, toF' (a i - a j)) =
        (∏ j ∈ K \ L, toF' (a i - a j)) * ∏ j ∈ K ∩ L, toF' (a i - a j) := by
      rw [← Finset.prod_union hdisjK, ← hKsplit]
    have hLprod_split : (∏ j ∈ L, toF' (a i - a j)) =
        (∏ j ∈ L \ K, toF' (a i - a j)) * ∏ j ∈ K ∩ L, toF' (a i - a j) := by
      rw [← Finset.prod_union hdisjL, ← hLsplit]
    rw [hKprod_split, hLprod_split]
    exact mul_div_mul_right _ _ hinter_ne
  -- Relate gHat(a_i)/hHat(a_i) to cHat_i times ξ_i / η_i.
  have hseed_eq : ∀ i : Fin n,
      gHat.eval (toE (a i)) / hHat.eval (toE (a i)) =
        cHat i *
          (if h : i ∈ K then ι (X (idxK ⟨i, h⟩)) else 1) *
          (if h : i ∈ L then (ι (X (idxL ⟨i, h⟩)))⁻¹ else 1) := fun i => by
    rw [hg_eval i, hh_eval i]
    have hKfac :
        (∏ j : ↥K, ι (MvPolynomial.C (toF' (a i - a j.1)) + X (idxK j))) =
          (∏ j ∈ (Finset.univ : Finset ↥K) with j.1 ≠ i,
              ι (MvPolynomial.C (toF' (a i - a j.1)) + X (idxK j))) *
            (if h : i ∈ K then ι (X (idxK ⟨i, h⟩)) else 1) := by
      by_cases hiK : i ∈ K
      · rw [dite_eq_left hiK,
          ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (⟨i, hiK⟩ : ↥K))]
        congr 1
        · refine Finset.prod_congr ?_ fun _ _ => rfl
          ext j; simp [Subtype.ext_iff]
        · simp
      · rw [dite_eq_right hiK, mul_one]
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
        exact fun h => hiK (h ▸ j.2)
    have hLfac :
        (∏ j : ↥L, ι (MvPolynomial.C (toF' (a i - a j.1)) + X (idxL j))) =
          (∏ j ∈ (Finset.univ : Finset ↥L) with j.1 ≠ i,
              ι (MvPolynomial.C (toF' (a i - a j.1)) + X (idxL j))) *
            (if h : i ∈ L then ι (X (idxL ⟨i, h⟩)) else 1) := by
      by_cases hiL : i ∈ L
      · rw [dite_eq_left hiL,
          ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (⟨i, hiL⟩ : ↥L))]
        congr 1
        · refine Finset.prod_congr ?_ fun _ _ => rfl
          ext j; simp [Subtype.ext_iff]
        · simp
      · rw [dite_eq_right hiL, mul_one]
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
        exact fun h => hiL (h ▸ j.2)
    rw [hKfac, hLfac]
    have hnum_eq : ι (numC i) = algebraMap F' E ζ *
        ∏ j ∈ (Finset.univ : Finset ↥K) with j.1 ≠ i,
          ι (MvPolynomial.C (toF' (a i - a j.1)) + X (idxK j)) := by
      simp only [numC, map_mul, map_prod]
      rfl
    have hden_eq : ι (denC i) =
        ∏ j ∈ (Finset.univ : Finset ↥L) with j.1 ≠ i,
          ι (MvPolynomial.C (toF' (a i - a j.1)) + X (idxL j)) := by
      simp only [denC, map_prod]
    simp only [cHat, hnum_eq, hden_eq]
    by_cases hiL : i ∈ L
    · rw [dite_eq_left hiL, dite_eq_left hiL]
      ring
    · rw [dite_eq_right hiL, dite_eq_right hiL]
      ring
  -- Step 4: Expand p by degree patterns on K ∪ L and apply laurent_minimal_nonzero.
  let ρ : Fin L.card → E := fun t => toE (a (eL.symm t).1) - ι (X (idxL (eL.symm t)))
  have hρ_inj : Function.Injective ρ := by
    intro t₁ t₂ heq
    have hpoly : toR (a (eL.symm t₁).1) - X (idxL (eL.symm t₁)) =
        toR (a (eL.symm t₂).1) - X (idxL (eL.symm t₂)) := hinjE (by
      simpa only [ρ, map_sub, htoE, RingHom.comp_apply] using heq)
    have hpoly' : toR (a (eL.symm t₁).1) + X (idxL (eL.symm t₂)) =
        toR (a (eL.symm t₂).1) + X (idxL (eL.symm t₁)) :=
      sub_eq_sub_iff_add_eq_add.mp hpoly
    have hc := congrArg (fun q => q.coeff (Finsupp.single (idxL (eL.symm t₁)) 1)) hpoly'
    have h0ne : (0 : Fin r →₀ ℕ) ≠ Finsupp.single (idxL (eL.symm t₁)) 1 :=
      Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
    rw [mvCoeff_add, mvCoeff_add] at hc
    simp only [toR, RingHom.comp_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_X,
      ite_eq_right h0ne, ↓reduceIte, zero_add] at hc
    by_contra hne
    have hidx_ne : idxL (eL.symm t₂) ≠ idxL (eL.symm t₁) := fun h => hne <| by
      have h1 : (K.card + (eL (eL.symm t₂)).1 : ℕ) = K.card + (eL (eL.symm t₁)).1 :=
        congrArg Fin.val h
      simp only [Equiv.apply_symm_apply] at h1
      exact Fin.ext (by omega)
    have hsingle_ne : Finsupp.single (idxL (eL.symm t₂)) 1 ≠
        Finsupp.single (idxL (eL.symm t₁)) 1 := fun h =>
      hidx_ne (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h)
    simp [hsingle_ne] at hc
  have hρ_ne : ∀ t i, ρ t ≠ toE (a i) := by
    intro t i heq
    have hpoly : toR (a (eL.symm t).1) - X (idxL (eL.symm t)) = toR (a i) := hinjE (by
      simpa only [ρ, map_sub, htoE, RingHom.comp_apply] using heq)
    have hpoly' : toR (a (eL.symm t).1) = toR (a i) + X (idxL (eL.symm t)) :=
      sub_eq_iff_eq_add.mp hpoly
    have hc := congrArg (fun q => q.coeff (Finsupp.single (idxL (eL.symm t)) 1)) hpoly'
    have h0ne : (0 : Fin r →₀ ℕ) ≠ Finsupp.single (idxL (eL.symm t)) 1 :=
      Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
    rw [mvCoeff_add] at hc
    simp only [toR, RingHom.comp_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_X,
      ite_eq_right h0ne, ↓reduceIte, zero_add] at hc
    exact zero_ne_one hc
  have hprod_ρ : ∀ i : Fin n,
      (∏ t : Fin L.card, (toE (a i) - ρ t)) = hHat.eval (toE (a i)) := fun i => by
    rw [← Equiv.prod_comp eL]
    simp only [hHat, ρ, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Equiv.symm_apply_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  have heval_zero :
      MvPolynomial.eval₂ toE (fun i => gHat.eval (toE (a i)) / hHat.eval (toE (a i))) p = 0 := by
    have hv := hvan (E := E) ρ hρ_inj hρ_ne gHat hg_deg
    simpa only [toE, hprod_ρ] using hv
  let D : Finset (DegreePattern (K ∪ L)) :=
    p.support.image (fun m => (fun j : ↥(K ∪ L) => m j.1))
  have hp_exp := eq_sum_patternCoeff (K ∪ L) p
  let toExp : DegreePattern (K ∪ L) → (Fin r → ℤ) := fun d u =>
    if hu : (u : ℕ) < K.card then
      (d ⟨(eK.symm ⟨u.1, hu⟩).1, Finset.mem_union_left L (eK.symm ⟨u.1, hu⟩).2⟩ : ℤ)
    else
      -((d ⟨(eL.symm ⟨u.1 - K.card, by omega⟩).1,
        Finset.mem_union_right K (eL.symm ⟨u.1 - K.card, by omega⟩).2⟩ : ℤ))
  have htoExp_inj : Function.Injective toExp := by
    intro d₁ d₂ h
    ext ⟨j, hj⟩
    rcases Finset.mem_union.mp hj with hjK | hjL
    · have hu := congrFun h (idxK ⟨j, hjK⟩)
      simp only [toExp, idxK, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta,
        Equiv.symm_apply_apply] at hu
      exact Int.ofNat.inj hu
    · have hu := congrFun h (idxL ⟨j, hjL⟩)
      have hnot : ¬ (K.card + (eL ⟨j, hjL⟩).1 < K.card) := by omega
      simp only [toExp, idxL, Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left,
        Fin.eta, Equiv.symm_apply_apply, neg_inj] at hu
      exact Int.ofNat.inj hu
  let Δ : Finset (Fin r → ℤ) := D.image toExp
  have hqHat_eq : ∀ d : DegreePattern (K ∪ L),
      MvPolynomial.eval₂ toE (fun i => gHat.eval (toE (a i)) / hHat.eval (toE (a i)))
          (patternCoeff d p) =
        MvPolynomial.eval₂ toE cHat (patternCoeff d p) := fun d => by
    have hsupp := patternCoeff_mem_supported d p
    have h1 := MvPolynomial.aeval_congr_of_mem_supported (A := E) hsupp
      (g₁ := fun i => gHat.eval (toE (a i)) / hHat.eval (toE (a i))) (g₂ := cHat)
      fun i hi => by
        have hi' : i ∉ K ∪ L := hi
        have hiK : i ∉ K := fun h => hi' (Finset.mem_union_left L h)
        have hiL : i ∉ L := fun h => hi' (Finset.mem_union_right K h)
        rw [hseed_eq i, dite_eq_right hiK, dite_eq_right hiL, mul_one, mul_one]
    simpa [MvPolynomial.aeval_def] using h1
  have hterm_eq : ∀ d : DegreePattern (K ∪ L),
      MvPolynomial.eval₂ toE (fun i => gHat.eval (toE (a i)) / hHat.eval (toE (a i)))
          (patternCoeff d p * ∏ j : ↥(K ∪ L), X j.1 ^ d j) =
        (MvPolynomial.eval₂ toE cHat (patternCoeff d p) *
          ∏ j : ↥(K ∪ L), cHat j.1 ^ d j) *
        ∏ u : Fin r, (ι (X u)) ^ (toExp d u) := fun d => by
    rw [eval₂_mul, hqHat_eq d, eval₂_prod]
    simp_rw [eval₂_pow, eval₂_X, hseed_eq, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← mul_assoc, ← mul_assoc,
      mul_assoc (MvPolynomial.eval₂ toE cHat (patternCoeff d p) * ∏ j : ↥(K ∪ L), cHat j.1 ^ d j)]
    congr 1
    -- Split ∏ u : Fin r into Fin K.card and Fin L.card
    rw [Fin.prod_univ_add]
    congr 1
    · -- K-part
      have hKprod :
          (∏ j : ↥(K ∪ L), (if h : j.1 ∈ K then ι (X (idxK ⟨j.1, h⟩)) else 1) ^ d j) =
            ∏ j : ↥K, ι (X (idxK j)) ^ d ⟨j.1, Finset.mem_union_left L j.2⟩ := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : ↥(K ∪ L) => j.1 ∈ K)]
        have hright :
            (∏ j ∈ Finset.univ.filter (fun j : ↥(K ∪ L) => j.1 ∉ K),
              (if h : j.1 ∈ K then ι (X (idxK ⟨j.1, h⟩)) else 1) ^ d j) = 1 :=
          Finset.prod_eq_one fun j hj => by
            rw [dite_eq_right (Finset.mem_filter.mp hj).2, one_pow]
        rw [hright, mul_one]
        refine Finset.prod_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ _ j₂ _ h => Subtype.ext (congrArg (Subtype.val : ↥K → Fin n) h))
          (fun j _ => ⟨⟨j.1, Finset.mem_union_left L j.2⟩, by simp [j.2], rfl⟩)
          (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
      rw [hKprod]
      refine Finset.prod_equiv eK (fun _ => by simp) fun j _ => ?_
      simp only [toExp, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta,
        Equiv.symm_apply_apply, zpow_natCast, idxK]
    · -- L-part
      have hLprod :
          (∏ j : ↥(K ∪ L), (if h : j.1 ∈ L then (ι (X (idxL ⟨j.1, h⟩)))⁻¹ else 1) ^ d j) =
            ∏ j : ↥L, (ι (X (idxL j)))⁻¹ ^ d ⟨j.1, Finset.mem_union_right K j.2⟩ := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : ↥(K ∪ L) => j.1 ∈ L)]
        have hright :
            (∏ j ∈ Finset.univ.filter (fun j : ↥(K ∪ L) => j.1 ∉ L),
              (if h : j.1 ∈ L then (ι (X (idxL ⟨j.1, h⟩)))⁻¹ else 1) ^ d j) = 1 :=
          Finset.prod_eq_one fun j hj => by
            rw [dite_eq_right (Finset.mem_filter.mp hj).2, one_pow]
        rw [hright, mul_one]
        refine Finset.prod_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ _ j₂ _ h => Subtype.ext (congrArg (Subtype.val : ↥L → Fin n) h))
          (fun j _ => ⟨⟨j.1, Finset.mem_union_right K j.2⟩, by simp [j.2], rfl⟩)
          (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
      rw [hLprod]
      refine Finset.prod_equiv eL (fun _ => by simp) fun j _ => ?_
      have hnot : ¬ (K.card + (eL j).1 < K.card) := by omega
      simp only [toExp, Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left,
        Fin.eta, Equiv.symm_apply_apply, zpow_neg, zpow_natCast, inv_pow, idxL]
  let coeffOf : (Fin r → ℤ) → E := fun δ =>
    if h : ∃ d ∈ D, toExp d = δ then
      MvPolynomial.eval₂ toE cHat (patternCoeff h.choose p) *
        ∏ j : ↥(K ∪ L), cHat j.1 ^ h.choose j
    else 0
  have hcoeffOf_toExp : ∀ d ∈ D,
      coeffOf (toExp d) =
        MvPolynomial.eval₂ toE cHat (patternCoeff d p) *
          ∏ j : ↥(K ∪ L), cHat j.1 ^ d j := fun d hd => by
    have hex : ∃ d' ∈ D, toExp d' = toExp d := ⟨d, hd, rfl⟩
    simp only [coeffOf, dite_eq_left hex]
    have hEq : hex.choose = d := htoExp_inj hex.choose_spec.2
    rw [hEq]
  have hsum_eq :
      MvPolynomial.eval₂ toE (fun i => gHat.eval (toE (a i)) / hHat.eval (toE (a i))) p =
        ∑ δ ∈ Δ, coeffOf δ * ∏ u : Fin r, (ι (X u)) ^ (δ u) := by
    conv_lhs => rw [hp_exp]
    rw [eval₂_sum]
    simp_rw [hterm_eq]
    rw [Finset.sum_image (fun d₁ _ d₂ _ h => htoExp_inj h)]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hcoeffOf_toExp d hd]
  -- Check membership in InLocalRingAtZero and compute evalAtZero on eval₂ toE cHat q.
  have heval₂_loc : ∀ q : MvPolynomial (Fin n) F,
      InLocalRingAtZero (MvPolynomial.eval₂ toE cHat q) ∧
        evalAtZero (MvPolynomial.eval₂ toE cHat q) =
          MvPolynomial.eval₂ toF' (fun i => evalAtZero (cHat i)) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [eval₂_C, eval₂_C, htoE, RingHom.comp_apply]
      exact ⟨inLocalRingAtZero_algebraMap _, by simp [ι, R, E, toR, evalAtZero_algebraMap]⟩
    | add q₁ q₂ h₁ h₂ =>
      rw [eval₂_add, eval₂_add]
      exact ⟨h₁.1.add h₂.1, by rw [evalAtZero_add h₁.1 h₂.1, h₁.2, h₂.2]⟩
    | mul_X q₁ i h₁ =>
      rw [eval₂_mul, eval₂_X, eval₂_mul, eval₂_X]
      exact ⟨h₁.1.mul (hcHat_mem i), by rw [evalAtZero_mul h₁.1 (hcHat_mem i), h₁.2]⟩
  have hcoeff_mem : ∀ δ ∈ Δ, InLocalRingAtZero (coeffOf δ) := fun δ hδ => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hδ
    rw [hcoeffOf_toExp d hd]
    exact (heval₂_loc _).1.mul (inLocalRingAtZero_prod _ fun j _ => (hcHat_mem j.1).pow _)
  -- Verify dStar ∈ D (because patternCoeff dStar p ≠ 0).
  have hpat_ne : patternCoeff dStar p ≠ 0 := by
    intro h0; rw [h0, eval₂_zero] at heval; exact heval rfl
  have hdStar_in : dStar ∈ degreePatterns (K ∪ L) p := (patternCoeff_ne_zero_iff dStar p).mp hpat_ne
  have hdStar_D : dStar ∈ D := by
    obtain ⟨m, hm, hmatch⟩ := hdStar_in
    refine Finset.mem_image.mpr ⟨m, hm, ?_⟩
    ext j; exact hmatch j
  have hδStar_mem : toExp dStar ∈ Δ := Finset.mem_image_of_mem toExp hdStar_D
  -- Verify minimality of toExp dStar in Δ from (K, L)-extremality of dStar.
  have hδStar_min : ∀ δ ∈ Δ, (∀ u : Fin r, δ u ≤ toExp dStar u) → δ = toExp dStar := by
    intro δ hδ hle
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hδ
    congr 1
    have hd_pat : d ∈ degreePatterns (K ∪ L) p := by
      obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.mp hd
      exact ⟨m, hm, fun j => congrFun hmeq j⟩
    refine hext d hd_pat ?_ ?_
    · intro j hjK
      have hu := hle (idxK ⟨j, hjK⟩)
      simp only [toExp, idxK, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta,
        Equiv.symm_apply_apply] at hu
      exact Int.ofNat_le.mp hu
    · intro j hjL
      have hu := hle (idxL ⟨j, hjL⟩)
      have hnot : ¬ (K.card + (eL ⟨j, hjL⟩).1 < K.card) := by omega
      simp only [toExp, idxL, Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left,
        Fin.eta, Equiv.symm_apply_apply, neg_le_neg_iff] at hu
      exact Int.ofNat_le.mp hu
  -- Verify evalAtZero (coeffOf (toExp dStar)) ≠ 0.
  have hcoeffStar_ne : evalAtZero (coeffOf (toExp dStar)) ≠ 0 := by
    rw [hcoeffOf_toExp dStar hdStar_D,
      evalAtZero_mul (heval₂_loc _).1 (inLocalRingAtZero_prod _ fun j _ => (hcHat_mem j.1).pow _),
      (heval₂_loc _).2, evalAtZero_prod _ fun j _ => (hcHat_mem j.1).pow _]
    refine mul_ne_zero ?_ ?_
    · have hsupp := patternCoeff_mem_supported dStar p
      have hcongr := MvPolynomial.aeval_congr_of_mem_supported (A := F') hsupp
        (g₁ := fun i => evalAtZero (cHat i))
        (g₂ := fun i => ζ * toF' (rfeTestPoint a K L i))
        (fun i hi => hcHat_zero_outside i hi)
      have h1 : MvPolynomial.eval₂ toF' (fun i => evalAtZero (cHat i)) (patternCoeff dStar p) =
          MvPolynomial.eval₂ toF' (fun i => ζ * toF' (rfeTestPoint a K L i))
            (patternCoeff dStar p) := by
        simpa [MvPolynomial.aeval_def] using hcongr
      rw [h1]
      have hcomp :
          algebraMap F[X] F' (MvPolynomial.eval₂ Polynomial.C
            (fun i => Polynomial.X * Polynomial.C (rfeTestPoint a K L i)) (patternCoeff dStar p)) =
            MvPolynomial.eval₂ toF' (fun i => ζ * toF' (rfeTestPoint a K L i))
              (patternCoeff dStar p) := by
        rw [MvPolynomial.hom_eval₂]
        congr 1
        funext i
        rw [map_mul]
        rfl
      rw [← hcomp]
      exact (map_ne_zero_iff _ (IsFractionRing.injective F[X] F')).mpr heval
    · refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      rw [evalAtZero_pow (hcHat_mem j.1)]
      exact pow_ne_zero _ (hcHat_zero_ne j.1)
  have hne := laurent_minimal_nonzero hcoeff_mem hδStar_mem hδStar_min hcoeffStar_ne
  exact hne (hsum_eq ▸ heval_zero)

/-- **Zoom Lemma (polynomial-in-`ζ` symbolic form)** (`s.zoom.tex`, `lem.multi-zsub-deriv`):
over ANY field `F`, if `a` is injective, `d*` is `(K, L)`-extremal in `p`, and the univariate
polynomial `q(ζ) = p_{d*}(ζ · rfeTestPoint a K L)` is nonzero in `F[ζ]`, then `RFE^{|K|}_{|L|}`
symbolically hits `p`. -/
theorem zoom_lemma_poly {a : Fin n → F} (ha : Function.Injective a)
    (K L : Finset (Fin n)) {p : MvPolynomial (Fin n) F}
    {dStar : DegreePattern (K ∪ L)} (hext : IsExtremal K L p dStar)
    (heval : MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.X * Polynomial.C (rfeTestPoint a K L i)) (patternCoeff dStar p) ≠ 0) :
    RFESymbolicHits a K.card L.card p := by
  intro hmem
  refine zoom_lemma_root_factored ha K L hext heval fun {E} _ _ ρ _ hρ_ne g hg_deg => ?_
  let h : E[X] := ∏ t : Fin L.card, (Polynomial.X - Polynomial.C (ρ t))
  have hh_deg : h.natDegree ≤ L.card := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simp
  have hh_eval : ∀ i : Fin n,
      h.eval (algebraMap F E (a i)) = ∏ t : Fin L.card, (algebraMap F E (a i) - ρ t) := fun i => by
    simp [h, Polynomial.eval_prod]
  have hh_ne : ∀ i : Fin n, h.eval (algebraMap F E (a i)) ≠ 0 := fun i => by
    rw [hh_eval i]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => sub_ne_zero.mpr (hρ_ne t i).symm
  simpa only [hh_eval] using eval₂_eq_zero_of_mem_rfeSymbolicIdeal hmem g h hg_deg hh_deg hh_ne

/-- **Zoom Lemma (symbolic form)** (`s.zoom.tex`, Lemma `lem.multi-zsub-deriv`):
for injective `a`, `(K, L)`-extremal degree pattern `d*` in `p`, and scalar `z ∈ F` such that
`p_{d*}(z · rfeTestPoint a K L) ≠ 0`, `RFE^{|K|}_{|L|}` symbolically hits `p` (valid over any
field `F`, including `z = 0`). -/
theorem zoom_lemma_symbolic {a : Fin n → F} (ha : Function.Injective a)
    (K L : Finset (Fin n)) {p : MvPolynomial (Fin n) F}
    {dStar : DegreePattern (K ∪ L)} (hext : IsExtremal K L p dStar)
    {z : F} (heval : eval (fun i => z * rfeTestPoint a K L i) (patternCoeff dStar p) ≠ 0) :
    RFESymbolicHits a K.card L.card p := by
  apply zoom_lemma_poly ha K L hext
  intro h0
  apply heval
  have h := congrArg (Polynomial.eval z) h0
  rw [Polynomial.eval_zero] at h
  have hcomp :
      Polynomial.eval z (MvPolynomial.eval₂ Polynomial.C
        (fun i => Polynomial.X * Polynomial.C (rfeTestPoint a K L i)) (patternCoeff dStar p)) =
        eval (fun i => z * rfeTestPoint a K L i) (patternCoeff dStar p) := by
    have hring := MvPolynomial.hom_eval₂ (patternCoeff dStar p) Polynomial.C
      (Polynomial.evalRingHom z) (fun i => Polynomial.X * Polynomial.C (rfeTestPoint a K L i))
    have hid : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id F := by ext x; simp
    have hfn : (fun i => Polynomial.eval z (Polynomial.X * Polynomial.C (rfeTestPoint a K L i))) =
        fun i => z * rfeTestPoint a K L i := funext fun i => by simp; ring
    rw [Polynomial.coe_evalRingHom, hid, hfn] at hring
    exact hring
  rw [← hcomp]
  exact h

/-- **Zoom Lemma (pointwise form over infinite fields)** (`s.zoom.tex`, Lemma
`lem.multi-zsub-deriv`). -/
theorem zoom_lemma [Infinite F] {a : Fin n → F} (ha : Function.Injective a)
    (K L : Finset (Fin n)) {p : MvPolynomial (Fin n) F}
    {dStar : DegreePattern (K ∪ L)} (hext : IsExtremal K L p dStar)
    {z : F} (heval : eval (fun i => z * rfeTestPoint a K L i) (patternCoeff dStar p) ≠ 0) :
    RFEHits a K.card L.card p :=
  rfeHits_iff_rfeSymbolicHits.mpr (zoom_lemma_symbolic ha K L hext heval)

end ZoomLemma

/-! ### RFE hits cored polynomials (`lem.rfe-hits-cored`) -/

section CoredHitting

variable {F : Type u} [Field F] {n : ℕ}

private theorem exists_minimal_pattern {J : Finset (Fin n)} {p : MvPolynomial (Fin n) F}
    (hp : p ≠ 0) :
    ∃ d : DegreePattern J, d ∈ degreePatterns J p ∧
      ∀ d' ∈ degreePatterns J p, (∀ j : ↥J, d' j ≤ d j) → d' = d := by
  classical
  let S : Finset (DegreePattern J) := p.support.image (fun m => (fun j : ↥J => m j.1))
  have hSne : S.Nonempty := (MvPolynomial.support_nonempty.mpr hp).image _
  obtain ⟨d, hdS, hdmin⟩ := S.exists_min_image (fun d : DegreePattern J => ∑ j : ↥J, d j) hSne
  have hd_pat : d ∈ degreePatterns J p := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hdS
    exact ⟨m, hm, fun _ => rfl⟩
  refine ⟨d, hd_pat, fun d' hd' hle => ?_⟩
  have hd'S : d' ∈ S := by
    obtain ⟨m, hm, hmatch⟩ := hd'
    exact Finset.mem_image.mpr ⟨m, hm, funext fun j => hmatch j⟩
  have hsum_ge : ∑ j : ↥J, d j ≤ ∑ j : ↥J, d' j := hdmin d' hd'S
  have hsum_le : ∑ j : ↥J, d' j ≤ ∑ j : ↥J, d j := Finset.sum_le_sum fun j _ => hle j
  have hsum_eq : ∑ j : ↥J, d' j = ∑ j : ↥J, d j := le_antisymm hsum_le hsum_ge
  ext j
  by_contra hne
  have hlt : d' j < d j := lt_of_le_of_ne (hle j) hne
  have hstrict : ∑ i : ↥J, d' i < ∑ i : ↥J, d i :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hlt⟩
  omega

private theorem exists_maximal_pattern {J : Finset (Fin n)} {p : MvPolynomial (Fin n) F}
    (hp : p ≠ 0) :
    ∃ d : DegreePattern J, d ∈ degreePatterns J p ∧
      ∀ d' ∈ degreePatterns J p, (∀ j : ↥J, d j ≤ d' j) → d' = d := by
  classical
  let S : Finset (DegreePattern J) := p.support.image (fun m => (fun j : ↥J => m j.1))
  have hSne : S.Nonempty := (MvPolynomial.support_nonempty.mpr hp).image _
  obtain ⟨d, hdS, hdmax⟩ := S.exists_max_image (fun d : DegreePattern J => ∑ j : ↥J, d j) hSne
  have hd_pat : d ∈ degreePatterns J p := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hdS
    exact ⟨m, hm, fun _ => rfl⟩
  refine ⟨d, hd_pat, fun d' hd' hge => ?_⟩
  have hd'S : d' ∈ S := by
    obtain ⟨m, hm, hmatch⟩ := hd'
    exact Finset.mem_image.mpr ⟨m, hm, funext fun j => hmatch j⟩
  have hsum_le : ∑ j : ↥J, d' j ≤ ∑ j : ↥J, d j := hdmax d' hd'S
  have hsum_ge : ∑ j : ↥J, d j ≤ ∑ j : ↥J, d' j := Finset.sum_le_sum fun j _ => hge j
  ext j
  by_contra hne
  have hlt : d j < d' j := lt_of_le_of_ne (hge j) (Ne.symm hne)
  have hstrict : ∑ i : ↥J, d i < ∑ i : ↥J, d' i :=
    Finset.sum_lt_sum (fun i _ => hge i) ⟨j, Finset.mem_univ j, hlt⟩
  omega

/-- A nonzero polynomial supported on at most one variable `i*` evaluates to a nonzero univariate
polynomial under `x_i ↦ c_i · ζ` whenever `c_{i*} ≠ 0`. -/
theorem eval₂_poly_ne_zero_of_vars_subset_singleton {q : MvPolynomial (Fin n) F} (hq : q ≠ 0)
    {S : Finset (Fin n)} (hScard : S.card ≤ 1)
    (hvars : ∀ m ∈ q.support, ∀ i : Fin n, m i ≠ 0 → i ∈ S)
    {lam : Fin n → F} (hlam : ∀ i ∈ S, lam i ≠ 0) :
    MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.X * Polynomial.C (lam i)) q ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hq
  rcases Finset.card_le_one.mp hScard with hle1
  by_cases hSempty : S = ∅
  · -- q is a nonzero constant
    have hm0 : m = 0 := by
      ext i
      by_contra hmi
      have := hvars m hm i hmi
      rw [hSempty] at this
      exact Finset.notMem_empty i this
    have hq_eq : q = MvPolynomial.C (q.coeff 0) := by
      ext m'
      by_cases hm' : m' = 0
      · subst hm'; simp
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm')]
        by_contra hne
        obtain ⟨i, hi⟩ : ∃ i, m' i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hm' (Finsupp.ext hall)
        have := hvars m' (MvPolynomial.mem_support_iff.mpr hne) i hi
        rw [hSempty] at this
        exact Finset.notMem_empty i this
    rw [hq_eq, eval₂_C]
    exact Polynomial.C_ne_zero.mpr (hm0 ▸ MvPolynomial.mem_support_iff.mp hm)
  · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
    have hSeq : S = {i0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hi0, fun j hj => hle1 j hj i0 hi0⟩
    have hcoeff_deg :
        (MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.X * Polynomial.C (lam i)) q).coeff
            (m i0) =
          q.coeff m * lam i0 ^ (m i0) := by
      rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single m]
      · have hprod :
            (∏ i : Fin n, (Polynomial.X * Polynomial.C (lam i)) ^ m i) =
              Polynomial.C (lam i0 ^ m i0) * Polynomial.X ^ m i0 := by
          rw [Finset.prod_eq_single i0]
          · rw [mul_pow, ← map_pow, mul_comm]
          · intro j _ hji0
            have hmj : m j = 0 := by
              by_contra h
              have hjS := hvars m hm j h
              rw [hSeq, Finset.mem_singleton] at hjS
              exact hji0 hjS
            rw [hmj, pow_zero]
          · intro h; exact absurd (Finset.mem_univ i0) h
        rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
          mul_one]
      · intro m' hm' hne
        have hm'i0 : m' i0 ≠ m i0 := by
          intro heq
          apply hne
          ext j
          by_cases hj : j = i0
          · exact hj ▸ heq
          · have h1 : m' j = 0 := by
              by_contra h
              have := hvars m' hm' j h
              rw [hSeq, Finset.mem_singleton] at this
              exact hj this
            have h2 : m j = 0 := by
              by_contra h
              have := hvars m hm j h
              rw [hSeq, Finset.mem_singleton] at this
              exact hj this
            rw [h1, h2]
        have hprod' :
            (∏ i : Fin n, (Polynomial.X * Polynomial.C (lam i)) ^ m' i) =
              Polynomial.C (lam i0 ^ m' i0) * Polynomial.X ^ m' i0 := by
          rw [Finset.prod_eq_single i0]
          · rw [mul_pow, ← map_pow, mul_comm]
          · intro j _ hji0
            have hmj : m' j = 0 := by
              by_contra h
              have hjS := hvars m' hm' j h
              rw [hSeq, Finset.mem_singleton] at hjS
              exact hji0 hjS
            rw [hmj, pow_zero]
          · intro h; exact absurd (Finset.mem_univ i0) h
        rw [hprod', ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right hm'i0.symm, mul_zero]
      · intro hnot; exact absurd hm hnot
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_deg
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (pow_ne_zero _ (hlam i0 hi0))
      hcoeff_deg.symm

/-- **Root-factored cored hitting lemma**: a nonzero `(k + 1, l)`-cored polynomial cannot vanish
at all root-factored rational evaluations `g(a_i) / ∏_{t : Fin rL} (a_i - ρ_t)` with `rL ≤ l`,
`deg g ≤ k`, and injective `ρ` avoiding `{a_i}`. -/
theorem rfe_hits_cored_root_factored {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) (hcored : IsCored (k + 1) l p)
    (hvan : ∀ {E : Type u} [Field E] [Algebra F E] {rL : ℕ} (_hrL : rL ≤ l)
      (ρ : Fin rL → E), Function.Injective ρ →
      (∀ t i, ρ t ≠ algebraMap F E (a i)) →
      ∀ (g : E[X]), g.natDegree ≤ k →
      MvPolynomial.eval₂ (algebraMap F E)
        (fun i => g.eval (algebraMap F E (a i)) /
          ∏ t : Fin rL, (algebraMap F E (a i) - ρ t)) p = 0) :
    False := by
  classical
  obtain ⟨C, hCcard, hCmon⟩ := hcored
  -- Step 1: Choose K ⊆ C with |K| ≤ k and |C \ K| ≤ 1.
  let K : Finset (Fin n) := if hne : C.Nonempty then C.erase hne.choose else ∅
  have hKC : K ⊆ C := by
    by_cases hne : C.Nonempty
    · simp only [K, dite_eq_left hne]; exact Finset.erase_subset _ _
    · simp only [K, dite_eq_right hne]; exact Finset.empty_subset _
  have hKcard : K.card ≤ k := by
    by_cases hne : C.Nonempty
    · simp only [K, dite_eq_left hne, Finset.card_erase_of_mem hne.choose_spec]
      omega
    · simp only [K, dite_eq_right hne, Finset.card_empty]; exact Nat.zero_le k
  have hCKcard : (C \ K).card ≤ 1 := by
    by_cases hne : C.Nonempty
    · simp only [K, dite_eq_left hne]
      have hsdiff : C \ C.erase hne.choose = {hne.choose} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hnot⟩; by_contra hne'; exact hnot ⟨hne', hx⟩
        · rintro rfl; exact ⟨hne.choose_spec, fun h => h.1 rfl⟩
      rw [hsdiff, Finset.card_singleton]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  -- Step 2: Pick a minimal degree pattern d_+ on K in p.
  obtain ⟨dPlus, hdPlus_mem, hdPlus_min⟩ := exists_minimal_pattern (J := K) hp
  have hpPlus_ne : patternCoeff dPlus p ≠ 0 := (patternCoeff_ne_zero_iff dPlus p).mpr hdPlus_mem
  -- Step 3: Pick a maximal degree pattern d_- on Cᶜ in patternCoeff dPlus p.
  obtain ⟨dMinus, hdMinus_mem, hdMinus_max⟩ := exists_maximal_pattern (J := Cᶜ) hpPlus_ne
  let L : Finset (Fin n) := Finset.univ.filter fun j => ∃ hj : j ∈ Cᶜ, 0 < dMinus ⟨j, hj⟩
  have hLC : Disjoint K L := by
    rw [Finset.disjoint_left]
    intro j hjK hjL
    obtain ⟨hjC, _⟩ := (Finset.mem_filter.mp hjL).2
    exact (Finset.mem_compl.mp hjC) (hKC hjK)
  have hLcard : L.card ≤ l := by
    obtain ⟨m', hm', hmatch'⟩ := hdMinus_mem
    rw [MvPolynomial.mem_support_iff, coeff_patternCoeff] at hm'
    split_ifs at hm' with hzero
    · let m := m' + ∑ j : ↥K, Finsupp.single j.1 (dPlus j)
      have hm_supp : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hm'
      have hLsub : L ⊆ m.support \ C := by
        intro j hjL
        obtain ⟨hjC, hpos⟩ := (Finset.mem_filter.mp hjL).2
        rw [Finset.mem_sdiff, Finsupp.mem_support_iff]
        refine ⟨?_, Finset.mem_compl.mp hjC⟩
        have h1 : m' j = dMinus ⟨j, hjC⟩ := hmatch' ⟨j, hjC⟩
        have h2 : m' j ≤ m j := by
          simp only [m, Finsupp.add_apply]; omega
        omega
      exact (Finset.card_le_card hLsub).trans (hCmon m hm_supp)
    · exact absurd rfl hm'
  -- Step 4: Combine dPlus on K and dMinus on L into dStar on K ∪ L.
  let dStar : DegreePattern (K ∪ L) := fun j =>
    if hjK : j.1 ∈ K then dPlus ⟨j.1, hjK⟩
    else
      have hjL : j.1 ∈ L := (Finset.mem_union.mp j.2).resolve_left hjK
      dMinus ⟨j.1, (Finset.mem_filter.mp hjL).2.choose⟩
  -- Helper: any monomial matching dStar on K ∪ L has m j = 0 for all j ∈ Cᶜ \ L if maximal.
  have hdStar_ext : IsExtremal K L p dStar := by
    rintro d ⟨m, hm, hmatch⟩ hle hge
    -- First show m restricted to K equals dPlus
    have hKeq : (fun j : ↥K => m j.1) = dPlus := by
      apply hdPlus_min
      · exact ⟨m, hm, fun _ => rfl⟩
      · intro j
        have h1 := hle j.1 j.2
        rw [← hmatch ⟨j.1, Finset.mem_union_left L j.2⟩] at h1
        simpa [dStar, j.2] using h1
    -- Therefore m.filter (· ∉ K) ∈ (patternCoeff dPlus p).support
    have hm'_supp : m.filter (· ∉ K) ∈ (patternCoeff dPlus p).support := by
      rw [MvPolynomial.mem_support_iff, coeff_patternCoeff, ite_eq_left (fun j hj => by
        simp [hj])]
      have hmeq : m.filter (· ∉ K) + ∑ j : ↥K, Finsupp.single j.1 (dPlus j) = m := by
        ext x
        rw [Finsupp.add_apply, Finsupp.filter_apply, finsupp_finset_sum_apply]
        by_cases hx : x ∈ K
        · rw [ite_eq_right (by simp [hx]), zero_add, Finset.sum_eq_single ⟨x, hx⟩]
          · simp [← hKeq]
          · intro j _ hj
            have hne : j.1 ≠ x := fun h => hj (Subtype.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_left hx]
          have h0 : ∑ j : ↥K, (Finsupp.single j.1 (dPlus j)) x = 0 :=
            Finset.sum_eq_zero fun j _ => by
              have hne : j.1 ≠ x := fun h => hx (h ▸ j.2)
              simp [hne]
          rw [h0, add_zero]
      rw [hmeq]
      exact MvPolynomial.mem_support_iff.mp hm
    -- Now show m restricted to Cᶜ equals dMinus!
    have hCceq : (fun j : ↥Cᶜ => (m.filter (· ∉ K)) j.1) = dMinus := by
      apply hdMinus_max
      · exact ⟨m.filter (· ∉ K), hm'_supp, fun _ => rfl⟩
      · intro j
        have hjnotK : j.1 ∉ K := fun h => (Finset.mem_compl.mp j.2) (hKC h)
        rw [Finsupp.filter_apply, ite_eq_left hjnotK]
        by_cases hpos : 0 < dMinus j
        · have hjL : j.1 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, hpos⟩
          have h2 := hge j.1 hjL
          rw [← hmatch ⟨j.1, Finset.mem_union_right K hjL⟩] at h2
          simpa [dStar, hjnotK] using h2
        · omega
    ext ⟨j, hj⟩
    rw [← hmatch ⟨j, hj⟩]
    by_cases hjK : j ∈ K
    · simp only [dStar, dite_eq_left hjK]
      exact congrFun hKeq ⟨j, hjK⟩
    · have hjL : j ∈ L := (Finset.mem_union.mp hj).resolve_left hjK
      have hjCc : j ∈ Cᶜ := (Finset.mem_filter.mp hjL).2.choose
      simp only [dStar, dite_eq_right hjK]
      have := congrFun hCceq ⟨j, hjCc⟩
      simpa [Finsupp.filter_apply, hjK] using this
  -- Step 5: Show patternCoeff dStar p is nonzero and supported inside C \ K (size ≤ 1).
  have hpatStar_ne : patternCoeff dStar p ≠ 0 := by
    rw [patternCoeff_ne_zero_iff]
    obtain ⟨m', hm', hmatch'⟩ := hdMinus_mem
    rw [MvPolynomial.mem_support_iff, coeff_patternCoeff] at hm'
    split_ifs at hm' with hzero
    · refine ⟨m' + ∑ j : ↥K, Finsupp.single j.1 (dPlus j), MvPolynomial.mem_support_iff.mpr hm', ?_⟩
      intro ⟨j, hj⟩
      by_cases hjK : j ∈ K
      · simp only [dStar, dite_eq_left hjK, Finsupp.add_apply, hzero j hjK, zero_add,
          finsupp_finset_sum_apply]
        rw [Finset.sum_eq_single ⟨j, hjK⟩]
        · simp
        · intro x _ hx
          have hne : x.1 ≠ j := fun h => hx (Subtype.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hjL : j ∈ L := (Finset.mem_union.mp hj).resolve_left hjK
        have hjCc : j ∈ Cᶜ := (Finset.mem_filter.mp hjL).2.choose
        simp only [dStar, dite_eq_right hjK, Finsupp.add_apply, finsupp_finset_sum_apply]
        have h0 : ∑ x : ↥K, (Finsupp.single x.1 (dPlus x)) j = 0 :=
          Finset.sum_eq_zero fun x _ => by
            have hne : x.1 ≠ j := fun h => hjK (h ▸ x.2)
            simp [hne]
        rw [h0, add_zero]
        exact hmatch' ⟨j, hjCc⟩
    · exact absurd rfl hm'
  have hpatStar_vars : ∀ m ∈ (patternCoeff dStar p).support, ∀ i : Fin n, m i ≠ 0 → i ∈ C \ K := by
    intro m hm i hmi
    rw [MvPolynomial.mem_support_iff, coeff_patternCoeff] at hm
    split_ifs at hm with hzero
    · have hiKL : i ∉ K ∪ L := fun h => hmi (hzero i h)
      have hiK : i ∉ K := fun h => hiKL (Finset.mem_union_left L h)
      have hiL : i ∉ L := fun h => hiKL (Finset.mem_union_right K h)
      rw [Finset.mem_sdiff]
      refine ⟨?_, hiK⟩
      by_contra hiC
      have hiCc : i ∈ Cᶜ := Finset.mem_compl.mpr hiC
      -- If m i ≠ 0 and i ∈ Cᶜ \ L, then m + dStar matches dPlus on K and exceeds dMinus on Cᶜ.
      let mFull := m + ∑ j : ↥(K ∪ L), Finsupp.single j.1 (dStar j)
      have hmFull_supp : mFull ∈ p.support := MvPolynomial.mem_support_iff.mpr hm
      have hmFull_K : ∀ j : ↥K, mFull j.1 = dPlus j := fun j => by
        simp only [mFull, Finsupp.add_apply, hzero j.1 (Finset.mem_union_left L j.2), zero_add,
          finsupp_finset_sum_apply]
        rw [Finset.sum_eq_single ⟨j.1, Finset.mem_union_left L j.2⟩]
        · simp [dStar, j.2]
        · intro x _ hx
          have hne : x.1 ≠ j.1 := fun h => hx (Subtype.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hmFull_filter_supp : mFull.filter (· ∉ K) ∈ (patternCoeff dPlus p).support := by
        rw [MvPolynomial.mem_support_iff, coeff_patternCoeff, ite_eq_left (fun j hj => by
          simp [hj])]
        have hmeq : mFull.filter (· ∉ K) + ∑ j : ↥K, Finsupp.single j.1 (dPlus j) = mFull := by
          ext x
          rw [Finsupp.add_apply, Finsupp.filter_apply, finsupp_finset_sum_apply]
          by_cases hx : x ∈ K
          · rw [ite_eq_right (by simp [hx]), zero_add, Finset.sum_eq_single ⟨x, hx⟩]
            · simp [hmFull_K ⟨x, hx⟩]
            · intro j _ hj
              have hne : j.1 ≠ x := fun h => hj (Subtype.ext h)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_left hx]
            have h0 : ∑ j : ↥K, (Finsupp.single j.1 (dPlus j)) x = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have hne : j.1 ≠ x := fun h => hx (h ▸ j.2)
                simp [hne]
            rw [h0, add_zero]
        rw [hmeq]
        exact MvPolynomial.mem_support_iff.mp hmFull_supp
      have hge_dMinus : ∀ j : ↥Cᶜ, dMinus j ≤ (mFull.filter (· ∉ K)) j.1 := fun j => by
        have hjnotK : j.1 ∉ K := fun h => (Finset.mem_compl.mp j.2) (hKC h)
        rw [Finsupp.filter_apply, ite_eq_left hjnotK]
        by_cases hpos : 0 < dMinus j
        · have hjL : j.1 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, hpos⟩
          simp only [mFull, Finsupp.add_apply, hzero j.1 (Finset.mem_union_right K hjL), zero_add,
            finsupp_finset_sum_apply]
          rw [Finset.sum_eq_single ⟨j.1, Finset.mem_union_right K hjL⟩]
          · simp [dStar, hjnotK]
          · intro x _ hx
            have hne : x.1 ≠ j.1 := fun h => hx (Subtype.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · omega
      have heq_dMinus := hdMinus_max (fun j : ↥Cᶜ => (mFull.filter (· ∉ K)) j.1)
        ⟨mFull.filter (· ∉ K), hmFull_filter_supp, fun _ => rfl⟩ hge_dMinus
      have hi_eq := congrFun heq_dMinus ⟨i, hiCc⟩
      rw [Finsupp.filter_apply, ite_eq_left hiK] at hi_eq
      have hmi_pos : 0 < dMinus ⟨i, hiCc⟩ := by
        rw [← hi_eq]
        exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hmi)
          (by simp only [mFull, Finsupp.add_apply]; exact Nat.le_add_right _ _)
      exact hiL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiCc, hmi_pos⟩)
    · exact absurd rfl hm
  have hlam_ne : ∀ i ∈ C \ K, rfeTestPoint a K L i ≠ 0 := fun i hi => by
    apply rfeTestPoint_ne_zero ha K L
    intro hiKL
    rcases Finset.mem_union.mp hiKL with hiK | hiL
    · exact (Finset.mem_sdiff.mp hi).2 hiK
    · exact (Finset.mem_compl.mp (Finset.mem_filter.mp hiL).2.choose) (Finset.mem_sdiff.mp hi).1
  have heval_ne := eval₂_poly_ne_zero_of_vars_subset_singleton hpatStar_ne hCKcard hpatStar_vars
    hlam_ne
  exact zoom_lemma_root_factored ha K L hdStar_ext heval_ne fun {E} _ _ ρ hρ_inj hρ_ne g hg =>
    hvan hLcard ρ hρ_inj hρ_ne g (hg.trans hKcard)

/-- **RFE hits cored polynomials (symbolic form)** (`s.gens.tex`, Lemma `lem.rfe-hits-cored`):
every nonzero `(k + 1, l)`-cored polynomial is symbolically hit by `RFE^k_l` over any field `F`. -/
theorem rfe_hits_cored_symbolic {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) (hcored : IsCored (k + 1) l p) :
    RFESymbolicHits a k l p := by
  intro hmem
  refine rfe_hits_cored_root_factored ha hp hcored fun {E} _ _ {rL} hrL ρ _ hρ_ne g hg => ?_
  let h : E[X] := ∏ t : Fin rL, (Polynomial.X - Polynomial.C (ρ t))
  have hh_deg : h.natDegree ≤ l := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simpa [Polynomial.natDegree_X_sub_C] using hrL
  have hh_eval : ∀ i : Fin n,
      h.eval (algebraMap F E (a i)) = ∏ t : Fin rL, (algebraMap F E (a i) - ρ t) := fun i => by
    simp [h, Polynomial.eval_prod]
  have hh_ne : ∀ i : Fin n, h.eval (algebraMap F E (a i)) ≠ 0 := fun i => by
    rw [hh_eval i]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => sub_ne_zero.mpr (hρ_ne t i).symm
  simpa only [hh_eval] using eval₂_eq_zero_of_mem_rfeSymbolicIdeal hmem g h hg hh_deg hh_ne

/-- **RFE hits cored polynomials (pointwise form over infinite fields)**
(`s.gens.tex`, Lemma `lem.rfe-hits-cored`). -/
theorem rfe_hits_cored [Infinite F] {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) (hcored : IsCored (k + 1) l p) :
    RFEHits a k l p :=
  rfeHits_iff_rfeSymbolicHits.mpr (rfe_hits_cored_symbolic ha hp hcored)

end CoredHitting

/-! ### Homogeneity of RFE vanishing ideals (`fact.rfe-homog`) -/

section Homogeneity

variable {F : Type*} [Field F] {n : ℕ}

/-- **Homogeneity of the symbolic RFE vanishing ideal** (`s.test.tex`, Proposition
`fact.rfe-homog`): a polynomial belongs to `rfeSymbolicIdeal a k l` iff every homogeneous
component of `p` belongs to `rfeSymbolicIdeal a k l` (over any field `F`). -/
theorem rfe_homog_iff_symbolic {a : Fin n → F} {k l : ℕ} {p : MvPolynomial (Fin n) F} :
    p ∈ rfeSymbolicIdeal a k l ↔
      ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ∈ rfeSymbolicIdeal a k l := by
  constructor
  · intro hp d
    let K := FractionRing (MvPolynomial (RFEParam k l) F)
    let K' := FractionRing K[X]
    let ιR : MvPolynomial (RFEParam k l) F →+* K := algebraMap _ _
    let ιK : K →+* K[X] := Polynomial.C
    let ιK' : K[X] →+* K' := algebraMap K[X] K'
    -- Form scaled generic seed ζ * g / h in K'[α] where ζ = X ∈ K[X] ⊆ K'.
    let gScaled : K'[X] := Polynomial.C (ιK' Polynomial.X) *
      ∑ r : Fin (k + 1), Polynomial.C (ιK' (ιK (ιR (X (Sum.inl r))))) * Polynomial.X ^ (r : ℕ)
    let hGen : K'[X] :=
      ∑ s : Fin (l + 1), Polynomial.C (ιK' (ιK (ιR (X (Sum.inr s))))) * Polynomial.X ^ (s : ℕ)
    have hg_deg : gScaled.natDegree ≤ k := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hh_deg : hGen.natDegree ≤ l :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hgeval : ∀ i : Fin n,
        gScaled.eval (algebraMap F K' (a i)) =
          ιK' Polynomial.X * ιK' (ιK (ιR (genericNum a k l i))) := fun i => by
      simp only [gScaled, genericNum_eq_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_comm, ← map_pow]
      rfl
    have hheval : ∀ i : Fin n,
        hGen.eval (algebraMap F K' (a i)) = ιK' (ιK (ιR (genericDen a k l i))) := fun i => by
      simp only [hGen, genericDen_eq_sum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_comm, ← map_pow]
      rfl
    have hh_ne : ∀ i : Fin n, hGen.eval (algebraMap F K' (a i)) ≠ 0 := fun i => by
      rw [hheval i]
      have h1 : ιR (genericDen a k l i) ≠ 0 :=
        (map_ne_zero_iff ιR (IsFractionRing.injective _ _)).mpr (genericDen_ne_zero a k l i)
      exact (map_ne_zero_iff ιK' (IsFractionRing.injective K[X] K')).mpr
        (Polynomial.C_ne_zero.mpr h1)
    have hev0 := eval₂_eq_zero_of_mem_rfeSymbolicIdeal (K := K') hp gScaled hGen hg_deg hh_deg hh_ne
    -- Express hev0 as the image of a polynomial Q(ζ) = ∑_j ζ^j · p^{(j)}(genericRFE) in K[X].
    let Q : K[X] := ∑ j ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (MvPolynomial.eval₂ (algebraMap F K) (genericRFE a k l)
        (MvPolynomial.homogeneousComponent j p)) * Polynomial.X ^ j
    have hQ_img : ιK' Q =
        MvPolynomial.eval₂ (algebraMap F K')
          (fun i => gScaled.eval (algebraMap F K' (a i)) /
            hGen.eval (algebraMap F K' (a i))) p := by
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent p]
      rw [map_sum, eval₂_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hhom : (MvPolynomial.homogeneousComponent j p).IsHomogeneous j :=
        MvPolynomial.homogeneousComponent_isHomogeneous j p
      rw [map_mul, map_pow]
      have hpt : ∀ i : Fin n,
          gScaled.eval (algebraMap F K' (a i)) / hGen.eval (algebraMap F K' (a i)) =
            ιK' Polynomial.X * ιK' (ιK (genericRFE a k l i)) := fun i => by
        rw [hgeval i, hheval i, genericRFE_apply, mul_div_assoc]
        congr 1
        exact (map_div₀ (ιK'.comp ιK) (ιR (genericNum a k l i)) (ιR (genericDen a k l i))).symm
      have hcomp_eq :
          MvPolynomial.eval₂ (algebraMap F K')
              (fun i => ιK' Polynomial.X * ιK' (ιK (genericRFE a k l i)))
              (MvPolynomial.homogeneousComponent j p) =
            ιK' Polynomial.X ^ j *
              MvPolynomial.eval₂ (algebraMap F K') (fun i => ιK' (ιK (genericRFE a k l i)))
                (MvPolynomial.homogeneousComponent j p) := by
        rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hdegm : ∑ i : Fin n, m i = j := by
          have h := hhom (MvPolynomial.mem_support_iff.mp hm)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
          simpa using h
        simp_rw [mul_pow]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegm]
        ring
      have hlift :
          MvPolynomial.eval₂ (algebraMap F K') (fun i => ιK' (ιK (genericRFE a k l i)))
              (MvPolynomial.homogeneousComponent j p) =
            ιK' (ιK (MvPolynomial.eval₂ (algebraMap F K) (genericRFE a k l)
              (MvPolynomial.homogeneousComponent j p))) := by
        rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
        congr 1
      rw [show (fun i => gScaled.eval (algebraMap F K' (a i)) / hGen.eval (algebraMap F K' (a i))) =
          (fun i => ιK' Polynomial.X * ιK' (ιK (genericRFE a k l i))) from funext hpt,
        hcomp_eq, hlift, mul_comm]
    rw [← hQ_img] at hev0
    have hQ0 : Q = 0 := IsFractionRing.injective K[X] K' (hev0.trans (map_zero ιK').symm)
    by_cases hd : d < p.totalDegree + 1
    · have hcoeff := congrArg (fun f : K[X] => f.coeff d) hQ0
      simp only [Q, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow] at hcoeff
      rw [Finset.sum_eq_single d] at hcoeff
      · simpa [mem_rfeSymbolicIdeal_iff] using hcoeff
      · intro j _ hjd; simp [hjd.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hd) hnot
    · rw [MvPolynomial.homogeneousComponent_eq_zero d p (by omega)]
      exact Submodule.zero_mem _
  · intro hall
    rw [← MvPolynomial.sum_homogeneousComponent p]
    exact Submodule.sum_mem _ fun d _ => hall d

/-- **Homogeneity of the pointwise RFE vanishing ideal over infinite fields** (`s.test.tex`,
Proposition `fact.rfe-homog`). -/
theorem rfe_homog_iff [Infinite F] {a : Fin n → F} {k l : ℕ} {p : MvPolynomial (Fin n) F} :
    p ∈ rfeVanishingIdeal a k l ↔
      ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ∈ rfeVanishingIdeal a k l := by
  simp_rw [rfeVanishingIdeal_eq_rfeSymbolicIdeal]
  exact rfe_homog_iff_symbolic

end Homogeneity

end Papers.arxiv_2211_01062

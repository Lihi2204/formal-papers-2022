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

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2206_15029.Defs
public import Papers.arxiv_2206_15029.RefinedEhrhart
public import Papers.arxiv_2206_15029.Simplex
public import Papers.arxiv_2206_15029.HypercubeSeries

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Refined Ehrhart Series of the Unit Hypercube and the MacMahon–Carlitz Identity

Chapoton's refined Ehrhart series for the unit $d$-hypercube $C_d = [0, 1]^d$, the Garsia–Stanton
cone bijection and MacMahon–Carlitz identity for symmetric weights $(1, \dots, 1)$, explicit
rational formulas for $C_2$ and $C_3$, and the resulting $q$-integer generating-series corollaries
from Adeyemo and Szendrői, *Refined Ehrhart series and bigraded rings* (`arXiv:2206.15029v1`),
formalized in Lean with standard Lean axioms.

## Main declarations

- Hypercube $q$-integer formulas: `evalOneLaurent_qInt_T`, `sliceLaurentPoly_unitHypercube`,
  `sliceLaurentPoly_unitHypercube_eq_prod_qInt`, `refinedEhrhartSeries_unitHypercube`,
  `refinedEhrhartSeries_unitHypercube_ones`.
- Garsia–Stanton cone bijection and MacMahon–Carlitz identity: `descentWeight`,
  `sum_descentWeight_eq_majorIndex`, `permPrefixVec`, `sum_permPrefixVec`,
  `cubeConeMonoidEquiv`, `cubeConeGarsiaStantonEquiv`,
  `prod_one_sub_mul_refinedEhrhartSeries_unitHypercube_ones`,
  `refinedEhrhartSeries_unitHypercube_ones_eq_mul_inv`,
  `coe_map_refinedEhrhartSeries_unitHypercube_ones`, `map_evalOneLaurent_symm_cube_formula`.
- Unit square ($d = 2$): `one_sub_mul_one_sub_mul_qInt_series`,
  `refinedEhrhartSeries_unitSquare_mul_denom`, `refinedEhrhartSeries_unitSquare_eq_mul_inv`,
  `coe_refinedEhrhartSeries_unitSquare_div`, `refinedEhrhartSeries_unitSquare_ones_mul_denom`,
  `coe_refinedEhrhartSeries_unitSquare_ones_div`, `cor_two_terms_qInt_series_mul`,
  `cor_two_terms_qInt_series_eq_mul_inv`, `cor_two_terms_qInt_series`.
- Unit cube ($d = 3$): `cubeThreeNumerator`, `refinedEhrhartSeries_unitCube_mul_denom`,
  `refinedEhrhartSeries_unitCube_eq_mul_inv`, `coe_refinedEhrhartSeries_unitCube_div`,
  `refinedEhrhartSeries_unitCube_ones_mul_denom`,
  `refinedEhrhartSeries_unitCube_ones_eq_refinedEulerianPoly`,
  `coe_refinedEhrhartSeries_unitCube_ones_div`, `cor_three_terms_qInt_series_mul`,
  `cor_three_terms_qInt_series_eq_mul_inv`, `cor_three_terms_qInt_series`.

## Source correspondence

- `main.tex` (`arXiv:2206.15029v1`, §2.4, lines 306–377):
  - `\label{cube_formula}` (lines 308–315): `sliceLaurentPoly_unitHypercube`,
    `sliceLaurentPoly_unitHypercube_eq_prod_qInt`, `refinedEhrhartSeries_unitHypercube`.
  - `\label{symm_cube_formula}` (lines 318–332): `cubeConeGarsiaStantonEquiv`,
    `prod_one_sub_mul_refinedEhrhartSeries_unitHypercube_ones`,
    `refinedEhrhartSeries_unitHypercube_ones_eq_mul_inv`,
    `coe_map_refinedEhrhartSeries_unitHypercube_ones`, `map_evalOneLaurent_symm_cube_formula`.
  - Proposition 2.3 (`\label{prop_two_terms}`, lines 334–346) and Corollary 2.4 (lines 348–350):
    `refinedEhrhartSeries_unitSquare_mul_denom`, `refinedEhrhartSeries_unitSquare_ones_mul_denom`,
    `cor_two_terms_qInt_series_mul`, `cor_two_terms_qInt_series`.
  - Proposition 2.5 (`\label{prop_three_terms}`, lines 352–372) and Corollary 2.6 (lines 373–376):
    `cubeThreeNumerator`, `refinedEhrhartSeries_unitCube_mul_denom`,
    `refinedEhrhartSeries_unitCube_ones_mul_denom`, `cor_three_terms_qInt_series_mul`,
    `cor_three_terms_qInt_series`.
-/

public section

open scoped Polynomial PowerSeries LaurentPolynomial
open LaurentPolynomial (T)

namespace Papers.arxiv_2206_15029

/-! ### 1. $q$-Integers and General Hypercube Refined Ehrhart Series -/

section HypercubeQInt

/-- Specializing `QAnalogue.qInt (T a) k` at $q = 1$ via `evalOneLaurent` yields `(k : ℤ)`. -/
@[simp, grind =]
theorem evalOneLaurent_qInt_T (a : ℤ) (k : ℕ) :
    evalOneLaurent (QAnalogue.qInt (T a) k) = (k : ℤ) := by
  rw [QAnalogue.map_qInt, evalOneLaurent_T, QAnalogue.qInt_one_left]

private lemma laurentT_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (T (∑ i ∈ s, f i) : LaurentPolynomial ℤ) = ∏ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, LaurentPolynomial.T_add, ih]

private lemma laurentT_pow_nat (a : ℤ) (n : ℕ) :
    (T a : LaurentPolynomial ℤ) ^ n = T ((n : ℤ) * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← LaurentPolynomial.T_add]; congr 1; push_cast; ring

/-- The slice Laurent polynomial of the unit $d$-hypercube $C_d$ at dilation $r$ with weight
vector $a \in \mathbb{Z}^d$ factors as
$L^a_{C_d, r}(q) = \prod_{j : \mathrm{Fin}\, d} \sum_{i = 0}^r q^{i a_j}$. -/
theorem sliceLaurentPoly_unitHypercube (d : ℕ) (a : Fin d → ℤ) (r : ℕ) :
    sliceLaurentPoly (unitHypercube d) a r =
      ∏ j : Fin d, ∑ i ∈ Finset.range (r + 1), T ((i : ℤ) * a j) := by
  rw [sliceLaurentPoly_eq_sum_equiv (latticeSetUnitHypercubeEquiv d r).symm a]
  have hterm : ∀ f : Fin d → Fin (r + 1),
      (T (intDot ((latticeSetUnitHypercubeEquiv d r).symm f).1 a) : LaurentPolynomial ℤ) =
        ∏ j : Fin d, T (((f j : ℕ) : ℤ) * a j) := fun f ↦ by
    rw [intDot_def, laurentT_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [latticeSetUnitHypercubeEquiv_symm_apply]
  simp_rw [hterm]
  rw [(Fintype.prod_sum fun j (i : Fin (r + 1)) ↦ (T (((i : ℕ) : ℤ) * a j) :
    LaurentPolynomial ℤ)).symm]
  exact Finset.prod_congr rfl fun j _ ↦
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (T ((i : ℤ) * a j) : LaurentPolynomial ℤ)) (r + 1)

/-- Product-of-$q$-integers formula for the slice Laurent polynomial of $C_d$:
$L^a_{C_d, r}(q) = \prod_{j : \mathrm{Fin}\, d} [r + 1]_{q^{a_j}}$. -/
theorem sliceLaurentPoly_unitHypercube_eq_prod_qInt (d : ℕ) (a : Fin d → ℤ) (r : ℕ) :
    sliceLaurentPoly (unitHypercube d) a r =
      ∏ j : Fin d, QAnalogue.qInt (T (a j)) (r + 1) := by
  rw [sliceLaurentPoly_unitHypercube]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [QAnalogue.qInt_def]
  exact Finset.sum_congr rfl fun i _ ↦ (laurentT_pow_nat (a j) i).symm

/-- Refined Ehrhart series of $C_d$ for arbitrary integer weights $a \in \mathbb{Z}^d$:
$E^a_{C_d}(t, q) = \sum_{r = 0}^\infty \left(\prod_{j = 1}^d [r + 1]_{q^{a_j}}\right) t^r$. -/
theorem refinedEhrhartSeries_unitHypercube (d : ℕ) (a : Fin d → ℤ) :
    refinedEhrhartSeries (unitHypercube d) a =
      PowerSeries.mk fun r ↦ ∏ j : Fin d, QAnalogue.qInt (T (a j)) (r + 1) := by
  ext r : 1
  rw [coeff_refinedEhrhartSeries, PowerSeries.coeff_mk,
    sliceLaurentPoly_unitHypercube_eq_prod_qInt]

/-- Refined Ehrhart series of $C_d$ for symmetric weights $a = (1, \dots, 1)$:
$E^{(1, \dots, 1)}_{C_d}(t, q) = \sum_{r = 0}^\infty [r + 1]_q^d \, t^r$. -/
theorem refinedEhrhartSeries_unitHypercube_ones (d : ℕ) :
    refinedEhrhartSeries (unitHypercube d) (onesWeight d) =
      PowerSeries.mk fun r ↦ QAnalogue.qInt (T 1) (r + 1) ^ d := by
  rw [refinedEhrhartSeries_unitHypercube]; ext r : 1; simp

end HypercubeQInt

/-! ### 2. Garsia–Stanton Cone Bijection and the MacMahon–Carlitz Identity -/

section GarsiaStantonAndMacMahonCarlitz

/-- The Garsia–Stanton descent weight vector of a permutation $\sigma \in S_d$: coordinate $k$
counts the descents $i \in \mathrm{Des}(\sigma)$ at or after position $\sigma^{-1}(k)$. -/
def descentWeight {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin d) : ℕ :=
  (σ.descentSet.filter fun i : Fin d ↦ σ.symm k ≤ i).card

/-- Definitional unfolding of `descentWeight`. -/
theorem descentWeight_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    descentWeight σ = fun k ↦ (σ.descentSet.filter fun i : Fin d ↦ σ.symm k ≤ i).card := by rfl

/-- Pointwise evaluation of `descentWeight`. -/
@[simp, grind =]
theorem descentWeight_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin d) :
    descentWeight σ k = (σ.descentSet.filter fun i : Fin d ↦ σ.symm k ≤ i).card := by rfl

/-- Evaluation of `descentWeight σ` at `σ j`. -/
theorem descentWeight_apply_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    descentWeight σ (σ j) = (σ.descentSet.filter fun i : Fin d ↦ j ≤ i).card := by
  rw [descentWeight_apply, σ.symm_apply_apply]

/-- Every coordinate of `descentWeight σ` is bounded above by `σ.descentCount`. -/
theorem descentWeight_le_descentCount {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin d) :
    descentWeight σ k ≤ σ.descentCount := by
  rw [descentWeight_apply, Equiv.Perm.descentCount_def]; exact Finset.card_filter_le _ _

/-- `descentWeight σ (σ j)` is antitone in `j : Fin d`. -/
theorem descentWeight_antitone {d : ℕ} (σ : Equiv.Perm (Fin d)) {j₁ j₂ : Fin d} (h : j₁ ≤ j₂) :
    descentWeight σ (σ j₂) ≤ descentWeight σ (σ j₁) := by
  rw [descentWeight_apply_perm, descentWeight_apply_perm]
  exact Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, h.trans (Finset.mem_filter.mp hi).2⟩

/-- At the initial position `0 : Fin (d + 1)`, `descentWeight σ (σ 0)` equals `σ.descentCount`. -/
theorem descentWeight_zero {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) :
    descentWeight σ (σ 0) = σ.descentCount := by
  rw [descentWeight_apply_perm, Equiv.Perm.descentCount_def]; congr 1; ext i; simp

/-- At the final position `Fin.last d`, `descentWeight σ (σ (Fin.last d))` vanishes. -/
theorem descentWeight_last {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) :
    descentWeight σ (σ (Fin.last d)) = 0 := by
  rw [descentWeight_apply_perm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi hle; exact σ.not_mem_descentSet_last ((le_antisymm (Fin.le_last i) hle) ▸ hi)

/-- Adjacent step relation for `descentWeight` along the permutation order:
`descentWeight σ (σ j.castSucc) = descentWeight σ (σ j.succ) + [j.castSucc ∈ σ.descentSet]`. -/
theorem descentWeight_castSucc {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) (j : Fin d) :
    descentWeight σ (σ j.castSucc) =
      descentWeight σ (σ j.succ) + if j.castSucc ∈ σ.descentSet then 1 else 0 := by
  classical
  rw [descentWeight_apply_perm, descentWeight_apply_perm]
  by_cases hj : j.castSucc ∈ σ.descentSet
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
    have hset : σ.descentSet.filter (fun i : Fin (d + 1) ↦ j.castSucc ≤ i) =
        insert j.castSucc (σ.descentSet.filter (fun i : Fin (d + 1) ↦ j.succ ≤ i)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hi, hle⟩ ↦
          (eq_or_lt_of_le hle).elim (fun h ↦ Or.inl h.symm) fun hlt ↦ Or.inr ⟨hi, hlt⟩,
        fun h ↦ h.elim (fun h ↦ h.symm ▸ ⟨hj, le_rfl⟩)
          fun ⟨hi, hle⟩ ↦ ⟨hi, Fin.castSucc_lt_succ.le.trans hle⟩⟩
    have hnot : j.castSucc ∉ σ.descentSet.filter (fun i : Fin (d + 1) ↦ j.succ ≤ i) := by
      simp only [Finset.mem_filter, not_and, not_le]; intro _; exact Fin.castSucc_lt_succ
    rw [hset, Finset.card_insert_of_notMem hnot, add_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, add_zero]
    congr 1; ext i; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hi, hle⟩ ↦ (eq_or_lt_of_le hle).elim (fun h ↦ (hj (h ▸ hi)).elim)
      fun hlt ↦ ⟨hi, hlt⟩, fun ⟨hi, hle⟩ ↦ ⟨hi, Fin.castSucc_lt_succ.le.trans hle⟩⟩

/-- The coordinate sum of `descentWeight σ` equals the major index `σ.majorIndex`. -/
theorem sum_descentWeight_eq_majorIndex {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    ∑ k : Fin d, descentWeight σ k = σ.majorIndex := by
  rw [← Equiv.sum_comp σ (fun k ↦ descentWeight σ k)]
  simp_rw [descentWeight_apply_perm, Finset.card_filter]
  rw [Finset.sum_comm, Equiv.Perm.majorIndex_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.card_filter]
  have hcard : (Finset.univ.filter fun j : Fin d ↦ j ≤ i).card =
      (Finset.range ((i : ℕ) + 1)).card :=
    Finset.card_bij (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦
        have hlt := Finset.mem_range.mp hn
        ⟨⟨n, lt_of_le_of_lt (Nat.le_of_lt_succ hlt) i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.le_of_lt_succ hlt)⟩, rfl⟩)
  rw [hcard, Finset.card_range]

/-- Prefix indicator vector for a permutation $\sigma \in S_d$ and length $k \in \{0, \dots, d\}$:
the $i$-th entry is $1$ if $\sigma^{-1}(i) < k$ and $0$ otherwise. -/
def permPrefixVec {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) (i : Fin d) : ℕ :=
  if (σ.symm i : ℕ) < (k : ℕ) then 1 else 0

/-- Definitional unfolding of `permPrefixVec`. -/
theorem permPrefixVec_def {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    permPrefixVec σ k = fun i ↦ if (σ.symm i : ℕ) < (k : ℕ) then 1 else 0 := by rfl

/-- Pointwise evaluation of `permPrefixVec`. -/
@[simp, grind =]
theorem permPrefixVec_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) (i : Fin d) :
    permPrefixVec σ k i = if (σ.symm i : ℕ) < (k : ℕ) then 1 else 0 := by rfl

/-- Evaluation of `permPrefixVec σ k` at `σ j`. -/
theorem permPrefixVec_apply_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) (j : Fin d) :
    permPrefixVec σ k (σ j) = if (j : ℕ) < (k : ℕ) then 1 else 0 := by
  rw [permPrefixVec_apply, σ.symm_apply_apply]

/-- Every coordinate of `permPrefixVec σ k` is at most $1$. -/
theorem permPrefixVec_le_one {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) (i : Fin d) :
    permPrefixVec σ k i ≤ 1 := by
  rw [permPrefixVec_apply]; split_ifs <;> omega

/-- The coordinate sum of `permPrefixVec σ k` equals `k`. -/
theorem sum_permPrefixVec {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    ∑ i : Fin d, permPrefixVec σ k i = (k : ℕ) := by
  rw [← Equiv.sum_comp σ (fun i ↦ permPrefixVec σ k i)]
  simp_rw [permPrefixVec_apply_perm]
  rw [← Finset.card_filter]
  have hcard : (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < (k : ℕ)).card =
      (Finset.range (k : ℕ)).card :=
    Finset.card_bij (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦
        have hlt := Finset.mem_range.mp hn
        ⟨⟨n, lt_of_lt_of_le hlt (Nat.le_of_lt_succ k.isLt)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
  rw [hcard, Finset.card_range]

/-- Equivalence identifying `polytopeConeMonoid (unitHypercube d)` with
`{p : ℕ × (Fin d → ℕ) // ∀ i, p.2 i ≤ p.1}`. -/
def cubeConeMonoidEquiv (d : ℕ) :
    polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) ≃
      {p : ℕ × (Fin d → ℕ) // ∀ i, p.2 i ≤ p.1} where
  toFun m :=
    ⟨(m.1.1, fun i ↦ (m.1.2 i).toNat), fun i ↦ by
      have hi := (mem_latticeSet_unitHypercube.mp (mem_polytopeConeMonoid.mp m.2)) i
      dsimp only; omega⟩
  invFun p :=
    ⟨(p.1.1, fun i ↦ (p.1.2 i : ℤ)), by
      rw [mem_polytopeConeMonoid, mem_latticeSet_unitHypercube]
      exact fun i ↦ ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (p.2 i)⟩⟩
  left_inv m := Subtype.ext <| Prod.ext rfl <| funext fun i ↦
    Int.toNat_of_nonneg ((mem_latticeSet_unitHypercube.mp (mem_polytopeConeMonoid.mp m.2)) i).1
  right_inv p := Subtype.ext <| Prod.ext rfl <| funext fun i ↦ Int.toNat_natCast (p.1.2 i)

/-- Forward evaluation of `cubeConeMonoidEquiv`. -/
@[simp, grind =]
theorem cubeConeMonoidEquiv_apply {d : ℕ}
    (m : polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d)
      (convex_unitHypercube d)) :
    (cubeConeMonoidEquiv d m).1 = (m.1.1, fun i ↦ (m.1.2 i).toNat) := by rfl

/-- Inverse evaluation of `cubeConeMonoidEquiv`. -/
@[simp, grind =]
theorem cubeConeMonoidEquiv_symm_apply {d : ℕ}
    (p : {p : ℕ × (Fin d → ℕ) // ∀ i, p.2 i ≤ p.1}) :
    ((cubeConeMonoidEquiv d).symm p).1 = (p.1.1, fun i ↦ (p.1.2 i : ℤ)) := by rfl

private lemma sum_fin_if_lt_step {d : ℕ} (c : Fin (d + 2) → ℕ) (j : Fin d) :
    (∑ k : Fin (d + 2), if (j.castSucc : ℕ) < (k : ℕ) then c k else 0) =
      c j.succ.castSucc + ∑ k : Fin (d + 2), if (j.succ : ℕ) < (k : ℕ) then c k else 0 := by
  have hsplit : ∀ k : Fin (d + 2),
      (if (j.castSucc : ℕ) < (k : ℕ) then c k else 0) =
        (if k = j.succ.castSucc then c k else 0) +
          (if (j.succ : ℕ) < (k : ℕ) then c k else 0) := fun k ↦ by
    by_cases hk : k = j.succ.castSucc
    · subst hk; simp
    · have hne : (k : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hk (Fin.ext h)
      simp only [Fin.val_castSucc, Fin.val_succ, hk, ↓reduceIte, zero_add]
      split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib]; simp

private lemma sum_fin_eq_zero_add_pos {d : ℕ} (c : Fin (d + 2) → ℕ) :
    ∑ k : Fin (d + 2), c k = c 0 + ∑ k : Fin (d + 2), if 0 < (k : ℕ) then c k else 0 := by
  have hsplit : ∀ k : Fin (d + 2),
      c k = (if k = 0 then c k else 0) + (if 0 < (k : ℕ) then c k else 0) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp
    · have hpos : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
      simp [hk, hpos]
  conv_lhs => rw [Finset.sum_congr rfl fun k _ ↦ hsplit k]
  rw [Finset.sum_add_distrib]; simp

private lemma sum_fin_if_last_lt {d : ℕ} (c : Fin (d + 2) → ℕ) :
    (∑ k : Fin (d + 2), if (Fin.last d : ℕ) < (k : ℕ) then c k else 0) =
      c (Fin.last (d + 1)) := by
  rw [Finset.sum_eq_single (Fin.last (d + 1))]
  · simp [Fin.val_last]
  · intro k _ hne
    have hne' : (k : ℕ) ≠ d + 1 := fun h ↦ hne (Fin.ext h)
    have hklt := k.isLt
    exact ite_eq_right_iff.mpr fun h ↦ by simp [Fin.val_last] at h; omega
  · intro h; exact (h (Finset.mem_univ _)).elim

private def gsKey {d : ℕ} (v : Fin d → ℕ) (i : Fin d) : Lex (OrderDual ℕ × Fin d) :=
  toLex (OrderDual.toDual (v i), i)

private lemma gsKey_injective {d : ℕ} (v : Fin d → ℕ) : Function.Injective (gsKey v) :=
  fun _ _ h ↦ (Prod.mk.inj (congrArg ofLex h)).2

private lemma gsKey_lt_iff {d : ℕ} (v : Fin d → ℕ) (i₁ i₂ : Fin d) :
    gsKey v i₁ < gsKey v i₂ ↔ v i₂ < v i₁ ∨ (v i₁ = v i₂ ∧ i₁ < i₂) := by
  change Prod.Lex (· < ·) (· < ·) (OrderDual.toDual (v i₁), i₁) (OrderDual.toDual (v i₂), i₂) ↔ _
  rw [Prod.lex_def]; simp [OrderDual.toDual_lt_toDual]

private lemma gsKey_comp_sort_strictMono {d : ℕ} (v : Fin d → ℕ) :
    StrictMono (gsKey v ∘ Tuple.sort (gsKey v)) :=
  (Tuple.monotone_sort (gsKey v)).strictMono_of_injective
    ((gsKey_injective v).comp (Tuple.sort (gsKey v)).injective)

private lemma eq_tuple_sort_of_strictMono {d : ℕ} (v : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
    (hσ : StrictMono (gsKey v ∘ σ)) : σ = Tuple.sort (gsKey v) := by
  let τ := Tuple.sort (gsKey v)
  have hτ : StrictMono (gsKey v ∘ τ) := gsKey_comp_sort_strictMono v
  let h : Equiv.Perm (Fin d) := σ.trans τ.symm
  have hh : StrictMono h := fun _ _ hlt ↦ hτ.lt_iff_lt.mp (by simpa [h] using hσ hlt)
  have hhi : StrictMono h.symm := fun _ _ hlt ↦ hσ.lt_iff_lt.mp (by simpa [h] using hτ hlt)
  refine Equiv.ext fun j ↦ ?_
  have heq : h j = j := le_antisymm (by simpa using hhi.id_le (h j)) (hh.id_le j)
  simpa [h] using congrArg τ heq

private def gsFwd {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) → ℕ) :
    {p : ℕ × (Fin d → ℕ) // ∀ i, p.2 i ≤ p.1} :=
  ⟨(σ.descentCount + ∑ k : Fin (d + 1), c k,
    fun i ↦ descentWeight σ i + ∑ k : Fin (d + 1), c k * permPrefixVec σ k i), fun i ↦
    add_le_add (descentWeight_le_descentCount σ i) <| Finset.sum_le_sum fun k _ ↦
      (Nat.mul_le_mul_left _ (permPrefixVec_le_one σ k i)).trans (mul_one _).le⟩

private lemma gsFwd_snd_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) → ℕ) (j : Fin d) :
    (gsFwd σ c).1.2 (σ j) =
      descentWeight σ (σ j) + ∑ k : Fin (d + 1), if (j : ℕ) < (k : ℕ) then c k else 0 := by
  change descentWeight σ (σ j) + ∑ k : Fin (d + 1), c k * permPrefixVec σ k (σ j) = _
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [permPrefixVec_apply_perm]; split_ifs <;> simp

private lemma gsFwd_snd_step {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) (c : Fin (d + 2) → ℕ)
    (j : Fin d) :
    (gsFwd σ c).1.2 (σ j.castSucc) =
      (gsFwd σ c).1.2 (σ j.succ) + c j.succ.castSucc +
        (if j.castSucc ∈ σ.descentSet then 1 else 0) := by
  rw [gsFwd_snd_perm, gsFwd_snd_perm, descentWeight_castSucc, sum_fin_if_lt_step]; abel

private lemma gsFwd_strictMono {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : Fin (d + 1) → ℕ) :
    StrictMono (gsKey (gsFwd σ c).1.2 ∘ σ) := by
  cases d with
  | zero => intro a; exact Fin.elim0 a
  | succ d =>
    refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
    change gsKey (gsFwd σ c).1.2 (σ j.castSucc) < gsKey (gsFwd σ c).1.2 (σ j.succ)
    rw [gsKey_lt_iff]
    have hstep := gsFwd_snd_step σ c j
    by_cases hd : j.castSucc ∈ σ.descentSet
    · left; rw [ite_eq_left_iff.mpr fun h ↦ (h hd).elim] at hstep; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim] at hstep
      have hlt : σ j.castSucc < σ j.succ :=
        lt_of_le_of_ne (not_lt.mp fun h ↦ hd ((σ.castSucc_mem_descentSet_iff j).mpr h))
          fun h ↦ Fin.castSucc_lt_succ.ne (σ.injective h)
      by_cases hc : 0 < c j.succ.castSucc
      · left; omega
      · right; exact ⟨by omega, hlt⟩

private def gsInvC {d : ℕ} (r : ℕ) (v : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) : ℕ :=
  if hk0 : (k : ℕ) = 0 then
    if hd : 0 < d then r - v (σ ⟨0, hd⟩) else r
  else if hkd : (k : ℕ) < d then
    v (σ ⟨(k : ℕ) - 1, by omega⟩) - v (σ ⟨(k : ℕ), hkd⟩) -
      if (⟨(k : ℕ) - 1, by omega⟩ : Fin d) ∈ σ.descentSet then 1 else 0
  else
    v (σ ⟨d - 1, by omega⟩)

private lemma gsInv_reconstruct_v {d : ℕ} (r : ℕ) (v : Fin d → ℕ) :
    let σ := Tuple.sort (gsKey v)
    ∀ j : Fin d,
      descentWeight σ (σ j) +
          ∑ k : Fin (d + 1), (if (j : ℕ) < (k : ℕ) then gsInvC r v σ k else 0) =
        v (σ j) := by
  intro σ
  cases d with
  | zero => intro j; exact Fin.elim0 j
  | succ d =>
    have hmono : StrictMono (gsKey v ∘ σ) := gsKey_comp_sort_strictMono v
    intro j
    refine Fin.reverseInduction (motive := fun j : Fin (d + 1) ↦
      descentWeight σ (σ j) +
          ∑ k : Fin (d + 2), (if (j : ℕ) < (k : ℕ) then gsInvC r v σ k else 0) =
        v (σ j)) ?_ ?_ j
    · rw [descentWeight_last, zero_add, sum_fin_if_last_lt]
      simp only [gsInvC, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, lt_self_iff_false,
        Nat.add_sub_cancel]; rfl
    · intro j ih
      have hkey := (gsKey_lt_iff v (σ j.castSucc) (σ j.succ)).mp (hmono Fin.castSucc_lt_succ)
      have hck : gsInvC r v σ j.succ.castSucc =
          v (σ j.castSucc) - v (σ j.succ) - if j.castSucc ∈ σ.descentSet then 1 else 0 := by
        have h0 : (j.succ.castSucc : ℕ) ≠ 0 := by simp
        have hlt : (j.succ.castSucc : ℕ) < d + 1 := by simp [j.isLt]
        simp only [gsInvC, h0, ↓reduceDIte, hlt]
        have heq1 : (⟨(j.succ.castSucc : ℕ) - 1, by omega⟩ : Fin (d + 1)) = j.castSucc := by
          ext; simp
        have heq2 : (⟨(j.succ.castSucc : ℕ), hlt⟩ : Fin (d + 1)) = j.succ := by ext; simp
        rw [heq1, heq2]
      rw [descentWeight_castSucc, sum_fin_if_lt_step, hck]
      by_cases hdes : j.castSucc ∈ σ.descentSet
      · have hltσ : σ j.succ < σ j.castSucc := (σ.castSucc_mem_descentSet_iff j).mp hdes
        have hvlt : v (σ j.succ) < v (σ j.castSucc) :=
          hkey.elim id fun ⟨_, hgt⟩ ↦ (lt_asymm hltσ hgt).elim
        rw [ite_eq_left_iff.mpr fun h ↦ (h hdes).elim]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ (hdes h).elim]
        have hvle : v (σ j.succ) ≤ v (σ j.castSucc) := hkey.elim Nat.le_of_lt fun ⟨h, _⟩ ↦ h.ge
        omega

/-- The Garsia–Stanton / Stanley bijection between `Equiv.Perm (Fin d) × (Fin (d + 1) → ℕ)` and
lattice points `(r, v)` in the cone over the unit $d$-hypercube $C_d$ (`∀ i, v i ≤ r`). -/
def cubeConeGarsiaStantonEquiv (d : ℕ) :
    Equiv.Perm (Fin d) × (Fin (d + 1) → ℕ) ≃ {p : ℕ × (Fin d → ℕ) // ∀ i, p.2 i ≤ p.1} where
  toFun p := gsFwd p.1 p.2
  invFun q :=
    let σ := Tuple.sort (gsKey q.1.2)
    (σ, gsInvC q.1.1 q.1.2 σ)
  left_inv := by
    rintro ⟨σ, c⟩
    have hσ : Tuple.sort (gsKey (gsFwd σ c).1.2) = σ :=
      (eq_tuple_sort_of_strictMono (gsFwd σ c).1.2 σ (gsFwd_strictMono σ c)).symm
    refine Prod.ext hσ ?_
    dsimp only; rw [hσ]; funext k
    cases d with
    | zero =>
      have hk0 : k = 0 := Fin.ext (by omega)
      subst hk0; simp [gsInvC, gsFwd]
    | succ d =>
      by_cases hk0 : (k : ℕ) = 0
      · have hk : k = 0 := Fin.ext hk0; subst hk
        simp only [gsInvC, Fin.val_zero, ↓reduceDIte, Nat.zero_lt_succ]
        have hv0 : (gsFwd σ c).1.2 (σ 0) =
            σ.descentCount + ∑ j : Fin (d + 2), if 0 < (j : ℕ) then c j else 0 := by
          rw [gsFwd_snd_perm, descentWeight_zero]; rfl
        change (σ.descentCount + ∑ j : Fin (d + 2), c j) - (gsFwd σ c).1.2 (σ 0) = c 0
        rw [hv0, sum_fin_eq_zero_add_pos]; omega
      · by_cases hkd : (k : ℕ) < d + 1
        · simp only [gsInvC, hk0, ↓reduceDIte, hkd]
          let j : Fin d := ⟨(k : ℕ) - 1, by omega⟩
          have hj1 : (⟨(k : ℕ) - 1, by omega⟩ : Fin (d + 1)) = j.castSucc := by ext; rfl
          have hj2 : (⟨(k : ℕ), hkd⟩ : Fin (d + 1)) = j.succ := by ext; simp [j]; omega
          have hk' : j.succ.castSucc = k := by ext; simp [j]; omega
          rw [hj1, hj2, gsFwd_snd_step σ c j, hk']; omega
        · have hkeq : k = Fin.last (d + 1) := by ext; simp [Fin.val_last]; omega
          subst hkeq
          simp only [gsInvC, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, lt_self_iff_false,
            Nat.add_sub_cancel]
          have hvlast := gsFwd_snd_perm σ c (Fin.last d)
          rw [descentWeight_last, zero_add, sum_fin_if_last_lt] at hvlast
          exact hvlast
  right_inv := by
    rintro ⟨⟨r, v⟩, hvr⟩
    apply Subtype.ext
    let σ := Tuple.sort (gsKey v)
    have hv_eq : ∀ i : Fin d, (gsFwd σ (gsInvC r v σ)).1.2 i = v i := fun i ↦ by
      have h : (gsFwd σ (gsInvC r v σ)).1.2 (σ (σ.symm i)) = v (σ (σ.symm i)) := by
        rw [gsFwd_snd_perm]; exact gsInv_reconstruct_v r v (σ.symm i)
      simpa using h
    refine Prod.ext ?_ (funext hv_eq)
    change σ.descentCount + ∑ k : Fin (d + 1), gsInvC r v σ k = r
    cases d with
    | zero => simp [gsInvC]
    | succ d =>
      have h0 : σ.descentCount +
          ∑ k : Fin (d + 2), (if 0 < (k : ℕ) then gsInvC r v σ k else 0) = v (σ 0) := by
        have h := gsInv_reconstruct_v r v 0
        change descentWeight σ (σ 0) +
          ∑ k : Fin (d + 2), (if 0 < (k : ℕ) then gsInvC r v σ k else 0) = v (σ 0) at h
        rwa [descentWeight_zero] at h
      have hc0 : gsInvC r v σ 0 = r - v (σ 0) := by simp [gsInvC]
      have hle0 : v (σ 0) ≤ r := hvr (σ 0)
      rw [sum_fin_eq_zero_add_pos, hc0]; omega

/-- First coordinate (dilation degree $r$) of `cubeConeGarsiaStantonEquiv`. -/
@[simp, grind =]
theorem cubeConeGarsiaStantonEquiv_apply_fst {d : ℕ} (σ : Equiv.Perm (Fin d))
    (c : Fin (d + 1) → ℕ) :
    (cubeConeGarsiaStantonEquiv d (σ, c)).1.1 = σ.descentCount + ∑ k : Fin (d + 1), c k := by rfl

/-- Second coordinate (lattice point $v$) of `cubeConeGarsiaStantonEquiv`. -/
@[simp, grind =]
theorem cubeConeGarsiaStantonEquiv_apply_snd {d : ℕ} (σ : Equiv.Perm (Fin d))
    (c : Fin (d + 1) → ℕ) (i : Fin d) :
    (cubeConeGarsiaStantonEquiv d (σ, c)).1.2 i =
      descentWeight σ i + ∑ k : Fin (d + 1), c k * permPrefixVec σ k i := by rfl

/-- Weight preservation under `cubeConeGarsiaStantonEquiv`:
$\sum_i v_i = \mathrm{maj}(\sigma) + \sum_{k = 0}^d k \, c_k$. -/
theorem sum_cubeConeGarsiaStantonEquiv_snd {d : ℕ} (σ : Equiv.Perm (Fin d))
    (c : Fin (d + 1) → ℕ) :
    ∑ i : Fin d, (cubeConeGarsiaStantonEquiv d (σ, c)).1.2 i =
      σ.majorIndex + ∑ k : Fin (d + 1), (k : ℕ) * c k := by
  simp_rw [cubeConeGarsiaStantonEquiv_apply_snd]
  rw [Finset.sum_add_distrib, sum_descentWeight_eq_majorIndex, Finset.sum_comm]
  exact congrArg _ <| Finset.sum_congr rfl fun k _ ↦ by
    rw [← Finset.mul_sum, sum_permPrefixVec, mul_comm]

private lemma isUnit_one_sub_C_mul_X (a : LaurentPolynomial ℤ) :
    IsUnit (1 - PowerSeries.C a * PowerSeries.X) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

private lemma one_sub_C_T_mul_geomSeries (a : ℤ) :
    (1 - PowerSeries.C (T a) * PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) *
        PowerSeries.mk (fun n : ℕ ↦ (T ((n : ℤ) * a) : LaurentPolynomial ℤ)) = 1 := by
  ext n : 1
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, map_mul,
      PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul, PowerSeries.constantCoeff_mk,
      Nat.cast_zero, zero_mul, LaurentPolynomial.T_zero]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero n h).elim,
      ← LaurentPolynomial.T_add]
    have hexp : a + (n : ℤ) * a = ((n + 1 : ℕ) : ℤ) * a := by push_cast; ring
    rw [hexp, sub_self]

private lemma coeff_fin_prod_powerSeries_mk {R : Type*} [CommSemiring R] :
    ∀ (n : ℕ) (f : Fin n → ℕ → R) (r : ℕ),
      PowerSeries.coeff r (∏ k : Fin n, PowerSeries.mk (f k)) =
        ∑ c ∈ (Finset.univ : Finset (Fin n → Fin (r + 1))).filter
            (fun c ↦ ∑ k : Fin n, (c k : ℕ) = r),
          ∏ k : Fin n, f k (c k)
  | 0, f, r => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one, Finset.sum_empty]
    by_cases hr : r = 0
    · subst hr
      have huniv : (Finset.univ : Finset (Fin 0 → Fin 1)).filter (fun _ ↦ 0 = 0) =
          {Fin.elim0} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, true_iff]
        funext i; exact Fin.elim0 i
      rw [huniv, Finset.sum_singleton, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · have hempty : (Finset.univ : Finset (Fin 0 → Fin (r + 1))).filter (fun _ ↦ 0 = r) = ∅ := by
        ext c; simp [Ne.symm hr]
      rw [hempty, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ (hr h).elim]
  | n + 1, f, r => by
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
        PowerSeries.coeff i (PowerSeries.mk (f 0)) *
          PowerSeries.coeff j (∏ k : Fin n, PowerSeries.mk (f k.succ))]
    simp_rw [PowerSeries.coeff_mk, coeff_fin_prod_powerSeries_mk n (fun k ↦ f k.succ),
      Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun x hx ↦
        have hi := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
        Fin.cons ⟨x.1, hi⟩ (fun k : Fin n ↦ ⟨(x.2 k : ℕ), by have := (x.2 k).isLt; omega⟩))
      (fun c hc ↦
        ⟨(c 0 : ℕ), fun k : Fin n ↦ ⟨(c k.succ : ℕ), by
          have hsum := (Finset.mem_filter.mp hc).2
          rw [Fin.sum_univ_succ] at hsum
          have hle : (c k.succ : ℕ) ≤ ∑ j : Fin n, (c j.succ : ℕ) :=
            Finset.single_le_sum (f := fun j : Fin n ↦ (c j.succ : ℕ))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
          omega⟩⟩)
      (fun x hx ↦ by
        have hi := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
        have hfilt := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega)
      (fun c hc ↦ by
        have hsum := (Finset.mem_filter.mp hc).2
        rw [Fin.sum_univ_succ] at hsum
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (c 0).isLt,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩)
      (fun x _ ↦ Sigma.ext rfl (heq_of_eq <| funext fun _ ↦ Fin.ext rfl))
      (fun c _ ↦ funext fun k ↦ Fin.cases (by simp [Fin.cons_zero]) (fun j ↦ by simp) k)
      (fun x _ ↦ by rw [Fin.prod_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ])

/-- MacMahon–Carlitz identity: in $(\mathbb{Z}[T; T^{-1}])⟦X⟧$,
$\left(\prod_{j = 0}^d (1 - q^j t)\right) E^{(1, \dots, 1)}_{C_d}(t, q) = \tilde{A}_d(t, q)$. -/
theorem prod_one_sub_mul_refinedEhrhartSeries_unitHypercube_ones (d : ℕ) :
    (∏ j ∈ Finset.range (d + 1),
        (1 - PowerSeries.C (T (j : ℤ)) * PowerSeries.X : PowerSeries (LaurentPolynomial ℤ))) *
      refinedEhrhartSeries (unitHypercube d) (onesWeight d) =
      (refinedEulerianPoly d : PowerSeries (LaurentPolynomial ℤ)) := by
  let G : Fin (d + 1) → PowerSeries (LaurentPolynomial ℤ) := fun k ↦
    PowerSeries.mk fun n : ℕ ↦ (T ((n : ℤ) * (k : ℤ)) : LaurentPolynomial ℤ)
  have hprod_inv :
      (∏ k : Fin (d + 1),
          (1 - PowerSeries.C (T (k : ℤ)) * PowerSeries.X : PowerSeries (LaurentPolynomial ℤ))) *
        (∏ k : Fin (d + 1), G k) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ ↦ one_sub_C_T_mul_geomSeries (k : ℤ)
  have hseries :
      refinedEhrhartSeries (unitHypercube d) (onesWeight d) =
        (∏ k : Fin (d + 1), G k) *
          (refinedEulerianPoly d : PowerSeries (LaurentPolynomial ℤ)) := by
    ext r : 1
    rw [coeff_refinedEhrhartSeries,
      sliceLaurentPoly_eq_sum_equiv (latticeSetUnitHypercubeEquiv d r).symm (onesWeight d)]
    have hlhs :
        (∑ v : Fin d → Fin (r + 1),
          (T (intDot ((latticeSetUnitHypercubeEquiv d r).symm v).1 (onesWeight d)) :
            LaurentPolynomial ℤ)) =
        ∑ v : Fin d → Fin (r + 1), (T ((∑ i : Fin d, (v i : ℕ) : ℕ) : ℤ) :
          LaurentPolynomial ℤ) :=
      Finset.sum_congr rfl fun v _ ↦ by
        congr 1; rw [intDot_def]; simp [latticeSetUnitHypercubeEquiv_symm_apply]
    rw [hlhs, refinedEulerianPoly_def]
    change _ = PowerSeries.coeff r ((∏ k : Fin (d + 1), G k) *
      Polynomial.coeToPowerSeries.ringHom (∑ σ : Equiv.Perm (Fin d),
        Polynomial.C (T (σ.majorIndex : ℤ)) * Polynomial.X ^ σ.descentCount))
    rw [map_sum, Finset.mul_sum, map_sum]
    have hterm_rhs : ∀ σ : Equiv.Perm (Fin d),
        PowerSeries.coeff r
          ((∏ k : Fin (d + 1), G k) *
            Polynomial.coeToPowerSeries.ringHom
              (Polynomial.C (T (σ.majorIndex : ℤ)) * Polynomial.X ^ σ.descentCount)) =
        ∑ c ∈ (Finset.univ : Finset (Fin (d + 1) → Fin (r + 1))).filter
            (fun c ↦ σ.descentCount + ∑ k : Fin (d + 1), (c k : ℕ) = r),
          (T (((σ.majorIndex + ∑ k : Fin (d + 1), (k : ℕ) * (c k : ℕ) : ℕ) : ℤ)) :
            LaurentPolynomial ℤ) := fun σ ↦ by
      have hcoe :
          Polynomial.coeToPowerSeries.ringHom
              (Polynomial.C (T (σ.majorIndex : ℤ) : LaurentPolynomial ℤ) *
                Polynomial.X ^ σ.descentCount) =
            PowerSeries.C (T (σ.majorIndex : ℤ) : LaurentPolynomial ℤ) *
              PowerSeries.X ^ σ.descentCount := by
        change ((Polynomial.C (T (σ.majorIndex : ℤ) : LaurentPolynomial ℤ) *
            Polynomial.X ^ σ.descentCount :
            Polynomial (LaurentPolynomial ℤ)) : PowerSeries (LaurentPolynomial ℤ)) = _
        rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
      rw [hcoe, mul_left_comm, PowerSeries.coeff_C_mul,
        mul_comm (∏ k : Fin (d + 1), G k), PowerSeries.coeff_X_pow_mul']
      by_cases hle : σ.descentCount ≤ r
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim,
          coeff_fin_prod_powerSeries_mk (d + 1)
            (fun k n ↦ (T ((n : ℤ) * (k : ℤ)) : LaurentPolynomial ℤ)) (r - σ.descentCount),
          Finset.mul_sum]
        refine Finset.sum_bij'
          (fun c _ ↦ fun k ↦ ⟨(c k : ℕ), lt_of_lt_of_le (c k).isLt (by omega)⟩)
          (fun c hc ↦ fun k ↦ ⟨(c k : ℕ), by
            have hsum := (Finset.mem_filter.mp hc).2
            have hck : (c k : ℕ) ≤ ∑ j : Fin (d + 1), (c j : ℕ) :=
              Finset.single_le_sum (f := fun j : Fin (d + 1) ↦ (c j : ℕ))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
            omega⟩)
          (fun c hc ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hc).2; dsimp; omega⟩)
          (fun c hc ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hc).2; dsimp; omega⟩)
          (fun _ _ ↦ funext fun _ ↦ Fin.ext rfl) (fun _ _ ↦ funext fun _ ↦ Fin.ext rfl)
          (fun c _ ↦ by
            rw [← laurentT_sum, ← LaurentPolynomial.T_add]
            congr 1; push_cast; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring)
      · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim, mul_zero]
        exact (Finset.sum_eq_zero fun c hc ↦ by have := (Finset.mem_filter.mp hc).2; omega).symm
    simp_rw [hterm_rhs]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij'
      (fun x hx ↦ fun i : Fin d ↦
        ⟨(cubeConeGarsiaStantonEquiv d (x.1, fun k ↦ (x.2 k : ℕ))).1.2 i, by
          have hle := (cubeConeGarsiaStantonEquiv d (x.1, fun k ↦ (x.2 k : ℕ))).2 i
          have hr : (cubeConeGarsiaStantonEquiv d (x.1, fun k ↦ (x.2 k : ℕ))).1.1 = r := by
            rw [cubeConeGarsiaStantonEquiv_apply_fst]
            exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
          omega⟩)
      (fun v _ ↦
        let p : {p : ℕ × (Fin d → ℕ) // ∀ i, p.2 i ≤ p.1} :=
          ⟨(r, fun i ↦ (v i : ℕ)), fun i ↦ Nat.le_of_lt_succ (v i).isLt⟩
        let sc := (cubeConeGarsiaStantonEquiv d).symm p
        ⟨sc.1, fun k ↦ ⟨sc.2 k, by
          have hr := congrArg (fun q : {p : ℕ × (Fin d → ℕ) // ∀ i, p.2 i ≤ p.1} ↦ q.1.1)
            ((cubeConeGarsiaStantonEquiv d).apply_symm_apply p)
          rw [cubeConeGarsiaStantonEquiv_apply_fst] at hr
          have hck : sc.2 k ≤ ∑ j : Fin (d + 1), sc.2 j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
          change sc.1.descentCount + ∑ j : Fin (d + 1), sc.2 j = r at hr
          omega⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun v _ ↦ by
        let p : {p : ℕ × (Fin d → ℕ) // ∀ i, p.2 i ≤ p.1} :=
          ⟨(r, fun i ↦ (v i : ℕ)), fun i ↦ Nat.le_of_lt_succ (v i).isLt⟩
        refine Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hr := congrArg (fun q : {p : ℕ × (Fin d → ℕ) // ∀ i, p.2 i ≤ p.1} ↦ q.1.1)
          ((cubeConeGarsiaStantonEquiv d).apply_symm_apply p)
        rwa [cubeConeGarsiaStantonEquiv_apply_fst] at hr)
      (fun x hx ↦ by
        have hsum := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        have hpeq : (⟨(r, fun i ↦
            (cubeConeGarsiaStantonEquiv d (x.1, fun k ↦ (x.2 k : ℕ))).1.2 i),
            fun i ↦ by
              have hle := (cubeConeGarsiaStantonEquiv d (x.1, fun k ↦ (x.2 k : ℕ))).2 i
              rw [cubeConeGarsiaStantonEquiv_apply_fst] at hle
              dsimp only; omega⟩ :
            {p : ℕ × (Fin d → ℕ) // ∀ i, p.2 i ≤ p.1}) =
            cubeConeGarsiaStantonEquiv d (x.1, fun k ↦ (x.2 k : ℕ)) :=
          Subtype.ext <| Prod.ext
            (hsum.symm.trans (cubeConeGarsiaStantonEquiv_apply_fst _ _).symm) rfl
        refine Sigma.ext (by dsimp only; rw [hpeq, Equiv.symm_apply_apply]) (heq_of_eq ?_)
        funext k; apply Fin.ext; dsimp only; rw [hpeq, Equiv.symm_apply_apply])
      (fun v _ ↦ funext fun i ↦
        let p : {p : ℕ × (Fin d → ℕ) // ∀ i, p.2 i ≤ p.1} :=
          ⟨(r, fun j ↦ (v j : ℕ)), fun j ↦ Nat.le_of_lt_succ (v j).isLt⟩
        Fin.ext <| congrFun
          (congrArg (fun q : {p : ℕ × (Fin d → ℕ) // ∀ i, p.2 i ≤ p.1} ↦ q.1.2)
            ((cubeConeGarsiaStantonEquiv d).apply_symm_apply p)) i)
      (fun x _ ↦ by
        congr 2; exact (sum_cubeConeGarsiaStantonEquiv_snd x.1 (fun k ↦ (x.2 k : ℕ))).symm)
  rw [← Fin.prod_univ_eq_prod_range
    (fun j : ℕ ↦
      (1 - PowerSeries.C (T (j : ℤ)) * PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)))
    (d + 1), hseries, ← mul_assoc, hprod_inv, one_mul]

private lemma map_eq_mul_inv_of_mul_eq {D E N : PowerSeries (LaurentPolynomial ℤ)}
    (hD : PowerSeries.constantCoeff D = 1) (hmul : D * E = N) :
    let φ := algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
    E.map φ = N.map φ * (D.map φ)⁻¹ := by
  intro φ
  have hmap : D.map φ * E.map φ = N.map φ := by rw [← map_mul, hmul]
  have hD0 : PowerSeries.constantCoeff (D.map φ) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hD, map_one]; exact one_ne_zero
  calc
    E.map φ = (D.map φ * (D.map φ)⁻¹) * E.map φ := by rw [PowerSeries.mul_inv_cancel _ hD0, one_mul]
    _ = (D.map φ * E.map φ) * (D.map φ)⁻¹ := by ring
    _ = N.map φ * (D.map φ)⁻¹ := by rw [hmap]

private lemma coe_map_eq_div_of_mul_eq {D E N : PowerSeries (LaurentPolynomial ℤ)}
    (hD : PowerSeries.constantCoeff D = 1) (hmul : D * E = N) :
    let K := FractionRing (LaurentPolynomial ℤ)
    let φ := algebraMap (LaurentPolynomial ℤ) K
    ((E.map φ : PowerSeries K) : LaurentSeries K) =
      ((N.map φ : PowerSeries K) : LaurentSeries K) /
        ((D.map φ : PowerSeries K) : LaurentSeries K) := by
  intro K φ
  have hmap : D.map φ * E.map φ = N.map φ := by rw [← map_mul, hmul]
  have hD0 : D.map φ ≠ 0 := fun h ↦ by
    have hc := congrArg PowerSeries.constantCoeff h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hD, map_one, map_zero] at hc
    exact one_ne_zero hc
  have hDl0 : ((D.map φ : PowerSeries K) : LaurentSeries K) ≠ 0 := fun h ↦
    hD0 (HahnSeries.ofPowerSeries_injective (h.trans PowerSeries.coe_zero.symm))
  rw [eq_div_iff hDl0, mul_comm, ← PowerSeries.coe_mul, hmap]

/-- Inverse-product form of the MacMahon–Carlitz identity over
`FractionRing (LaurentPolynomial ℤ)`. -/
theorem refinedEhrhartSeries_unitHypercube_ones_eq_mul_inv (d : ℕ) :
    let φ := algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
    (refinedEhrhartSeries (unitHypercube d) (onesWeight d)).map φ =
      ((refinedEulerianPoly d : PowerSeries (LaurentPolynomial ℤ)).map φ) *
        (∏ j ∈ Finset.range (d + 1),
          (1 - PowerSeries.C (φ (T (j : ℤ))) * PowerSeries.X))⁻¹ := by
  have h := map_eq_mul_inv_of_mul_eq (by simp)
    (prod_one_sub_mul_refinedEhrhartSeries_unitHypercube_ones d)
  simpa [map_prod, PowerSeries.map_C, PowerSeries.map_X] using h

/-- Laurent-series division form of the MacMahon–Carlitz identity over
`FractionRing (LaurentPolynomial ℤ)`:
$E^{(1, \dots, 1)}_{C_d}(t, q) = \tilde{A}_d(t, q) / \prod_{j = 0}^d (1 - q^j t)$. -/
theorem coe_map_refinedEhrhartSeries_unitHypercube_ones (d : ℕ) :
    let K := FractionRing (LaurentPolynomial ℤ)
    let φ := algebraMap (LaurentPolynomial ℤ) K
    (((refinedEhrhartSeries (unitHypercube d) (onesWeight d)).map φ : PowerSeries K) :
        LaurentSeries K) =
      (((refinedEulerianPoly d : PowerSeries (LaurentPolynomial ℤ)).map φ : PowerSeries K) :
          LaurentSeries K) /
        ((∏ j ∈ Finset.range (d + 1),
          (1 - PowerSeries.C (φ (T (j : ℤ))) * PowerSeries.X) : PowerSeries K) :
          LaurentSeries K) := by
  have h := coe_map_eq_div_of_mul_eq (by simp)
    (prod_one_sub_mul_refinedEhrhartSeries_unitHypercube_ones d)
  simpa [map_prod, PowerSeries.map_C, PowerSeries.map_X] using h

/-- Specializing the MacMahon–Carlitz identity at $q = 1$ via `evalOneLaurent` recovers the
classical Eulerian generating-series identity for $C_d$. -/
theorem map_evalOneLaurent_symm_cube_formula (d : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℤ) ^ (d + 1) *
        (refinedEhrhartSeries (unitHypercube d) (onesWeight d)).map evalOneLaurent =
      (eulerianPoly d : PowerSeries ℤ) := by
  have h := congrArg (PowerSeries.map evalOneLaurent)
    (prod_one_sub_mul_refinedEhrhartSeries_unitHypercube_ones d)
  rw [map_mul, map_prod] at h
  have hprod :
      (∏ j ∈ Finset.range (d + 1),
        (1 - PowerSeries.C (T (j : ℤ)) * PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)).map
          evalOneLaurent) = (1 - PowerSeries.X : PowerSeries ℤ) ^ (d + 1) := by
    have hterm : ∀ j ∈ Finset.range (d + 1),
        (1 - PowerSeries.C (T (j : ℤ)) * PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)).map
          evalOneLaurent = (1 - PowerSeries.X : PowerSeries ℤ) := fun _ _ ↦ by
      simp [PowerSeries.map_C, PowerSeries.map_X]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  have hrhs :
      ((refinedEulerianPoly d : PowerSeries (LaurentPolynomial ℤ))).map evalOneLaurent =
        (eulerianPoly d : PowerSeries ℤ) := by
    ext n : 1
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe,
      ← Polynomial.coeff_map, map_evalOneLaurent_refinedEulerianPoly]
  rw [hprod, hrhs] at h; exact h

end GarsiaStantonAndMacMahonCarlitz

/-! ### 3. Proposition 2.3 and Corollary 2.4 ($d = 2$, Unit Square) -/

section UnitSquareRefined

private noncomputable def onesSeries : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun _ ↦ 1

private noncomputable def qIntSeries (a : ℤ) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun r ↦ QAnalogue.qInt (T a) (r + 1)

private lemma one_sub_X_mul_onesSeries : (1 - PowerSeries.X) * onesSeries = 1 := by
  ext n : 1
  cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp [onesSeries]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero n h).elim]
    simp [onesSeries]

private lemma one_sub_C_T_mul_qIntSeries (a : ℤ) :
    (1 - PowerSeries.C (T a) * PowerSeries.X) * qIntSeries a = onesSeries := by
  ext n : 1
  cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp [qIntSeries, onesSeries]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
    simp only [qIntSeries, onesSeries, PowerSeries.coeff_mk]
    rw [QAnalogue.qInt_succ']; ring

/-- One-dimensional $q$-integer generating-series identity:
$(1 - X)(1 - q^a X) \sum_{r = 0}^\infty [r + 1]_{q^a} X^r = 1$. -/
theorem one_sub_mul_one_sub_mul_qInt_series (a : ℤ) :
    (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) *
        (1 - PowerSeries.C (T a) * PowerSeries.X) *
        PowerSeries.mk (fun r ↦ QAnalogue.qInt (T a) (r + 1)) = 1 := by
  change (1 - PowerSeries.X) * (1 - PowerSeries.C (T a) * PowerSeries.X) * qIntSeries a = 1
  rw [mul_assoc, one_sub_C_T_mul_qIntSeries a, one_sub_X_mul_onesSeries]

private lemma unitSquare_series_eq (a b : ℤ) :
    refinedEhrhartSeries (unitHypercube 2) ![a, b] =
      PowerSeries.mk fun r ↦
        (QAnalogue.qInt (T a) (r + 1) * QAnalogue.qInt (T b) (r + 1) : LaurentPolynomial ℤ) := by
  rw [refinedEhrhartSeries_unitHypercube]; ext r : 1; simp [Fin.prod_univ_two]

private lemma one_sub_ab_mul_unitSquare_series (a b : ℤ) :
    (1 - PowerSeries.C (T (a + b)) * PowerSeries.X) *
        refinedEhrhartSeries (unitHypercube 2) ![a, b] =
      onesSeries + PowerSeries.C (T a) * PowerSeries.X * qIntSeries a +
        PowerSeries.C (T b) * PowerSeries.X * qIntSeries b := by
  rw [unitSquare_series_eq]; ext n : 1
  cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp [onesSeries, qIntSeries]
  | succ n =>
    simp only [sub_mul, one_mul, map_sub, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, onesSeries, qIntSeries, PowerSeries.coeff_mk]
    rw [QAnalogue.qInt_succ' (T a), QAnalogue.qInt_succ' (T b), LaurentPolynomial.T_add]; ring

/-- Cleared-denominator refined Ehrhart series of the unit square $C_2$ for arbitrary integer
weights $(a, b)$:
$(1 - t)(1 - q^a t)(1 - q^b t)(1 - q^{a + b} t) E^{(a, b)}_{C_2}(t, q) = 1 - q^{a + b} t^2$. -/
theorem refinedEhrhartSeries_unitSquare_mul_denom (a b : ℤ) :
    (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) *
        (1 - PowerSeries.C (T a) * PowerSeries.X) *
        (1 - PowerSeries.C (T b) * PowerSeries.X) *
        (1 - PowerSeries.C (T (a + b)) * PowerSeries.X) *
        refinedEhrhartSeries (unitHypercube 2) ![a, b] =
      1 - PowerSeries.C (T (a + b)) * PowerSeries.X ^ 2 := by
  let fx : PowerSeries (LaurentPolynomial ℤ) := 1 - PowerSeries.X
  let fa : PowerSeries (LaurentPolynomial ℤ) := 1 - PowerSeries.C (T a) * PowerSeries.X
  let fb : PowerSeries (LaurentPolynomial ℤ) := 1 - PowerSeries.C (T b) * PowerSeries.X
  have h1 : fx * onesSeries = 1 := one_sub_X_mul_onesSeries
  have ha : fx * fa * qIntSeries a = 1 := one_sub_mul_one_sub_mul_qInt_series a
  have hb : fx * fb * qIntSeries b = 1 := one_sub_mul_one_sub_mul_qInt_series b
  have hstep := congrArg ((fx * fa * fb) * ·) (one_sub_ab_mul_unitSquare_series a b)
  change fx * fa * fb * (1 - PowerSeries.C (T (a + b)) * PowerSeries.X) *
      refinedEhrhartSeries (unitHypercube 2) ![a, b] = _
  rw [mul_assoc, hstep, mul_add, mul_add]
  have ht1 : fx * fa * fb * onesSeries = fa * fb := by linear_combination fa * fb * h1
  have ht2 : fx * fa * fb * (PowerSeries.C (T a) * PowerSeries.X * qIntSeries a) =
      PowerSeries.C (T a) * PowerSeries.X * fb := by
    linear_combination PowerSeries.C (T a) * PowerSeries.X * fb * ha
  have ht3 : fx * fa * fb * (PowerSeries.C (T b) * PowerSeries.X * qIntSeries b) =
      PowerSeries.C (T b) * PowerSeries.X * fa := by
    linear_combination PowerSeries.C (T b) * PowerSeries.X * fa * hb
  rw [ht1, ht2, ht3, LaurentPolynomial.T_add, map_mul]; dsimp only [fa, fb]; ring

/-- Inverse-denominator refined Ehrhart series of $C_2$ over `FractionRing (LaurentPolynomial ℤ)`.
-/
theorem refinedEhrhartSeries_unitSquare_eq_mul_inv (a b : ℤ) :
    let φ := algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
    (refinedEhrhartSeries (unitHypercube 2) ![a, b]).map φ =
      (1 - PowerSeries.C (φ (T (a + b))) * PowerSeries.X ^ 2) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (φ (T a)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T b)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + b))) * PowerSeries.X))⁻¹ := by
  have h := map_eq_mul_inv_of_mul_eq (by simp) (refinedEhrhartSeries_unitSquare_mul_denom a b)
  simpa [PowerSeries.map_C, PowerSeries.map_X] using h

/-- Laurent-series division formula for the refined Ehrhart series of $C_2$ over
`FractionRing (LaurentPolynomial ℤ)`. -/
theorem coe_refinedEhrhartSeries_unitSquare_div (a b : ℤ) :
    let K := FractionRing (LaurentPolynomial ℤ)
    let φ := algebraMap (LaurentPolynomial ℤ) K
    (((refinedEhrhartSeries (unitHypercube 2) ![a, b]).map φ : PowerSeries K) :
        LaurentSeries K) =
      (((1 - PowerSeries.C (φ (T (a + b))) * PowerSeries.X ^ 2 : PowerSeries K) :
          LaurentSeries K)) /
        ((((1 - PowerSeries.X) * (1 - PowerSeries.C (φ (T a)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T b)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + b))) * PowerSeries.X) : PowerSeries K) :
          LaurentSeries K)) := by
  have h := coe_map_eq_div_of_mul_eq (by simp) (refinedEhrhartSeries_unitSquare_mul_denom a b)
  simpa [PowerSeries.map_C, PowerSeries.map_X] using h

/-- The symmetric $(1, 1)$ cancellation for the unit square $C_2$:
$(1 - t)(1 - q t)(1 - q^2 t) E^{(1, 1)}_{C_2}(t, q) = 1 + q t$. -/
theorem refinedEhrhartSeries_unitSquare_ones_mul_denom :
    (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) *
        (1 - PowerSeries.C (T 1) * PowerSeries.X) *
        (1 - PowerSeries.C (T 2) * PowerSeries.X) *
        refinedEhrhartSeries (unitHypercube 2) ![1, 1] =
      1 + PowerSeries.C (T 1) * PowerSeries.X := by
  have h := refinedEhrhartSeries_unitSquare_mul_denom 1 1
  rw [show (1 + 1 : ℤ) = 2 by norm_num] at h
  have hT2 : (T 2 : LaurentPolynomial ℤ) = T 1 * T 1 := by
    rw [← LaurentPolynomial.T_add]; norm_num
  refine (isUnit_one_sub_C_mul_X (T 1)).mul_left_cancel ?_
  calc
    _ = (1 - PowerSeries.X) * (1 - PowerSeries.C (T 1) * PowerSeries.X) *
          (1 - PowerSeries.C (T 1) * PowerSeries.X) * (1 - PowerSeries.C (T 2) * PowerSeries.X) *
          refinedEhrhartSeries (unitHypercube 2) ![1, 1] := by ring
    _ = 1 - PowerSeries.C (T 2) * PowerSeries.X ^ 2 := h
    _ = (1 - PowerSeries.C (T 1) * PowerSeries.X) *
          (1 + PowerSeries.C (T 1) * PowerSeries.X) := by rw [hT2, map_mul]; ring

/-- Laurent-series division form of the $(1, 1)$ specialization for $C_2$. -/
theorem coe_refinedEhrhartSeries_unitSquare_ones_div :
    let K := FractionRing (LaurentPolynomial ℤ)
    let φ := algebraMap (LaurentPolynomial ℤ) K
    (((refinedEhrhartSeries (unitHypercube 2) ![1, 1]).map φ : PowerSeries K) :
        LaurentSeries K) =
      (((1 + PowerSeries.C (φ (T 1)) * PowerSeries.X : PowerSeries K) : LaurentSeries K)) /
        ((((1 - PowerSeries.X) * (1 - PowerSeries.C (φ (T 1)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T 2)) * PowerSeries.X) : PowerSeries K) : LaurentSeries K)) := by
  have h := coe_map_eq_div_of_mul_eq (by simp) refinedEhrhartSeries_unitSquare_ones_mul_denom
  simpa [PowerSeries.map_C, PowerSeries.map_X] using h

/-- Two-term $q$-integer generating-series identity (cleared-denominator form): for arbitrary
integers $a, b$, $(1 - t)(1 - q^a t)(1 - q^b t)(1 - q^{a + b} t)
  \sum_{r = 0}^\infty [r + 1]_{q^a} [r + 1]_{q^b} t^r = 1 - q^{a + b} t^2$. -/
theorem cor_two_terms_qInt_series_mul (a b : ℤ) :
    (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) *
        (1 - PowerSeries.C (T a) * PowerSeries.X) *
        (1 - PowerSeries.C (T b) * PowerSeries.X) *
        (1 - PowerSeries.C (T (a + b)) * PowerSeries.X) *
        PowerSeries.mk (fun r ↦
          (QAnalogue.qInt (T a) (r + 1) * QAnalogue.qInt (T b) (r + 1) : LaurentPolynomial ℤ)) =
      1 - PowerSeries.C (T (a + b)) * PowerSeries.X ^ 2 := by
  rw [← unitSquare_series_eq a b]; exact refinedEhrhartSeries_unitSquare_mul_denom a b

/-- Two-term $q$-integer generating-series identity (inverse-denominator form over
`FractionRing (LaurentPolynomial ℤ)`). -/
theorem cor_two_terms_qInt_series_eq_mul_inv (a b : ℤ) :
    let φ := algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
    (PowerSeries.mk fun r ↦
        (QAnalogue.qInt (T a) (r + 1) * QAnalogue.qInt (T b) (r + 1) :
          LaurentPolynomial ℤ)).map φ =
      (1 - PowerSeries.C (φ (T (a + b))) * PowerSeries.X ^ 2) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (φ (T a)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T b)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + b))) * PowerSeries.X))⁻¹ := by
  rw [← unitSquare_series_eq a b]; exact refinedEhrhartSeries_unitSquare_eq_mul_inv a b

/-- Two-term $q$-integer generating-series identity (Laurent-series division form over
`FractionRing (LaurentPolynomial ℤ)`). -/
theorem cor_two_terms_qInt_series (a b : ℤ) :
    let K := FractionRing (LaurentPolynomial ℤ)
    let φ := algebraMap (LaurentPolynomial ℤ) K
    (((PowerSeries.mk fun r ↦
        (QAnalogue.qInt (T a) (r + 1) * QAnalogue.qInt (T b) (r + 1) :
          LaurentPolynomial ℤ)).map φ : PowerSeries K) : LaurentSeries K) =
      (((1 - PowerSeries.C (φ (T (a + b))) * PowerSeries.X ^ 2 : PowerSeries K) :
          LaurentSeries K)) /
        ((((1 - PowerSeries.X) * (1 - PowerSeries.C (φ (T a)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T b)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + b))) * PowerSeries.X) : PowerSeries K) :
          LaurentSeries K)) := by
  rw [← unitSquare_series_eq a b]; exact coe_refinedEhrhartSeries_unitSquare_div a b

end UnitSquareRefined

/-! ### 4. Proposition 2.5 and Corollary 2.6 ($d = 3$, Unit Cube) -/

section UnitCubeRefined

/-- The numerator polynomial $N^{(a, b, c)}_{C_3}(t, q)$ in the rational refined Ehrhart series
of the unit cube $C_3$ with integer weights $(a, b, c)$. -/
noncomputable def cubeThreeNumerator (a b c : ℤ) : PowerSeries (LaurentPolynomial ℤ) :=
  1
  - PowerSeries.C (3 * T (a + b + c) + T (2 * a + b + c) + T (a + 2 * b + c) + T (a + b + 2 * c) +
      T (a + b) + T (a + c) + T (b + c)) * PowerSeries.X ^ 2
  + PowerSeries.C (2 * T (a + b + c) + 2 * T (2 * a + b + c) + 2 * T (a + 2 * b + c) +
      2 * T (a + b + 2 * c) + 2 * T (2 * a + 2 * b + c) + 2 * T (2 * a + b + 2 * c) +
      2 * T (a + 2 * b + 2 * c) + 2 * T (2 * (a + b + c))) * PowerSeries.X ^ 3
  - PowerSeries.C (T (2 * a + 2 * b + c) + T (2 * a + b + 2 * c) + T (a + 2 * b + 2 * c) +
      3 * T (2 * (a + b + c)) + T (3 * a + 2 * b + 2 * c) + T (2 * a + 3 * b + 2 * c) +
      T (2 * a + 2 * b + 3 * c)) * PowerSeries.X ^ 4
  + PowerSeries.C (T (3 * (a + b + c))) * PowerSeries.X ^ 6

/-- Definitional unfolding of `cubeThreeNumerator`. -/
theorem cubeThreeNumerator_def (a b c : ℤ) :
    cubeThreeNumerator a b c =
      1
      - PowerSeries.C (3 * T (a + b + c) + T (2 * a + b + c) + T (a + 2 * b + c) +
          T (a + b + 2 * c) + T (a + b) + T (a + c) + T (b + c)) * PowerSeries.X ^ 2
      + PowerSeries.C (2 * T (a + b + c) + 2 * T (2 * a + b + c) + 2 * T (a + 2 * b + c) +
          2 * T (a + b + 2 * c) + 2 * T (2 * a + 2 * b + c) + 2 * T (2 * a + b + 2 * c) +
          2 * T (a + 2 * b + 2 * c) + 2 * T (2 * (a + b + c))) * PowerSeries.X ^ 3
      - PowerSeries.C (T (2 * a + 2 * b + c) + T (2 * a + b + 2 * c) + T (a + 2 * b + 2 * c) +
          3 * T (2 * (a + b + c)) + T (3 * a + 2 * b + 2 * c) + T (2 * a + 3 * b + 2 * c) +
          T (2 * a + 2 * b + 3 * c)) * PowerSeries.X ^ 4
      + PowerSeries.C (T (3 * (a + b + c))) * PowerSeries.X ^ 6 := by rfl

private lemma unitCube_series_eq (a b c : ℤ) :
    refinedEhrhartSeries (unitHypercube 3) ![a, b, c] =
      PowerSeries.mk fun r ↦
        (QAnalogue.qInt (T a) (r + 1) * QAnalogue.qInt (T b) (r + 1) *
          QAnalogue.qInt (T c) (r + 1) : LaurentPolynomial ℤ) := by
  rw [refinedEhrhartSeries_unitHypercube]; ext r : 1; simp [Fin.prod_univ_three, mul_assoc]

private lemma one_sub_abc_mul_unitCube_series (a b c : ℤ) :
    (1 - PowerSeries.C (T (a + b + c)) * PowerSeries.X) *
        refinedEhrhartSeries (unitHypercube 3) ![a, b, c] =
      onesSeries
        + PowerSeries.C (T a) * PowerSeries.X * qIntSeries a
        + PowerSeries.C (T b) * PowerSeries.X * qIntSeries b
        + PowerSeries.C (T c) * PowerSeries.X * qIntSeries c
        + PowerSeries.C (T (a + b)) * PowerSeries.X *
            refinedEhrhartSeries (unitHypercube 2) ![a, b]
        + PowerSeries.C (T (a + c)) * PowerSeries.X *
            refinedEhrhartSeries (unitHypercube 2) ![a, c]
        + PowerSeries.C (T (b + c)) * PowerSeries.X *
            refinedEhrhartSeries (unitHypercube 2) ![b, c] := by
  rw [unitCube_series_eq, unitSquare_series_eq a b, unitSquare_series_eq a c,
    unitSquare_series_eq b c]
  ext n : 1
  cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp [onesSeries, qIntSeries]
  | succ n =>
    simp only [sub_mul, one_mul, map_sub, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, onesSeries, qIntSeries, PowerSeries.coeff_mk]
    rw [QAnalogue.qInt_succ' (T a), QAnalogue.qInt_succ' (T b), QAnalogue.qInt_succ' (T c)]
    simp only [LaurentPolynomial.T_add]
    ring

private lemma laurentT_lincomb (a b c : ℤ) :
    (T (2 * a + b + c) : LaurentPolynomial ℤ) = T a ^ 2 * T b * T c ∧
      (T (a + 2 * b + c) : LaurentPolynomial ℤ) = T a * T b ^ 2 * T c ∧
      (T (a + b + 2 * c) : LaurentPolynomial ℤ) = T a * T b * T c ^ 2 ∧
      (T (2 * a + 2 * b + c) : LaurentPolynomial ℤ) = T a ^ 2 * T b ^ 2 * T c ∧
      (T (2 * a + b + 2 * c) : LaurentPolynomial ℤ) = T a ^ 2 * T b * T c ^ 2 ∧
      (T (a + 2 * b + 2 * c) : LaurentPolynomial ℤ) = T a * T b ^ 2 * T c ^ 2 ∧
      (T (2 * (a + b + c)) : LaurentPolynomial ℤ) = T a ^ 2 * T b ^ 2 * T c ^ 2 ∧
      (T (3 * a + 2 * b + 2 * c) : LaurentPolynomial ℤ) = T a ^ 3 * T b ^ 2 * T c ^ 2 ∧
      (T (2 * a + 3 * b + 2 * c) : LaurentPolynomial ℤ) = T a ^ 2 * T b ^ 3 * T c ^ 2 ∧
      (T (2 * a + 2 * b + 3 * c) : LaurentPolynomial ℤ) = T a ^ 2 * T b ^ 2 * T c ^ 3 ∧
      (T (3 * (a + b + c)) : LaurentPolynomial ℤ) = T a ^ 3 * T b ^ 3 * T c ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [pow_succ, pow_zero, one_mul, ← LaurentPolynomial.T_add]; congr 1; ring

/-- Cleared-denominator refined Ehrhart series of the unit cube $C_3$ for arbitrary integer
weights $(a, b, c)$:
$(1 - t)(1 - q^a t)(1 - q^b t)(1 - q^c t)(1 - q^{a + b} t)(1 - q^{a + c} t)(1 - q^{b + c} t)
  (1 - q^{a + b + c} t) E^{(a, b, c)}_{C_3}(t, q) = N^{(a, b, c)}_{C_3}(t, q)$. -/
theorem refinedEhrhartSeries_unitCube_mul_denom (a b c : ℤ) :
    (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) *
        (1 - PowerSeries.C (T a) * PowerSeries.X) *
        (1 - PowerSeries.C (T b) * PowerSeries.X) *
        (1 - PowerSeries.C (T c) * PowerSeries.X) *
        (1 - PowerSeries.C (T (a + b)) * PowerSeries.X) *
        (1 - PowerSeries.C (T (a + c)) * PowerSeries.X) *
        (1 - PowerSeries.C (T (b + c)) * PowerSeries.X) *
        (1 - PowerSeries.C (T (a + b + c)) * PowerSeries.X) *
        refinedEhrhartSeries (unitHypercube 3) ![a, b, c] =
      cubeThreeNumerator a b c := by
  let fx : PowerSeries (LaurentPolynomial ℤ) := 1 - PowerSeries.X
  let fa : PowerSeries (LaurentPolynomial ℤ) := 1 - PowerSeries.C (T a) * PowerSeries.X
  let fb : PowerSeries (LaurentPolynomial ℤ) := 1 - PowerSeries.C (T b) * PowerSeries.X
  let fc : PowerSeries (LaurentPolynomial ℤ) := 1 - PowerSeries.C (T c) * PowerSeries.X
  let fab : PowerSeries (LaurentPolynomial ℤ) := 1 - PowerSeries.C (T (a + b)) * PowerSeries.X
  let fac : PowerSeries (LaurentPolynomial ℤ) := 1 - PowerSeries.C (T (a + c)) * PowerSeries.X
  let fbc : PowerSeries (LaurentPolynomial ℤ) := 1 - PowerSeries.C (T (b + c)) * PowerSeries.X
  let D7 : PowerSeries (LaurentPolynomial ℤ) := fx * fa * fb * fc * fab * fac * fbc
  have h1 : fx * onesSeries = 1 := one_sub_X_mul_onesSeries
  have ha : fx * fa * qIntSeries a = 1 := one_sub_mul_one_sub_mul_qInt_series a
  have hb : fx * fb * qIntSeries b = 1 := one_sub_mul_one_sub_mul_qInt_series b
  have hc : fx * fc * qIntSeries c = 1 := one_sub_mul_one_sub_mul_qInt_series c
  have hab : fx * fa * fb * fab * refinedEhrhartSeries (unitHypercube 2) ![a, b] =
      1 - PowerSeries.C (T (a + b)) * PowerSeries.X ^ 2 :=
    refinedEhrhartSeries_unitSquare_mul_denom a b
  have hac : fx * fa * fc * fac * refinedEhrhartSeries (unitHypercube 2) ![a, c] =
      1 - PowerSeries.C (T (a + c)) * PowerSeries.X ^ 2 :=
    refinedEhrhartSeries_unitSquare_mul_denom a c
  have hbc : fx * fb * fc * fbc * refinedEhrhartSeries (unitHypercube 2) ![b, c] =
      1 - PowerSeries.C (T (b + c)) * PowerSeries.X ^ 2 :=
    refinedEhrhartSeries_unitSquare_mul_denom b c
  have hstep := congrArg (D7 * ·) (one_sub_abc_mul_unitCube_series a b c)
  change D7 * (1 - PowerSeries.C (T (a + b + c)) * PowerSeries.X) *
      refinedEhrhartSeries (unitHypercube 3) ![a, b, c] = _
  rw [mul_assoc, hstep]; simp only [mul_add]
  have ht0 : D7 * onesSeries = fa * fb * fc * fab * fac * fbc := by
    dsimp only [D7]; linear_combination fa * fb * fc * fab * fac * fbc * h1
  have hta : D7 * (PowerSeries.C (T a) * PowerSeries.X * qIntSeries a) =
      PowerSeries.C (T a) * PowerSeries.X * (fb * fc * fab * fac * fbc) := by
    dsimp only [D7]; linear_combination
      PowerSeries.C (T a) * PowerSeries.X * fb * fc * fab * fac * fbc * ha
  have htb : D7 * (PowerSeries.C (T b) * PowerSeries.X * qIntSeries b) =
      PowerSeries.C (T b) * PowerSeries.X * (fa * fc * fab * fac * fbc) := by
    dsimp only [D7]; linear_combination
      PowerSeries.C (T b) * PowerSeries.X * fa * fc * fab * fac * fbc * hb
  have htc : D7 * (PowerSeries.C (T c) * PowerSeries.X * qIntSeries c) =
      PowerSeries.C (T c) * PowerSeries.X * (fa * fb * fab * fac * fbc) := by
    dsimp only [D7]; linear_combination
      PowerSeries.C (T c) * PowerSeries.X * fa * fb * fab * fac * fbc * hc
  have htab : D7 * (PowerSeries.C (T (a + b)) * PowerSeries.X *
        refinedEhrhartSeries (unitHypercube 2) ![a, b]) =
      PowerSeries.C (T (a + b)) * PowerSeries.X * (fc * fac * fbc) *
        (1 - PowerSeries.C (T (a + b)) * PowerSeries.X ^ 2) := by
    dsimp only [D7]
    linear_combination PowerSeries.C (T (a + b)) * PowerSeries.X * fc * fac * fbc * hab
  have htac : D7 * (PowerSeries.C (T (a + c)) * PowerSeries.X *
        refinedEhrhartSeries (unitHypercube 2) ![a, c]) =
      PowerSeries.C (T (a + c)) * PowerSeries.X * (fb * fab * fbc) *
        (1 - PowerSeries.C (T (a + c)) * PowerSeries.X ^ 2) := by
    dsimp only [D7]
    linear_combination PowerSeries.C (T (a + c)) * PowerSeries.X * fb * fab * fbc * hac
  have htbc : D7 * (PowerSeries.C (T (b + c)) * PowerSeries.X *
        refinedEhrhartSeries (unitHypercube 2) ![b, c]) =
      PowerSeries.C (T (b + c)) * PowerSeries.X * (fa * fab * fac) *
        (1 - PowerSeries.C (T (b + c)) * PowerSeries.X ^ 2) := by
    dsimp only [D7]
    linear_combination PowerSeries.C (T (b + c)) * PowerSeries.X * fa * fab * fac * hbc
  rw [ht0, hta, htb, htc, htab, htac, htbc, cubeThreeNumerator_def]
  dsimp only [fa, fb, fc, fab, fac, fbc]
  rcases laurentT_lincomb a b c with
    ⟨h211, h121, h112, h221, h212, h122, h222, h322, h232, h223, h333⟩
  rw [h211, h121, h112, h221, h212, h122, h222, h322, h232, h223, h333]
  simp only [LaurentPolynomial.T_add, map_add, map_mul, map_pow, map_ofNat]; ring

/-- Inverse-denominator refined Ehrhart series of $C_3$ over `FractionRing (LaurentPolynomial ℤ)`.
-/
theorem refinedEhrhartSeries_unitCube_eq_mul_inv (a b c : ℤ) :
    let φ := algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
    (refinedEhrhartSeries (unitHypercube 3) ![a, b, c]).map φ =
      (cubeThreeNumerator a b c).map φ *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (φ (T a)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T b)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T c)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + b))) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + c))) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (b + c))) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + b + c))) * PowerSeries.X))⁻¹ := by
  have h := map_eq_mul_inv_of_mul_eq (by simp) (refinedEhrhartSeries_unitCube_mul_denom a b c)
  simpa [PowerSeries.map_C, PowerSeries.map_X] using h

/-- Laurent-series division formula for the refined Ehrhart series of $C_3$ over
`FractionRing (LaurentPolynomial ℤ)`. -/
theorem coe_refinedEhrhartSeries_unitCube_div (a b c : ℤ) :
    let K := FractionRing (LaurentPolynomial ℤ)
    let φ := algebraMap (LaurentPolynomial ℤ) K
    (((refinedEhrhartSeries (unitHypercube 3) ![a, b, c]).map φ : PowerSeries K) :
        LaurentSeries K) =
      (((cubeThreeNumerator a b c).map φ : PowerSeries K) : LaurentSeries K) /
        ((((1 - PowerSeries.X) * (1 - PowerSeries.C (φ (T a)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T b)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T c)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + b))) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + c))) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (b + c))) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + b + c))) * PowerSeries.X) : PowerSeries K) :
          LaurentSeries K)) := by
  have h := coe_map_eq_div_of_mul_eq (by simp) (refinedEhrhartSeries_unitCube_mul_denom a b c)
  simpa [PowerSeries.map_C, PowerSeries.map_X] using h

/-- Three-term $q$-integer generating-series identity for weights $(a, 1, 1)$ (cleared-denominator
form): for every integer $a$,
$(1 - t)(1 - q t)(1 - q^2 t)(1 - q^a t)(1 - q^{a + 1} t)(1 - q^{a + 2} t)
  \sum_{r = 0}^\infty [r + 1]_{q^a} [r + 1]_q^2 \, t^r
= 1 + q(q^a + 1) t - 2(q^2 + q + 1) q^{a + 1} t^2 + (q^a + 1) q^{a + 3} t^3 + q^{2 a + 4} t^4$. -/
theorem cor_three_terms_qInt_series_mul (a : ℤ) :
    (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) *
        (1 - PowerSeries.C (T 1) * PowerSeries.X) *
        (1 - PowerSeries.C (T 2) * PowerSeries.X) *
        (1 - PowerSeries.C (T a) * PowerSeries.X) *
        (1 - PowerSeries.C (T (a + 1)) * PowerSeries.X) *
        (1 - PowerSeries.C (T (a + 2)) * PowerSeries.X) *
        PowerSeries.mk (fun r ↦
          (QAnalogue.qInt (T a) (r + 1) * QAnalogue.qInt (T 1) (r + 1) ^ 2 :
            LaurentPolynomial ℤ)) =
      1 + PowerSeries.C (T 1 * (T a + 1)) * PowerSeries.X
        - PowerSeries.C (2 * (T 2 + T 1 + 1) * T (a + 1)) * PowerSeries.X ^ 2
        + PowerSeries.C ((T a + 1) * T (a + 3)) * PowerSeries.X ^ 3
        + PowerSeries.C (T (2 * a + 4)) * PowerSeries.X ^ 4 := by
  have hser :
      PowerSeries.mk (fun r ↦
          (QAnalogue.qInt (T a) (r + 1) * QAnalogue.qInt (T 1) (r + 1) ^ 2 :
            LaurentPolynomial ℤ)) =
        refinedEhrhartSeries (unitHypercube 3) ![a, 1, 1] := by
    rw [unitCube_series_eq]; ext r : 1; simp [sq, mul_assoc]
  rw [hser]
  have hu := (isUnit_one_sub_C_mul_X (T 1)).mul (isUnit_one_sub_C_mul_X (T (a + 1)))
  refine hu.mul_left_cancel ?_
  have hprop := refinedEhrhartSeries_unitCube_mul_denom a 1 1
  have hlhs :
      (1 - PowerSeries.C (T 1) * PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) *
          (1 - PowerSeries.C (T (a + 1)) * PowerSeries.X) *
          ((1 - PowerSeries.X) * (1 - PowerSeries.C (T 1) * PowerSeries.X) *
            (1 - PowerSeries.C (T 2) * PowerSeries.X) *
            (1 - PowerSeries.C (T a) * PowerSeries.X) *
            (1 - PowerSeries.C (T (a + 1)) * PowerSeries.X) *
            (1 - PowerSeries.C (T (a + 2)) * PowerSeries.X) *
            refinedEhrhartSeries (unitHypercube 3) ![a, 1, 1]) =
        cubeThreeNumerator a 1 1 := by
    rw [show (1 + 1 : ℤ) = 2 by norm_num, show a + 1 + 1 = a + 2 by ring] at hprop
    linear_combination hprop
  rw [hlhs, cubeThreeNumerator_def]
  rcases laurentT_lincomb a 1 1 with
    ⟨h211, h121, h112, h221, h212, h122, h222, h322, h232, h223, h333⟩
  rw [h211, h121, h112, h221, h212, h122, h222, h322, h232, h223, h333]
  have hT2 : (T 2 : LaurentPolynomial ℤ) = T 1 ^ 2 := by rw [laurentT_pow_nat]; norm_num
  have hTa3 : (T (a + 3) : LaurentPolynomial ℤ) = T a * T 1 ^ 3 := by
    rw [laurentT_pow_nat, ← LaurentPolynomial.T_add]; congr 1
  have hT2a4 : (T (2 * a + 4) : LaurentPolynomial ℤ) = T a ^ 2 * T 1 ^ 4 := by
    rw [laurentT_pow_nat, laurentT_pow_nat, ← LaurentPolynomial.T_add]; congr 1
  rw [hT2, hTa3, hT2a4]
  simp only [LaurentPolynomial.T_add, map_add, map_mul, map_pow, map_one, map_ofNat]; ring

/-- Three-term $q$-integer generating-series identity for weights $(a, 1, 1)$
(inverse-denominator form over `FractionRing (LaurentPolynomial ℤ)`). -/
theorem cor_three_terms_qInt_series_eq_mul_inv (a : ℤ) :
    let φ := algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
    (PowerSeries.mk fun r ↦
        (QAnalogue.qInt (T a) (r + 1) * QAnalogue.qInt (T 1) (r + 1) ^ 2 :
          LaurentPolynomial ℤ)).map φ =
      (1 + PowerSeries.C (φ (T 1 * (T a + 1))) * PowerSeries.X
        - PowerSeries.C (φ (2 * (T 2 + T 1 + 1) * T (a + 1))) * PowerSeries.X ^ 2
        + PowerSeries.C (φ ((T a + 1) * T (a + 3))) * PowerSeries.X ^ 3
        + PowerSeries.C (φ (T (2 * a + 4))) * PowerSeries.X ^ 4) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (φ (T 1)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T 2)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T a)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + 1))) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + 2))) * PowerSeries.X))⁻¹ := by
  have h := map_eq_mul_inv_of_mul_eq (by simp) (cor_three_terms_qInt_series_mul a)
  simpa [PowerSeries.map_C, PowerSeries.map_X] using h

/-- Three-term $q$-integer generating-series identity for weights $(a, 1, 1)$
(Laurent-series division form over `FractionRing (LaurentPolynomial ℤ)`). -/
theorem cor_three_terms_qInt_series (a : ℤ) :
    let K := FractionRing (LaurentPolynomial ℤ)
    let φ := algebraMap (LaurentPolynomial ℤ) K
    (((PowerSeries.mk fun r ↦
        (QAnalogue.qInt (T a) (r + 1) * QAnalogue.qInt (T 1) (r + 1) ^ 2 :
          LaurentPolynomial ℤ)).map φ : PowerSeries K) : LaurentSeries K) =
      (((1 + PowerSeries.C (φ (T 1 * (T a + 1))) * PowerSeries.X
        - PowerSeries.C (φ (2 * (T 2 + T 1 + 1) * T (a + 1))) * PowerSeries.X ^ 2
        + PowerSeries.C (φ ((T a + 1) * T (a + 3))) * PowerSeries.X ^ 3
        + PowerSeries.C (φ (T (2 * a + 4))) * PowerSeries.X ^ 4 : PowerSeries K) :
          LaurentSeries K)) /
        ((((1 - PowerSeries.X) * (1 - PowerSeries.C (φ (T 1)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T 2)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T a)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + 1))) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T (a + 2))) * PowerSeries.X) : PowerSeries K) :
          LaurentSeries K)) := by
  have h := coe_map_eq_div_of_mul_eq (by simp) (cor_three_terms_qInt_series_mul a)
  simpa [PowerSeries.map_C, PowerSeries.map_X] using h

/-- Specialization of the refined Ehrhart series of $C_3$ at symmetric weights $(1, 1, 1)$:
$(1 - t)(1 - q t)(1 - q^2 t)(1 - q^3 t) E^{(1, 1, 1)}_{C_3}(t, q) =
  1 + 2 q (1 + q) t + q^3 t^2$. -/
theorem refinedEhrhartSeries_unitCube_ones_mul_denom :
    (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) *
        (1 - PowerSeries.C (T 1) * PowerSeries.X) *
        (1 - PowerSeries.C (T 2) * PowerSeries.X) *
        (1 - PowerSeries.C (T 3) * PowerSeries.X) *
        refinedEhrhartSeries (unitHypercube 3) ![1, 1, 1] =
      1 + PowerSeries.C (2 * T 1 * (1 + T 1)) * PowerSeries.X +
        PowerSeries.C (T 3) * PowerSeries.X ^ 2 := by
  have hcor := cor_three_terms_qInt_series_mul 1
  have hser :
      PowerSeries.mk (fun r ↦
          (QAnalogue.qInt (T 1) (r + 1) * QAnalogue.qInt (T 1) (r + 1) ^ 2 :
            LaurentPolynomial ℤ)) =
        refinedEhrhartSeries (unitHypercube 3) ![1, 1, 1] := by
    rw [unitCube_series_eq]; ext r : 1; simp [sq, mul_assoc]
  rw [hser, show (1 + 1 : ℤ) = 2 by norm_num, show (1 + 2 : ℤ) = 3 by norm_num,
    show (1 + 3 : ℤ) = 4 by norm_num, show (2 * 1 + 4 : ℤ) = 6 by norm_num] at hcor
  have hu := (isUnit_one_sub_C_mul_X (T 1)).mul (isUnit_one_sub_C_mul_X (T 2))
  refine hu.mul_left_cancel ?_
  have hlhs :
      (1 - PowerSeries.C (T 1) * PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) *
          (1 - PowerSeries.C (T 2) * PowerSeries.X) *
          ((1 - PowerSeries.X) * (1 - PowerSeries.C (T 1) * PowerSeries.X) *
            (1 - PowerSeries.C (T 2) * PowerSeries.X) *
            (1 - PowerSeries.C (T 3) * PowerSeries.X) *
            refinedEhrhartSeries (unitHypercube 3) ![1, 1, 1]) =
        1 + PowerSeries.C (T 1 * (T 1 + 1)) * PowerSeries.X
          - PowerSeries.C (2 * (T 2 + T 1 + 1) * T 2) * PowerSeries.X ^ 2
          + PowerSeries.C ((T 1 + 1) * T 4) * PowerSeries.X ^ 3
          + PowerSeries.C (T 6) * PowerSeries.X ^ 4 := by
    linear_combination hcor
  rw [hlhs]
  have hT2 : (T 2 : LaurentPolynomial ℤ) = T 1 ^ 2 := by rw [laurentT_pow_nat]; norm_num
  have hT3 : (T 3 : LaurentPolynomial ℤ) = T 1 ^ 3 := by rw [laurentT_pow_nat]; norm_num
  have hT4 : (T 4 : LaurentPolynomial ℤ) = T 1 ^ 4 := by rw [laurentT_pow_nat]; norm_num
  have hT6 : (T 6 : LaurentPolynomial ℤ) = T 1 ^ 6 := by rw [laurentT_pow_nat]; norm_num
  rw [hT2, hT3, hT4, hT6]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat]; ring

/-- The $(1, 1, 1)$ numerator $1 + 2 q (1 + q) t + q^3 t^2$ equals the refined Eulerian polynomial
$\tilde{A}_3(t, q)$. -/
theorem refinedEhrhartSeries_unitCube_ones_eq_refinedEulerianPoly :
    (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) *
        (1 - PowerSeries.C (T 1) * PowerSeries.X) *
        (1 - PowerSeries.C (T 2) * PowerSeries.X) *
        (1 - PowerSeries.C (T 3) * PowerSeries.X) *
        refinedEhrhartSeries (unitHypercube 3) ![1, 1, 1] =
      (refinedEulerianPoly 3 : PowerSeries (LaurentPolynomial ℤ)) := by
  rw [refinedEhrhartSeries_unitCube_ones_mul_denom, refinedEulerianPoly_three]
  simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, Polynomial.coe_pow]
  congr 2; congr 1; ring

/-- Laurent-series division form of the $(1, 1, 1)$ specialization for $C_3$. -/
theorem coe_refinedEhrhartSeries_unitCube_ones_div :
    let K := FractionRing (LaurentPolynomial ℤ)
    let φ := algebraMap (LaurentPolynomial ℤ) K
    (((refinedEhrhartSeries (unitHypercube 3) ![1, 1, 1]).map φ : PowerSeries K) :
        LaurentSeries K) =
      (((1 + PowerSeries.C (φ (2 * T 1 * (1 + T 1))) * PowerSeries.X +
          PowerSeries.C (φ (T 3)) * PowerSeries.X ^ 2 : PowerSeries K) : LaurentSeries K)) /
        ((((1 - PowerSeries.X) * (1 - PowerSeries.C (φ (T 1)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T 2)) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (T 3)) * PowerSeries.X) : PowerSeries K) : LaurentSeries K)) := by
  have h := coe_map_eq_div_of_mul_eq (by simp) refinedEhrhartSeries_unitCube_ones_mul_denom
  simpa [PowerSeries.map_C, PowerSeries.map_X] using h

end UnitCubeRefined

end Papers.arxiv_2206_15029

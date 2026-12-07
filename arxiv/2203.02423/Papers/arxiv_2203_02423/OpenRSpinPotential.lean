module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Gross, Tyler L. Kelly, Ran J. Tessler,
   "Mirror Symmetry for open r-spin invariants", arXiv:2203.02423,
   https://arxiv.org/abs/2203.02423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2203_02423.OscillatoryIntegrals
public import Papers.arxiv_2203_02423.OpenRSpinCombinatorics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Open $r$-Spin Mirror Symmetry in Dimension One

This module formalizes Section 1 (`Theorem 1.1`) and Section 4
(`Eq. (4.3)`–`(4.6)`) of Gross, Kelly, and Tessler,
*Mirror Symmetry for open $r$-spin invariants* (`arXiv:2203.02423`), under standard Lean axioms:

1. **Open $r$-spin generating potential $W_{\mathbf{t}}$ (`Eq. (1.3)` / `Eq. (4.3)`)**:
   - `openRSpinPerturb` and `openRSpinPotential` in `Polynomial (MvPowerSeries (Fin (r - 1)) ℂ)`,
     together with `openRSpinPotential_eq_full_sum` identifying `x^r + openRSpinPerturb r` with the
     full sum over `k, l ≥ 0`.
   - Polynomial counterpart `openRSpinPotentialPoly` and homogeneous monomial ideal
     `homogIdeal r d`.
2. **Universal unfolding congruence (`Eq. (4.4)`)**:
   - `openRSpinPotentialPoly_mod_I1` ($W_{\mathbf{t}} \equiv x^r \pmod{\mathcal{I}_1}$) and
     `openRSpinPotentialPoly_mod_I2`
     ($W_{\mathbf{t}} \equiv x^r + \sum_{a=0}^{r-2} t_a x^a \pmod{\mathcal{I}_2}$).
3. **Oscillatory integral expansion and vanishing of $\Lambda_I$ (`Eq. (4.5)`–`(4.16)`)**:
   - `oscIntegral_openRSpinPerturb_neg_eq_zero` and `oscIntegral_openRSpinPerturb_zero_eq`
     establishing `open_r_spin_primitive_form`.
   - Reduction of the coefficient of $t_I$ (`|I| = l ≥ 2`) in `flatCoord1D` to
     `partContribSum r l`, yielding `flatCoord1D_openRSpinPerturb_coeff_eq_zero`.
4. **Main Mirror Symmetry Theorem (`Theorem 1.1` & `Theorem 4.5`) and `r = 4` check**:
   - `open_r_spin_flat_coordinates`, `open_r_spin_mirror_symmetry`, and
     `openRSpinPerturb_four_eq_quarticPerturbT`.
-/

public section

namespace Papers.arxiv_2203_02423

open scoped BigOperators Nat

/-! ### 1. Open $r$-Spin Generating Potential $W_{\mathbf{t}}$ (Eq. (1.3) / Eq. (4.3)) -/

/-- Perturbation part `W_{\mathbf{t}} - x^r` of the open $r$-spin generating potential
(`Eq. (1.3)` / `Eq. (4.3)`). -/
@[expose] noncomputable def openRSpinPerturb (r : ℕ) :
    Polynomial (MvPowerSeries (Fin (r - 1)) ℂ) :=
  ∑ k ∈ Finset.range r,
    ∑ l ∈ (Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l),
      ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
          (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))),
        Polynomial.C
          (MvPowerSeries.C
            (((-1 : ℚ) ^ ((l : ℤ) - 1) * openRSpinInvariant r k A /
              ((k.factorial : ℚ) * (autCard A : ℚ)) : ℚ) : ℂ) *
            (A.map (fun a ↦ if h : a < r - 1 then MvPowerSeries.X ⟨a, h⟩ else 0)).prod) *
          Polynomial.X ^ k

lemma openRSpinPerturb_def (r : ℕ) :
    openRSpinPerturb r =
      ∑ k ∈ Finset.range r,
        ∑ l ∈ (Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l),
          ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
              (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))),
            Polynomial.C
              (MvPowerSeries.C
                (((-1 : ℚ) ^ ((l : ℤ) - 1) * openRSpinInvariant r k A /
                  ((k.factorial : ℚ) * (autCard A : ℚ)) : ℚ) : ℂ) *
                (A.map (fun a ↦ if h : a < r - 1 then MvPowerSeries.X ⟨a, h⟩ else 0)).prod) *
              Polynomial.X ^ k :=
  rfl

/-- Full open $r$-spin generating potential `W_{\mathbf{t}} = x^r + (W_{\mathbf{t}} - x^r)`
(`Eq. (1.3)` / `Eq. (4.3)`). -/
@[expose] noncomputable def openRSpinPotential (r : ℕ) :
    Polynomial (MvPowerSeries (Fin (r - 1)) ℂ) :=
  Polynomial.X ^ r + openRSpinPerturb r

lemma openRSpinPotential_def (r : ℕ) :
    openRSpinPotential r = Polynomial.X ^ r + openRSpinPerturb r :=
  rfl

/-- Single summand of `openRSpinPotential` indexed by `(k, l, A)` in `ℂ[[t_0, ..., t_{r-2}]][x]`. -/
@[expose] noncomputable def openRSpinTerm (r k l : ℕ) (A : Multiset ℕ) :
    Polynomial (MvPowerSeries (Fin (r - 1)) ℂ) :=
  Polynomial.C
    (MvPowerSeries.C
      (((-1 : ℚ) ^ ((l : ℤ) - 1) * openRSpinInvariant r k A /
        ((k.factorial : ℚ) * (autCard A : ℚ)) : ℚ) : ℂ) *
      (A.map (fun a ↦ if h : a < r - 1 then MvPowerSeries.X ⟨a, h⟩ else 0)).prod) *
    Polynomial.X ^ k

lemma openRSpinTerm_def (r k l : ℕ) (A : Multiset ℕ) :
    openRSpinTerm r k l A =
      Polynomial.C
        (MvPowerSeries.C
          (((-1 : ℚ) ^ ((l : ℤ) - 1) * openRSpinInvariant r k A /
            ((k.factorial : ℚ) * (autCard A : ℚ)) : ℚ) : ℂ) *
          (A.map (fun a ↦ if h : a < r - 1 then MvPowerSeries.X ⟨a, h⟩ else 0)).prod) *
        Polynomial.X ^ k :=
  rfl

lemma openRSpinPerturb_eq_sum_term (r : ℕ) :
    openRSpinPerturb r =
      ∑ k ∈ Finset.range r,
        ∑ l ∈ (Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l),
          ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
              (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))),
            openRSpinTerm r k l A :=
  rfl

/-- Equivalence between `Polynomial.X ^ r + openRSpinPerturb r` and the full sum over
`0 ≤ k ≤ r` and `0 ≤ l ≤ r` (`Eq. (4.3)`). -/
theorem openRSpinPotential_eq_full_sum {r : ℕ} (hr : 2 ≤ r) :
    openRSpinPotential r =
      ∑ k ∈ Finset.range (r + 1),
        ∑ l ∈ Finset.range (r + 1),
          ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
              (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))),
            Polynomial.C
              (MvPowerSeries.C
                (((-1 : ℚ) ^ ((l : ℤ) - 1) * openRSpinInvariant r k A /
                  ((k.factorial : ℚ) * (autCard A : ℚ)) : ℚ) : ℂ) *
                (A.map (fun a ↦ if h : a < r - 1 then MvPowerSeries.X ⟨a, h⟩ else 0)).prod) *
              Polynomial.X ^ k := by
  change Polynomial.X ^ r + openRSpinPerturb r =
    ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1),
      ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
          (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm r k l A
  have h_l0 :
      (∑ k ∈ Finset.range (r + 1),
        ∑ A ∈ (Finset.univ : Finset (Fin 0 → Fin (r - 1))).image
            (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm r k 0 A) =
      Polynomial.X ^ r := by
    have himg0 :
        ((Finset.univ : Finset (Fin 0 → Fin (r - 1))).image
          (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ)))) = {0} := by
      ext A
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨by rintro ⟨a, rfl⟩; simp [multisetOfFn_def],
        by rintro rfl; exact ⟨Fin.elim0, by simp [multisetOfFn_def]⟩⟩
    simp_rw [himg0, Finset.sum_singleton, Finset.sum_range_succ]
    have hlt0 : ∑ k ∈ Finset.range r, openRSpinTerm r k 0 0 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [openRSpinTerm, openRSpinInvariant_empty hr, Nat.ne_of_lt (Finset.mem_range.mp hk)]
    rw [hlt0, zero_add]
    have hfac : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hq :
        (- (openRSpinInvariant r r 0) /
          ((r.factorial : ℚ) * (autCard (0 : Multiset ℕ) : ℚ))) = 1 := by
      rw [openRSpinInvariant_empty hr]
      simp only [↓reduceIte, autCard, Multiset.toFinset_zero,
        Finset.prod_empty, Nat.cast_one, mul_one]
      field_simp [hfac]
    simp [openRSpinTerm, hq]
  have h_kr_ge1 :
      (∑ l ∈ (Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l),
        ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
            (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm r r l A) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun A hA ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_filter.mp hl).2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
    have hne0 : multisetOfFn (fun i : Fin l ↦ (a i : ℕ)) ≠ 0 := fun h0 ↦ by
      have hc := congrArg Multiset.card h0; simp at hc; omega
    have hle : ∀ x ∈ multisetOfFn (fun i : Fin l ↦ (a i : ℕ)), x ≤ r - 2 := fun x hx ↦ by
      rw [multisetOfFn_def, Multiset.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx; have := (a i).2; omega
    have hinv0 : openRSpinInvariant r r (multisetOfFn (fun i : Fin l ↦ (a i : ℕ))) = 0 := by
      by_contra hinv
      have hcond := ((openRSpinInvariant_ne_zero_iff hr hne0 hle).mp hinv).1
      have hlt := twistRem_lt (by omega : 0 < r) (multisetOfFn (fun i : Fin l ↦ (a i : ℕ)))
      omega
    simp [openRSpinTerm, hinv0]
  have hsplit_l :
      ∀ k : ℕ,
        (∑ l ∈ Finset.range (r + 1),
          ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
              (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm r k l A) =
        (∑ A ∈ (Finset.univ : Finset (Fin 0 → Fin (r - 1))).image
            (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm r k 0 A) +
          ∑ l ∈ (Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l),
            ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
                (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm r k l A := by
    intro k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos r))]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]; omega
  rw [openRSpinPerturb_eq_sum_term]
  simp_rw [hsplit_l, Finset.sum_add_distrib]
  rw [h_l0, Finset.sum_range_succ (fun k ↦
    ∑ l ∈ (Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l),
      ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
          (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm r k l A), h_kr_ge1, add_zero]

/-- Polynomial-coefficient version of `openRSpinPerturb` in `ℂ[t_0, ..., t_{r-2}][x]`. -/
@[expose] noncomputable def openRSpinPerturbPoly (r : ℕ) :
    Polynomial (MvPolynomial (Fin (r - 1)) ℂ) :=
  ∑ k ∈ Finset.range r,
    ∑ l ∈ (Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l),
      ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
          (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))),
        Polynomial.C
          (MvPolynomial.C
            (((-1 : ℚ) ^ ((l : ℤ) - 1) * openRSpinInvariant r k A /
              ((k.factorial : ℚ) * (autCard A : ℚ)) : ℚ) : ℂ) *
            (A.map (fun a ↦ if h : a < r - 1 then MvPolynomial.X ⟨a, h⟩ else 0)).prod) *
          Polynomial.X ^ k

/-- Polynomial-coefficient version of `openRSpinPotential` in `ℂ[t_0, ..., t_{r-2}][x]`. -/
@[expose] noncomputable def openRSpinPotentialPoly (r : ℕ) :
    Polynomial (MvPolynomial (Fin (r - 1)) ℂ) :=
  Polynomial.X ^ r + openRSpinPerturbPoly r

/-- Single summand of `openRSpinPotentialPoly` indexed by `(k, l, A)` in
`ℂ[t_0, ..., t_{r-2}][x]`. -/
@[expose] noncomputable def openRSpinTermPoly (r k l : ℕ) (A : Multiset ℕ) :
    Polynomial (MvPolynomial (Fin (r - 1)) ℂ) :=
  Polynomial.C
    (MvPolynomial.C
      (((-1 : ℚ) ^ ((l : ℤ) - 1) * openRSpinInvariant r k A /
        ((k.factorial : ℚ) * (autCard A : ℚ)) : ℚ) : ℂ) *
      (A.map (fun a ↦ if h : a < r - 1 then MvPolynomial.X ⟨a, h⟩ else 0)).prod) *
    Polynomial.X ^ k

/-- Homogeneous ideal $\mathcal{I}_d \subset \mathbb{C}[t_0, \dots, t_{r-2}]$ generated by all
monomials of total degree at least $d$ (`Theorem 4.5`). -/
@[expose] noncomputable def homogIdeal (r d : ℕ) : Ideal (MvPolynomial (Fin (r - 1)) ℂ) :=
  Ideal.span
    {m | ∃ α : Fin (r - 1) →₀ ℕ, d ≤ α.sum (fun _ n ↦ n) ∧ m = MvPolynomial.monomial α 1}

/-! ### 2. Degree Bounds, Constant Term Vanishing, and Universal Unfolding (Eq. (4.4)) -/

/-- Every term in `openRSpinPerturb r` has degree at most `r - 1` in `x` (`Theorem 4.5` proof). -/
private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

theorem openRSpinPerturb_natDegree_le {r : ℕ} (hr : 2 ≤ r) :
    (openRSpinPerturb r).natDegree ≤ r - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [openRSpinPerturb_def]
  simp only [coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun A _ ↦ ?_
  have hkr : k < r := Finset.mem_range.mp hk
  have hmk : m ≠ k := by omega
  simp [hmk]

private lemma multiset_prod_mvPowerSeries_X_const_eq_zero {r l : ℕ} (hl : 1 ≤ l)
    (a : Fin l → Fin (r - 1)) :
    MvPowerSeries.constantCoeff
      ((multisetOfFn (fun i : Fin l ↦ (a i : ℕ))).map
        (fun b ↦ if h : b < r - 1 then (MvPowerSeries.X ⟨b, h⟩ : MvPowerSeries (Fin (r - 1)) ℂ)
          else 0)).prod = 0 := by
  let i₀ : Fin l := ⟨0, by omega⟩
  have hmem : (a i₀ : ℕ) ∈ multisetOfFn (fun i : Fin l ↦ (a i : ℕ)) :=
    Multiset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩
  obtain ⟨B, hB⟩ := Multiset.exists_cons_of_mem hmem
  rw [hB, Multiset.map_cons, Multiset.prod_cons]
  split_ifs with h
  · simp
  · exact absurd (a i₀).2 h

/-- Every coefficient of `openRSpinPerturb r` has zero constant term in `ℂ[[t_0, ..., t_{r-2}]]`. -/
theorem openRSpinPerturb_const (r k : ℕ) :
    MvPowerSeries.constantCoeff ((openRSpinPerturb r).coeff k) = 0 := by
  rw [openRSpinPerturb_def]
  simp only [coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, map_sum]
  refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun l hl ↦
    Finset.sum_eq_zero fun A hA ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_filter.mp hl).2
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
  split_ifs with hkk
  · simp [multiset_prod_mvPowerSeries_X_const_eq_zero hl1 a]
  · simp

private lemma mvPolynomial_X_mem_homogIdeal_one (r : ℕ) (i : Fin (r - 1)) :
    (MvPolynomial.X i : MvPolynomial (Fin (r - 1)) ℂ) ∈ homogIdeal r 1 :=
  Ideal.subset_span ⟨Finsupp.single i 1, by simp, rfl⟩

private lemma mvPolynomial_X_mul_mem_homogIdeal_two (r : ℕ) (i j : Fin (r - 1)) :
    (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin (r - 1)) ℂ) ∈ homogIdeal r 2 := by
  refine Ideal.subset_span ⟨Finsupp.single i 1 + Finsupp.single j 1, ?_, ?_⟩
  · rw [Finsupp.sum_add_index (by simp) (by intros; simp)]; simp
  · change
      MvPolynomial.monomial (Finsupp.single i 1) 1 *
        MvPolynomial.monomial (Finsupp.single j 1) 1 = _
    rw [MvPolynomial.monomial_mul_monomial, mul_one]

/-- First congruence in the proof of `Theorem 4.5`:
$W_{\mathbf{t}} \equiv x^r \pmod{\mathcal{I}_1}$. -/
theorem openRSpinPotentialPoly_mod_I1 (r k : ℕ) :
    (openRSpinPotentialPoly r).coeff k - (Polynomial.X ^ r).coeff k ∈ homogIdeal r 1 := by
  have hdiff : openRSpinPotentialPoly r - Polynomial.X ^ r = openRSpinPerturbPoly r := by
    simp [openRSpinPotentialPoly]
  rw [← Polynomial.coeff_sub, hdiff, openRSpinPerturbPoly]
  simp only [coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine Submodule.sum_mem _ fun k' _ ↦ Submodule.sum_mem _ fun l hl ↦
    Submodule.sum_mem _ fun A hA ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_filter.mp hl).2
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
  split_ifs with hkk <;> simp only [mul_one, mul_zero]
  · let i₀ : Fin l := ⟨0, by omega⟩
    have hmem : (a i₀ : ℕ) ∈ multisetOfFn (fun i : Fin l ↦ (a i : ℕ)) :=
      Multiset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩
    obtain ⟨B, hB⟩ := Multiset.exists_cons_of_mem hmem
    rw [hB, Multiset.map_cons, Multiset.prod_cons]
    split_ifs with h
    · exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_right _ _ (mvPolynomial_X_mem_homogIdeal_one r (a i₀)))
    · exact absurd (a i₀).2 h
  · exact Ideal.zero_mem _

private lemma l1_coeff_identity {r : ℕ} (hr : 2 ≤ r) (a : Fin 1 → Fin (r - 1)) :
    ((-1 : ℚ) ^ (((1 : ℕ) : ℤ) - 1) *
        openRSpinInvariant r (a 0 : ℕ) (multisetOfFn (fun i : Fin 1 ↦ (a i : ℕ))) /
      (((a 0 : ℕ).factorial : ℚ) *
        (autCard (multisetOfFn (fun i : Fin 1 ↦ (a i : ℕ))) : ℚ))) = 1 := by
  have hmult : multisetOfFn (fun i : Fin 1 ↦ (a i : ℕ)) = {(a 0 : ℕ)} := by
    simp [multisetOfFn_def]
  have ha_le : (a 0 : ℕ) ≤ r - 2 := by have := (a 0).2; omega
  have hfac : ((a 0 : ℕ).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hmult, openRSpinInvariant_singleton_of_le hr ha_le]
  simp only [↓reduceIte, Nat.cast_one, sub_self, zpow_zero, one_mul, autCard_def,
    Multiset.toFinset_singleton, Finset.prod_singleton, Multiset.count_singleton_self,
    Nat.factorial_one, mul_one]
  exact div_self hfac

private lemma multisetOfFn_fin1_inj (r : ℕ) :
    Function.Injective (fun a : Fin 1 → Fin (r - 1) ↦ multisetOfFn (fun i ↦ (a i : ℕ))) := by
  intro a b hab
  ext i; fin_cases i
  have ha : ({(a 0 : ℕ)} : Multiset ℕ) = {(b 0 : ℕ)} := by simpa [multisetOfFn_def] using hab
  exact congrArg Fin.val (Fin.ext (Multiset.singleton_inj.mp ha))

private lemma multisetOfFn_split_two {l : ℕ} (hl : 2 ≤ l) (f : Fin l → ℕ) :
    ∃ (i₀ i₁ : Fin l) (R : Multiset ℕ), multisetOfFn f = f i₀ ::ₘ (f i₁ ::ₘ R) := by
  let i₀ : Fin l := ⟨0, by omega⟩
  let i₁ : Fin l := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  refine ⟨i₀, i₁, (((Finset.univ : Finset (Fin l)).erase i₀).erase i₁).val.map f, ?_⟩
  rw [multisetOfFn_def]
  have hsplit :
      (Finset.univ : Finset (Fin l)).val =
        i₀ ::ₘ (i₁ ::ₘ (((Finset.univ : Finset (Fin l)).erase i₀).erase i₁).val) := by
    rw [← Multiset.cons_erase
      (Finset.mem_val.mpr (Finset.mem_univ i₀))]
    change i₀ ::ₘ ((Finset.univ : Finset (Fin l)).erase i₀).val = _
    rw [← Multiset.cons_erase
      (Finset.mem_val.mpr (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₁⟩))]
    rfl
  rw [hsplit, Multiset.map_cons, Multiset.map_cons]

/-- Universal unfolding congruence `Eq. (4.4)`:
$W_{\mathbf{t}} \equiv x^r + t_{r-2} x^{r-2} + \dots + t_0 \pmod{\mathcal{I}_2}$. -/
theorem openRSpinPotentialPoly_mod_I2 {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (openRSpinPotentialPoly r).coeff k -
      (Polynomial.X ^ r +
        ∑ a : Fin (r - 1), Polynomial.C (MvPolynomial.X a) * Polynomial.X ^ (a : ℕ)).coeff k ∈
      homogIdeal r 2 := by
  have h1mem : 1 ∈ (Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩
  have hl1_eq :
      (∑ k' ∈ Finset.range r,
        ∑ A ∈ (Finset.univ : Finset (Fin 1 → Fin (r - 1))).image
            (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTermPoly r k' 1 A) =
      ∑ a : Fin (r - 1), Polynomial.C (MvPolynomial.X a) * Polynomial.X ^ (a : ℕ) := by
    simp_rw [Finset.sum_image (fun _ _ _ _ h ↦ multisetOfFn_fin1_inj r h)]
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (r - 1))) _ _ fun a ↦ ?_
    have hmult : multisetOfFn (fun i : Fin 1 ↦ (a i : ℕ)) = {(a 0 : ℕ)} := by
      simp [multisetOfFn_def]
    have ha_le : (a 0 : ℕ) ≤ r - 2 := by have := (a 0).2; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : (a 0 : ℕ) < r))]
    have hrest :
        (∑ k' ∈ (Finset.range r).erase (a 0 : ℕ),
          openRSpinTermPoly r k' 1 (multisetOfFn (fun i ↦ (a i : ℕ)))) = 0 :=
      Finset.sum_eq_zero fun k' hk' ↦ by
        rw [hmult]
        simp [openRSpinTermPoly, openRSpinInvariant_singleton_of_le hr ha_le,
          (Finset.mem_erase.mp hk').1]
    rw [hrest, add_zero]
    dsimp only [openRSpinTermPoly]
    rw [l1_coeff_identity hr a, hmult]
    simp
  have hdiff :
      openRSpinPotentialPoly r -
        (Polynomial.X ^ r +
          ∑ a : Fin (r - 1), Polynomial.C (MvPolynomial.X a) * Polynomial.X ^ (a : ℕ)) =
      ∑ k' ∈ Finset.range r,
        ∑ l ∈ ((Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l)).erase 1,
          ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
              (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTermPoly r k' l A := by
    change Polynomial.X ^ r +
        (∑ k' ∈ Finset.range r,
          ∑ l ∈ (Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l),
            ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
                (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTermPoly r k' l A) - _ = _
    simp_rw [← Finset.add_sum_erase _ _ h1mem, Finset.sum_add_distrib, hl1_eq]
    abel
  rw [← Polynomial.coeff_sub, hdiff]
  simp only [coeff_finset_sum]
  refine Submodule.sum_mem _ fun k' _ ↦ Submodule.sum_mem _ fun l hl ↦
    Submodule.sum_mem _ fun A hA ↦ ?_
  have hl_ne1 : l ≠ 1 := (Finset.mem_erase.mp hl).1
  have hl_ge1 : 1 ≤ l := (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).2
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
  dsimp only [openRSpinTermPoly]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hkk <;> simp only [mul_one, mul_zero]
  · obtain ⟨i₀, i₁, R, hmult_eq⟩ := multisetOfFn_split_two (by omega : 2 ≤ l) (fun i ↦ (a i : ℕ))
    rw [hmult_eq, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    split_ifs with h₁ h₂
    · simp only [Fin.eta]
      rw [← mul_assoc (MvPolynomial.X (a i₀))]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_right _ _ (mvPolynomial_X_mul_mem_homogIdeal_two r (a i₀) (a i₁)))
    · exact absurd (a i₁).2 h₂
    · exact absurd (a i₀).2 h₁
    · exact absurd (a i₀).2 h₁
  · exact Ideal.zero_mem _

/-! ### 3. Oscillatory Integral Expansion and Vanishing of Higher-Order Coefficients -/

private lemma mul_pred_le_iff {r m : ℕ} (hr : 2 ≤ r) :
    (m * (r - 1) < r * m ↔ 1 ≤ m) ∧ (r * m ≤ m * (r - 1) ↔ m = 0) := by
  have hrm_eq : m * (r - 1) + m = r * m := by
    cases r with | zero => omega | succ r' => simp; ring
  constructor <;> constructor <;> intro h <;> omega

private lemma openRSpinPerturb_pow_coeff_eq_zero_of_gt {r : ℕ} (hr : 2 ≤ r) (m k : ℕ)
    (hk : m * (r - 1) < k) :
    ((openRSpinPerturb r) ^ m * 1).coeff k = 0 := by
  rw [mul_one]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  have hpow : ((openRSpinPerturb r) ^ m).natDegree ≤ m * (openRSpinPerturb r).natDegree :=
    Polynomial.natDegree_pow_le
  have hmul : m * (openRSpinPerturb r).natDegree ≤ m * (r - 1) :=
    Nat.mul_le_mul_left m (openRSpinPerturb_natDegree_le hr)
  linarith

/-- Vanishing of positive powers of $\hbar$ (`j < 0`) in the oscillatory integral of
$W_{\mathbf{t}}$ (`Eq. (4.5)`–`(4.6)`). -/
theorem oscIntegral_openRSpinPerturb_neg_eq_zero {ℏ : ℂ} {theta : ℝ} {r d : ℕ} (hr : 2 ≤ r)
    {j : ℤ} (hj : j < 0) :
    oscIntegral1DCoeff ℏ theta r d (openRSpinPerturb r) 1 j = 0 := by
  ext α
  rw [MvPowerSeries.coeff_apply, oscIntegral1DCoeff_apply]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hcond
  · by_cases hk : m * (r - 1) < k
    · rw [openRSpinPerturb_pow_coeff_eq_zero_of_gt hr m k hk, map_zero, zero_div, zero_mul]
    · exfalso
      have hk_le : k ≤ m * (r - 1) := Nat.not_lt.mp hk
      have hrm_eq : m * (r - 1) + m = r * m := by
        cases r with | zero => omega | succ r' => simp; ring
      have hdiv : k / r ≤ m := Nat.div_le_of_le_mul (by omega)
      have hnonneg : (0 : ℤ) ≤ (m : ℤ) - (k / r : ℕ) :=
        Int.sub_nonneg.mpr (Int.ofNat_le.mpr hdiv)
      have := hcond.2; linarith
  · rfl

/-- Constant term $\delta_{0d}$ in $\hbar^0$ (`j = 0`) of the oscillatory integral of
$W_{\mathbf{t}}$ (`Eq. (4.6)`). -/
theorem oscIntegral_openRSpinPerturb_zero_eq {ℏ : ℂ} {theta : ℝ} {r d : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (hd : d < r - 1) :
    oscIntegral1DCoeff ℏ theta r d (openRSpinPerturb r) 1 0 = if d = 0 then 1 else 0 := by
  ext α
  rw [MvPowerSeries.coeff_apply, oscIntegral1DCoeff_apply]
  have hterm_zero :
      ∀ m k : ℕ, (m, k) ≠ (0, 0) →
        (if k % r = d % r ∧ (m : ℤ) - (k / r : ℕ) = 0 then
          (MvPowerSeries.coeff α (((openRSpinPerturb r) ^ m * 1).coeff k) / (m.factorial : ℂ)) *
            (dualCycleOscIntegral ℏ theta r d k / ℏ ^ (k / r))
        else 0) = 0 := by
    intro m k hne
    split_ifs with hcond
    · by_cases hk : m * (r - 1) < k
      · rw [openRSpinPerturb_pow_coeff_eq_zero_of_gt hr m k hk, map_zero, zero_div, zero_mul]
      · exfalso; apply hne
        have hk_le : k ≤ m * (r - 1) := Nat.not_lt.mp hk
        have hmeq : m = k / r := Int.ofNat.inj (sub_eq_zero.mp hcond.2)
        have hrm : r * m ≤ k := by rw [hmeq]; exact Nat.mul_div_le k r
        have hm0 : m = 0 := (mul_pred_le_iff hr).2.mp (by omega)
        simp only [hm0, zero_mul] at hk_le
        have hk0 : k = 0 := by omega
        exact Prod.ext hm0 hk0
    · rfl
  rw [Finset.sum_eq_single 0 (fun m _ hm0 ↦ Finset.sum_eq_zero fun k _ ↦
      hterm_zero m k (fun h ↦ hm0 (congrArg Prod.fst h)))
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h),
    Finset.sum_eq_single 0 (fun k _ hk0 ↦ hterm_zero 0 k (fun h ↦ hk0 (congrArg Prod.snd h)))
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)]
  by_cases hd0 : d = 0
  · subst hd0
    have hcond : 0 % r = 0 % r ∧ ((0 : ℕ) : ℤ) - ((0 / r : ℕ) : ℤ) = 0 := by simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
      dualCycleOscIntegral_monomial hr hℏ hd (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simp
  · have hcond : ¬ (0 % r = d % r ∧ ((0 : ℕ) : ℤ) - ((0 / r : ℕ) : ℤ) = 0) := by
      rintro ⟨hmod, _⟩
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : d < r)] at hmod
      exact hd0 hmod.symm
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd0), ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
      map_zero]

private lemma finsupp_sum_eq_zero_imp_zero {D : Type*} {α : D →₀ ℕ}
    (h : α.sum (fun _ n ↦ n) = 0) : α = 0 := by
  ext x
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hx
  have hle : α x ≤ ∑ y ∈ α.support, α y :=
    Finset.single_le_sum (fun y _ ↦ Nat.zero_le (α y)) (Finsupp.mem_support_iff.mpr hx)
  change ∑ y ∈ α.support, α y = 0 at h
  omega

lemma openRSpinPerturb_split_l1 {r : ℕ} (hr : 2 ≤ r) :
    openRSpinPerturb r =
      (∑ a : Fin (r - 1), Polynomial.C (MvPowerSeries.X a) * Polynomial.X ^ (a : ℕ)) +
        ∑ k' ∈ Finset.range r,
          ∑ l ∈ ((Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l)).erase 1,
            ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
                (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))),
              openRSpinTerm r k' l A := by
  have h1mem : 1 ∈ (Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩
  have hl1_eq :
      (∑ k' ∈ Finset.range r,
        ∑ A ∈ (Finset.univ : Finset (Fin 1 → Fin (r - 1))).image
            (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))), openRSpinTerm r k' 1 A) =
      ∑ a : Fin (r - 1), Polynomial.C (MvPowerSeries.X a) * Polynomial.X ^ (a : ℕ) := by
    simp_rw [Finset.sum_image (fun _ _ _ _ h ↦ multisetOfFn_fin1_inj r h)]
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (r - 1))) _ _ fun a ↦ ?_
    have hmult : multisetOfFn (fun i : Fin 1 ↦ (a i : ℕ)) = {(a 0 : ℕ)} := by
      simp [multisetOfFn_def]
    have ha_le : (a 0 : ℕ) ≤ r - 2 := by have := (a 0).2; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : (a 0 : ℕ) < r))]
    have hrest :
        (∑ k' ∈ (Finset.range r).erase (a 0 : ℕ),
          openRSpinTerm r k' 1 (multisetOfFn (fun i ↦ (a i : ℕ)))) = 0 :=
      Finset.sum_eq_zero fun k' hk' ↦ by
        rw [hmult]
        simp [openRSpinTerm, openRSpinInvariant_singleton_of_le hr ha_le,
          (Finset.mem_erase.mp hk').1]
    rw [hrest, add_zero]
    dsimp only [openRSpinTerm]
    rw [l1_coeff_identity hr a, hmult]
    simp
  rw [openRSpinPerturb_eq_sum_term]
  simp_rw [← Finset.add_sum_erase _ _ h1mem, Finset.sum_add_distrib, hl1_eq]

private lemma openRSpinPerturb_pow_coeff_eq_zero_of_sum_lt {r : ℕ} :
    ∀ (m k : ℕ) {α : Fin (r - 1) →₀ ℕ}, α.sum (fun _ n ↦ n) < m →
      MvPowerSeries.coeff α (((openRSpinPerturb r) ^ m * 1).coeff k) = 0
  | 0, _, _, hα => by omega
  | m + 1, k, α, hα => by
    rw [mul_one, pow_succ, Polynomial.coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hβ_sum : β.1.sum (fun _ n ↦ n) + β.2.sum (fun _ n ↦ n) = α.sum (fun _ n ↦ n) := by
      rw [← Finset.mem_antidiagonal.mp hβ, Finsupp.sum_add_index (by simp) (by intros; simp)]
    by_cases hβ2 : β.2.sum (fun _ n ↦ n) = 0
    · have hβ2_zero : β.2 = 0 := finsupp_sum_eq_zero_imp_zero hβ2
      rw [hβ2_zero, MvPowerSeries.coeff_zero_eq_constantCoeff, openRSpinPerturb_const, mul_zero]
    · have hβ1_lt : β.1.sum (fun _ n ↦ n) < m := by omega
      have ih := openRSpinPerturb_pow_coeff_eq_zero_of_sum_lt m p.1 hβ1_lt
      rw [mul_one] at ih
      rw [ih, zero_mul]

lemma flatCoord1D_openRSpinPerturb_coeff_of_le_one {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (d : Fin (r - 1)) {α : Fin (r - 1) →₀ ℕ}
    (hα : α.sum (fun _ n ↦ n) ≤ 1) :
    MvPowerSeries.coeff α (flatCoord1D ℏ theta r (openRSpinPerturb r) 1 d) =
      MvPowerSeries.coeff α (MvPowerSeries.X d) := by
  rw [MvPowerSeries.coeff_apply, flatCoord1D_def, oscIntegral1DCoeff_apply]
  have hterm_zero :
      ∀ m k : ℕ, (m, k) ≠ (1, (d : ℕ)) →
        (if k % r = (d : ℕ) % r ∧ (m : ℤ) - (k / r : ℕ) = 1 then
          (MvPowerSeries.coeff α (((openRSpinPerturb r) ^ m * 1).coeff k) / (m.factorial : ℂ)) *
            (dualCycleOscIntegral ℏ theta r d k / ℏ ^ (k / r))
        else 0) = 0 := by
    intro m k hne
    split_ifs with hcond
    · by_cases hm2 : 2 ≤ m
      · rw [openRSpinPerturb_pow_coeff_eq_zero_of_sum_lt m k (by omega), zero_div, zero_mul]
      · by_cases hk : m * (r - 1) < k
        · rw [openRSpinPerturb_pow_coeff_eq_zero_of_gt hr m k hk, map_zero, zero_div, zero_mul]
        · exfalso; apply hne
          have hk_le : k ≤ m * (r - 1) := Nat.not_lt.mp hk
          have hm_eq_succ : m = k / r + 1 := by
            have hz : (m : ℤ) = ((k / r + 1 : ℕ) : ℤ) := by
              rw [Nat.cast_add, Nat.cast_one]; linarith [hcond.2]
            exact Int.ofNat.inj hz
          have hm1 : m = 1 := by
            cases m with
            | zero => simp at hm_eq_succ
            | succ m' =>
              cases m' with
              | zero => rfl
              | succ _ => omega
          have hk_lt_r : k < r := by rw [hm1, one_mul] at hk_le; omega
          have hkd : k = (d : ℕ) := by
            have hmod := hcond.1
            rw [Nat.mod_eq_of_lt hk_lt_r,
              Nat.mod_eq_of_lt (by omega : (d : ℕ) < r)] at hmod
            exact hmod
          exact Prod.ext hm1 hkd
    · rfl
  rcases Nat.eq_zero_or_pos (α.sum (fun _ n ↦ n)) with h0 | hpos
  · have hα0 : α = 0 := finsupp_sum_eq_zero_imp_zero h0
    subst hα0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_X]
    refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hm0 : m = 0 := by have := Finset.mem_range.mp hm; omega
    exact hterm_zero m k (by simp [hm0])
  · rw [Finset.sum_eq_single 1 (fun m _ hm1 ↦ Finset.sum_eq_zero fun k _ ↦
        hterm_zero m k (fun h ↦ hm1 (congrArg Prod.fst h)))
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega : 1 < α.sum (fun _ n ↦ n) + 1)) h)]
    have hcoeff_d : MvPowerSeries.coeff α ((openRSpinPerturb r).coeff d) =
        MvPowerSeries.coeff α (MvPowerSeries.X d) := by
      rw [openRSpinPerturb_split_l1 hr]
      simp only [Polynomial.coeff_add, coeff_finset_sum,
        Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, map_add, openRSpinTerm]
      have hlin_d :
          (∑ b : Fin (r - 1),
            (MvPowerSeries.coeff α)
              (if (d : ℕ) = (b : ℕ) then
                (MvPowerSeries.X b : MvPowerSeries (Fin (r - 1)) ℂ) else 0)) =
            MvPowerSeries.coeff α (MvPowerSeries.X d) := by
        rw [Finset.sum_eq_single d]
        · simp
        · intro b _ hbd; simp [show (d : ℕ) ≠ (b : ℕ) from fun h ↦ hbd (Fin.ext h.symm)]
        · intro hd_not; exact absurd (Finset.mem_univ d) hd_not
      have hrem_zero :
          (∑ k' ∈ Finset.range r,
            ∑ l ∈ ((Finset.range (r + 1)).filter (fun l ↦ 1 ≤ l)).erase 1,
              ∑ A ∈ (Finset.univ : Finset (Fin l → Fin (r - 1))).image
                  (fun a ↦ multisetOfFn (fun i ↦ (a i : ℕ))),
                (MvPowerSeries.coeff α)
                  (if (d : ℕ) = k' then
                    MvPowerSeries.C
                      (((-1 : ℚ) ^ ((l : ℤ) - 1) * openRSpinInvariant r k' A /
                        ((k'.factorial : ℚ) * (autCard A : ℚ)) : ℚ) : ℂ) *
                      (A.map (fun a ↦ if h : a < r - 1 then MvPowerSeries.X ⟨a, h⟩ else 0)).prod
                  else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun l hl ↦
          Finset.sum_eq_zero fun A hA ↦ ?_
        have hl_ne1 : l ≠ 1 := (Finset.mem_erase.mp hl).1
        have hl_ge1 : 1 ≤ l := (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
        split_ifs with hkk
        · obtain ⟨i₀, i₁, R, hmult_eq⟩ :=
            multisetOfFn_split_two (by omega : 2 ≤ l) (fun i ↦ (a i : ℕ))
          rw [hmult_eq, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
            Multiset.prod_cons]
          split_ifs with h₁ h₂
          · simp only [Fin.eta]
            rw [← mul_assoc (MvPowerSeries.X (a i₀)), MvPowerSeries.coeff_C_mul]
            have hcoeff0 :
                MvPowerSeries.coeff α
                  (((MvPowerSeries.X (a i₀) : MvPowerSeries (Fin (r - 1)) ℂ) *
                      (MvPowerSeries.X (a i₁) : MvPowerSeries (Fin (r - 1)) ℂ)) *
                    (R.map (fun b ↦
                      if h : b < r - 1 then
                        (MvPowerSeries.X ⟨b, h⟩ : MvPowerSeries (Fin (r - 1)) ℂ)
                      else 0)).prod) =
                  0 := by
              rw [mul_assoc, MvPowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun β hβ ↦ ?_
              have hβ_sum :
                  β.1.sum (fun _ n ↦ n) + β.2.sum (fun _ n ↦ n) = α.sum (fun _ n ↦ n) := by
                rw [← Finset.mem_antidiagonal.mp hβ,
                  Finsupp.sum_add_index (by simp) (by intros; simp)]
              by_cases hβ1 : β.1.sum (fun _ n ↦ n) = 0
              · rw [finsupp_sum_eq_zero_imp_zero hβ1, MvPowerSeries.coeff_zero_eq_constantCoeff,
                  MvPowerSeries.constantCoeff_X, zero_mul]
              · have hβ2 : β.2.sum (fun _ n ↦ n) = 0 := by omega
                rw [finsupp_sum_eq_zero_imp_zero hβ2, MvPowerSeries.coeff_zero_eq_constantCoeff,
                  map_mul, MvPowerSeries.constantCoeff_X, zero_mul, mul_zero]
            rw [hcoeff0, mul_zero]
          · exact absurd (a i₁).2 h₂
          · exact absurd (a i₀).2 h₁
          · exact absurd (a i₀).2 h₁
        · simp
      simp only [map_sum, mul_ite, mul_one, mul_zero]
      rw [hlin_d, hrem_zero, add_zero]
    by_cases hdeg_d : (d : ℕ) ≤ ((openRSpinPerturb r) ^ 1 * 1).natDegree
    · rw [Finset.sum_eq_single (d : ℕ) (fun k _ hkd ↦
          hterm_zero 1 k (fun h ↦ hkd (congrArg Prod.snd h)))
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
      have hcond : (d : ℕ) % r = (d : ℕ) % r ∧ ((1 : ℕ) : ℤ) - (((d : ℕ) / r : ℕ) : ℤ) = 1 := by
        simp [Nat.div_eq_of_lt (by omega : (d : ℕ) < r)]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        dualCycleOscIntegral_monomial hr hℏ d.2 d.2, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp [Nat.div_eq_of_lt (by omega : (d : ℕ) < r), hcoeff_d]
    · have hdeg_lt : ((openRSpinPerturb r) ^ 1 * 1).natDegree < (d : ℕ) := by omega
      simp only [pow_one, mul_one] at hdeg_lt
      have hP0 : (openRSpinPerturb r).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
      rw [hP0, map_zero] at hcoeff_d
      rw [← hcoeff_d]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      exact hterm_zero 1 k (fun h ↦ by have := congrArg Prod.snd h; omega)


end Papers.arxiv_2203_02423

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_02700.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Multivariate Generating Series Infrastructure for $L(5, n)$

This module develops the formal power series and rational-function machinery used in Section 4 of
`arXiv:2212.02700` to prove that the nine parallel chain families $C_1, \dots, C_9$ partition
$L(5, n)$ for every $n \in \mathbb{N}$:

- **`PS6`, `K6`, `toK6`, `X6`, `monPS`, `mon`**: Formal power series in six variables
  `MvPowerSeries (Fin 6) ℤ`, their fraction field `FractionRing (MvPowerSeries (Fin 6) ℤ)`, and
  monomial helpers together with non-vanishing lemmas (`mon_X6_sub_ne_zero`,
  `one_add_mon_X6_ne_zero`).
- **`gradedSeries` and `gapSeries`**: Formal generating series of a graded finite family of
  elements of `YoungLattice 5 n` (or directly of 6-tuples of gaps), together with the exact
  multiplicity extraction lemma `coeff_gradedSeries_gapTuple`.
- **`coneSeries`**: Generating series of a free `ℕ^d` affine cone of gap vectors and the closed
  rational formula `toK6_coneSeries`.
- **`segSeries`**: Generating series of a graded family of half-open segments and the general
  telescoping identity `mul_segSeries_eq` / `toK6_segSeries` covering both single-coordinate
  segments and even/odd zigzag sub-segments (uniformly including length `0`).

## Main declarations

- `Papers.arxiv_2212_02700.PS6`, `Papers.arxiv_2212_02700.K6`,
  `Papers.arxiv_2212_02700.toK6`, `Papers.arxiv_2212_02700.X6`.
- `Papers.arxiv_2212_02700.monPS`, `Papers.arxiv_2212_02700.mon`.
- `Papers.arxiv_2212_02700.gradedSeries`, `Papers.arxiv_2212_02700.gapSeries`,
  `Papers.arxiv_2212_02700.segSeries`, `Papers.arxiv_2212_02700.coneSeries`.
- `Papers.arxiv_2212_02700.toK6_coneSeries`, `Papers.arxiv_2212_02700.toK6_segSeries`,
  `Papers.arxiv_2212_02700.coeff_gradedSeries_gapTuple`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Section 4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_02700

/-! ### Formal power series ring `PS6`, fraction field `K6`, and monomials -/

/-- The six-variable integer formal power series ring `ℤ[[x_0, ..., x_5]]`. -/
abbrev PS6 := MvPowerSeries (Fin 6) ℤ

/-- The fraction field of `PS6 = ℤ[[x_0, ..., x_5]]`. -/
abbrev K6 := FractionRing PS6

/-- Canonical embedding `PS6 →+* K6`. -/
noncomputable def toK6 : PS6 →+* K6 := algebraMap PS6 K6

/-- The embedding `toK6 : PS6 →+* K6` is injective. -/
theorem toK6_injective : Function.Injective toK6 :=
  IsFractionRing.injective PS6 K6

/-- Image of the `c`-th formal indeterminate `X_c` in `K6`. -/
noncomputable def X6 (c : Fin 6) : K6 := toK6 (MvPowerSeries.X c)

/-- Convert a function `e : Fin 6 → ℕ` into an exponent `Fin 6 →₀ ℕ`. -/
noncomputable def toExp (e : Fin 6 → ℕ) : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm e

@[simp]
theorem toExp_apply (e : Fin 6 → ℕ) (c : Fin 6) : toExp e c = e c := rfl

@[simp]
theorem toExp_zero : toExp 0 = 0 := by
  ext c; rfl

@[simp]
theorem toExp_add (e₁ e₂ : Fin 6 → ℕ) : toExp (e₁ + e₂) = toExp e₁ + toExp e₂ := by
  ext c; rfl

theorem toExp_injective : Function.Injective toExp :=
  Finsupp.equivFunOnFinite.symm.injective

/-- The unit-coefficient monomial `X^e` in `PS6`. -/
noncomputable def monPS (e : Fin 6 → ℕ) : PS6 :=
  MvPowerSeries.monomial (toExp e) 1

/-- The monomial `∏ c, x c ^ e c` in any commutative ring `R`. -/
def mon {R : Type*} [CommRing R] (x : Fin 6 → R) (e : Fin 6 → ℕ) : R :=
  ∏ c : Fin 6, x c ^ e c

@[simp]
theorem monPS_zero : monPS 0 = 1 := by
  simp [monPS, MvPowerSeries.monomial_zero_eq_C]

theorem monPS_add (e₁ e₂ : Fin 6 → ℕ) : monPS (e₁ + e₂) = monPS e₁ * monPS e₂ := by
  simp [monPS, MvPowerSeries.monomial_mul_monomial]

theorem monPS_single (c : Fin 6) : monPS (Pi.single c 1) = MvPowerSeries.X c := by
  have h : toExp (Pi.single c 1) = Finsupp.single c 1 := by
    ext i
    by_cases hci : i = c
    · subst hci; simp
    · simp [hci]
  rw [monPS, h, MvPowerSeries.X]

theorem mon_zero {R : Type*} [CommRing R] (x : Fin 6 → R) : mon x 0 = 1 := by
  simp [mon]

theorem mon_add {R : Type*} [CommRing R] (x : Fin 6 → R) (e₁ e₂ : Fin 6 → ℕ) :
    mon x (e₁ + e₂) = mon x e₁ * mon x e₂ := by
  simp [mon, pow_add, Finset.prod_mul_distrib]

theorem mon_single {R : Type*} [CommRing R] (x : Fin 6 → R) (c : Fin 6) :
    mon x (Pi.single c 1) = x c := by
  simp [mon, Pi.single_apply]

/-- Explicit evaluation of `mon x` on a 6-element vector literal. -/
theorem mon_vec6 {R : Type*} [CommRing R] (x : Fin 6 → R) (a b c d e f : ℕ) :
    mon x ![a, b, c, d, e, f] =
      x 0 ^ a * x 1 ^ b * x 2 ^ c * x 3 ^ d * x 4 ^ e * x 5 ^ f := by
  simp only [mon, Fin.prod_univ_six]
  rfl

theorem weight_toMvPowerSeries_eq_monPS {n : ℕ} (a : YoungLattice 5 n) :
    (YoungLattice.weight a).toMvPowerSeries = monPS (YoungLattice.gapTuple a) := by
  rw [YoungLattice.weight_def, MvPolynomial.coe_monomial]
  rfl

theorem monPS_eq_prod_X (e : Fin 6 → ℕ) :
    monPS e = ∏ c : Fin 6, (MvPowerSeries.X c : PS6) ^ e c := by
  have h : (MvPolynomial.coeToMvPowerSeries.ringHom (R := ℤ) (σ := Fin 6))
      (MvPolynomial.monomial (toExp e) 1) = monPS e := by
    simp [MvPolynomial.coe_monomial, monPS]
  rw [← h, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    map_prod]
  apply Finset.prod_congr rfl
  intro c _
  simp [MvPolynomial.coe_X]

theorem toK6_monPS (e : Fin 6 → ℕ) : toK6 (monPS e) = mon X6 e := by
  rw [monPS_eq_prod_X, map_prod]
  simp [mon, X6]

theorem monPS_sub_monPS_ne_zero {u v : Fin 6 → ℕ} (huv : u ≠ v) :
    monPS u - monPS v ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (toExp u)) h
  simp only [map_sub, map_zero, monPS, MvPowerSeries.coeff_monomial_same] at hc
  have hne : toExp u ≠ toExp v := fun h' ↦ huv (toExp_injective h')
  rw [MvPowerSeries.coeff_monomial_ne hne] at hc
  omega

theorem one_add_monPS_ne_zero {v : Fin 6 → ℕ} (hv : v ≠ 0) :
    (1 : PS6) + monPS v ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (0 : Fin 6 →₀ ℕ)) h
  simp only [map_add, map_zero, MvPowerSeries.coeff_one, ↓reduceIte, monPS] at hc
  have hne : (0 : Fin 6 →₀ ℕ) ≠ toExp v := fun h' ↦ hv (toExp_injective (by simpa using h'.symm))
  rw [MvPowerSeries.coeff_monomial_ne hne] at hc
  omega

theorem mon_X6_sub_ne_zero {u v : Fin 6 → ℕ} (huv : u ≠ v) :
    mon X6 u - mon X6 v ≠ 0 := by
  rw [← toK6_monPS, ← toK6_monPS, ← map_sub]
  intro h
  exact monPS_sub_monPS_ne_zero huv (toK6_injective (by simpa using h))

theorem one_sub_mon_X6_ne_zero {v : Fin 6 → ℕ} (hv : v ≠ 0) :
    (1 : K6) - mon X6 v ≠ 0 := by
  have h := mon_X6_sub_ne_zero (u := 0) (v := v) hv.symm
  simpa [mon_zero] using h

theorem one_add_mon_X6_ne_zero {v : Fin 6 → ℕ} (hv : v ≠ 0) :
    (1 : K6) + mon X6 v ≠ 0 := by
  rw [← map_one toK6, ← toK6_monPS, ← map_add]
  intro h
  exact one_add_monPS_ne_zero hv (toK6_injective (by simpa using h))

theorem toK6_generatingSeries :
    toK6 (YoungLattice.generatingSeries 5) = (∏ c : Fin 6, (1 - X6 c))⁻¹ := by
  have h := congrArg toK6 (YoungLattice.generatingSeries_mul_prod_one_sub_eq_one 5)
  rw [map_mul, map_one, map_prod] at h
  simp only [map_sub, map_one] at h
  have hprod : (∏ c : Fin 6, (1 - X6 c)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro c _
    have hne : Pi.single c 1 ≠ (0 : Fin 6 → ℕ) := by
      intro h0
      have := congrFun h0 c
      simp at this
    simpa [mon_single] using one_sub_mon_X6_ne_zero hne
  exact eq_inv_of_mul_eq_one_left (by simpa [X6] using h)

/-! ### Graded series, gap series, and multiplicity extraction -/

/-- Formal generating series of a graded family of gap tuples `g n : ι n → (Fin 6 → ℕ)`. -/
noncomputable def gapSeries {ι : ℕ → Type*} (S : ∀ n, Finset (ι n))
    (g : ∀ n, ι n → Fin 6 → ℕ) : PS6 :=
  fun e ↦ MvPowerSeries.coeff e (∑ x ∈ S (∑ c, e c), monPS (g (∑ c, e c) x))

/-- Formal generating series of a graded family of elements `f n : ι n → YoungLattice 5 n`. -/
noncomputable def gradedSeries {ι : ℕ → Type*} (S : ∀ n, Finset (ι n))
    (f : ∀ n, ι n → YoungLattice 5 n) : PS6 :=
  gapSeries S (fun n x ↦ YoungLattice.gapTuple (f n x))

theorem coeff_gapSeries {ι : ℕ → Type*} (S : ∀ n, Finset (ι n))
    (g : ∀ n, ι n → Fin 6 → ℕ) (e : Fin 6 →₀ ℕ) :
    MvPowerSeries.coeff e (gapSeries S g) =
      (((S (∑ c, e c)).filter (fun x ↦ g (∑ c, e c) x = (e : Fin 6 → ℕ))).card : ℤ) := by
  change MvPowerSeries.coeff e (∑ x ∈ S (∑ c, e c), monPS (g (∑ c, e c) x)) = _
  rw [map_sum]
  have hterm : ∀ x ∈ S (∑ c, e c),
      MvPowerSeries.coeff e (monPS (g (∑ c, e c) x)) =
        if g (∑ c, e c) x = (e : Fin 6 → ℕ) then (1 : ℤ) else 0 := by
    intro x _
    rw [monPS, MvPowerSeries.coeff_monomial]
    have hiff : e = toExp (g (∑ c, e c) x) ↔ g (∑ c, e c) x = (e : Fin 6 → ℕ) := by
      constructor
      · intro h; ext c; exact (congrArg (fun f : Fin 6 →₀ ℕ ↦ f c) h).symm
      · intro h; ext c; exact (congrFun h c).symm
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]

/-- The coefficient of `gapTuple a` in `gradedSeries S f` is the exact multiplicity of `a`
in the family `(S n, f n)`. -/
theorem coeff_gradedSeries_gapTuple {ι : ℕ → Type*} (S : ∀ n, Finset (ι n))
    (f : ∀ n, ι n → YoungLattice 5 n) {n : ℕ} (a : YoungLattice 5 n) :
    MvPowerSeries.coeff (toExp (YoungLattice.gapTuple a)) (gradedSeries S f) =
      (((S n).filter (fun x ↦ f n x = a)).card : ℤ) := by
  rw [gradedSeries, coeff_gapSeries]
  congr 1
  have hsum : ∑ c : Fin 6, toExp (YoungLattice.gapTuple a) c = n := YoungLattice.sum_gapTuple a
  have haux : ∀ (m : ℕ), m = n →
      ((S m).filter (fun x ↦ YoungLattice.gapTuple (f m x) =
        (toExp (YoungLattice.gapTuple a) : Fin 6 → ℕ))).card =
      ((S n).filter (fun x ↦ f n x = a)).card := by
    intro m hm
    subst hm
    congr 1
    ext x
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro h
      apply (YoungLattice.equivGapTuple 5 m).injective
      ext c
      exact congrFun h c
    · intro h
      subst h
      rfl
  exact haux _ hsum

/-- Bijective reindexing preserves `gapSeries`. -/
theorem gapSeries_congr_bij {ι₁ ι₂ : ℕ → Type*}
    (S₁ : ∀ n, Finset (ι₁ n)) (g₁ : ∀ n, ι₁ n → Fin 6 → ℕ)
    (S₂ : ∀ n, Finset (ι₂ n)) (g₂ : ∀ n, ι₂ n → Fin 6 → ℕ)
    (hbij : ∀ n, ∃ (e : ∀ x ∈ S₁ n, ι₂ n),
      (∀ x hx, e x hx ∈ S₂ n) ∧
      (∀ x₁ hx₁ x₂ hx₂, e x₁ hx₁ = e x₂ hx₂ → x₁ = x₂) ∧
      (∀ y ∈ S₂ n, ∃ x, ∃ hx : x ∈ S₁ n, e x hx = y) ∧
      (∀ x hx, g₁ n x = g₂ n (e x hx))) :
    gapSeries S₁ g₁ = gapSeries S₂ g₂ := by
  ext e
  change MvPowerSeries.coeff e (∑ x ∈ S₁ (∑ c, e c), monPS (g₁ (∑ c, e c) x)) =
    MvPowerSeries.coeff e (∑ y ∈ S₂ (∑ c, e c), monPS (g₂ (∑ c, e c) y))
  obtain ⟨φ, hmem, hinj, hsurj, hval⟩ := hbij (∑ c, e c)
  congr 1
  exact Finset.sum_bij φ hmem hinj hsurj (fun x hx ↦ congrArg monPS (hval x hx))

/-! ### Half-open segment telescoping -/

/-- Exact telescoping of a half-open segment `r ∈ range ℓ` in `PS6`. -/
theorem telescope_segment {ℓ : ℕ} {gap : ℕ → Fin 6 → ℕ} {δm δp : Fin 6 → ℕ}
    (hstep : ∀ r < ℓ, gap r + δp = gap (r + 1) + δm) :
    (monPS δm - monPS δp) * (∑ r ∈ Finset.range ℓ, monPS (gap r)) =
      monPS δm * (monPS (gap 0) - monPS (gap ℓ)) := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih (fun r hr ↦ hstep r (Nat.lt_succ_of_lt hr))]
    have hlast : monPS δp * monPS (gap k) = monPS δm * monPS (gap (k + 1)) := by
      rw [← monPS_add, ← monPS_add, add_comm δp, add_comm δm, hstep k (Nat.lt_succ_self k)]
    rw [sub_mul, hlast]
    ring

/-- Formal generating series of a graded family of half-open segments `r ∈ range (ℓ n x)`. -/
noncomputable def segSeries {ι : ℕ → Type*} (P : ∀ n, Finset (ι n))
    (ℓ : ∀ n, ι n → ℕ) (g : ∀ n, ι n → ℕ → Fin 6 → ℕ) : PS6 :=
  fun e ↦ MvPowerSeries.coeff e
    (∑ x ∈ P (∑ c, e c), ∑ r ∈ Finset.range (ℓ (∑ c, e c) x), monPS (g (∑ c, e c) x r))

private noncomputable def gradedPS (F : ℕ → PS6) : PS6 :=
  fun e' ↦ MvPowerSeries.coeff e' (F (∑ c, e' c))

private lemma coeff_monPS_mul_graded (δ : Fin 6 → ℕ) (F : ℕ → PS6) (e : Fin 6 →₀ ℕ) :
    MvPowerSeries.coeff e (monPS δ * gradedPS F) =
      if ∑ c, δ c ≤ ∑ c, e c then
        MvPowerSeries.coeff e (monPS δ * F (∑ c, e c - ∑ c, δ c))
      else 0 := by
  rw [monPS, MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul]
  by_cases hle : toExp δ ≤ e
  · have hsum_le : ∑ c : Fin 6, δ c ≤ ∑ c : Fin 6, e c := by
      apply Finset.sum_le_sum
      intro c _
      exact hle c
    have hsum_sub : ∑ c : Fin 6, (e - toExp δ) c = ∑ c : Fin 6, e c - ∑ c : Fin 6, δ c := by
      have hadd : ∑ c : Fin 6, (e - toExp δ) c + ∑ c : Fin 6, δ c = ∑ c : Fin 6, e c := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro c _
        have hc : δ c ≤ e c := hle c
        simp only [Finsupp.tsub_apply, toExp_apply]
        omega
      omega
    simp only [hle, ↓reduceIte, hsum_le, one_mul]
    change MvPowerSeries.coeff (e - toExp δ) (F (∑ c, (e - toExp δ) c)) = _
    rw [hsum_sub]
  · simp only [hle, ↓reduceIte]
    split_ifs <;> rfl

/-- Telescoping identity for `segSeries` in `PS6`. -/
theorem mul_segSeries_eq {ι : ℕ → Type*} (P : ∀ n, Finset (ι n))
    (ℓ : ∀ n, ι n → ℕ) (g : ∀ n, ι n → ℕ → Fin 6 → ℕ)
    (δm δp : Fin 6 → ℕ) (hδ : ∑ c, δm c = ∑ c, δp c)
    (hstep : ∀ n, ∀ x ∈ P n, ∀ r < ℓ n x, g n x r + δp = g n x (r + 1) + δm) :
    (monPS δm - monPS δp) * segSeries P ℓ g =
      monPS δm * (gapSeries P (fun n x ↦ g n x 0) - gapSeries P (fun n x ↦ g n x (ℓ n x))) := by
  ext e
  rw [sub_mul, mul_sub, map_sub, map_sub]
  let F : ℕ → PS6 := fun n ↦ ∑ x ∈ P n, ∑ r ∈ Finset.range (ℓ n x), monPS (g n x r)
  let F₀ : ℕ → PS6 := fun n ↦ ∑ x ∈ P n, monPS (g n x 0)
  let F₁ : ℕ → PS6 := fun n ↦ ∑ x ∈ P n, monPS (g n x (ℓ n x))
  change MvPowerSeries.coeff e (monPS δm * gradedPS F) -
      MvPowerSeries.coeff e (monPS δp * gradedPS F) =
    MvPowerSeries.coeff e (monPS δm * gradedPS F₀) -
      MvPowerSeries.coeff e (monPS δm * gradedPS F₁)
  rw [coeff_monPS_mul_graded δm F, coeff_monPS_mul_graded δp F,
      coeff_monPS_mul_graded δm F₀, coeff_monPS_mul_graded δm F₁, ← hδ]
  by_cases hle : ∑ c : Fin 6, δm c ≤ ∑ c : Fin 6, e c
  · simp only [hle, ↓reduceIte, ← map_sub, ← sub_mul, ← mul_sub]
    congr 1
    dsimp only [F, F₀, F₁]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    exact telescope_segment (hstep _ x hx)
  · simp [hle]

/-- Telescoping identity for `segSeries` in the fraction field `K6`. -/
theorem toK6_segSeries {ι : ℕ → Type*} (P : ∀ n, Finset (ι n))
    (ℓ : ∀ n, ι n → ℕ) (g : ∀ n, ι n → ℕ → Fin 6 → ℕ)
    (δm δp : Fin 6 → ℕ) (hδ : ∑ c, δm c = ∑ c, δp c) (hne : δm ≠ δp)
    (hstep : ∀ n, ∀ x ∈ P n, ∀ r < ℓ n x, g n x r + δp = g n x (r + 1) + δm) :
    toK6 (segSeries P ℓ g) =
      mon X6 δm / (mon X6 δm - mon X6 δp) *
        (toK6 (gapSeries P (fun n x ↦ g n x 0)) -
         toK6 (gapSeries P (fun n x ↦ g n x (ℓ n x)))) := by
  have h := congrArg toK6 (mul_segSeries_eq P ℓ g δm δp hδ hstep)
  simp only [map_mul, map_sub, toK6_monPS] at h
  have hd : mon X6 δm - mon X6 δp ≠ 0 := mon_X6_sub_ne_zero hne
  rw [div_mul_eq_mul_div, eq_div_iff hd, mul_comm]
  exact h

/-- Closed telescoping of a nonempty segment `r ∈ range (M + 1)` using only in-range endpoints
`gap 0` and `gap M`. -/
theorem telescope_segment_closed {M : ℕ} {gap : ℕ → Fin 6 → ℕ} {δm δp : Fin 6 → ℕ}
    (hstep : ∀ r < M, gap r + δp = gap (r + 1) + δm) :
    (monPS δm - monPS δp) * (∑ r ∈ Finset.range (M + 1), monPS (gap r)) =
      monPS δm * monPS (gap 0) - monPS δp * monPS (gap M) := by
  rw [Finset.sum_range_succ, mul_add, telescope_segment hstep]
  ring

/-- Closed telescoping identity for nonempty `segSeries` in `PS6`. -/
theorem mul_segSeries_closed_eq {ι : ℕ → Type*} (P : ∀ n, Finset (ι n))
    (M : ∀ n, ι n → ℕ) (g : ∀ n, ι n → ℕ → Fin 6 → ℕ)
    (δm δp : Fin 6 → ℕ) (hδ : ∑ c, δm c = ∑ c, δp c)
    (hstep : ∀ n, ∀ x ∈ P n, ∀ r < M n x, g n x r + δp = g n x (r + 1) + δm) :
    (monPS δm - monPS δp) * segSeries P (fun n x ↦ M n x + 1) g =
      monPS δm * gapSeries P (fun n x ↦ g n x 0) -
        monPS δp * gapSeries P (fun n x ↦ g n x (M n x)) := by
  ext e
  rw [sub_mul, map_sub, map_sub]
  let F : ℕ → PS6 := fun n ↦ ∑ x ∈ P n, ∑ r ∈ Finset.range (M n x + 1), monPS (g n x r)
  let F₀ : ℕ → PS6 := fun n ↦ ∑ x ∈ P n, monPS (g n x 0)
  let F₁ : ℕ → PS6 := fun n ↦ ∑ x ∈ P n, monPS (g n x (M n x))
  change MvPowerSeries.coeff e (monPS δm * gradedPS F) -
      MvPowerSeries.coeff e (monPS δp * gradedPS F) =
    MvPowerSeries.coeff e (monPS δm * gradedPS F₀) -
      MvPowerSeries.coeff e (monPS δp * gradedPS F₁)
  rw [coeff_monPS_mul_graded δm F, coeff_monPS_mul_graded δp F,
      coeff_monPS_mul_graded δm F₀, coeff_monPS_mul_graded δp F₁, ← hδ]
  by_cases hle : ∑ c : Fin 6, δm c ≤ ∑ c : Fin 6, e c
  · simp only [hle, ↓reduceIte, ← map_sub, ← sub_mul]
    congr 1
    dsimp only [F, F₀, F₁]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    exact telescope_segment_closed (hstep _ x hx)
  · simp [hle]

/-- Closed telescoping identity for nonempty `segSeries` in `K6`. -/
theorem toK6_segSeries_closed {ι : ℕ → Type*} (P : ∀ n, Finset (ι n))
    (M : ∀ n, ι n → ℕ) (g : ∀ n, ι n → ℕ → Fin 6 → ℕ)
    (δm δp : Fin 6 → ℕ) (hδ : ∑ c, δm c = ∑ c, δp c) (hne : δm ≠ δp)
    (hstep : ∀ n, ∀ x ∈ P n, ∀ r < M n x, g n x r + δp = g n x (r + 1) + δm) :
    toK6 (segSeries P (fun n x ↦ M n x + 1) g) =
      (mon X6 δm * toK6 (gapSeries P (fun n x ↦ g n x 0)) -
       mon X6 δp * toK6 (gapSeries P (fun n x ↦ g n x (M n x)))) /
        (mon X6 δm - mon X6 δp) := by
  have h := congrArg toK6 (mul_segSeries_closed_eq P M g δm δp hδ hstep)
  simp only [map_mul, map_sub, toK6_monPS] at h
  have hd : mon X6 δm - mon X6 δp ≠ 0 := mon_X6_sub_ne_zero hne
  rw [eq_div_iff hd, mul_comm]
  exact h

/-! ### Splitting a segment range and extracting parity sub-segments -/

/-- Splitting `Finset.range (a + b)` splits `segSeries` into two `segSeries`. -/
theorem segSeries_add {ι : ℕ → Type*} (P : ∀ n, Finset (ι n))
    (ℓ₁ ℓ₂ : ∀ n, ι n → ℕ) (g : ∀ n, ι n → ℕ → Fin 6 → ℕ) :
    segSeries P (fun n x ↦ ℓ₁ n x + ℓ₂ n x) g =
      segSeries P ℓ₁ g + segSeries P ℓ₂ (fun n x r ↦ g n x (ℓ₁ n x + r)) := by
  ext e
  change MvPowerSeries.coeff e
      (∑ x ∈ P (∑ c, e c), ∑ r ∈ Finset.range (ℓ₁ _ x + ℓ₂ _ x), monPS (g _ x r)) =
    MvPowerSeries.coeff e
      (∑ x ∈ P (∑ c, e c), ∑ r ∈ Finset.range (ℓ₁ _ x), monPS (g _ x r)) +
    MvPowerSeries.coeff e
      (∑ x ∈ P (∑ c, e c), ∑ r ∈ Finset.range (ℓ₂ _ x), monPS (g _ x (ℓ₁ _ x + r)))
  rw [← map_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_range_add (fun r ↦ monPS (g _ x r)) (ℓ₁ _ x) (ℓ₂ _ x)

/-- Splitting a single-step range `Finset.range 1` yields a `gapSeries`. -/
theorem segSeries_one {ι : ℕ → Type*} (P : ∀ n, Finset (ι n))
    (g : ∀ n, ι n → ℕ → Fin 6 → ℕ) :
    segSeries P (fun _ _ ↦ 1) g = gapSeries P (fun n x ↦ g n x 0) := by
  ext e
  change MvPowerSeries.coeff e (∑ x ∈ P (∑ c, e c), ∑ r ∈ Finset.range 1, monPS (g _ x r)) =
    MvPowerSeries.coeff e (∑ x ∈ P (∑ c, e c), monPS (g _ x 0))
  simp

/-- Splitting an even-length range `2 * M` into even (`2 * r`) and odd (`2 * r + 1`) indices. -/
theorem segSeries_two_mul {ι : ℕ → Type*} (P : ∀ n, Finset (ι n))
    (M : ∀ n, ι n → ℕ) (g : ∀ n, ι n → ℕ → Fin 6 → ℕ) :
    segSeries P (fun n x ↦ 2 * M n x) g =
      segSeries P M (fun n x r ↦ g n x (2 * r)) +
      segSeries P M (fun n x r ↦ g n x (2 * r + 1)) := by
  ext e
  change MvPowerSeries.coeff e
      (∑ x ∈ P (∑ c, e c), ∑ r ∈ Finset.range (2 * M _ x), monPS (g _ x r)) =
    MvPowerSeries.coeff e
      (∑ x ∈ P (∑ c, e c), ∑ r ∈ Finset.range (M _ x), monPS (g _ x (2 * r))) +
    MvPowerSeries.coeff e
      (∑ x ∈ P (∑ c, e c), ∑ r ∈ Finset.range (M _ x), monPS (g _ x (2 * r + 1)))
  rw [← map_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have hsplit : ∀ m : ℕ,
      ∑ r ∈ Finset.range (2 * m), monPS (g (∑ c, e c) x r) =
        ∑ r ∈ Finset.range m, monPS (g (∑ c, e c) x (2 * r)) +
        ∑ r ∈ Finset.range m, monPS (g (∑ c, e c) x (2 * r + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  exact hsplit (M (∑ c, e c) x)

/-! ### Free `ℕ^d` affine cone generating series -/

/-- Affine map `(t : Fin d → ℕ) ↦ g₀ + ∑ j, t j • v j` into `Fin 6 → ℕ`. -/
def coneGap {d : ℕ} (g₀ : Fin 6 → ℕ) (v : Fin d → Fin 6 → ℕ) (t : Fin d → ℕ) : Fin 6 → ℕ :=
  fun c ↦ g₀ c + ∑ j : Fin d, t j * v j c

/-- Finite index set of cone parameters `t : Fin d → Fin (n + 1)` with total gap sum `n`. -/
def coneIdx {d : ℕ} (g₀ : Fin 6 → ℕ) (v : Fin d → Fin 6 → ℕ) (n : ℕ) :
    Finset (Fin d → Fin (n + 1)) :=
  Finset.univ.filter fun t ↦ ∑ c : Fin 6, coneGap g₀ v (fun j ↦ (t j).val) c = n

/-- Coordinatewise evaluation of `coneGap`. -/
theorem coneGap_apply {d : ℕ} (g₀ : Fin 6 → ℕ) (v : Fin d → Fin 6 → ℕ) (t : Fin d → ℕ)
    (c : Fin 6) :
    coneGap g₀ v t c = g₀ c + ∑ j : Fin d, t j * v j c := rfl

/-- Unfolding lemma for `coneIdx`. -/
theorem coneIdx_def {d : ℕ} (g₀ : Fin 6 → ℕ) (v : Fin d → Fin 6 → ℕ) (n : ℕ) :
    coneIdx g₀ v n =
      Finset.univ.filter fun t : Fin d → Fin (n + 1) ↦
        ∑ c : Fin 6, coneGap g₀ v (fun j ↦ (t j).val) c = n := rfl

/-- Formal generating series of the affine cone `coneGap g₀ v` over `ℕ^d`. -/
noncomputable def coneSeries {d : ℕ} (g₀ : Fin 6 → ℕ) (v : Fin d → Fin 6 → ℕ) : PS6 :=
  gapSeries (coneIdx g₀ v) (fun _ t ↦ coneGap g₀ v (fun j ↦ (t j).val))

private lemma coeff_coneSeries {d : ℕ} (g₀ : Fin 6 → ℕ) (v : Fin d → Fin 6 → ℕ)
    (e : Fin 6 →₀ ℕ) :
    MvPowerSeries.coeff e (coneSeries g₀ v) =
      ((Finset.univ.filter fun t : Fin d → Fin (∑ c, e c + 1) ↦
        coneGap g₀ v (fun j ↦ (t j).val) = (e : Fin 6 → ℕ)).card : ℤ) := by
  rw [coneSeries, coeff_gapSeries]
  congr 2
  ext t
  simp only [coneIdx, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  rw [h]

private lemma coneSeries_zero (g₀ : Fin 6 → ℕ) (v : Fin 0 → Fin 6 → ℕ) :
    coneSeries g₀ v = monPS g₀ := by
  ext e
  rw [coeff_coneSeries, monPS, MvPowerSeries.coeff_monomial]
  have hgap : ∀ t : Fin 0 → Fin (∑ c, e c + 1), coneGap g₀ v (fun j ↦ (t j).val) = g₀ := by
    intro t; ext c; simp [coneGap]
  simp_rw [hgap]
  have hiff : e = toExp g₀ ↔ g₀ = (e : Fin 6 → ℕ) := by
    constructor
    · intro h; subst h; rfl
    · intro h; ext c; exact (congrFun h c).symm
  by_cases he : e = toExp g₀
  · have hg : g₀ = (e : Fin 6 → ℕ) := hiff.mp he
    have hf : (Finset.univ.filter fun _ : Fin 0 → Fin (∑ c, e c + 1) ↦ g₀ = (e : Fin 6 → ℕ)) =
        Finset.univ := Finset.filter_true_of_mem (fun _ _ ↦ hg)
    rw [hf]
    simp [he]
  · have hg : g₀ ≠ (e : Fin 6 → ℕ) := mt hiff.mpr he
    have hf : (Finset.univ.filter fun _ : Fin 0 → Fin (∑ c, e c + 1) ↦ g₀ = (e : Fin 6 → ℕ)) =
        ∅ := Finset.filter_false_of_mem (fun _ _ ↦ hg)
    rw [hf]
    simp [he]

private lemma coneSeries_succ_mul {d : ℕ} (g₀ : Fin 6 → ℕ) (w : Fin 6 → ℕ)
    (v : Fin d → Fin 6 → ℕ) (hw : 0 < ∑ c, w c) (hv : ∀ j, 0 < ∑ c, v j c) :
    coneSeries g₀ (Fin.cons w v) * (1 - monPS w) = coneSeries g₀ v := by
  ext e
  rw [mul_sub, mul_one, map_sub, coeff_coneSeries, coeff_coneSeries,
      monPS, MvPowerSeries.coeff_mul_monomial, mul_one]
  let N := ∑ c : Fin 6, e c
  let S := Finset.univ.filter fun t : Fin (d + 1) → Fin (N + 1) ↦
    coneGap g₀ (Fin.cons w v) (fun j ↦ (t j).val) = (e : Fin 6 → ℕ)
  let S₀ := S.filter fun t ↦ (t 0).val = 0
  let S₁ := S.filter fun t ↦ (t 0).val ≠ 0
  have hpart : S.card = S₀.card + S₁.card := by
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_filter]; intro t _ h0 h1; exact h1 h0
    have hunion : S₀ ∪ S₁ = S := by
      ext t; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS₀ : S₀.card =
      (Finset.univ.filter fun t : Fin d → Fin (N + 1) ↦
        coneGap g₀ v (fun j ↦ (t j).val) = (e : Fin 6 → ℕ)).card := by
    apply Finset.card_bij (fun t _ j ↦ t j.succ)
    · intro t ht
      simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      ext c
      have hc := congrFun ht.1 c
      simp only [coneGap, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ht.2, zero_mul,
        zero_add] at hc
      exact hc
    · intro t₁ ht₁ t₂ ht₂ hEq
      simp only [S₀, Finset.mem_filter] at ht₁ ht₂
      ext j
      refine Fin.cases ?_ (fun i ↦ congrArg Fin.val (congrFun hEq i)) j
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨Fin.cons ⟨0, Nat.succ_pos N⟩ t, ?_, ?_⟩
      · simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero, and_true]
        ext c
        have hc := congrFun ht c
        simp only [coneGap, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
        exact hc
      · ext j; simp
  have hS₁ : (S₁.card : ℤ) =
      if toExp w ≤ e then MvPowerSeries.coeff (e - toExp w) (coneSeries g₀ (Fin.cons w v))
      else 0 := by
    by_cases hle : toExp w ≤ e
    · simp only [hle, ↓reduceIte, coeff_coneSeries]
      congr 1
      let N' := ∑ c : Fin 6, (e - toExp w) c
      have hN'le : N' ≤ N := by
        apply Finset.sum_le_sum
        intro c _
        simp only [Finsupp.tsub_apply, toExp_apply]
        omega
      apply Finset.card_bij (fun t ht j ↦
        if hj : j = 0 then
          ⟨(t 0).val - 1, by
            have htS := (Finset.mem_filter.mp ht).1
            have hte := (Finset.mem_filter.mp htS).2
            have ht0 : (t 0).val ≠ 0 := (Finset.mem_filter.mp ht).2
            have hbound : ((t 0).val - 1) * (∑ c, w c) ≤ N' := by
              have hsum_e : ∑ c : Fin 6, coneGap g₀ (Fin.cons w v) (fun i ↦ (t i).val) c = N := by
                rw [hte]
              have hsum_ge : (t 0).val * ∑ c : Fin 6, w c ≤ N := by
                calc (t 0).val * ∑ c : Fin 6, w c
                    = ∑ c : Fin 6, (t 0).val * w c := Finset.mul_sum _ _ _
                  _ ≤ ∑ c : Fin 6, coneGap g₀ (Fin.cons w v) (fun i ↦ (t i).val) c := by
                      apply Finset.sum_le_sum
                      intro c _
                      simp only [coneGap, Fin.sum_univ_succ, Fin.cons_zero]
                      omega
                  _ = N := hsum_e
              have hN'_eq : N' + ∑ c : Fin 6, w c = N := by
                dsimp only [N', N]
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro c _
                have hc : w c ≤ e c := hle c
                simp only [Finsupp.tsub_apply, toExp_apply]
                omega
              have : ((t 0).val - 1) * ∑ c, w c + ∑ c, w c = (t 0).val * ∑ c, w c := by
                cases h : (t 0).val with
                | zero => exact absurd h ht0
                | succ m => simp [Nat.succ_mul]
              omega
            have h1 : (t 0).val - 1 ≤ ((t 0).val - 1) * (∑ c, w c) :=
              Nat.le_mul_of_pos_right _ hw
            omega⟩
        else
          ⟨(t j).val, by
            have htS := (Finset.mem_filter.mp ht).1
            have hte := (Finset.mem_filter.mp htS).2
            have ht0 : (t 0).val ≠ 0 := (Finset.mem_filter.mp ht).2
            obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj
            have hsum_e : ∑ c : Fin 6, coneGap g₀ (Fin.cons w v) (fun i ↦ (t i).val) c = N := by
              rw [hte]
            have hN'_eq : N' + ∑ c : Fin 6, w c = N := by
              dsimp only [N', N]
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro c _
              have hc : w c ≤ e c := hle c
              simp only [Finsupp.tsub_apply, toExp_apply]
              omega
            have hsum_ge : ∑ c : Fin 6, w c + (t j'.succ).val * ∑ c : Fin 6, v j' c ≤ N := by
              calc ∑ c : Fin 6, w c + (t j'.succ).val * ∑ c : Fin 6, v j' c
                  = ∑ c : Fin 6, (w c + (t j'.succ).val * v j' c) := by
                      rw [Finset.mul_sum, Finset.sum_add_distrib]
                _ ≤ ∑ c : Fin 6, coneGap g₀ (Fin.cons w v) (fun i ↦ (t i).val) c := by
                      apply Finset.sum_le_sum
                      intro c _
                      simp only [coneGap, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
                      have hterm : (t j'.succ).val * v j' c ≤
                          ∑ i : Fin d, (t i.succ).val * v i c :=
                        Finset.single_le_sum (f := fun i : Fin d ↦ (t i.succ).val * v i c)
                          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j')
                      have hw1 : w c ≤ (t 0).val * w c :=
                        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ht0)
                      omega
                _ = N := hsum_e
            have h1 : (t j'.succ).val ≤ (t j'.succ).val * ∑ c : Fin 6, v j' c :=
              Nat.le_mul_of_pos_right _ (hv j')
            omega⟩)
      · intro t ht
        simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        ext c
        have hc := congrFun ht.1 c
        have hwc : w c ≤ e c := hle c
        simp only [coneGap, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ↓reduceDIte,
          Fin.succ_ne_zero, Finsupp.tsub_apply, toExp_apply] at hc ⊢
        cases h0 : (t 0).val with
        | zero => exact absurd h0 ht.2
        | succ m =>
          simp only [h0, Nat.add_sub_cancel, Nat.succ_mul] at hc ⊢
          omega
      · intro t₁ ht₁ t₂ ht₂ hEq
        have h10 : (t₁ 0).val ≠ 0 := (Finset.mem_filter.mp ht₁).2
        have h20 : (t₂ 0).val ≠ 0 := (Finset.mem_filter.mp ht₂).2
        ext j
        by_cases hj : j = 0
        · subst hj
          have h0 := congrArg Fin.val (congrFun hEq 0)
          simp only [↓reduceDIte] at h0
          omega
        · have hj' := congrArg Fin.val (congrFun hEq j)
          simp only [hj, ↓reduceDIte] at hj'
          exact hj'
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hu0 : (u 0).val + 1 < N + 1 := by
          have hN'_eq : N' + ∑ c : Fin 6, w c = N := by
            dsimp only [N', N]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro c _
            have hc : w c ≤ e c := hle c
            simp only [Finsupp.tsub_apply, toExp_apply]
            omega
          have := (u 0).isLt
          omega
        let t : Fin (d + 1) → Fin (N + 1) := fun j ↦
          if j = 0 then ⟨(u 0).val + 1, hu0⟩
          else ⟨(u j).val, Nat.lt_of_lt_of_le (u j).isLt (Nat.add_le_add_right hN'le 1)⟩
        refine ⟨t, ?_, ?_⟩
        · simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, by simp [t]⟩
          ext c
          have hc := congrFun hu c
          have hwc : w c ≤ e c := hle c
          simp only [coneGap, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, t, ↓reduceIte,
            Fin.succ_ne_zero, Finsupp.tsub_apply, toExp_apply, Nat.succ_mul] at hc ⊢
          omega
        · ext j
          by_cases hj : j = 0
          · subst hj; simp [t]
          · simp [t, hj]
    · simp only [hle, ↓reduceIte]
      have hempty : S₁ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        apply hle
        intro c
        have htS := (Finset.mem_filter.mp ht).1
        have hte := (Finset.mem_filter.mp htS).2
        have ht0 : (t 0).val ≠ 0 := (Finset.mem_filter.mp ht).2
        have hc := congrFun hte c
        simp only [coneGap, Fin.sum_univ_succ, Fin.cons_zero] at hc
        have hw1 : w c ≤ (t 0).val * w c := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ht0)
        simp only [toExp_apply]
        omega
      simp [hempty]
  have hpart' : (S.card : ℤ) = (S₀.card : ℤ) + (S₁.card : ℤ) := by exact_mod_cast hpart
  change (S.card : ℤ) - _ = _
  rw [hpart', hS₀, hS₁]
  ring

/-- Fundamental rational-function identity for a free `ℕ^d` affine cone in `PS6`:
`coneSeries g₀ v * ∏ j, (1 - monPS (v j)) = monPS g₀`. -/
theorem coneSeries_mul_prod {d : ℕ} (g₀ : Fin 6 → ℕ) (v : Fin d → Fin 6 → ℕ)
    (hv : ∀ j, 0 < ∑ c, v j c) :
    coneSeries g₀ v * ∏ j : Fin d, (1 - monPS (v j)) = monPS g₀ := by
  induction d with
  | zero => simp [coneSeries_zero]
  | succ k ih =>
    rw [Fin.prod_univ_succ, ← mul_assoc]
    have hcons : v = Fin.cons (v 0) (fun j ↦ v j.succ) := (Fin.cons_self_tail v).symm
    conv_lhs =>
      arg 1
      arg 1
      rw [hcons]
    rw [coneSeries_succ_mul g₀ (v 0) (fun j ↦ v j.succ) (hv 0) (fun j ↦ hv j.succ)]
    exact ih (fun j ↦ v j.succ) (fun j ↦ hv j.succ)

/-- Closed rational-function expression for `coneSeries g₀ v` in `K6`. -/
theorem toK6_coneSeries {d : ℕ} (g₀ : Fin 6 → ℕ) (v : Fin d → Fin 6 → ℕ)
    (hv : ∀ j, 0 < ∑ c, v j c) :
    toK6 (coneSeries g₀ v) = mon X6 g₀ / ∏ j : Fin d, (1 - mon X6 (v j)) := by
  have h := congrArg toK6 (coneSeries_mul_prod g₀ v hv)
  simp only [map_mul, map_prod, map_sub, map_one, toK6_monPS] at h
  have hprod : (∏ j : Fin d, (1 - mon X6 (v j))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply one_sub_mon_X6_ne_zero
    intro h0
    have := hv j
    simp [h0] at this
  exact eq_div_iff hprod |>.mpr h

end Papers.arxiv_2212_02700

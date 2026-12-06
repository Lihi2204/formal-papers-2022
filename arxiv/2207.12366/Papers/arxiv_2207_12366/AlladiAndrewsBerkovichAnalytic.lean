module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12366.Basic
public import Papers.arxiv_2207_12366.BivariateSeries

import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Analytic Recurrence for the Alladi–Andrews–Berkovich $(5, 2)$ Identity

Formalization of the quaternary bivariate $q$-series recurrence (`rTilde`, `fScaled`, `tScaled`),
iterated step identity (`coeff_evalTriangular_fScaled_iter`), identification with
`regularPartitionsSeries ℤ 5 2`, and truncation splitting into the three branches
`aabG1`, `aabG2`, `aabG3` (`coeff_regularPartitionsSeries_five_two_eq_aabG_sum`) for Section 5
(`\label{theo:AAB}`, lines 424–437) of Isaac Konan, *The arithmetical combinatorics of
$k,l$-regular partitions*, `arXiv:2207.12366`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_12366.aabGeomZ2`: even-degree geometric factor `(1 - c * z^2)⁻¹`.
- `Papers.arxiv_2207_12366.aabNumFactor`, `Papers.arxiv_2207_12366.aabLinDenFactor`:
  level-`m` six-term secondary numerator and four-term primary denominator factors.
- `Papers.arxiv_2207_12366.aabTail`, `Papers.arxiv_2207_12366.aabG1`,
  `Papers.arxiv_2207_12366.aabG2`, `Papers.arxiv_2207_12366.aabG3`: truncated bivariate series
  for the three disjoint cases (`1 ∈ μ`, `1 ∉ μ ∧ 2 ∈ μ`, `1, 2 ∉ μ`).
- `Papers.arxiv_2207_12366.coeff_regularPartitionsSeries_five_two_eq_aabG_sum`: expresses
  `(regularPartitionsSeries ℤ 5 2).coeff n` as the sum of the degree-`n` triangular evaluations
  `evalTri 5` of `aabG1 n`, `aabG2 n`, and `aabG3 n`.

## Source correspondence

Source file: `main.tex`, Section 5 (`\label{theo:AAB}`,
lines 422–437): specialization of the four-parameter Alladi–Andrews–Berkovich recurrence via
`(q, a, b, c, d) ↦ (q^5, q^{-4}, q^{-3}, q^{-2}, q^{-1})` shifted by `q^{15}` and evaluated at
triangular exponents `z^N ↦ q^{5 \binom{N}{2}}`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers.arxiv_2207_12366.AlladiAndrewsBerkovich` for
the `n = 10` counterexample to the verbatim lower bound on `ν` and the missing pairwise gap `≥ 20`.
-/

public section

namespace Papers.arxiv_2207_12366

open PowerSeries (X)
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Even-Degree Geometric Factor and Quaternary Series Recurrence -/

/-- Even-degree geometric series `∑_{k ≥ 0} c^k z^{2k}` in `QSeries⟦X⟧`. -/
@[expose] noncomputable def aabGeomZ2 (c : QSeries) : QSeries⟦X⟧ :=
  PowerSeries.mk fun k ↦ if k % 2 = 0 then c ^ (k / 2) else 0

/-- Definitional unfolding of `Papers.arxiv_2207_12366.aabGeomZ2`. -/
theorem aabGeomZ2_def (c : QSeries) :
    aabGeomZ2 c = PowerSeries.mk fun k ↦ if k % 2 = 0 then c ^ (k / 2) else 0 := rfl

@[simp]
theorem coeff_aabGeomZ2 (c : QSeries) (k : ℕ) :
    (aabGeomZ2 c).coeff k = if k % 2 = 0 then c ^ (k / 2) else 0 :=
  PowerSeries.coeff_mk _ _

private noncomputable def x5 : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ 5
private theorem x5_eq : x5 = (X : ℤ⟦X⟧) ^ 5 := rfl
private noncomputable abbrev CZ : ℤ⟦X⟧ →+* PowerSeries (ℤ⟦X⟧) := PowerSeries.C
private noncomputable abbrev ZZ : PowerSeries (ℤ⟦X⟧) := PowerSeries.X
private noncomputable abbrev geomZ1 : ℤ⟦X⟧ → PowerSeries (ℤ⟦X⟧) := geomInv
private noncomputable abbrev geomZ2 : ℤ⟦X⟧ → PowerSeries (ℤ⟦X⟧) := aabGeomZ2

private theorem mul_geomZ1 (c : ℤ⟦X⟧) : (1 - CZ c * ZZ) * geomZ1 c = 1 := by
  simpa only [CZ, ZZ, zVar_def] using one_sub_mul_geomInv c

private theorem mul_geomZ2 (c : ℤ⟦X⟧) : (1 - CZ c * ZZ ^ 2) * geomZ2 c = 1 := by
  have heq : geomZ2 c = 1 + CZ c * (ZZ * (ZZ * geomZ2 c)) := by
    ext (_ | _ | k)
    · simp [geomZ2, aabGeomZ2]
    · simp [geomZ2, aabGeomZ2]
    · simp only [geomZ2, aabGeomZ2, CZ, ZZ, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, zero_add, show (k + 1 + 1) % 2 = k % 2 by omega,
        show (k + 1 + 1) / 2 = k / 2 + 1 by omega, pow_succ']
      split_ifs <;> simp
  exact (by ring : (1 - CZ c * ZZ ^ 2) * geomZ2 c =
    geomZ2 c - CZ c * (ZZ * (ZZ * geomZ2 c))).trans (sub_eq_iff_eq_add.mpr heq)

private theorem rescale_ZZ (a : ℤ⟦X⟧) : PowerSeries.rescale a ZZ = CZ a * ZZ := by
  ext k; simp only [ZZ, CZ, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs with hk <;> simp [hk]

private theorem rescale_geomZ1 (a c : ℤ⟦X⟧) :
    PowerSeries.rescale a (geomZ1 c) = geomZ1 (a * c) :=
  rescale_geomInv a c

private theorem rescale_geomZ2 (a c : ℤ⟦X⟧) :
    PowerSeries.rescale a (geomZ2 c) = geomZ2 (a ^ 2 * c) := by
  ext k; simp only [PowerSeries.coeff_rescale, geomZ2, aabGeomZ2, PowerSeries.coeff_mk]
  split_ifs with hk <;> [rw [mul_pow, ← pow_mul, show 2 * (k / 2) = k by omega]; simp]

private theorem coeff_mul_x5_pow_eq_zero {m d : ℕ} (a : ℤ⟦X⟧) (hd : d < 5 * m) :
    (a * x5 ^ m).coeff d = 0 := by
  rw [x5_eq, ← pow_mul, PowerSeries.coeff_mul_X_pow', ite_eq_right_iff]; omega

private noncomputable def evalTriangular (g : PowerSeries (ℤ⟦X⟧)) : ℤ⟦X⟧ :=
  PowerSeries.mk fun d ↦
    ∑ N ∈ Finset.range (d + 2), (g.coeff N * x5 ^ (N * (N - 1) / 2)).coeff d

private theorem coeff_evalTriangular_of_le (g : PowerSeries (ℤ⟦X⟧)) {d B : ℕ} (hB : d + 2 ≤ B) :
    (evalTriangular g).coeff d =
      ∑ N ∈ Finset.range B, (g.coeff N * x5 ^ (N * (N - 1) / 2)).coeff d := by
  rw [evalTriangular, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.range_mono hB) fun N _ hNd ↦ ?_
  rw [Finset.mem_range] at hNd
  have hmul : 2 * (d + 1) ≤ N * (N - 1) :=
    (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_le_mul_left _ (by omega))
  exact coeff_mul_x5_pow_eq_zero _ (by omega)

private theorem evalTriangular_add (f g : PowerSeries (ℤ⟦X⟧)) :
    evalTriangular (f + g) = evalTriangular f + evalTriangular g := by
  ext d; simp [evalTriangular, add_mul, Finset.sum_add_distrib]

private theorem evalTriangular_sub (f g : PowerSeries (ℤ⟦X⟧)) :
    evalTriangular (f - g) = evalTriangular f - evalTriangular g := by
  ext d; simp [evalTriangular, sub_mul, Finset.sum_sub_distrib]

private theorem evalTriangular_CZ_mul (c : ℤ⟦X⟧) (g : PowerSeries (ℤ⟦X⟧)) :
    evalTriangular (CZ c * g) = c * evalTriangular g := by
  ext d; rw [coeff_evalTriangular_of_le _ (le_refl (d + 2)), PowerSeries.coeff_mul]
  have hrw : ∑ p ∈ Finset.antidiagonal d, c.coeff p.1 * (evalTriangular g).coeff p.2 =
      ∑ p ∈ Finset.antidiagonal d, ∑ N ∈ Finset.range (d + 2),
        c.coeff p.1 * (g.coeff N * x5 ^ (N * (N - 1) / 2)).coeff p.2 :=
    Finset.sum_congr rfl fun p hp ↦ by
      have := Finset.mem_antidiagonal.mp hp
      rw [coeff_evalTriangular_of_le g (by omega : p.2 + 2 ≤ d + 2), Finset.mul_sum]
  rw [hrw, Finset.sum_comm]
  exact Finset.sum_congr rfl fun N _ ↦ by rw [← PowerSeries.coeff_mul, PowerSeries.coeff_C_mul,
    mul_assoc]

private theorem evalTriangular_rescale_sub (g : PowerSeries (ℤ⟦X⟧)) :
    evalTriangular (PowerSeries.rescale x5 g - ZZ * g) = 0 := by
  have htri (N : ℕ) : N + N * (N - 1) / 2 = (N + 1) * N / 2 := by
    induction N with
    | zero => rfl
    | succ m _ =>
      rw [Nat.add_sub_cancel, show (m + 2) * (m + 1) = (m + 1) * m + (m + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ (by decide : 0 < 2), add_comm]
  rw [evalTriangular_sub, sub_eq_zero]; ext d
  rw [coeff_evalTriangular_of_le (PowerSeries.rescale x5 g) (le_refl (d + 2)),
    coeff_evalTriangular_of_le (ZZ * g) (Nat.le_succ (d + 2))]
  conv_rhs => rw [Finset.sum_range_succ']
  rw [ZZ, PowerSeries.coeff_zero_X_mul, zero_mul, map_zero, add_zero]
  exact Finset.sum_congr rfl fun N _ ↦ by
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_succ_X_mul, mul_right_comm, ← pow_add, htri N,
      Nat.add_sub_cancel, mul_comm (x5 ^ _)]

private def EqModX (K : ℕ) (f g : PowerSeries (ℤ⟦X⟧)) : Prop :=
  ∀ N d, d < K → (f.coeff N).coeff d = (g.coeff N).coeff d
private theorem EqModX.refl (K : ℕ) (f : PowerSeries (ℤ⟦X⟧)) : EqModX K f f := fun _ _ _ ↦ rfl
private theorem EqModX.symm {K : ℕ} {f g : PowerSeries (ℤ⟦X⟧)} (h : EqModX K f g) : EqModX K g f :=
  fun N d hd ↦ (h N d hd).symm
private theorem EqModX.trans {K : ℕ} {f g k : PowerSeries (ℤ⟦X⟧)} (h₁ : EqModX K f g)
    (h₂ : EqModX K g k) : EqModX K f k := fun N d hd ↦ (h₁ N d hd).trans (h₂ N d hd)
private theorem EqModX.sub {K : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries (ℤ⟦X⟧)}
    (hf : EqModX K f₁ f₂) (hg : EqModX K g₁ g₂) : EqModX K (f₁ - g₁) (f₂ - g₂) :=
  fun N d hd ↦ by simp only [map_sub, hf N d hd, hg N d hd]
private theorem EqModX.mono {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {f g : PowerSeries (ℤ⟦X⟧)}
    (h : EqModX K₂ f g) : EqModX K₁ f g := fun N d hd ↦ h N d (lt_of_lt_of_le hd hK)

private theorem EqModX.mul {K : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries (ℤ⟦X⟧)}
    (hf : EqModX K f₁ f₂) (hg : EqModX K g₁ g₂) : EqModX K (f₁ * g₁) (f₂ * g₂) := by
  intro N d hd; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have := Finset.mem_antidiagonal.mp hq; rw [hf p.1 q.1 (by omega), hg p.2 q.2 (by omega)]

private theorem EqModX.evalTriangular_coeff {K d : ℕ} {f g : PowerSeries (ℤ⟦X⟧)}
    (h : EqModX K f g) (hd : d < K) : (evalTriangular f).coeff d = (evalTriangular g).coeff d := by
  simp only [evalTriangular, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have := Finset.mem_antidiagonal.mp hq; rw [h N q.1 (by omega)]

private theorem eqModX_prod {K : ℕ} {ι : Type*} (s : Finset ι) (F : ι → PowerSeries (ℤ⟦X⟧))
    (hF : ∀ i ∈ s, EqModX K (F i) 1) : EqModX K (∏ i ∈ s, F i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact EqModX.refl K 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mul_one (1 : PowerSeries (ℤ⟦X⟧))]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem eqModX_one_add {M : ℕ} (c : ℤ⟦X⟧) :
    EqModX (5 * M) (1 + CZ (c * x5 ^ M) * ZZ) 1 := by
  intro N d hd
  simp only [CZ, ZZ, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  rcases eq_or_ne N 1 with rfl | hN <;> [simp [coeff_mul_x5_pow_eq_zero c hd]; simp [hN]]

private theorem eqModX_geomZ1 {M : ℕ} (c : ℤ⟦X⟧) : EqModX (5 * M) (geomZ1 (c * x5 ^ M)) 1 := by
  intro N d hd; rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [geomZ1]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    simp only [geomZ1, coeff_geomInv, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
      pow_succ, show (c * x5 ^ M) ^ k * (c * x5 ^ M) = ((c * x5 ^ M) ^ k * c) * x5 ^ M by ring]
    exact coeff_mul_x5_pow_eq_zero _ hd

private theorem eqModX_geomZ2 {M : ℕ} (c : ℤ⟦X⟧) : EqModX (5 * M) (geomZ2 (c * x5 ^ M)) 1 := by
  intro N d hd; rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [geomZ2, aabGeomZ2]
  · simp only [geomZ2, aabGeomZ2, PowerSeries.coeff_mk, PowerSeries.coeff_one, hN.ne', ↓reduceIte]
    split_ifs with hmod
    · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N / 2 ≠ 0)
      rw [hk_eq, pow_succ,
        show (c * x5 ^ M) ^ k * (c * x5 ^ M) = ((c * x5 ^ M) ^ k * c) * x5 ^ M by ring]
      exact coeff_mul_x5_pow_eq_zero _ hd
    · rfl

private theorem eqModX_prod_shift1 {K M : ℕ} (hM : 1 ≤ M) (g : ℕ → PowerSeries (ℤ⟦X⟧))
    (u : PowerSeries (ℤ⟦X⟧)) (hu : u * g 0 = 1) (ht : EqModX K (g M) 1) :
    EqModX K (∏ j ∈ Finset.range M, g (j + 1)) (u * ∏ j ∈ Finset.range M, g j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : M ≠ 0)
  rw [Finset.prod_range_succ, Finset.prod_range_succ' g m,
    show (∏ k ∈ Finset.range m, g (k + 1)) * g (m + 1) =
      (u * ((∏ k ∈ Finset.range m, g (k + 1)) * g 0)) * g (m + 1) by
      calc _ = (u * g 0) * (∏ k ∈ Finset.range m, g (k + 1)) * g (m + 1) := by rw [hu, one_mul]
        _ = _ := by ring]
  simpa [mul_one] using (EqModX.refl K _).mul ht

private theorem eqModX_CZ_pow_mul {K M : ℕ} {f g : PowerSeries (ℤ⟦X⟧)} (h : EqModX K f g) :
    EqModX (K + M) (CZ ((X : ℤ⟦X⟧) ^ M) * f) (CZ ((X : ℤ⟦X⟧) ^ M) * g) := by
  intro N d hd
  rw [CZ, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with hM
  · exact h N (d - M) (by omega)
  · rfl

private theorem eqModX_prod_trunc {K N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (f : ℕ → PowerSeries (ℤ⟦X⟧)) (hf : ∀ m, N₁ ≤ m → EqModX K (f m) 1) :
    EqModX K (∏ m ∈ Finset.range N₂, f m) (∏ m ∈ Finset.range N₁, f m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Finset.prod_range_add]
  have h1 : EqModX K (∏ x ∈ Finset.range k, f (N₁ + x)) 1 :=
    eqModX_prod _ _ fun x _ ↦ hf (N₁ + x) (Nat.le_add_right N₁ x)
  simpa only [mul_one] using (EqModX.refl K _).mul h1

private noncomputable def numFactor (m : ℕ) (A B C D : ℤ⟦X⟧) : PowerSeries (ℤ⟦X⟧) :=
  (1 + CZ (A * B * x5 ^ m) * ZZ) * (1 + CZ (A * C * x5 ^ m) * ZZ) *
    (1 + CZ (A * D * x5 ^ m) * ZZ) * (1 + CZ (B * C * x5 ^ m) * ZZ) *
    (1 + CZ (B * D * x5 ^ m) * ZZ) * (1 + CZ (C * D * x5 ^ m) * ZZ)
private noncomputable def linDenFactor (m : ℕ) (A B C D : ℤ⟦X⟧) : PowerSeries (ℤ⟦X⟧) :=
  geomZ1 (A * x5 ^ m) * geomZ1 (B * x5 ^ m) * geomZ1 (C * x5 ^ m) * geomZ1 (D * x5 ^ m)

private noncomputable def pHatFin (M : ℕ) (A B C D q4 : ℤ⟦X⟧) : PowerSeries (ℤ⟦X⟧) :=
  (∏ m ∈ Finset.range M, numFactor m A B C D) * (∏ m ∈ Finset.range M, linDenFactor m A B C D) *
    (∏ m ∈ Finset.range M, geomZ2 (q4 * x5 ^ m))
private noncomputable def rTilde (A B C D : ℤ⟦X⟧) : PowerSeries (ℤ⟦X⟧) :=
  let e1 := A + B + C + D; let e4 := A * B * C * D
  let e3 := A * B * C + A * B * D + A * C * D + B * C * D
  CZ (x5 ^ 3) + ZZ ^ 2 * CZ (x5 ^ 2 * e3 - x5 * e4) +
    ZZ ^ 3 * CZ (x5 * e4 * e1 - x5 ^ 2 * e4) + ZZ ^ 5 * CZ (e4 ^ 2)
private noncomputable def fScaled (M : ℕ) (A B C D q4 : ℤ⟦X⟧) : PowerSeries (ℤ⟦X⟧) :=
  rTilde A B C D * pHatFin M A B C D q4
private noncomputable def tScaled (M : ℕ) (A B C D q4 : ℤ⟦X⟧) : PowerSeries (ℤ⟦X⟧) :=
  -CZ A * (CZ x5 + ZZ * CZ (B * C)) * (CZ x5 + ZZ * CZ (B * D)) *
    (CZ x5 + ZZ * CZ (C * D)) * pHatFin M A B C D q4
private noncomputable def pCore (M : ℕ) (A B C D q4 : ℤ⟦X⟧) : PowerSeries (ℤ⟦X⟧) :=
  (∏ k ∈ Finset.range (M - 1), numFactor (k + 1) A B C D) *
    (∏ m ∈ Finset.range M, linDenFactor m A B C D) * (∏ m ∈ Finset.range M, geomZ2 (q4 * x5 ^ m))

private theorem pHatFin_eq_pCore {M : ℕ} (hM : 1 ≤ M) (A B C D q4 : ℤ⟦X⟧) :
    pHatFin M A B C D q4 = numFactor 0 A B C D * pCore M A B C D q4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : M ≠ 0)
  simp only [pHatFin, pCore, Nat.add_sub_cancel, Finset.prod_range_succ']; ring

private theorem eqModX_pHatFin_shift {M : ℕ} (hM : 1 ≤ M) (A B C D q4 : ℤ⟦X⟧) :
    EqModX (5 * M) (pHatFin M (A * x5) B C D (q4 * x5))
      ((1 + CZ (B * C) * ZZ) * (1 + CZ (B * D) * ZZ) * (1 + CZ (C * D) * ZZ) *
        (1 - CZ A * ZZ) * (1 - CZ q4 * ZZ ^ 2) * pCore M A B C D q4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : M ≠ 0)
  let numA (k : ℕ) := (1 + CZ (A * B * x5 ^ k) * ZZ) * (1 + CZ (A * C * x5 ^ k) * ZZ) *
    (1 + CZ (A * D * x5 ^ k) * ZZ)
  let numBCD (k : ℕ) := (1 + CZ (B * C * x5 ^ k) * ZZ) * (1 + CZ (B * D * x5 ^ k) * ZZ) *
    (1 + CZ (C * D * x5 ^ k) * ZZ)
  have hnum : EqModX (5 * (m + 1)) (∏ j ∈ Finset.range (m + 1), numFactor j (A * x5) B C D)
      (numBCD 0 * ∏ j ∈ Finset.range m, numFactor (j + 1) A B C D) := by
    have hf (j : ℕ) : numFactor j (A * x5) B C D = numA (j + 1) * numBCD j := by
      simp only [numFactor, numA, numBCD, pow_succ', map_mul]; ring
    have hc : (∏ j ∈ Finset.range m, numA (j + 1)) * (∏ j ∈ Finset.range m, numBCD (j + 1)) =
        ∏ j ∈ Finset.range m, numFactor (j + 1) A B C D := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [numFactor, numA, numBCD]; ring
    have ht : EqModX (5 * (m + 1)) (numA (m + 1)) 1 := by
      simpa [numA, mul_one] using
        ((eqModX_one_add (A * B)).mul (eqModX_one_add (A * C))).mul (eqModX_one_add (A * D))
    simp_rw [hf, Finset.prod_mul_distrib, Finset.prod_range_succ (fun j ↦ numA (j + 1)),
      Finset.prod_range_succ' numBCD]
    rw [show ((∏ k ∈ Finset.range m, numA (k + 1)) * numA (m + 1)) *
        ((∏ k ∈ Finset.range m, numBCD (k + 1)) * numBCD 0) =
        (numBCD 0 * ((∏ k ∈ Finset.range m, numA (k + 1)) *
          (∏ k ∈ Finset.range m, numBCD (k + 1)))) * numA (m + 1) by ring, hc]
    simpa [mul_one] using (EqModX.refl _ _).mul ht
  have hden : EqModX (5 * (m + 1)) (∏ j ∈ Finset.range (m + 1), linDenFactor j (A * x5) B C D)
      ((1 - CZ A * ZZ) * ∏ j ∈ Finset.range (m + 1), linDenFactor j A B C D) := by
    have hf (j : ℕ) : linDenFactor j (A * x5) B C D = geomZ1 (A * x5 ^ (j + 1)) *
        (geomZ1 (B * x5 ^ j) * geomZ1 (C * x5 ^ j) * geomZ1 (D * x5 ^ j)) := by
      simp only [linDenFactor, pow_succ', mul_assoc]
    have hg : (∏ j ∈ Finset.range (m + 1), geomZ1 (A * x5 ^ j)) *
        (((∏ j ∈ Finset.range (m + 1), geomZ1 (B * x5 ^ j)) *
          (∏ j ∈ Finset.range (m + 1), geomZ1 (C * x5 ^ j))) *
          ∏ j ∈ Finset.range (m + 1), geomZ1 (D * x5 ^ j)) =
        ∏ j ∈ Finset.range (m + 1), linDenFactor j A B C D := by
      simp only [← Finset.prod_mul_distrib, linDenFactor]
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    simp_rw [hf, Finset.prod_mul_distrib]
    have hs := eqModX_prod_shift1 (Nat.succ_pos m) (fun j ↦ geomZ1 (A * x5 ^ j))
      (1 - CZ A * ZZ) (by simpa using mul_geomZ1 A) (eqModX_geomZ1 A)
    convert hs.mul (EqModX.refl _ _) using 1; rw [mul_assoc, hg]
  have hq4 : EqModX (5 * (m + 1)) (∏ j ∈ Finset.range (m + 1), geomZ2 (q4 * x5 * x5 ^ j))
      ((1 - CZ q4 * ZZ ^ 2) * ∏ j ∈ Finset.range (m + 1), geomZ2 (q4 * x5 ^ j)) := by
    have hf (j : ℕ) : q4 * x5 * x5 ^ j = q4 * x5 ^ (j + 1) := by rw [pow_succ']; ring
    simp_rw [hf]
    exact eqModX_prod_shift1 (Nat.succ_pos m) (fun j ↦ geomZ2 (q4 * x5 ^ j))
      (1 - CZ q4 * ZZ ^ 2) (by simpa using mul_geomZ2 q4) (eqModX_geomZ2 q4)
  convert (hnum.mul hden).mul hq4 using 1
  · simp only [pHatFin]
  · simp only [numBCD, pCore, pow_zero, mul_one, Nat.add_sub_cancel]; ring

private theorem eqModX_rescale_pHatFin {M : ℕ} (hM : 2 ≤ M) (A B C D q4 : ℤ⟦X⟧) :
    EqModX (5 * M) (PowerSeries.rescale x5 (pHatFin M A B C D q4))
      ((1 - CZ A * ZZ) * (1 - CZ B * ZZ) * (1 - CZ C * ZZ) * (1 - CZ D * ZZ) *
        (1 - CZ q4 * ZZ ^ 2) * (1 - CZ (q4 * x5) * ZZ ^ 2) * pCore M A B C D q4) := by
  have hM1 : 1 ≤ M := by omega
  have hr_mul : ∀ f g : PowerSeries (ℤ⟦X⟧),
      PowerSeries.rescale x5 (f * g) = PowerSeries.rescale x5 f * PowerSeries.rescale x5 g :=
    fun f g ↦ (PowerSeries.rescale x5).map_mul f g
  have hr_prod : ∀ (s : Finset ℕ) (f : ℕ → PowerSeries (ℤ⟦X⟧)),
      PowerSeries.rescale x5 (∏ m ∈ s, f m) = ∏ m ∈ s, PowerSeries.rescale x5 (f m) :=
    fun s f ↦ map_prod (PowerSeries.rescale x5) f s
  have hr_one (c : ℤ⟦X⟧) : PowerSeries.rescale x5 (1 + CZ c * ZZ) = 1 + CZ (c * x5) * ZZ := by
    rw [map_add, map_one, map_mul, PowerSeries.rescale_C, rescale_ZZ, ← mul_assoc, ← CZ.map_mul]
  have hr_num (j : ℕ) :
      PowerSeries.rescale x5 (numFactor j A B C D) = numFactor (j + 1) A B C D := by
    have h1 (a b : ℤ⟦X⟧) : PowerSeries.rescale x5 (1 + CZ (a * b * x5 ^ j) * ZZ) =
        1 + CZ (a * b * x5 ^ (j + 1)) * ZZ := by
      rw [hr_one, mul_assoc, ← pow_succ]
    simp only [numFactor, hr_mul, h1]
  have hr_den (j : ℕ) :
      PowerSeries.rescale x5 (linDenFactor j A B C D) = linDenFactor (j + 1) A B C D := by
    simp only [linDenFactor, hr_mul, rescale_geomZ1]
    simp_rw [show ∀ u : ℤ⟦X⟧, x5 * (u * x5 ^ j) = u * x5 ^ (j + 1) from
      fun u ↦ by rw [pow_succ']; ring]
  have hr_q4 (j : ℕ) :
      PowerSeries.rescale x5 (geomZ2 (q4 * x5 ^ j)) = geomZ2 (q4 * x5 ^ (j + 2)) := by
    rw [rescale_geomZ2]; congr 1; ring
  have hnum : EqModX (5 * M) (∏ j ∈ Finset.range M, numFactor (j + 1) A B C D)
      (∏ k ∈ Finset.range (M - 1), numFactor (k + 1) A B C D) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : M ≠ 0)
    rw [Nat.add_sub_cancel, Finset.prod_range_succ]
    have hn : EqModX (5 * (m + 1)) (numFactor (m + 1) A B C D) 1 := by
      simpa [numFactor, mul_one] using
        (((((eqModX_one_add (A * B)).mul (eqModX_one_add (A * C))).mul
          (eqModX_one_add (A * D))).mul (eqModX_one_add (B * C))).mul
          (eqModX_one_add (B * D))).mul (eqModX_one_add (C * D))
    simpa [mul_one] using (EqModX.refl _ _).mul hn
  have hden : EqModX (5 * M) (∏ j ∈ Finset.range M, linDenFactor (j + 1) A B C D)
      ((1 - CZ A * ZZ) * (1 - CZ B * ZZ) * (1 - CZ C * ZZ) * (1 - CZ D * ZZ) *
        ∏ j ∈ Finset.range M, linDenFactor j A B C D) := by
    refine eqModX_prod_shift1 hM1 (fun j ↦ linDenFactor j A B C D) _ ?_ ?_
    · simp only [linDenFactor, pow_zero, mul_one]
      calc _ = ((1 - CZ A * ZZ) * geomZ1 A) * ((1 - CZ B * ZZ) * geomZ1 B) *
            ((1 - CZ C * ZZ) * geomZ1 C) * ((1 - CZ D * ZZ) * geomZ1 D) := by ring
        _ = 1 := by rw [mul_geomZ1, mul_geomZ1, mul_geomZ1, mul_geomZ1]; ring
    · simpa [linDenFactor, mul_one] using
        (((eqModX_geomZ1 A).mul (eqModX_geomZ1 B)).mul (eqModX_geomZ1 C)).mul (eqModX_geomZ1 D)
  have hq4 : EqModX (5 * M) (∏ j ∈ Finset.range M, geomZ2 (q4 * x5 ^ (j + 2)))
      ((1 - CZ q4 * ZZ ^ 2) * (1 - CZ (q4 * x5) * ZZ ^ 2) *
        ∏ j ∈ Finset.range M, geomZ2 (q4 * x5 ^ j)) := by
    have hs1 := eqModX_prod_shift1 hM1 (fun j ↦ geomZ2 (q4 * x5 ^ (j + 1)))
      (1 - CZ (q4 * x5) * ZZ ^ 2) (by simpa using mul_geomZ2 (q4 * x5))
      (by rw [show q4 * x5 ^ (M + 1) = (q4 * x5) * x5 ^ M by ring]; exact eqModX_geomZ2 (q4 * x5))
    have hs2 := eqModX_prod_shift1 hM1 (fun j ↦ geomZ2 (q4 * x5 ^ j))
      (1 - CZ q4 * ZZ ^ 2) (by simpa using mul_geomZ2 q4) (eqModX_geomZ2 q4)
    have hrhs : (1 - CZ (q4 * x5) * ZZ ^ 2) * ((1 - CZ q4 * ZZ ^ 2) *
          ∏ j ∈ Finset.range M, geomZ2 (q4 * x5 ^ j)) =
        (1 - CZ q4 * ZZ ^ 2) * (1 - CZ (q4 * x5) * ZZ ^ 2) *
          ∏ j ∈ Finset.range M, geomZ2 (q4 * x5 ^ j) := by ring
    exact hrhs ▸ hs1.trans ((EqModX.refl (5 * M) (1 - CZ (q4 * x5) * ZZ ^ 2)).mul hs2)
  have htot := (hnum.mul hden).mul hq4
  have hrhs2 : ((∏ k ∈ Finset.range (M - 1), numFactor (k + 1) A B C D) *
        ((1 - CZ A * ZZ) * (1 - CZ B * ZZ) * (1 - CZ C * ZZ) * (1 - CZ D * ZZ) *
          ∏ j ∈ Finset.range M, linDenFactor j A B C D)) *
        ((1 - CZ q4 * ZZ ^ 2) * (1 - CZ (q4 * x5) * ZZ ^ 2) *
          ∏ j ∈ Finset.range M, geomZ2 (q4 * x5 ^ j)) =
      (1 - CZ A * ZZ) * (1 - CZ B * ZZ) * (1 - CZ C * ZZ) * (1 - CZ D * ZZ) *
        (1 - CZ q4 * ZZ ^ 2) * (1 - CZ (q4 * x5) * ZZ ^ 2) * pCore M A B C D q4 := by
    rw [pCore]; ring
  rw [pHatFin, hr_mul, hr_mul, hr_prod, hr_prod, hr_prod]
  simp only [hr_num, hr_den, hr_q4]
  exact hrhs2 ▸ htot

private theorem coeff_evalTriangular_fScaled_step {M d : ℕ} (hM : 2 ≤ M)
    (hd : d + 20 < 5 * M) {A B C D q4 : ℤ⟦X⟧} (hq4 : q4 * x5 ^ 2 = A * B * C * D) :
    (evalTriangular (fScaled M A B C D q4)).coeff d =
      ((1 + A) * evalTriangular (fScaled M (A * x5) B C D (q4 * x5))).coeff d := by
  have hM1 : 1 ≤ M := by omega
  have hc_q4 : CZ q4 * CZ x5 ^ 2 = CZ A * CZ B * CZ C * CZ D := by
    simpa only [map_mul, map_pow] using congrArg CZ hq4
  let U1 := (1 + CZ (B * C) * ZZ) * (1 + CZ (B * D) * ZZ) * (1 + CZ (C * D) * ZZ)
  let V1 := CZ (x5 ^ 4) * (U1 * (1 - CZ A * ZZ) * (1 - CZ q4 * ZZ ^ 2))
  let V2 := CZ (x5 ^ 4) * ((1 - CZ A * ZZ) * (1 - CZ B * ZZ) * (1 - CZ C * ZZ) * (1 - CZ D * ZZ) *
    (1 - CZ q4 * ZZ ^ 2) * (1 - CZ (q4 * x5) * ZZ ^ 2))
  let W := CZ (x5 ^ 4) * (-CZ A * (CZ x5 + ZZ * CZ (B * C)) * (CZ x5 + ZZ * CZ (B * D)) *
    (CZ x5 + ZZ * CZ (C * D)) * numFactor 0 A B C D)
  have hpoly : CZ (x5 ^ 4) * rTilde A B C D * numFactor 0 A B C D -
      CZ (1 + A) * rTilde (A * x5) B C D * V1 =
      (-CZ A * CZ (x5 ^ 3) * U1) * V2 - ZZ * W := by
    have hp2 : V1 = CZ x5 ^ 2 * U1 * (1 - CZ A * ZZ) *
        (CZ x5 ^ 2 - CZ A * CZ B * CZ C * CZ D * ZZ ^ 2) := by
      dsimp only [V1]; rw [map_pow]
      calc _ = CZ x5 ^ 2 * U1 * (1 - CZ A * ZZ) * (CZ x5 ^ 2 - (CZ q4 * CZ x5 ^ 2) * ZZ ^ 2) := by
            ring
        _ = _ := by rw [hc_q4]
    have hdex : V2 = (1 - CZ A * ZZ) * (1 - CZ B * ZZ) * (1 - CZ C * ZZ) * (1 - CZ D * ZZ) *
        (CZ x5 ^ 2 - CZ A * CZ B * CZ C * CZ D * ZZ ^ 2) *
        (CZ x5 ^ 2 - CZ A * CZ B * CZ C * CZ D * CZ x5 * ZZ ^ 2) := by
      dsimp only [V2]; rw [map_pow, map_mul]
      calc _ = (1 - CZ A * ZZ) * (1 - CZ B * ZZ) * (1 - CZ C * ZZ) * (1 - CZ D * ZZ) *
            (CZ x5 ^ 2 - (CZ q4 * CZ x5 ^ 2) * ZZ ^ 2) *
            (CZ x5 ^ 2 - (CZ q4 * CZ x5 ^ 2) * CZ x5 * ZZ ^ 2) := by ring
        _ = _ := by rw [hc_q4]
    rw [hp2, hdex]
    simp only [U1, W, rTilde, numFactor, pow_zero, mul_one, map_add, map_sub, map_mul, map_pow,
      map_one]; ring
  have hlhs : EqModX (5 * M)
      (CZ (x5 ^ 4) * (fScaled M A B C D q4 - CZ (1 + A) * fScaled M (A * x5) B C D (q4 * x5)))
      ((CZ (x5 ^ 4) * rTilde A B C D * numFactor 0 A B C D -
        CZ (1 + A) * rTilde (A * x5) B C D * V1) * pCore M A B C D q4) := by
    rw [show CZ (x5 ^ 4) * (fScaled M A B C D q4 -
        CZ (1 + A) * fScaled M (A * x5) B C D (q4 * x5)) =
        CZ (x5 ^ 4) * rTilde A B C D * numFactor 0 A B C D * pCore M A B C D q4 -
          CZ (1 + A) * rTilde (A * x5) B C D * CZ (x5 ^ 4) *
            pHatFin M (A * x5) B C D (q4 * x5) by rw [fScaled, fScaled, pHatFin_eq_pCore hM1]; ring,
      sub_mul]
    refine (EqModX.refl (5 * M) _).sub ?_
    convert (EqModX.refl (5 * M) (CZ (1 + A) * rTilde (A * x5) B C D * CZ (x5 ^ 4))).mul
      (eqModX_pHatFin_shift hM1 A B C D q4) using 1; dsimp only [V1, U1]; ring
  have hrhs : EqModX (5 * M)
      (CZ (x5 ^ 4) * (PowerSeries.rescale x5 (tScaled M A B C D q4) - ZZ * tScaled M A B C D q4))
      (((-CZ A * CZ (x5 ^ 3) * U1) * V2 - ZZ * W) * pCore M A B C D q4) := by
    have ht_rs : PowerSeries.rescale x5 (tScaled M A B C D q4) =
        (-CZ A * CZ (x5 ^ 3) * U1) * PowerSeries.rescale x5 (pHatFin M A B C D q4) := by
      simp only [tScaled, U1, map_mul, map_neg, map_add, PowerSeries.rescale_C, rescale_ZZ, map_pow]
      ring
    rw [show CZ (x5 ^ 4) * (PowerSeries.rescale x5 (tScaled M A B C D q4) -
        ZZ * tScaled M A B C D q4) =
        CZ (x5 ^ 4) * (-CZ A * CZ (x5 ^ 3) * U1) * PowerSeries.rescale x5 (pHatFin M A B C D q4) -
        ZZ * W * pCore M A B C D q4 by rw [ht_rs, tScaled, pHatFin_eq_pCore hM1]; dsimp [W]; ring,
      sub_mul]
    refine EqModX.sub ?_ (EqModX.refl (5 * M) _)
    convert (EqModX.refl (5 * M) (CZ (x5 ^ 4) * (-CZ A * CZ (x5 ^ 3) * U1))).mul
      (eqModX_rescale_pHatFin hM A B C D q4) using 1; dsimp only [V2]; ring
  rw [hpoly] at hlhs
  have heq := (hlhs.trans hrhs.symm).evalTriangular_coeff hd
  rw [evalTriangular_CZ_mul, evalTriangular_CZ_mul, evalTriangular_rescale_sub, mul_zero,
    map_zero, evalTriangular_sub, evalTriangular_CZ_mul,
    show x5 ^ 4 = (X : ℤ⟦X⟧) ^ 20 by rw [x5_eq, ← pow_mul], PowerSeries.coeff_X_pow_mul,
    map_sub, sub_eq_zero] at heq
  exact heq

private theorem fScaled_rot (M : ℕ) (A B C D q4 : ℤ⟦X⟧) :
    fScaled M B C D A q4 = fScaled M A B C D q4 := by
  have hr : rTilde B C D A = rTilde A B C D := by
    simp only [rTilde, map_add, map_sub, map_mul, map_pow]; ring
  have hn (m : ℕ) : numFactor m B C D A = numFactor m A B C D := by
    simp only [numFactor, map_mul]; ring
  have hd (m : ℕ) : linDenFactor m B C D A = linDenFactor m A B C D := by
    simp only [linDenFactor]; ring
  simp only [fScaled, pHatFin, hr, hn, hd]

private theorem fScaled_rot_step {M : ℕ} (hM : 2 ≤ M) {A B C D q4 : ℤ⟦X⟧}
    (hq4 : q4 * x5 ^ 2 = A * B * C * D) :
    ∀ d < 5 * M - 20, (evalTriangular (fScaled M A B C D q4)).coeff d =
      ((1 + A) * evalTriangular (fScaled M B C D (A * x5) (q4 * x5))).coeff d := fun d hd ↦ by
  rw [coeff_evalTriangular_fScaled_step hM (by omega) hq4, ← fScaled_rot M (A * x5) B C D]

private theorem coeff_mul_congr_below {K : ℕ} {a g₁ g₂ : ℤ⟦X⟧}
    (hg : ∀ d < K, g₁.coeff d = g₂.coeff d) {d : ℕ} (hd : d < K) :
    (a * g₁).coeff d = (a * g₂).coeff d := by
  simp only [PowerSeries.coeff_mul]
  exact Finset.sum_congr rfl fun p hp ↦ by
    have := Finset.mem_antidiagonal.mp hp; rw [hg p.2 (by omega)]

private noncomputable def roundFactor (k : ℕ) : ℤ⟦X⟧ :=
  (1 + (X : ℤ⟦X⟧) ^ (5 * k + 1)) * (1 + (X : ℤ⟦X⟧) ^ (5 * k + 2)) *
    (1 + (X : ℤ⟦X⟧) ^ (5 * k + 3)) * (1 + (X : ℤ⟦X⟧) ^ (5 * k + 4))

private theorem coeff_evalTriangular_fScaled_iter (K : ℕ) {M : ℕ} (hM : 2 ≤ M) :
    ∀ d, d + 20 < 5 * M →
      (evalTriangular (fScaled M X (X ^ 2) (X ^ 3) (X ^ 4) 1)).coeff d =
        ((∏ k ∈ Finset.range K, roundFactor k) *
          evalTriangular (fScaled M (X * x5 ^ K) (X ^ 2 * x5 ^ K) (X ^ 3 * x5 ^ K)
            (X ^ 4 * x5 ^ K) (x5 ^ (4 * K)))).coeff d := by
  induction K with
  | zero => intro d _; simp
  | succ k ih =>
    intro d hd; rw [ih d hd, Finset.prod_range_succ, mul_assoc]
    refine coeff_mul_congr_below (K := 5 * M - 20) (fun d' hd' ↦ ?_) (by omega)
    let Ak := (X : ℤ⟦X⟧) * x5 ^ k; let Bk := (X : ℤ⟦X⟧) ^ 2 * x5 ^ k
    let Ck := (X : ℤ⟦X⟧) ^ 3 * x5 ^ k; let Dk := (X : ℤ⟦X⟧) ^ 4 * x5 ^ k; let qk := x5 ^ (4 * k)
    have hq0 : qk * x5 ^ 2 = Ak * Bk * Ck * Dk := by simp only [Ak, Bk, Ck, Dk, qk, x5_eq]; ring
    rw [fScaled_rot_step hM hq0 d' hd',
      coeff_mul_congr_below (fScaled_rot_step hM (by linear_combination x5 * hq0)) hd',
      ← mul_assoc,
      coeff_mul_congr_below (fScaled_rot_step hM (by linear_combination x5 ^ 2 * hq0)) hd',
      ← mul_assoc,
      coeff_mul_congr_below (fScaled_rot_step hM (by linear_combination x5 ^ 3 * hq0)) hd',
      ← mul_assoc]
    have hrf : (1 + Ak) * (1 + Bk) * (1 + Ck) * (1 + Dk) = roundFactor k := by
      simp only [Ak, Bk, Ck, Dk, roundFactor, x5_eq, ← pow_mul, pow_add, pow_one]; ring
    rw [hrf, show Ak * x5 = X * x5 ^ (k + 1) by simp [Ak, pow_succ]; ring,
      show Bk * x5 = X ^ 2 * x5 ^ (k + 1) by simp [Bk, pow_succ]; ring,
      show Ck * x5 = X ^ 3 * x5 ^ (k + 1) by simp [Ck, pow_succ]; ring,
      show Dk * x5 = X ^ 4 * x5 ^ (k + 1) by simp [Dk, pow_succ]; ring,
      show qk * x5 * x5 * x5 * x5 = x5 ^ (4 * (k + 1)) by simp [qk, mul_add, pow_add]; ring]

private theorem coeff_evalTriangular_fScaled_eq_reg (n : ℕ) :
    (evalTriangular (fScaled (n + 8) X (X ^ 2) (X ^ 3) (X ^ 4) 1)).coeff (n + 15) =
      (regularPartitionsSeries ℤ 5 2).coeff n := by
  let K := n + 4; let M := n + 8
  rw [coeff_evalTriangular_fScaled_iter K (by omega) (n + 15) (by omega)]
  let AK := (X : ℤ⟦X⟧) * x5 ^ K; let BK := (X : ℤ⟦X⟧) ^ 2 * x5 ^ K
  let CK := (X : ℤ⟦X⟧) ^ 3 * x5 ^ K; let DK := (X : ℤ⟦X⟧) ^ 4 * x5 ^ K; let qK := x5 ^ (4 * K)
  have hc_num (m : ℕ) : EqModX (5 * K) (numFactor m AK BK CK DK) 1 := by
    have rw2 (a b : ℤ⟦X⟧) : (a * x5 ^ K) * (b * x5 ^ K) * x5 ^ m =
        (a * b * x5 ^ K * x5 ^ m) * x5 ^ K := by ring
    dsimp only [numFactor, AK, BK, CK, DK]
    rw [rw2 X (X ^ 2), rw2 X (X ^ 3), rw2 X (X ^ 4), rw2 (X ^ 2) (X ^ 3), rw2 (X ^ 2) (X ^ 4),
      rw2 (X ^ 3) (X ^ 4)]
    simpa only [mul_one] using (((((eqModX_one_add _).mul (eqModX_one_add _)).mul
      (eqModX_one_add _)).mul (eqModX_one_add _)).mul (eqModX_one_add _)).mul (eqModX_one_add _)
  have hc_den (m : ℕ) : EqModX (5 * K) (linDenFactor m AK BK CK DK) 1 := by
    have rw1 (a : ℤ⟦X⟧) : (a * x5 ^ K) * x5 ^ m = (a * x5 ^ m) * x5 ^ K := by ring
    dsimp only [linDenFactor, AK, BK, CK, DK]; rw [rw1 X, rw1 (X ^ 2), rw1 (X ^ 3), rw1 (X ^ 4)]
    simpa only [mul_one] using (((eqModX_geomZ1 _).mul (eqModX_geomZ1 _)).mul
      (eqModX_geomZ1 _)).mul (eqModX_geomZ1 _)
  have hc_q (m : ℕ) : EqModX (5 * K) (geomZ2 (qK * x5 ^ m)) 1 := by
    rw [show qK * x5 ^ m = (x5 ^ (3 * K) * x5 ^ m) * x5 ^ K by
      simp only [qK, show 4 * K = 3 * K + K by omega, pow_add]; ring]
    exact eqModX_geomZ2 _
  have hc_pHat : EqModX (5 * K) (pHatFin M AK BK CK DK qK) 1 := by
    simpa only [pHatFin, mul_one] using ((eqModX_prod _ _ fun m _ ↦ hc_num m).mul
      (eqModX_prod _ _ fun m _ ↦ hc_den m)).mul (eqModX_prod _ _ fun m _ ↦ hc_q m)
  have hc_rTilde : EqModX (5 * K) (rTilde AK BK CK DK) (CZ (x5 ^ 3)) := by
    intro N d hd; rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [rTilde, CZ, ZZ]
    · set u := ((X : ℤ⟦X⟧) ^ 6 + X ^ 7 + X ^ 8 + X ^ 9) * x5 ^ (2 * K)
      set v := (X : ℤ⟦X⟧) ^ 10 * x5 ^ (3 * K)
      have hu : AK * BK * CK + AK * BK * DK + AK * CK * DK + BK * CK * DK = u * x5 ^ K := by
        simp only [u, AK, BK, CK, DK, two_mul, pow_add]; ring
      have hv : AK * BK * CK * DK = v * x5 ^ K := by
        simp only [v, AK, BK, CK, DK, show 3 * K = K + K + K by omega, pow_add]; ring
      dsimp only [rTilde]; rw [hu, hv,
        show x5 ^ 2 * (u * x5 ^ K) - x5 * (v * x5 ^ K) = (x5 ^ 2 * u - x5 * v) * x5 ^ K by ring,
        show x5 * (v * x5 ^ K) * (AK + BK + CK + DK) - x5 ^ 2 * (v * x5 ^ K) =
          (x5 * v * (AK + BK + CK + DK) - x5 ^ 2 * v) * x5 ^ K by ring,
        show (v * x5 ^ K) ^ 2 = (v ^ 2 * x5 ^ K) * x5 ^ K by ring]
      simp only [map_add, CZ, ZZ, PowerSeries.X_pow_mul,
        PowerSeries.coeff_C_of_ne_zero (Nat.ne_of_gt hN), PowerSeries.coeff_C_mul_X_pow, zero_add]
      repeat split_ifs <;> simp [coeff_mul_x5_pow_eq_zero _ hd]
  have heval_eq : ∀ d' < 5 * K,
      (evalTriangular (fScaled M AK BK CK DK qK)).coeff d' = ((X : ℤ⟦X⟧) ^ 15).coeff d' := by
    intro d' hd'
    have hf : EqModX (5 * K) (fScaled M AK BK CK DK qK) (CZ (x5 ^ 3) * 1) := hc_rTilde.mul hc_pHat
    have he1 : evalTriangular 1 = 1 := by
      ext m; rw [evalTriangular, PowerSeries.coeff_mk, Finset.sum_range_succ']; simp
    rw [hf.evalTriangular_coeff hd', evalTriangular_CZ_mul, he1, mul_one, x5_eq, ← pow_mul]
  rw [coeff_mul_congr_below heval_eq (by omega), PowerSeries.coeff_mul_X_pow]
  let _instTop : TopologicalSpace ℤ := ⊥
  have _instDisc : DiscreteTopology ℤ := ⟨rfl⟩
  have hhp := hasProd_regularPartitionsSeries ℤ 5 (by decide : 0 < 2)
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hhp
  have hev := hhp n
  rw [nhds_discrete, SummationFilter.unconditional_filter, Filter.tendsto_pure,
    Filter.eventually_atTop] at hev
  obtain ⟨S, hS⟩ := hev
  let B := max K (S.sup id + 1)
  have hB_eq := (hS (Finset.range (5 * B)) fun i hi ↦ Finset.mem_range.mpr (by
    have : i ≤ S.sup id := Finset.le_sup (f := id) hi; dsimp [B]; omega)).symm
  let regFactor (i : ℕ) : ℤ⟦X⟧ :=
    if ¬ 5 ∣ (i + 1) then ∑ j ∈ Finset.range 2, (X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1
  have hprod5 (m : ℕ) : ∏ i ∈ Finset.range (5 * m), regFactor i =
      ∏ k ∈ Finset.range m, roundFactor k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.prod_range_add, ih, Finset.prod_range_succ]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, regFactor,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, pow_zero, mul_one,
        show ¬ 5 ∣ (5 * m + 0 + 1) by omega, show ¬ 5 ∣ (5 * m + 1 + 1) by omega,
        show ¬ 5 ∣ (5 * m + 2 + 1) by omega, show ¬ 5 ∣ (5 * m + 3 + 1) by omega,
        show 5 ∣ (5 * m + 4 + 1) from ⟨m + 1, by omega⟩, not_false_eq_true, not_true_eq_false,
        ↓reduceIte, roundFactor, show 5 * m + 0 + 1 = 5 * m + 1 by omega,
        show 5 * m + 1 + 1 = 5 * m + 2 by omega, show 5 * m + 2 + 1 = 5 * m + 3 by omega,
        show 5 * m + 3 + 1 = 5 * m + 4 by omega]
  rw [hB_eq]; change (∏ k ∈ Finset.range K, roundFactor k).coeff n =
    (∏ i ∈ Finset.range (5 * B), regFactor i).coeff n
  rw [hprod5 B]
  obtain ⟨t, htB⟩ := Nat.exists_eq_add_of_le (le_max_left K (S.sup id + 1))
  dsimp only [B]; rw [htB]
  clear hS hB_eq htB B
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, Finset.prod_range_succ _ (K + t), ih]
    have htail : ∀ d' < 5 * (K + t) + 1, (roundFactor (K + t)).coeff d' = (1 : ℤ⟦X⟧).coeff d' := by
      intro d' hd'
      have hc1 (r : ℕ) (hr : 1 ≤ r) : ∀ d'' < 5 * (K + t) + 1,
          (1 + (X : ℤ⟦X⟧) ^ (5 * (K + t) + r)).coeff d'' = (1 : ℤ⟦X⟧).coeff d'' := fun d'' hd'' ↦ by
        rw [map_add, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega), add_zero]
      simp only [roundFactor]
      rw [coeff_mul_congr_below (hc1 4 (by decide)) hd', mul_one,
        coeff_mul_congr_below (hc1 3 (by decide)) hd', mul_one,
        coeff_mul_congr_below (hc1 2 (by decide)) hd', mul_one, hc1 1 (by decide) d' hd']
    rw [coeff_mul_congr_below htail (by omega), mul_one]

private theorem tri_succ_eq (r : ℕ) : tri (r + 1) = tri r + r := rfl

private theorem tri_eq_div (N : ℕ) : tri N = N * (N - 1) / 2 := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [tri_succ_eq, ih, Nat.add_sub_cancel]
    have h : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem evalTriangular_eq_evalTri (g : PowerSeries (ℤ⟦X⟧)) :
    evalTriangular g = evalTri 5 g := by
  ext d
  rw [evalTriangular, PowerSeries.coeff_mk, coeff_evalTri_eq_sum (by decide : 1 ≤ 5) g le_rfl]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [tri_eq_div, x5_eq, qVar_def, mul_comm (g.coeff N)]

private theorem eqModX_numFactor (m : ℕ) :
    EqModX (5 * m + 3) (numFactor m X (X ^ 2) (X ^ 3) (X ^ 4)) 1 := by
  have heq1 (c : ℤ⟦X⟧) (a : ℕ) (ha : 3 ≤ a) :
      EqModX (5 * m + 3) (1 + CZ (c * (X : ℤ⟦X⟧) ^ (5 * m + a)) * ZZ) 1 := by
    intro N d hd
    simp only [CZ, ZZ, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases eq_or_ne N 1 with rfl | hN
    · have hmul : (c * (X : ℤ⟦X⟧) ^ (5 * m + a)).coeff d = 0 := by
        rw [PowerSeries.coeff_mul_X_pow', ite_eq_right_iff]; intro hle; omega
      simp [hmul]
    · simp [hN]
  have hpow (a : ℕ) : (X : ℤ⟦X⟧) ^ a * x5 ^ m = (X : ℤ⟦X⟧) ^ (5 * m + a) := by
    rw [x5_eq, ← pow_mul, ← pow_add, add_comm]
  dsimp only [numFactor]
  rw [show X * X ^ 2 * x5 ^ m = 1 * (X : ℤ⟦X⟧) ^ (5 * m + 3) by rw [← hpow 3]; ring,
    show X * X ^ 3 * x5 ^ m = 1 * (X : ℤ⟦X⟧) ^ (5 * m + 4) by rw [← hpow 4]; ring,
    show X * X ^ 4 * x5 ^ m = 1 * (X : ℤ⟦X⟧) ^ (5 * m + 5) by rw [← hpow 5]; ring,
    show X ^ 2 * X ^ 3 * x5 ^ m = 1 * (X : ℤ⟦X⟧) ^ (5 * m + 5) by rw [← hpow 5]; ring,
    show X ^ 2 * X ^ 4 * x5 ^ m = 1 * (X : ℤ⟦X⟧) ^ (5 * m + 6) by rw [← hpow 6]; ring,
    show X ^ 3 * X ^ 4 * x5 ^ m = 1 * (X : ℤ⟦X⟧) ^ (5 * m + 7) by rw [← hpow 7]; ring]
  simpa only [mul_one] using (((((heq1 1 3 (by decide)).mul (heq1 1 4 (by decide))).mul
    (heq1 1 5 (by decide))).mul (heq1 1 5 (by decide))).mul
    (heq1 1 6 (by decide))).mul (heq1 1 7 (by decide))

private theorem eqModX_linDenFactor (m : ℕ) :
    EqModX (5 * m) (linDenFactor m X (X ^ 2) (X ^ 3) (X ^ 4)) 1 := by
  dsimp only [linDenFactor]
  simpa only [mul_one] using (((eqModX_geomZ1 (X : ℤ⟦X⟧)).mul (eqModX_geomZ1 (X ^ 2))).mul
    (eqModX_geomZ1 (X ^ 3))).mul (eqModX_geomZ1 (X ^ 4))

/-- Six-term secondary numerator factor at level `m` for parameters `(A, B, C, D)`. -/
@[expose] noncomputable def aabNumFactor (m : ℕ) (A B C D : QSeries) : QSeries⟦X⟧ :=
  linFac (A * B * (qVar ^ 5) ^ m) * linFac (A * C * (qVar ^ 5) ^ m) *
    linFac (A * D * (qVar ^ 5) ^ m) * linFac (B * C * (qVar ^ 5) ^ m) *
    linFac (B * D * (qVar ^ 5) ^ m) * linFac (C * D * (qVar ^ 5) ^ m)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.aabNumFactor`. -/
theorem aabNumFactor_def (m : ℕ) (A B C D : QSeries) :
    aabNumFactor m A B C D =
      linFac (A * B * (qVar ^ 5) ^ m) * linFac (A * C * (qVar ^ 5) ^ m) *
        linFac (A * D * (qVar ^ 5) ^ m) * linFac (B * C * (qVar ^ 5) ^ m) *
        linFac (B * D * (qVar ^ 5) ^ m) * linFac (C * D * (qVar ^ 5) ^ m) := rfl

/-- Four-term primary geometric denominator factor at level `m` for `(A, B, C, D)`. -/
@[expose] noncomputable def aabLinDenFactor (m : ℕ) (A B C D : QSeries) : QSeries⟦X⟧ :=
  geomInv (A * (qVar ^ 5) ^ m) * geomInv (B * (qVar ^ 5) ^ m) *
    geomInv (C * (qVar ^ 5) ^ m) * geomInv (D * (qVar ^ 5) ^ m)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.aabLinDenFactor`. -/
theorem aabLinDenFactor_def (m : ℕ) (A B C D : QSeries) :
    aabLinDenFactor m A B C D =
      geomInv (A * (qVar ^ 5) ^ m) * geomInv (B * (qVar ^ 5) ^ m) *
        geomInv (C * (qVar ^ 5) ^ m) * geomInv (D * (qVar ^ 5) ^ m) := rfl

private theorem aabNumFactor_eq (m : ℕ) (A B C D : QSeries) :
    aabNumFactor m A B C D = numFactor m A B C D := by
  simp only [aabNumFactor, numFactor, linFac_def, zVar_def, qVar_def, x5_eq]

private theorem aabLinDenFactor_eq (m : ℕ) (A B C D : QSeries) :
    aabLinDenFactor m A B C D = linDenFactor m A B C D := by
  simp only [aabLinDenFactor, linDenFactor, geomZ1, qVar_def, x5_eq]

/-- Truncated tail product `∏_{m < n} aabNumFactor * aabLinDenFactor * aabGeomZ2` used in `aabG1`,
`aabG2`, and `aabG3`. -/
@[expose] noncomputable def aabTail (n : ℕ) : QSeries⟦X⟧ :=
  geomInv (qVar ^ 3) * geomInv (qVar ^ 4) *
    (∏ m ∈ Finset.range n, aabNumFactor m qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4)) *
    (∏ m ∈ Finset.range n, aabLinDenFactor (m + 1) qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4)) *
    (∏ m ∈ Finset.range n, aabGeomZ2 ((qVar ^ 5) ^ (m + 1)))

/-- Definitional unfolding of `Papers.arxiv_2207_12366.aabTail`. -/
theorem aabTail_def (n : ℕ) :
    aabTail n = geomInv (qVar ^ 3) * geomInv (qVar ^ 4) *
      (∏ m ∈ Finset.range n, aabNumFactor m qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4)) *
      (∏ m ∈ Finset.range n, aabLinDenFactor (m + 1) qVar (qVar ^ 2) (qVar ^ 3) (qVar ^ 4)) *
      (∏ m ∈ Finset.range n, aabGeomZ2 ((qVar ^ 5) ^ (m + 1))) := rfl

/-- First truncated bivariate branch (`1 ∈ μ`) of the `(5, 2)` Alladi–Andrews–Berkovich
decomposition. -/
@[expose] noncomputable def aabG1 (n : ℕ) : QSeries⟦X⟧ :=
  (PowerSeries.C qVar * zVar * geomInv qVar) * (1 + zVar) * linFac qVar * linFac (qVar ^ 2) *
    geomInv (qVar ^ 2) * aabGeomZ2 1 * aabTail n

/-- Definitional unfolding of `Papers.arxiv_2207_12366.aabG1`. -/
theorem aabG1_def (n : ℕ) :
    aabG1 n = (PowerSeries.C qVar * zVar * geomInv qVar) * (1 + zVar) * linFac qVar *
      linFac (qVar ^ 2) * geomInv (qVar ^ 2) * aabGeomZ2 1 * aabTail n := rfl

/-- Second truncated bivariate branch (`1 ∉ μ ∧ 2 ∈ μ`) of the `(5, 2)` Alladi–Andrews–Berkovich
decomposition. -/
@[expose] noncomputable def aabG2 (n : ℕ) : QSeries⟦X⟧ :=
  (PowerSeries.C (qVar ^ 2) * zVar * geomInv (qVar ^ 2)) * linFac (qVar ^ 2) * aabTail n

/-- Definitional unfolding of `Papers.arxiv_2207_12366.aabG2`. -/
theorem aabG2_def (n : ℕ) :
    aabG2 n = (PowerSeries.C (qVar ^ 2) * zVar * geomInv (qVar ^ 2)) * linFac (qVar ^ 2) *
      aabTail n := rfl

/-- Third truncated bivariate branch (`1 ∉ μ ∧ 2 ∉ μ`) of the `(5, 2)` Alladi–Andrews–Berkovich
decomposition. -/
@[expose] noncomputable def aabG3 (n : ℕ) : QSeries⟦X⟧ := aabTail n

/-- Definitional unfolding of `Papers.arxiv_2207_12366.aabG3`. -/
theorem aabG3_def (n : ℕ) : aabG3 n = aabTail n := rfl

/-- The coefficient of `X^n` in `regularPartitionsSeries ℤ 5 2` equals the sum of the degree-`n`
triangular evaluations `evalTri 5` of the three disjoint branches `aabG1 n`, `aabG2 n`, and
`aabG3 n`. -/
theorem coeff_regularPartitionsSeries_five_two_eq_aabG_sum (n : ℕ) :
    (regularPartitionsSeries ℤ 5 2).coeff n =
      (evalTri 5 (aabG1 n)).coeff n + (evalTri 5 (aabG2 n)).coeff n +
        (evalTri 5 (aabG3 n)).coeff n := by
  have hnum : EqModX (n + 1) (∏ m ∈ Finset.range (n + 8), numFactor m X (X ^ 2) (X ^ 3) (X ^ 4))
      (∏ m ∈ Finset.range n, numFactor m X (X ^ 2) (X ^ 3) (X ^ 4)) :=
    eqModX_prod_trunc (K := n + 1) (by omega) _ fun m hm ↦ (eqModX_numFactor m).mono (by omega)
  have hden : EqModX (n + 1)
      (∏ m ∈ Finset.range (n + 8), linDenFactor m X (X ^ 2) (X ^ 3) (X ^ 4))
      (geomZ1 X * geomZ1 (X ^ 2) * (geomZ1 (X ^ 3) * geomZ1 (X ^ 4) *
        ∏ m ∈ Finset.range n, linDenFactor (m + 1) X (X ^ 2) (X ^ 3) (X ^ 4))) := by
    have ht := eqModX_prod_trunc (K := n + 1) (by omega : n + 1 ≤ n + 8)
      (fun m ↦ linDenFactor m X (X ^ 2) (X ^ 3) (X ^ 4))
      fun m hm ↦ (eqModX_linDenFactor m).mono (by omega)
    have hsplit : (∏ m ∈ Finset.range (n + 1), linDenFactor m X (X ^ 2) (X ^ 3) (X ^ 4)) =
        geomZ1 X * geomZ1 (X ^ 2) * (geomZ1 (X ^ 3) * geomZ1 (X ^ 4) *
          ∏ m ∈ Finset.range n, linDenFactor (m + 1) X (X ^ 2) (X ^ 3) (X ^ 4)) := by
      rw [Finset.prod_range_succ']; simp only [linDenFactor, pow_zero, mul_one]; ring
    exact hsplit ▸ ht
  have hq : EqModX (n + 1) (∏ m ∈ Finset.range (n + 8), geomZ2 (1 * x5 ^ m))
      (geomZ2 1 * ∏ m ∈ Finset.range n, geomZ2 (x5 ^ (m + 1))) := by
    have ht := eqModX_prod_trunc (K := n + 1) (by omega : n + 1 ≤ n + 8)
      (fun m ↦ geomZ2 (1 * x5 ^ m))
      fun m hm ↦ (eqModX_geomZ2 (M := m) (1 : ℤ⟦X⟧)).mono (by omega)
    have hsplit : (∏ m ∈ Finset.range (n + 1), geomZ2 (1 * x5 ^ m)) =
        geomZ2 1 * ∏ m ∈ Finset.range n, geomZ2 (x5 ^ (m + 1)) := by
      rw [Finset.prod_range_succ', mul_comm]; simp only [one_mul, pow_zero]
    exact hsplit ▸ ht
  have hp : EqModX (n + 1) (pHatFin (n + 8) X (X ^ 2) (X ^ 3) (X ^ 4) 1)
      (geomZ1 X * geomZ1 (X ^ 2) * geomZ2 1 * aabTail n) := by
    convert (hnum.mul hden).mul hq using 1
    · rfl
    · rw [aabTail_def]; simp_rw [aabNumFactor_eq, aabLinDenFactor_eq, qVar_def, ← x5_eq]; ring
  have hr : rTilde (X : ℤ⟦X⟧) (X ^ 2) (X ^ 3) (X ^ 4) =
      CZ (x5 ^ 3) * ((CZ X * ZZ * (1 + ZZ) * (1 + CZ X * ZZ) * (1 + CZ (X ^ 2) * ZZ)) +
        (1 - CZ X * ZZ) * (1 - ZZ ^ 2) *
          (CZ (X ^ 2) * ZZ * (1 + CZ (X ^ 2) * ZZ) + (1 - CZ (X ^ 2) * ZZ))) := by
    simp only [rTilde, x5_eq, map_add, map_sub, map_mul, map_pow]; ring
  have halg : ((CZ X * ZZ * (1 + ZZ) * (1 + CZ X * ZZ) * (1 + CZ (X ^ 2) * ZZ)) +
        (1 - CZ X * ZZ) * (1 - ZZ ^ 2) *
          (CZ (X ^ 2) * ZZ * (1 + CZ (X ^ 2) * ZZ) + (1 - CZ (X ^ 2) * ZZ))) *
      (geomZ1 X * geomZ1 (X ^ 2) * geomZ2 1 * aabTail n) = aabG1 n + aabG2 n + aabG3 n := by
    have h1 : (1 - CZ (X : ℤ⟦X⟧) * ZZ) * geomZ1 X = 1 := mul_geomZ1 X
    have h2 : (1 - CZ ((X : ℤ⟦X⟧) ^ 2) * ZZ) * geomZ1 (X ^ 2) = 1 := mul_geomZ1 (X ^ 2)
    have h3 : (1 - ZZ ^ 2) * geomZ2 1 = 1 := by simpa using mul_geomZ2 1
    rw [aabG1_def, aabG2_def, aabG3_def, linFac_def, linFac_def, qVar_def, zVar_def]
    calc _ = ((CZ X * ZZ * geomZ1 X) * (1 + ZZ) * (1 + CZ X * ZZ) * (1 + CZ (X ^ 2) * ZZ) *
          geomZ1 (X ^ 2) * geomZ2 1 +
        ((1 - CZ X * ZZ) * geomZ1 X) * ((1 - ZZ ^ 2) * geomZ2 1) *
          ((CZ (X ^ 2) * ZZ * geomZ1 (X ^ 2)) * (1 + CZ (X ^ 2) * ZZ) +
            ((1 - CZ (X ^ 2) * ZZ) * geomZ1 (X ^ 2)))) * aabTail n := by ring
      _ = _ := by rw [h1, h2, h3]; ring
  have hmod : EqModX (n + 16) (fScaled (n + 8) X (X ^ 2) (X ^ 3) (X ^ 4) 1)
      (CZ ((X : ℤ⟦X⟧) ^ 15) * (aabG1 n + aabG2 n + aabG3 n)) := by
    have hx3 : x5 ^ 3 = (X : ℤ⟦X⟧) ^ 15 := by rw [x5_eq, ← pow_mul]
    rw [fScaled, hr, hx3, mul_assoc, ← halg]
    exact eqModX_CZ_pow_mul (M := 15) ((EqModX.refl (n + 1) _).mul hp)
  have evalTri_add (U V : PowerSeries (ℤ⟦X⟧)) :
      evalTri 5 (U + V) = evalTri 5 U + evalTri 5 V := by
    ext d
    rw [map_add, coeff_evalTri_eq_sum (by decide : 1 ≤ 5) _ le_rfl,
      coeff_evalTri_eq_sum (by decide : 1 ≤ 5) U le_rfl,
      coeff_evalTri_eq_sum (by decide : 1 ≤ 5) V le_rfl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [map_add, mul_add]
  rw [← coeff_evalTriangular_fScaled_eq_reg n,
    hmod.evalTriangular_coeff (by omega : n + 15 < n + 16),
    evalTriangular_CZ_mul, PowerSeries.coeff_X_pow_mul, evalTriangular_eq_evalTri,
    evalTri_add, evalTri_add, map_add, map_add]

end Papers.arxiv_2207_12366

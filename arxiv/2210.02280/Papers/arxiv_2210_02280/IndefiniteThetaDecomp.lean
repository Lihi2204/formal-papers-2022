module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02280.IndefiniteCoefficients

import Papers.arxiv_2210_02280.MockThetaProp71

/-!
# Theta Decomposition of $G^{(i)[m,p]\,\ast}(\tau, z)$ (Section 9.1)

This module proves equation `(9.1b)` of Minoru Wakimoto, *Mock theta
functions and indefinite modular forms II* (`arXiv:2210.02280v2`): expanding
$G^{(i)[m,p]\,\ast}(\tau, z)$ ($i \in \{1, 2\}$) in the basis
$\{[\theta_{k,m} + \theta_{-k,m}](\tau, z)\}_{0 \le k \le m}$ with coefficients
$g_k^{(i)[m,p]\,\ast}(\tau)$.

## Main declarations

- `G1_eq_sum_thetaPlus`, `G1_eq_sum_thetaPlus_split`: theta decomposition `(9.1b)` for $i = 1$.
- `G2_eq_sum_thetaPlus`, `G2_eq_sum_thetaPlus_split`: theta decomposition `(9.1b)` for $i = 2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v2`), Section 9.1,
lines 4418--4465, derived from Proposition 7.1.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

private lemma sum_Ioc_neg_symm_half_sq {m : ℕ} (hm : 0 < m) (p : ℕ) (τ : ℂ) :
    (∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
        cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + (0 : ℤ)) ^ 2))) =
      2 * ∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2)) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsplit : Finset.Ioc (-(p : ℤ)) p = Finset.Ioc (-(p : ℤ)) 0 ∪ Finset.Ioc 0 (p : ℤ) := by
    ext r; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc (-(p : ℤ)) 0) (Finset.Ioc 0 (p : ℤ)) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
  have hpos : (∑ r ∈ Finset.Ioc 0 (p : ℤ),
      cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + (0 : ℤ)) ^ 2))) =
      ∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2)) := by
    refine (Finset.sum_bij (fun (r : ℕ) _ ↦ ((r + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_).symm
    · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Ioc]; omega
    · intro a _ b _ h; omega
    · intro r hr; simp only [Finset.mem_Ioc] at hr
      exact ⟨(r - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r _; congr 2; push_cast; field_simp [hmC]; ring
  have hneg : (∑ r ∈ Finset.Ioc (-(p : ℤ)) 0,
      cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + (0 : ℤ)) ^ 2))) =
      ∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2)) := by
    refine (Finset.sum_bij (fun (r : ℕ) _ ↦ -(r : ℤ)) ?_ ?_ ?_ ?_).symm
    · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Ioc]; omega
    · intro a _ b _ h; omega
    · intro r hr; simp only [Finset.mem_Ioc] at hr
      exact ⟨(-r).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r _; congr 2; push_cast; field_simp [hmC]; ring
  rw [hsplit, Finset.sum_union hdisj, hneg, hpos, ← two_mul]

private lemma tsum_specBlock2_split {eps : ℂ} (heps : eps = 1 ∨ eps = -1)
    {m : ℕ} (hm : 0 < m) (p : ℕ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∑' j : ℤ,
        ((∑ r ∈ Finset.Ico (0 : ℤ) j,
            ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term eps m p τ z j r k) -
          ∑ r ∈ Finset.Ico j (0 : ℤ),
            ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term eps m p τ z j r k)) =
      ∑ k ∈ Finset.Ioo 0 m,
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff eps m p τ j r k) -
            ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff eps m p τ j r k)) *
          (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z) := by
  let f : ℕ → ℤ → ℂ := fun k j ↦
    ((∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff eps m p τ j r k) -
      ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff eps m p τ j r k) *
      (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)
  have hf_sum : ∀ k ∈ Finset.Ioo 0 m, Summable (f k) := fun k hk ↦ by
    rw [Finset.mem_Ioo] at hk
    exact (summable_indBlock2Coeff heps hm p hτ k (by omega) (by omega)).mul_right _
  have htsum_eq : ∑ k ∈ Finset.Ioo 0 m, ∑' j : ℤ, f k j = ∑' j : ℤ, ∑ k ∈ Finset.Ioo 0 m, f k j :=
    (Summable.tsum_finsetSum hf_sum).symm
  have hnat_bij : ∀ (g : ℤ → ℂ),
      ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), g k = ∑ k ∈ Finset.Ioo 0 m, g k := fun g ↦ by
    refine (Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro k hk; simp only [Finset.mem_Ioo] at hk ⊢; omega
    · intro a _ b _ h; omega
    · intro k hk; simp only [Finset.mem_Ioo] at hk
      exact ⟨k.toNat, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
  have hinner : ∀ j : ℤ,
      ((∑ r ∈ Finset.Ico (0 : ℤ) j,
          ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term eps m p τ z j r k) -
        ∑ r ∈ Finset.Ico j (0 : ℤ),
          ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term eps m p τ z j r k) =
      ∑ k ∈ Finset.Ioo 0 m, f k j := fun j ↦ by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Ico j (0 : ℤ)),
      hnat_bij, hnat_bij, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    have ht : ∀ r : ℤ, specBlock2Term eps m p τ z j r k =
        indBlock2Coeff eps m p τ j r k * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z) := by
      intro r; rw [specBlock2Term_def, indBlock2Coeff_def]; push_cast; rfl
    simp_rw [ht, ← Finset.sum_mul, sub_mul]
  rw [tsum_congr hinner, ← htsum_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [f]
  rw [tsum_mul_right]

private lemma tsum_specBlock1_split {eps : ℂ} (heps : eps = 1 ∨ eps = -1)
    {m : ℕ} (hm : 0 < m) (p : ℕ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∑' j : ℤ,
        ((∑ r ∈ Finset.Icc (0 : ℤ) j,
            ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ),
            ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k)) =
      ∑ k ∈ Finset.Icc 0 m,
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff eps m p τ j r k) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff eps m p τ j r k)) *
          (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z) := by
  let f : ℕ → ℤ → ℂ := fun k j ↦
    ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff eps m p τ j r k) -
      ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff eps m p τ j r k) *
      (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)
  have hf_sum : ∀ k ∈ Finset.Icc 0 m, Summable (f k) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    exact (summable_indBlock1Coeff heps hm p hτ k (by omega) (by omega)).mul_right _
  have htsum_eq : ∑ k ∈ Finset.Icc 0 m, ∑' j : ℤ, f k j = ∑' j : ℤ, ∑ k ∈ Finset.Icc 0 m, f k j :=
    (Summable.tsum_finsetSum hf_sum).symm
  have hnat_bij : ∀ (g : ℤ → ℂ),
      ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), g k = ∑ k ∈ Finset.Icc 0 m, g k := fun g ↦ by
    refine (Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ h; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hinner : ∀ j : ℤ,
      ((∑ r ∈ Finset.Icc (0 : ℤ) j,
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k) -
        ∑ r ∈ Finset.Ioo j (0 : ℤ),
          ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term eps m p τ z j r k) =
      ∑ k ∈ Finset.Icc 0 m, f k j := fun j ↦ by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Ioo j (0 : ℤ)),
      hnat_bij, hnat_bij, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    have ht : ∀ r : ℤ, specBlock1Term eps m p τ z j r k =
        indBlock1Coeff eps m p τ j r k * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z) := by
      intro r; rw [specBlock1Term_def, indBlock1Coeff_def]; push_cast; rfl
    simp_rw [ht, ← Finset.sum_mul, sub_mul]
  rw [tsum_congr hinner, ← htsum_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [f]
  rw [tsum_mul_right]

private lemma sum_Icc_thetaPlus_split {m : ℕ} (hm : 0 < m) (c : ℕ → ℂ) (τ z : ℂ) :
    (∑ k ∈ Finset.Icc 0 m, c k * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) =
      (∑ k ∈ Finset.Ioo 0 m, c k * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) +
        2 * c 0 * thetaPlus 0 m τ z + 2 * c m * thetaPlus m m τ z := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hset : Finset.Icc 0 m = insert 0 (insert m (Finset.Ioo 0 m)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
  have h0mem : 0 ∉ insert m (Finset.Ioo 0 m) := by
    simp only [Finset.mem_insert, Finset.mem_Ioo, not_or, not_and]; exact ⟨hm.ne, by omega⟩
  have hmmem : m ∉ Finset.Ioo 0 m := by simp
  have hth_m : thetaPlus (-(m : ℝ)) m τ z = thetaPlus m m τ z := by
    rw [show (-(m : ℝ)) = (m : ℝ) + 2 * (-1 : ℤ) * m by push_cast; ring]
    exact thetaPlus_shift_index (m : ℝ) hm0 (-1) τ z
  rw [hset, Finset.sum_insert h0mem, Finset.sum_insert hmmem]
  simp only [Nat.cast_zero, neg_zero]
  rw [hth_m]
  ring

private lemma sum_Ico_finite_split {m : ℕ} (hm : 0 < m) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.Ico (0 : ℤ) m, f k.toNat) = f 0 + ∑ k ∈ Finset.Ioo 0 m, f k := by
  have hbij : (∑ k ∈ Finset.Ico (0 : ℤ) m, f k.toNat) = ∑ k ∈ Finset.range m, f k := by
    refine (Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ)) ?_ ?_ ?_ ?_).symm
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
    · intro a _ b _ h; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk
      exact ⟨k.toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; simp
  have hsplit : Finset.range m = insert 0 (Finset.Ioo 0 m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hbij, hsplit, Finset.sum_insert (by simp)]

private lemma sum_Ioc_Ico_thetaPlus_split {m : ℕ} (hm : 0 < m) (eps : ℂ) (p : ℕ) (τ z : ℂ) :
    (∑ r ∈ Finset.Ioc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
        eps ^ k * cexp (2 * π * I * τ *
          (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) *
          (thetaPlus k m τ z + thetaPlus (-k) m τ z)) =
      4 * (∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))) *
          thetaPlus 0 m τ z +
        ∑ k ∈ Finset.Ioo 0 m,
          (∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
            eps ^ k * cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2))) *
            (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z) := by
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.Ico (0 : ℤ) m,
      (∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
        eps ^ k * cexp (2 * π * I * τ *
          (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) *
          (thetaPlus k m τ z + thetaPlus (-k) m τ z)) =
        (∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
          eps ^ k.toNat * cexp (2 * π * I * τ *
            (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + (k.toNat : ℂ)) ^ 2))) *
          (thetaPlus (k.toNat : ℝ) m τ z + thetaPlus (-(k.toNat : ℝ)) m τ z) := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have hk0 : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.1
    rw [← Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hkC : (k.toNat : ℂ) = (k : ℂ) := by exact_mod_cast hk0
      rw [← zpow_natCast eps k.toNat, hk0, hkC]
    · have hkR : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast hk0
      rw [hkR]
  rw [Finset.sum_congr rfl hterm,
    sum_Ico_finite_split hm (fun k ↦
      (∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
        eps ^ k * cexp (2 * π * I * τ *
          (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2))) *
        (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z))]
  simp only [Nat.cast_zero, pow_zero, one_mul, neg_zero]
  have h0 :
      (∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + (0 : ℤ)) ^ 2))) *
          (thetaPlus 0 m τ z + thetaPlus 0 m τ z) =
        4 * (∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))) *
          thetaPlus 0 m τ z := by
    rw [sum_Ioc_neg_symm_half_sq hm]; ring
  simp only [Int.cast_zero] at h0
  rw [h0]

/-- **Equation `(9.1b)` (`i = 1`)**: for $m \in \mathbb{N}_+$,
$p \in \mathbb{N}$, $\mathrm{Im}\,\tau > 0$, and $\theta_{0,\frac12}(\tau, z) \neq 0$,
$$G^{(1)[m,p]\,\ast}(\tau, z) =
\sum_{k=0}^m g_k^{(1)[m,p]\,\ast}(\tau) \big[\theta_{k,m} + \theta_{-k,m}\big](\tau, z).$$ -/
theorem G1_eq_sum_thetaPlus {m : ℕ} (hm : 0 < m) (p : ℕ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    G1 m p τ z =
      ∑ k ∈ Finset.Icc 0 m,
        g1_k m p k τ * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z) := by
  have hp71 := prop_7_1_part1 hm p hτ hz
  have hXi : Xi1 m p τ z =
      (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
        thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
        phiTildeAst m τ (z / 2 + τ / 2 - 1 / 2) (z / 2 - τ / 2 + 1 / 2) := by
    rw [Xi1_def, psiTilde1_def, zpow_natCast]; push_cast; rfl
  have hUp : Upsilon1 m p τ z =
      (ModularForm.eta τ ^ 3 / thetaPlus 0 (1 / 2) τ z) *
        (thetaPlus p ((m : ℝ) + 1 / 2) τ z + thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) := by
    rw [Upsilon1_def]; push_cast; ring
  have hth_eq : (-1 : ℂ) ^ p * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 =
      thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 := by
    simpa [zpow_natCast] using thetaMinus_half_p_sub_eq m p τ
  set th : ℂ := thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0
  have hth_p1 : (-1 : ℂ) ^ p * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 = th :=
    hth_eq
  have hth_p2 :
      2 * (-1 : ℂ) ^ p * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 = 2 * th := by
    rw [mul_assoc (2 : ℂ), hth_eq]
  have hth_p3 :
      (-1 : ℂ) ^ (m + p) * thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 =
        (-1 : ℂ) ^ m * th := by
    rw [pow_add, mul_assoc, hth_eq]
  rw [hth_p1, hth_p2, hth_p3] at hp71
  have hG_raw : G1 m p τ z =
      -(∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j,
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term (-1) m p τ z j r k) -
            ∑ r ∈ Finset.Ico j (0 : ℤ),
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term (-1) m p τ z j r k)) -
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j,
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term (-1) m p τ z j r k) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ),
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term (-1) m p τ z j r k)) -
        th * (∑ r ∈ Finset.Ioc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
            (-1 : ℂ) ^ k * cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) *
              (thetaPlus k m τ z + thetaPlus (-k) m τ z)) +
        2 * th * (∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))) *
          thetaPlus 0 m τ z -
        (-1 : ℂ) ^ m * th *
          (∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2))) *
          thetaPlus m m τ z := by
    rw [G1_def, hXi, hUp]; linear_combination hp71
  rw [hG_raw, tsum_specBlock2_split (Or.inr rfl) hm p hτ z,
    tsum_specBlock1_split (Or.inr rfl) hm p hτ z,
    sum_Ioc_Ico_thetaPlus_split hm (-1) p τ z,
    sum_Icc_thetaPlus_split hm _ τ z, sum_Icc_thetaPlus_split hm (fun k ↦ g1_k m p k τ) τ z]
  simp only [g1_k_zero, g1_k_self hm]
  have hpos_sum :
      (∑ k ∈ Finset.Ioo 0 m, g1_k m p k τ * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) =
        -(∑ k ∈ Finset.Ioo 0 m,
          (∑' j : ℤ,
              ((∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff (-1) m p τ j r k) -
                ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff (-1) m p τ j r k)) *
            (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) -
          (∑ k ∈ Finset.Ioo 0 m,
            (∑' j : ℤ,
                ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) m p τ j r k) -
                  ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) m p τ j r k)) *
              (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) -
          th * (∑ k ∈ Finset.Ioo 0 m,
            (∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
              (-1 : ℂ) ^ k * cexp (2 * π * I * τ *
                (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2))) *
              (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    rw [g1_k_pos_lt hk.1 hk.2 p τ]
    dsimp only [th]
    ring
  rw [hpos_sum]
  dsimp only [th]
  ring_nf

/-- Expanded form of equation `(9.1b)` (`i = 1`):
$$G^{(1)[m,p]\,\ast}(\tau, z) = \sum_{0 < k < m} g_k^{(1)[m,p]\,\ast}(\tau)
[\theta_{k,m} + \theta_{-k,m}](\tau, z) + 2 g_0^{(1)[m,p]\,\ast}(\tau) \theta_{0,m}(\tau, z) +
2 g_m^{(1)[m,p]\,\ast}(\tau) \theta_{m,m}(\tau, z).$$ -/
theorem G1_eq_sum_thetaPlus_split {m : ℕ} (hm : 0 < m) (p : ℕ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    G1 m p τ z =
      (∑ k ∈ Finset.Ioo 0 m,
          g1_k m p k τ * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) +
        2 * g1_k m p 0 τ * thetaPlus 0 m τ z +
        2 * g1_k m p m τ * thetaPlus m m τ z := by
  rw [G1_eq_sum_thetaPlus hm p hτ hz, sum_Icc_thetaPlus_split hm]

/-- **Equation `(9.1b)` (`i = 2`)**: for $m \in \mathbb{N}_+$,
$p \in \mathbb{N}$, $\mathrm{Im}\,\tau > 0$, and $\theta_{0,\frac12}^{(-)}(\tau, z) \neq 0$,
$$G^{(2)[m,p]\,\ast}(\tau, z) =
\sum_{k=0}^m g_k^{(2)[m,p]\,\ast}(\tau) \big[\theta_{k,m} + \theta_{-k,m}\big](\tau, z).$$ -/
theorem G2_eq_sum_thetaPlus {m : ℕ} (hm : 0 < m) (p : ℕ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaMinus 0 (1 / 2) τ z ≠ 0) :
    G2 m p τ z =
      ∑ k ∈ Finset.Icc 0 m,
        g2_k m p k τ * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z) := by
  have hp71 := prop_7_1_part2 hm p hτ hz
  have hth_symm : thetaMinus (-p + (m : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) τ 0 =
      thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 := by
    rw [show (-(p : ℝ) + (m : ℝ) + 1 / 2) = -((p : ℝ) - m - 1 / 2) by ring,
      thetaMinus_neg_index, neg_zero]
  have hXi : (-1 : ℂ) ^ p * Xi2 m p τ z =
      (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
        thetaMinus (-p + (m : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) τ 0 *
        phiTildeAst m τ (z / 2 + τ / 2) (z / 2 - τ / 2) := by
    rw [Xi2_def, psiTilde2_def]; push_cast at hth_symm ⊢; rw [hth_symm]; ring
  have hUp : (-1 : ℂ) ^ p * Upsilon2 m p τ z =
      (-1 : ℂ) ^ p * (ModularForm.eta τ ^ 3 / thetaMinus 0 (1 / 2) τ z) *
        (thetaMinus p ((m : ℝ) + 1 / 2) τ z + thetaMinus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) := by
    rw [Upsilon2_def]; push_cast; ring
  have hp2 : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
    rw [← pow_add, show p + p = 2 * p by ring, pow_mul]; norm_num
  have hsub := congrArg ((-1 : ℂ) ^ p * ·) hp71
  have hG_raw : G2 m p τ z =
      -(-1 : ℂ) ^ p * (∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j,
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term 1 m p τ z j r k) -
            ∑ r ∈ Finset.Ico j (0 : ℤ),
              ∑ k ∈ Finset.Ioo (0 : ℤ) (m : ℤ), specBlock2Term 1 m p τ z j r k)) -
        (-1 : ℂ) ^ p * (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j,
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term 1 m p τ z j r k) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ),
              ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), specBlock1Term 1 m p τ z j r k)) -
        (-1 : ℂ) ^ p * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.Ioc (-(p : ℤ)) p, ∑ k ∈ Finset.Ico (0 : ℤ) m,
            (1 : ℂ) ^ k * cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) *
              (thetaPlus k m τ z + thetaPlus (-k) m τ z)) +
        2 * (-1 : ℂ) ^ p * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))) *
          thetaPlus 0 m τ z -
        (-1 : ℂ) ^ p * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          (∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2))) *
          thetaPlus m m τ z := by
    simp only [one_zpow, one_mul]
    rw [G2_def]
    calc
      Xi2 m p τ z - Upsilon2 m p τ z
        = ((-1 : ℂ) ^ p * (-1 : ℂ) ^ p) * (Xi2 m p τ z - Upsilon2 m p τ z) := by
            rw [hp2, one_mul]
      _ = (-1 : ℂ) ^ p * ((-1 : ℂ) ^ p * Xi2 m p τ z - (-1 : ℂ) ^ p * Upsilon2 m p τ z) := by
            ring
      _ = _ := by
            rw [hXi, hUp]
            linear_combination hsub
  rw [hG_raw, tsum_specBlock2_split (Or.inl rfl) hm p hτ z,
    tsum_specBlock1_split (Or.inl rfl) hm p hτ z,
    sum_Ioc_Ico_thetaPlus_split hm 1 p τ z,
    sum_Icc_thetaPlus_split hm _ τ z, sum_Icc_thetaPlus_split hm (fun k ↦ g2_k m p k τ) τ z]
  simp only [g2_k_zero, g2_k_self hm]
  have hpos_sum :
      (∑ k ∈ Finset.Ioo 0 m, g2_k m p k τ * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) =
        -(-1 : ℂ) ^ p * (∑ k ∈ Finset.Ioo 0 m,
          (∑' j : ℤ,
              ((∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff 1 m p τ j r k) -
                ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff 1 m p τ j r k)) *
            (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) -
          (-1 : ℂ) ^ p * (∑ k ∈ Finset.Ioo 0 m,
            (∑' j : ℤ,
                ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff 1 m p τ j r k) -
                  ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff 1 m p τ j r k)) *
              (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) -
          ((-1 : ℂ) ^ p * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0) *
            (∑ k ∈ Finset.Ioo 0 m,
              (∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
                cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2))) *
                (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    rw [g2_k_pos_lt hk.1 hk.2 p τ]
    ring
  rw [hpos_sum]
  ring_nf

/-- Expanded form of equation `(9.1b)` (`i = 2`):
$$G^{(2)[m,p]\,\ast}(\tau, z) = \sum_{0 < k < m} g_k^{(2)[m,p]\,\ast}(\tau)
[\theta_{k,m} + \theta_{-k,m}](\tau, z) + 2 g_0^{(2)[m,p]\,\ast}(\tau) \theta_{0,m}(\tau, z) +
2 g_m^{(2)[m,p]\,\ast}(\tau) \theta_{m,m}(\tau, z).$$ -/
theorem G2_eq_sum_thetaPlus_split {m : ℕ} (hm : 0 < m) (p : ℕ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaMinus 0 (1 / 2) τ z ≠ 0) :
    G2 m p τ z =
      (∑ k ∈ Finset.Ioo 0 m,
          g2_k m p k τ * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) +
        2 * g2_k m p 0 τ * thetaPlus 0 m τ z +
        2 * g2_k m p m τ * thetaPlus m m τ z := by
  rw [G2_eq_sum_thetaPlus hm p hτ hz, sum_Icc_thetaPlus_split hm]

end Papers.arxiv_2210_02280

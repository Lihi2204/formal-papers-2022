module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01516.CMIProjection
public import Papers.arxiv_2210_01516.EmpiricalSample

/-!
# Empirical Maximum Likelihood Estimation over Conditional Independence

This module formalizes, under standard Lean axioms, the empirical probability mass function
$\hat p$, its conditional-independence projection $\hat p_{ci}$, the sample log-likelihood, and
constrained maximum-likelihood optimality of $\hat p_{ci}$ over $\mathcal{P}_{ci}$ (Remark 4).

## Main declarations

* `Papers.arxiv_2210_01516.empiricalPMF`,
  `Papers.arxiv_2210_01516.empiricalPMF_apply`,
  `Papers.arxiv_2210_01516.jointProb_empiricalPMF`,
  `Papers.arxiv_2210_01516.jointProb_ciProjection_empiricalPMF`:
  empirical discrete triple PMF $\hat p$ and identification of `ciProjection (empiricalPMF ...)`
  with `empiricalCIProb`.
* `Papers.arxiv_2210_01516.sampleLogLikelihood`,
  `Papers.arxiv_2210_01516.sampleLogLikelihood_eq_sum_counts`,
  `Papers.arxiv_2210_01516.sampleLogLikelihood_le_ciProjection_empiricalPMF`,
  `Papers.arxiv_2210_01516.sampleLogLikelihood_eq_ciProjection_empiricalPMF_iff`:
  constrained maximum-likelihood maximization over $\mathcal{P}_{ci}$ yielding $\hat p_{ci}$
  (Remark 4).

## Source correspondence

In `arXiv.tex` (`arXiv:2210.01516v2`):
* Section 4, Remark 4 (lines 388–395): `empiricalPMF`, `jointProb_ciProjection_empiricalPMF`,
  `sampleLogLikelihood`, `sampleLogLikelihood_le_ciProjection_empiricalPMF`,
  `sampleLogLikelihood_eq_ciProjection_empiricalPMF_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_01516

section EmpiricalMLE

variable {𝒳 𝒴 𝒵 : Type*}

/-- Empirical discrete triple PMF $\hat p$ for a non-empty sample `sample : Fin n → 𝒳 × 𝒴 × 𝒵`
($0 < n$). -/
def empiricalPMF [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] {n : ℕ} (hn : 0 < n)
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) : PMF (𝒳 × 𝒴 × 𝒵) :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal (empiricalProb sample w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ by
      rw [empiricalProb_apply]
      positivity]
    have hsum : (∑ w : 𝒳 × 𝒴 × 𝒵, empiricalProb sample w) = 1 := by
      simp_rw [Fintype.sum_prod_type, empiricalProb_apply, ← Finset.sum_div, ← Nat.cast_sum]
      have hcnt : (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵, sampleCountXYZ sample x y z) = n := by
        calc (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵, sampleCountXYZ sample x y z)
          _ = ∑ x : 𝒳, ∑ z : 𝒵, ∑ y : 𝒴, sampleCountXYZ sample x y z :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ z : 𝒵, ∑ x : 𝒳, sampleCountXZ sample x z := by
              simp_rw [sum_sampleCountXYZ_mid]; exact Finset.sum_comm
          _ = n := by simp_rw [sum_sampleCountXZ, sum_sampleCountZ]
      rw [hcnt, div_self (Nat.cast_ne_zero.mpr hn.ne')]
    rw [hsum, ENNReal.ofReal_one])

@[simp, grind =]
theorem empiricalPMF_apply [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] {n : ℕ} (hn : 0 < n)
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (w : 𝒳 × 𝒴 × 𝒵) :
    empiricalPMF hn sample w = ENNReal.ofReal (empiricalProb sample w) := by
  simp [empiricalPMF]

@[simp, grind =]
theorem jointProb_empiricalPMF [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] {n : ℕ} (hn : 0 < n)
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    jointProb (empiricalPMF hn sample) x y z = empiricalProb sample (x, y, z) := by
  rw [jointProb_def, empiricalPMF_apply, empiricalProb_apply,
    ENNReal.toReal_ofReal (by positivity)]

/-- The conditional-independence projection of `empiricalPMF hn sample` coincides cellwise with
the plug-in estimator `empiricalCIProb sample`. -/
theorem jointProb_ciProjection_empiricalPMF [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] {n : ℕ}
    (hn : 0 < n) (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    jointProb (ciProjection (empiricalPMF hn sample)) x y z =
      empiricalCIProb sample (x, y, z) := by
  have hxz (x' : 𝒳) :
      marginalXZ (empiricalPMF hn sample) x' z = (sampleCountXZ sample x' z : ℝ) / n := by
    simp_rw [marginalXZ_def, jointProb_empiricalPMF, empiricalProb_apply, ← Finset.sum_div,
      ← Nat.cast_sum, sum_sampleCountXYZ_mid]
  have hyz : marginalYZ (empiricalPMF hn sample) y z = (sampleCountYZ sample y z : ℝ) / n := by
    simp_rw [marginalYZ_def, jointProb_empiricalPMF, empiricalProb_apply, ← Finset.sum_div,
      ← Nat.cast_sum, sum_sampleCountXYZ_left]
  have hz : marginalZ (empiricalPMF hn sample) z = empiricalMarginalZ sample z := by
    rw [← sum_marginalXZ_eq_marginalZ]
    simp_rw [hxz, ← Finset.sum_div, ← Nat.cast_sum, sum_sampleCountXZ, ← empiricalMarginalZ_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [jointProb_ciProjection, condProbXGivenZ_def, condProbYGivenZ_def, hxz, hyz, hz,
    empiricalCIProb_apply, empiricalCondXGivenZ_def, empiricalCondYGivenZ_def,
    empiricalMarginalZ_def]
  by_cases hcz : (sampleCountZ sample z : ℝ) = 0
  · simp [hcz]
  · field_simp [hn', hcz]

/-- Sample log-likelihood $\sum_{i=1}^n \log q(X_i, Y_i, Z_i)$ of a discrete triple PMF `q`. -/
def sampleLogLikelihood {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (q : PMF (𝒳 × 𝒴 × 𝒵)) : ℝ :=
  ∑ i : Fin n, Real.log (jointProb q (sample i).1 (sample i).2.1 (sample i).2.2)

/-- Definitional unfolding of `sampleLogLikelihood`. -/
theorem sampleLogLikelihood_def {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (q : PMF (𝒳 × 𝒴 × 𝒵)) :
    sampleLogLikelihood sample q =
      ∑ i : Fin n, Real.log (jointProb q (sample i).1 (sample i).2.1 (sample i).2.2) := by rfl

/-- Contingency-table representation $\sum_{x, y, z} n(x, y, z)\log q(x, y, z)$ of
`sampleLogLikelihood`. -/
theorem sampleLogLikelihood_eq_sum_counts [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (q : PMF (𝒳 × 𝒴 × 𝒵)) :
    sampleLogLikelihood sample q =
      ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
        (sampleCountXYZ sample x y z : ℝ) * Real.log (jointProb q x y z) := by
  classical
  rw [sampleLogLikelihood_def]
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (𝒳 × 𝒴 × 𝒵)))
    (g := sample) (fun _ _ ↦ Finset.mem_univ _)
    (f := fun i : Fin n ↦ Real.log (jointProb q (sample i).1 (sample i).2.1 (sample i).2.2))
  rw [← hpart]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ ?_
  have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ sample i = (x, y, z)),
      Real.log (jointProb q (sample i).1 (sample i).2.1 (sample i).2.2) =
        Real.log (jointProb q x y z) := fun i hi ↦ by
    rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    ← sampleCountXYZ_eq_card_filter]

private lemma finite_kl_nonneg_of_pos [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    {r q : PMF (𝒳 × 𝒴 × 𝒵)} (hr : ∀ w, 0 < r w) (hq : ∀ w, 0 < q w) :
    0 ≤ ∑ w : 𝒳 × 𝒴 × 𝒵,
      jointProb r w.1 w.2.1 w.2.2 *
        Real.log (jointProb r w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2) := by
  have hterm : ∀ w : 𝒳 × 𝒴 × 𝒵,
      jointProb r w.1 w.2.1 w.2.2 - jointProb q w.1 w.2.1 w.2.2 ≤
        jointProb r w.1 w.2.1 w.2.2 *
          Real.log (jointProb r w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2) := fun ⟨x, y, z⟩ ↦ by
    have hrx : 0 < jointProb r x y z := jointProb_pos hr x y z
    have hqx : 0 < jointProb q x y z := jointProb_pos hq x y z
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqx hrx)
    have hneg : 1 - jointProb q x y z / jointProb r x y z ≤
        Real.log (jointProb r x y z / jointProb q x y z) := by
      have hinv : Real.log (jointProb q x y z / jointProb r x y z) =
          -Real.log (jointProb r x y z / jointProb q x y z) := by
        rw [← Real.log_inv, inv_div]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hneg hrx.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hrx.ne'] at hmul
  have hsum_le := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hterm w
  have hzero : (∑ w : 𝒳 × 𝒴 × 𝒵,
      (jointProb r w.1 w.2.1 w.2.2 - jointProb q w.1 w.2.1 w.2.2)) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp_rw [Fintype.sum_prod_type, sum_jointProb, sub_self]
  linarith

private lemma kl_triple_split [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    {p q : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) (hq_ci : q ∈ ciFamily) (hq : ∀ w, 0 < q w) :
    (∑ w : 𝒳 × 𝒴 × 𝒵,
        jointProb p w.1 w.2.1 w.2.2 *
          Real.log (jointProb p w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2)) =
      (∑ w : 𝒳 × 𝒴 × 𝒵,
        jointProb p w.1 w.2.1 w.2.2 *
          Real.log (jointProb p w.1 w.2.1 w.2.2 /
            jointProb (ciProjection p) w.1 w.2.1 w.2.2)) +
      ∑ w : 𝒳 × 𝒴 × 𝒵,
        jointProb (ciProjection p) w.1 w.2.1 w.2.2 *
          Real.log (jointProb (ciProjection p) w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2) := by
  rw [mem_ciFamily_iff] at hq_ci
  have hlog_split : ∀ (x : 𝒳) (y : 𝒴) (z : 𝒵),
      jointProb p x y z * Real.log (jointProb p x y z / jointProb q x y z) -
        jointProb p x y z *
          Real.log (jointProb p x y z / jointProb (ciProjection p) x y z) =
      jointProb p x y z *
        (Real.log (marginalXZ p x z / marginalXZ q x z) +
          Real.log (marginalYZ p y z / marginalYZ q y z) -
          Real.log (marginalZ p z / marginalZ q z)) := fun x y z ↦ by
    have hp_xyz := (jointProb_pos hp x y z).ne'
    have hq_xyz := (jointProb_pos hq x y z).ne'
    have hpci_xyz := (jointProb_pos (ciProjection_pos hp) x y z).ne'
    have hp_xz := (marginalXZ_pos hp x z).ne'
    have hq_xz := (marginalXZ_pos hq x z).ne'
    have hp_yz := (marginalYZ_pos hp y z).ne'
    have hq_yz := (marginalYZ_pos hq y z).ne'
    have hp_z := (marginalZ_pos hp z).ne'
    have hq_z := (marginalZ_pos hq z).ne'
    have hpci_eq : jointProb (ciProjection p) x y z =
        marginalXZ p x z * marginalYZ p y z / marginalZ p z := by
      rw [jointProb_ciProjection, condProbXGivenZ_def, condProbYGivenZ_def]
      field_simp [hp_z]
    have hq_eq : jointProb q x y z =
        marginalXZ q x z * marginalYZ q y z / marginalZ q z := by
      rw [hq_ci x y z, condProbXGivenZ_def, condProbYGivenZ_def]
      field_simp [hq_z]
    rw [Real.log_div hp_xyz hq_xyz, Real.log_div hp_xyz hpci_xyz, hpci_eq, hq_eq,
      Real.log_div (mul_ne_zero hp_xz hp_yz) hp_z, Real.log_mul hp_xz hp_yz,
      Real.log_div (mul_ne_zero hq_xz hq_yz) hq_z, Real.log_mul hq_xz hq_yz,
      Real.log_div hp_xz hq_xz, Real.log_div hp_yz hq_yz, Real.log_div hp_z hq_z]
    ring
  have hlog_pci : ∀ (x : 𝒳) (y : 𝒴) (z : 𝒵),
      jointProb (ciProjection p) x y z *
        Real.log (jointProb (ciProjection p) x y z / jointProb q x y z) =
      jointProb (ciProjection p) x y z *
        (Real.log (marginalXZ p x z / marginalXZ q x z) +
          Real.log (marginalYZ p y z / marginalYZ q y z) -
          Real.log (marginalZ p z / marginalZ q z)) := fun x y z ↦ by
    have hp_xz := (marginalXZ_pos hp x z).ne'
    have hq_xz := (marginalXZ_pos hq x z).ne'
    have hp_yz := (marginalYZ_pos hp y z).ne'
    have hq_yz := (marginalYZ_pos hq y z).ne'
    have hp_z := (marginalZ_pos hp z).ne'
    have hq_z := (marginalZ_pos hq z).ne'
    have hpci_eq : jointProb (ciProjection p) x y z =
        marginalXZ p x z * marginalYZ p y z / marginalZ p z := by
      rw [jointProb_ciProjection, condProbXGivenZ_def, condProbYGivenZ_def]
      field_simp [hp_z]
    have hq_eq : jointProb q x y z =
        marginalXZ q x z * marginalYZ q y z / marginalZ q z := by
      rw [hq_ci x y z, condProbXGivenZ_def, condProbYGivenZ_def]
      field_simp [hq_z]
    congr 1
    rw [hpci_eq, hq_eq,
      Real.log_div (div_ne_zero (mul_ne_zero hp_xz hp_yz) hp_z)
        (div_ne_zero (mul_ne_zero hq_xz hq_yz) hq_z),
      Real.log_div (mul_ne_zero hp_xz hp_yz) hp_z, Real.log_mul hp_xz hp_yz,
      Real.log_div (mul_ne_zero hq_xz hq_yz) hq_z, Real.log_mul hq_xz hq_yz,
      Real.log_div hp_xz hq_xz, Real.log_div hp_yz hq_yz, Real.log_div hp_z hq_z]
    ring
  suffices hdiff : (∑ w : 𝒳 × 𝒴 × 𝒵,
        (jointProb p w.1 w.2.1 w.2.2 *
            Real.log (jointProb p w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2) -
          jointProb p w.1 w.2.1 w.2.2 *
            Real.log (jointProb p w.1 w.2.1 w.2.2 /
              jointProb (ciProjection p) w.1 w.2.1 w.2.2))) =
      ∑ w : 𝒳 × 𝒴 × 𝒵,
        jointProb (ciProjection p) w.1 w.2.1 w.2.2 *
          Real.log (jointProb (ciProjection p) w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2) by
    rw [Finset.sum_sub_distrib] at hdiff; linarith
  simp_rw [Fintype.sum_prod_type, hlog_split, hlog_pci, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hterm1 : (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
        jointProb p x y z * Real.log (marginalXZ p x z / marginalXZ q x z)) =
      ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
        jointProb (ciProjection p) x y z * Real.log (marginalXZ p x z / marginalXZ q x z) := by
    have hswap (r : PMF (𝒳 × 𝒴 × 𝒵)) :
        (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
          jointProb r x y z * Real.log (marginalXZ p x z / marginalXZ q x z)) =
        ∑ x : 𝒳, ∑ z : 𝒵, marginalXZ r x z * Real.log (marginalXZ p x z / marginalXZ q x z) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.sum_mul, ← marginalXZ_def]
    rw [hswap p, hswap (ciProjection p)]
    simp_rw [marginalXZ_ciProjection]
  have hterm2 : (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
        jointProb p x y z * Real.log (marginalYZ p y z / marginalYZ q y z)) =
      ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
        jointProb (ciProjection p) x y z * Real.log (marginalYZ p y z / marginalYZ q y z) := by
    have hswap (r : PMF (𝒳 × 𝒴 × 𝒵)) :
        (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
          jointProb r x y z * Real.log (marginalYZ p y z / marginalYZ q y z)) =
        ∑ y : 𝒴, ∑ z : 𝒵, marginalYZ r y z * Real.log (marginalYZ p y z / marginalYZ q y z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.sum_mul, ← marginalYZ_def]
    rw [hswap p, hswap (ciProjection p)]
    simp_rw [marginalYZ_ciProjection]
  have hterm3 : (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
        jointProb p x y z * Real.log (marginalZ p z / marginalZ q z)) =
      ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
        jointProb (ciProjection p) x y z * Real.log (marginalZ p z / marginalZ q z) := by
    have hswap (r : PMF (𝒳 × 𝒴 × 𝒵)) :
        (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
          jointProb r x y z * Real.log (marginalZ p z / marginalZ q z)) =
        ∑ z : 𝒵, marginalZ r z * Real.log (marginalZ p z / marginalZ q z) := by
      have hs1 : (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
          jointProb r x y z * Real.log (marginalZ p z / marginalZ q z)) =
          ∑ x : 𝒳, ∑ z : 𝒵, ∑ y : 𝒴,
            jointProb r x y z * Real.log (marginalZ p z / marginalZ q z) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hs1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp_rw [← Finset.sum_mul, ← marginalXZ_def, sum_marginalXZ_eq_marginalZ]
    rw [hswap p, hswap (ciProjection p)]
    simp_rw [marginalZ_ciProjection]
  rw [hterm1, hterm2, hterm3]

private lemma finite_kl_eq_zero_iff [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    {r q : PMF (𝒳 × 𝒴 × 𝒵)} (hr : ∀ w, 0 < r w) (hq : ∀ w, 0 < q w) :
    (∑ w : 𝒳 × 𝒴 × 𝒵,
      jointProb r w.1 w.2.1 w.2.2 *
        Real.log (jointProb r w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2)) = 0 ↔
      q = r := by
  refine ⟨fun hsum0 ↦ ?_, fun h ↦ by subst h; simp⟩
  have hterm : ∀ w : 𝒳 × 𝒴 × 𝒵,
      0 ≤ jointProb r w.1 w.2.1 w.2.2 *
        Real.log (jointProb r w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2) -
        (jointProb r w.1 w.2.1 w.2.2 - jointProb q w.1 w.2.1 w.2.2) := fun ⟨x, y, z⟩ ↦ by
    have hrx : 0 < jointProb r x y z := jointProb_pos hr x y z
    have hqx : 0 < jointProb q x y z := jointProb_pos hq x y z
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqx hrx)
    have hinv : Real.log (jointProb q x y z / jointProb r x y z) =
        -Real.log (jointProb r x y z / jointProb q x y z) := by
      rw [← Real.log_inv, inv_div]
    have hmul := mul_le_mul_of_nonneg_left (show 1 - jointProb q x y z / jointProb r x y z ≤
      Real.log (jointProb r x y z / jointProb q x y z) by linarith) hrx.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hrx.ne'] at hmul
    linarith
  have hzero_sum : (∑ w : 𝒳 × 𝒴 × 𝒵,
      (jointProb r w.1 w.2.1 w.2.2 *
        Real.log (jointProb r w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2) -
        (jointProb r w.1 w.2.1 w.2.2 - jointProb q w.1 w.2.1 w.2.2))) = 0 := by
    rw [Finset.sum_sub_distrib, hsum0, Finset.sum_sub_distrib]
    simp_rw [Fintype.sum_prod_type, sum_jointProb, sub_self]
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hterm w).mp hzero_sum
  refine PMF.ext fun ⟨x, y, z⟩ ↦ ?_
  have hw := hall0 (x, y, z) (Finset.mem_univ _)
  have hrx : 0 < jointProb r x y z := jointProb_pos hr x y z
  have hqx : 0 < jointProb q x y z := jointProb_pos hq x y z
  have hratio_pos : 0 < jointProb q x y z / jointProb r x y z := div_pos hqx hrx
  have hdiv : Real.log (jointProb q x y z / jointProb r x y z) =
      jointProb q x y z / jointProb r x y z - 1 := by
    have hinv : Real.log (jointProb q x y z / jointProb r x y z) =
        -Real.log (jointProb r x y z / jointProb q x y z) := by
      rw [← Real.log_inv, inv_div]
    have hdiv_mul : jointProb r x y z * (jointProb q x y z / jointProb r x y z - 1) =
        jointProb q x y z - jointProb r x y z := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hrx.ne']
    nlinarith [mul_neg (jointProb r x y z) (Real.log (jointProb q x y z / jointProb r x y z))]
  have h_one : jointProb q x y z / jointProb r x y z = 1 := by
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos hratio_pos hne
    linarith
  have heq_real : (q (x, y, z)).toReal = (r (x, y, z)).toReal := by
    rw [← jointProb_def, ← jointProb_def]; exact (div_eq_one_iff_eq hrx.ne').mp h_one
  exact (ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top _) (r.apply_ne_top _)).mp heq_real

/-- **Remark 4 (Constrained Maximum Likelihood Estimator over $\mathcal{P}_{ci}$)**: for any sample
with strictly positive cell counts ($n(x, y, z) > 0$ for all $(x, y, z)$) and any $q \in
\mathcal{P}_{ci}$ assigning positive mass to every observed cell, the sample log-likelihood is
maximized by `ciProjection (empiricalPMF hn sample)` ($\hat p_{ci}$). -/
theorem sampleLogLikelihood_le_ciProjection_empiricalPMF [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    {n : ℕ} (hn : 0 < n) {sample : Fin n → 𝒳 × 𝒴 × 𝒵}
    (hpos : ∀ x y z, 0 < sampleCountXYZ sample x y z)
    {q : PMF (𝒳 × 𝒴 × 𝒵)} (hq : q ∈ ciFamily) (hq_pos : ∀ w, 0 < q w) :
    sampleLogLikelihood sample q ≤
      sampleLogLikelihood sample (ciProjection (empiricalPMF hn sample)) := by
  let pHat := empiricalPMF hn sample
  have hpHat_pos : ∀ w, 0 < pHat w := fun ⟨x, y, z⟩ ↦ by
    rw [empiricalPMF_apply, ENNReal.ofReal_pos, empiricalProb_apply]
    exact div_pos (Nat.cast_pos.mpr (hpos x y z)) (Nat.cast_pos.mpr hn)
  have hkl : (0 : ℝ) ≤ ∑ w : 𝒳 × 𝒴 × 𝒵,
      jointProb (ciProjection pHat) w.1 w.2.1 w.2.2 *
        Real.log (jointProb (ciProjection pHat) w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2) :=
    finite_kl_nonneg_of_pos (ciProjection_pos hpHat_pos) hq_pos
  have hsum_eq := kl_triple_split hpHat_pos hq hq_pos
  have hdiff : sampleLogLikelihood sample (ciProjection pHat) - sampleLogLikelihood sample q =
      (n : ℝ) * ∑ w : 𝒳 × 𝒴 × 𝒵,
        jointProb (ciProjection pHat) w.1 w.2.1 w.2.2 *
          Real.log (jointProb (ciProjection pHat) w.1 w.2.1 w.2.2 /
            jointProb q w.1 w.2.1 w.2.2) := by
    rw [sampleLogLikelihood_eq_sum_counts, sampleLogLikelihood_eq_sum_counts]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmul := congrArg ((n : ℝ) * ·) hsum_eq
    rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hmul
    have hlhs_simp : (∑ w : 𝒳 × 𝒴 × 𝒵, (n : ℝ) * (jointProb pHat w.1 w.2.1 w.2.2 *
          Real.log (jointProb pHat w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2))) -
        (∑ w : 𝒳 × 𝒴 × 𝒵, (n : ℝ) * (jointProb pHat w.1 w.2.1 w.2.2 *
          Real.log (jointProb pHat w.1 w.2.1 w.2.2 /
            jointProb (ciProjection pHat) w.1 w.2.1 w.2.2))) =
        (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
          (sampleCountXYZ sample x y z : ℝ) * Real.log (jointProb (ciProjection pHat) x y z)) -
        (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
          (sampleCountXYZ sample x y z : ℝ) * Real.log (jointProb q x y z)) := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [Fintype.sum_prod_type]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hp_ne := (jointProb_pos hpHat_pos x y z).ne'
      have hq_ne := (jointProb_pos hq_pos x y z).ne'
      have hpci_ne := (jointProb_pos (ciProjection_pos hpHat_pos) x y z).ne'
      rw [Real.log_div hp_ne hq_ne, Real.log_div hp_ne hpci_ne,
        jointProb_empiricalPMF hn sample x y z, empiricalProb_apply]
      field_simp [hn']
      ring
    rw [← hlhs_simp, hmul, add_sub_cancel_left]
  have hprod : 0 ≤ (n : ℝ) * ∑ w : 𝒳 × 𝒴 × 𝒵,
      jointProb (ciProjection pHat) w.1 w.2.1 w.2.2 *
        Real.log (jointProb (ciProjection pHat) w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2) :=
    mul_nonneg (Nat.cast_nonneg n) hkl
  linarith

/-- **Remark 4 (Uniqueness of the Empirical Maximum Likelihood Estimator over $\mathcal{P}_{ci}$)**:
under strictly positive cell counts and `q ∈ ciFamily` with `∀ w, 0 < q w`, equality in
`sampleLogLikelihood_le_ciProjection_empiricalPMF` holds if and only if
`q = ciProjection (empiricalPMF hn sample)`. -/
theorem sampleLogLikelihood_eq_ciProjection_empiricalPMF_iff [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    {n : ℕ} (hn : 0 < n) {sample : Fin n → 𝒳 × 𝒴 × 𝒵}
    (hpos : ∀ x y z, 0 < sampleCountXYZ sample x y z)
    {q : PMF (𝒳 × 𝒴 × 𝒵)} (hq : q ∈ ciFamily) (hq_pos : ∀ w, 0 < q w) :
    sampleLogLikelihood sample q =
        sampleLogLikelihood sample (ciProjection (empiricalPMF hn sample)) ↔
      q = ciProjection (empiricalPMF hn sample) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  let pHat := empiricalPMF hn sample
  have hpHat_pos : ∀ w, 0 < pHat w := fun ⟨x, y, z⟩ ↦ by
    rw [empiricalPMF_apply, ENNReal.ofReal_pos, empiricalProb_apply]
    exact div_pos (Nat.cast_pos.mpr (hpos x y z)) (Nat.cast_pos.mpr hn)
  have hsum_eq := kl_triple_split hpHat_pos hq hq_pos
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [sampleLogLikelihood_eq_sum_counts, sampleLogLikelihood_eq_sum_counts] at heq
  have hmul : (n : ℝ) * (∑ w : 𝒳 × 𝒴 × 𝒵,
        jointProb pHat w.1 w.2.1 w.2.2 *
          Real.log (jointProb pHat w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2)) -
      (n : ℝ) * (∑ w : 𝒳 × 𝒴 × 𝒵,
        jointProb pHat w.1 w.2.1 w.2.2 *
          Real.log (jointProb pHat w.1 w.2.1 w.2.2 /
            jointProb (ciProjection pHat) w.1 w.2.1 w.2.2)) =
      (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
        (sampleCountXYZ sample x y z : ℝ) * Real.log (jointProb (ciProjection pHat) x y z)) -
      (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
        (sampleCountXYZ sample x y z : ℝ) * Real.log (jointProb q x y z)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [Fintype.sum_prod_type]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hp_ne := (jointProb_pos hpHat_pos x y z).ne'
    have hq_ne := (jointProb_pos hq_pos x y z).ne'
    have hpci_ne := (jointProb_pos (ciProjection_pos hpHat_pos) x y z).ne'
    rw [Real.log_div hp_ne hq_ne, Real.log_div hp_ne hpci_ne,
      jointProb_empiricalPMF hn sample x y z, empiricalProb_apply]
    field_simp [hn']
    ring
  have hkl0 : (∑ w : 𝒳 × 𝒴 × 𝒵,
      jointProb (ciProjection pHat) w.1 w.2.1 w.2.2 *
        Real.log (jointProb (ciProjection pHat) w.1 w.2.1 w.2.2 /
          jointProb q w.1 w.2.1 w.2.2)) = 0 := by
    have h0 : (n : ℝ) * (∑ w : 𝒳 × 𝒴 × 𝒵,
        jointProb (ciProjection pHat) w.1 w.2.1 w.2.2 *
          Real.log (jointProb (ciProjection pHat) w.1 w.2.1 w.2.2 /
            jointProb q w.1 w.2.1 w.2.2)) = 0 := by
      have hsub := congrArg ((n : ℝ) * ·) hsum_eq
      rw [mul_add] at hsub
      linarith
    exact (mul_eq_zero.mp h0).resolve_left hn'
  exact (finite_kl_eq_zero_iff (ciProjection_pos hpHat_pos) hq_pos).mp hkl0

end EmpiricalMLE

end Papers.arxiv_2210_01516

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Gao Chen, Yuchen Ding, "Quantitative
   results of the Romanov type representation functions", arXiv:2204.12287 (v4),
   https://arxiv.org/abs/2204.12287, DOI: https://doi.org/10.1093/qmath/haad022. Original paper
   copyright (c) 2022-2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import PaperLib.NumberTheory.DiophantineApproximation.IrrationalityType
public import PaperLib.NumberTheory.PrimeClusters.WellDistributed
public import Papers.arxiv_2204_12287.BeattyProgression

import PaperLib.Analysis.Asymptotics.EulerMaclaurin
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Papers.arxiv_2204_12287.BeattyVonMangoldt

/-!
# Uniform Dyadic Beatty Prime-Count Transfer

This module proves the uniform dyadic prime-count transfer estimates along shifted Beatty
sequences $\{\lfloor \beta k + \gamma \rfloor : k \ge 1\}$ (`Beatty.shiftedSet β γ`) for
slopes $\beta > 1$ of finite irrationality type (and in particular slopes with bounded partial
quotients), inside `Papers.arxiv_2204_12287.Beatty`.

Given an affine linear form $L(n) = u n + v$ ($u \ge 1$, $v \in \mathbb{Z}$) and a modulus $q$
with $1 \le q, u \le X^{\kappa_2}$, Euclidean division $v = u k_0 + a_2$ ($0 \le a_2 < u$) and
modulo-$\beta$ shift reduction (`Beatty.add_mem_shiftedSet_iff`) reduce
`Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v (Beatty.shiftedSet β γ) X q a` to the shifted
prefix range with reduced shift $\gamma_0 \in [0, \beta)$. Continuous-integral Abel summation
(`Asymptotics.sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral_of_hasDerivAt`), a prime-power
tail bound, and the uniform shifted Beatty von Mangoldt theorem
(`Beatty.exists_kappa_sum_shiftedSeq_modEq_vonMangoldt_sub_le_uniform`) then yield the power-saving
transfer bound
$$
  \left| \mathcal{P}_{L, \mathcal{A}}[X; q, a] - \beta^{-1} \mathcal{P}_{L, \mathbb{Z}}[X; q, a]
  \right| \le C X^{1 - \kappa_2} + C \bigl(|k_0| + 1\bigr).
$$

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Beatty.exists_kappa_abs_linearFormPrimeModCount_shiftedSet_sub_le_uniform`: uniform-in-$\gamma$
  dyadic Beatty prime-count transfer in arithmetic progressions for slopes $\beta > 1$ of finite
  type.
- `Beatty.exists_kappa_abs_linearFormPrimeModCount_shiftedSet_sub_le_of_type`: fixed-shift
  dyadic Beatty prime-count transfer in arithmetic progressions for slopes $\beta > 1$ of finite
  type.
- `Beatty.exists_kappa_abs_linearFormPrimeModCount_shiftedSet_sub_le`: fixed-shift dyadic Beatty
  prime-count transfer in arithmetic progressions for slopes $\beta > 1$ with bounded partial
  quotients.
- `Beatty.exists_kappa_abs_linearFormPrimeCount_shiftedSet_sub_le`: unfiltered dyadic Beatty
  prime-count transfer ($q = 1$).

## Source correspondence

- `main.tex`, Section 5:
  dyadic linear-form prime-count transfer between `Beatty.shiftedSet β γ` and `Set.univ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12287

namespace Beatty

open scoped ArithmeticFunction

/-! ### 1. Elementary Bounds, Integral Sum Helpers, and Prime-Power Counts -/

private lemma one_add_log_le_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    1 + Real.log x ≤ (1 + 1 / δ) * x ^ δ := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlog : Real.log x ≤ (1 / δ) * x ^ δ := by
    have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
    rw [Real.log_rpow hx_pos δ] at h1
    have h2 : δ * Real.log x ≤ x ^ δ := by linarith
    rw [one_div_mul_eq_div, le_div_iff₀' hδ]
    exact h2
  have h1_le : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  linarith

private lemma sum_Ioc_int_eq_sum_Icc (a b : ℕ) (f : ℤ → ℝ) :
    ∑ m ∈ Finset.Ioc (a : ℤ) (b : ℤ), f m = ∑ m ∈ Finset.Icc (a + 1) b, f (m : ℤ) := by
  refine Finset.sum_bij (fun z _ ↦ z.toNat) ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_Ioc] at hz
    rw [Finset.mem_Icc]
    omega
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [Finset.mem_Ioc] at hz₁ hz₂
    have h1 : 0 ≤ z₁ := by omega
    have h2 : 0 ≤ z₂ := by omega
    have hz_eq : ((z₁.toNat : ℕ) : ℤ) = ((z₂.toNat : ℕ) : ℤ) := by exact_mod_cast heq
    rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at hz_eq
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨(m : ℤ), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast m⟩
  · intro z hz
    rw [Finset.mem_Ioc] at hz
    have hnn : 0 ≤ z := by omega
    rw [Int.toNat_of_nonneg hnn]

private lemma card_filter_isPrimePow_not_prime_le {A B u a₂ : ℕ} (hu : 1 ≤ u) :
    (((Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
        IsPrimePow (u * m + a₂) ∧ ¬ (u * m + a₂).Prime)).card : ℝ) ≤
      (Nat.sqrt (u * B + a₂) : ℝ) * (Nat.log 2 (u * B + a₂) : ℝ) := by
  classical
  let L : ℕ := u * B + a₂
  let S : Finset ℕ := (Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
    IsPrimePow (u * m + a₂) ∧ ¬ (u * m + a₂).Prime)
  let P_box : Finset (ℕ × ℕ) := Finset.Icc 1 (Nat.sqrt L) ×ˢ Finset.Icc 2 (Nat.log 2 L)
  have hinj : Function.Injective (fun m : ℕ ↦ u * m + a₂) := fun m₁ m₂ h ↦ by
    dsimp only at h
    exact mul_left_cancel₀ (by omega : u ≠ 0) (Nat.add_right_cancel h)
  have hsub : S.image (fun m : ℕ ↦ u * m + a₂) ⊆ P_box.image (fun pr ↦ pr.1 ^ pr.2) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨m, hmS, rfl⟩
    obtain ⟨hm_Icc, hpp, hnp⟩ := Finset.mem_filter.mp hmS
    have hm_le : m ≤ B := (Finset.mem_Icc.mp hm_Icc).2
    have hn_le_L : u * m + a₂ ≤ L := by dsimp [L]; nlinarith
    obtain ⟨p, r, hp_prime, hr_pos, hpr⟩ := (isPrimePow_nat_iff _).mp hpp
    have hr_ne1 : r ≠ 1 := by
      rintro rfl
      rw [pow_one] at hpr
      exact hnp (hpr ▸ hp_prime)
    have hr2 : 2 ≤ r := by omega
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hp_sq : p * p ≤ L := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ r := Nat.pow_le_pow_right hp_prime.pos hr2
        _ = u * m + a₂ := hpr
        _ ≤ L := hn_le_L
    have h2_pow : 2 ^ r ≤ L := by
      calc 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp2 r
        _ = u * m + a₂ := hpr
        _ ≤ L := hn_le_L
    have hp_mem : p ∈ Finset.Icc 1 (Nat.sqrt L) :=
      Finset.mem_Icc.mpr ⟨hp_prime.one_le, Nat.le_sqrt.mpr hp_sq⟩
    have hr_mem : r ∈ Finset.Icc 2 (Nat.log 2 L) :=
      Finset.mem_Icc.mpr ⟨hr2, Nat.le_log_of_pow_le one_lt_two h2_pow⟩
    exact Finset.mem_image.mpr ⟨(p, r), Finset.mem_product.mpr ⟨hp_mem, hr_mem⟩, hpr⟩
  have hcard_nat : S.card ≤ Nat.sqrt L * Nat.log 2 L := by
    calc S.card = (S.image (fun m : ℕ ↦ u * m + a₂)).card :=
          (Finset.card_image_of_injective S hinj).symm
      _ ≤ (P_box.image (fun pr ↦ pr.1 ^ pr.2)).card := Finset.card_le_card hsub
      _ ≤ P_box.card := Finset.card_image_le
      _ = (Finset.Icc 1 (Nat.sqrt L)).card * (Finset.Icc 2 (Nat.log 2 L)).card :=
          Finset.card_product _ _
      _ ≤ Nat.sqrt L * Nat.log 2 L := by
          refine Nat.mul_le_mul (by simp) ?_
          simp only [Nat.card_Icc]
          omega
  exact_mod_cast hcard_nat

private lemma abs_sum_vonMangoldt_mul_inv_log_sub_card_le
    {A u a₂ : ℕ} (hA : 2 ≤ A) (hu : 1 ≤ u) (F : Finset ℕ) (hF : ∀ m ∈ F, A + 1 ≤ m)
    {B : ℕ} (hFB : ∀ m ∈ F, m ≤ B) :
    |(∑ m ∈ F, Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹) -
      ((F.filter (fun m : ℕ ↦ (u * m + a₂).Prime)).card : ℝ)| ≤
      (((Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
        IsPrimePow (u * m + a₂) ∧ ¬ (u * m + a₂).Prime)).card : ℝ) := by
  classical
  let F_pr := F.filter (fun m : ℕ ↦ (u * m + a₂).Prime)
  let F_np := F.filter (fun m : ℕ ↦ ¬ (u * m + a₂).Prime)
  let T_pp := (Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
    IsPrimePow (u * m + a₂) ∧ ¬ (u * m + a₂).Prime)
  have hsplit :
      (∑ m ∈ F, Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹) =
        (∑ m ∈ F_pr, Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹) +
          (∑ m ∈ F_np, Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not F (fun m ↦ (u * m + a₂).Prime) _).symm
  have hpr_eq :
      (∑ m ∈ F_pr, Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹) =
        (F_pr.card : ℝ) := by
    have hterm : ∀ m ∈ F_pr,
        Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹ = 1 := by
      intro m hm
      have hpm : (u * m + a₂).Prime := (Finset.mem_filter.mp hm).2
      have hm_ge : A + 1 ≤ m := hF m (Finset.mem_filter.mp hm).1
      have harg_ge2 : (2 : ℝ) ≤ (u : ℝ) * (m : ℝ) + (a₂ : ℝ) := by
        have h1 : 2 ≤ u * m + a₂ := by nlinarith
        exact_mod_cast h1
      have hlog_pos : 0 < Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)) :=
        Real.log_pos (by linarith)
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpm]
      push_cast
      exact mul_inv_cancel₀ hlog_pos.ne'
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hnp_nn :
      0 ≤ ∑ m ∈ F_np, Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹ := by
    refine Finset.sum_nonneg fun m hm ↦ ?_
    have hm_ge : A + 1 ≤ m := hF m (Finset.mem_filter.mp hm).1
    have harg_ge2 : (2 : ℝ) ≤ (u : ℝ) * (m : ℝ) + (a₂ : ℝ) := by
      have h1 : 2 ≤ u * m + a₂ := by nlinarith
      exact_mod_cast h1
    have hlog_nn : 0 ≤ Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)) :=
      (Real.log_pos (by linarith)).le
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (inv_nonneg.mpr hlog_nn)
  have hnp_le :
      (∑ m ∈ F_np, Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹) ≤
        (T_pp.card : ℝ) := by
    let F_pp := F_np.filter (fun m : ℕ ↦ IsPrimePow (u * m + a₂))
    have hsub : F_pp ⊆ T_pp := fun m hm ↦ by
      rw [Finset.mem_filter] at hm
      have hm_np := Finset.mem_filter.mp hm.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hF m hm_np.1, hFB m hm_np.1⟩, hm.2, hm_np.2⟩
    have hsplit_np :
        (∑ m ∈ F_np, Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹) =
          ∑ m ∈ F_pp, Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹ := by
      rw [← Finset.sum_filter_add_sum_filter_not F_np (fun m ↦ IsPrimePow (u * m + a₂))]
      have hzero :
          (∑ m ∈ F_np.filter (fun m ↦ ¬ IsPrimePow (u * m + a₂)),
            Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hnot : ¬ IsPrimePow (u * m + a₂) := (Finset.mem_filter.mp hm).2
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot, zero_mul]
      rw [hzero, add_zero]
    rw [hsplit_np]
    have hterm_le1 : ∀ m ∈ F_pp,
        Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹ ≤ 1 := by
      intro m hm
      have hm_F : m ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
      have hm_ge : A + 1 ≤ m := hF m hm_F
      have harg_ge2 : (2 : ℝ) ≤ (u : ℝ) * (m : ℝ) + (a₂ : ℝ) := by
        have h1 : 2 ≤ u * m + a₂ := by nlinarith
        exact_mod_cast h1
      have hlog_pos : 0 < Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)) :=
        Real.log_pos (by linarith)
      have hvm : Λ (u * m + a₂) ≤ Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)) := by
        have h := ArithmeticFunction.vonMangoldt_le_log (n := u * m + a₂)
        push_cast at h
        exact h
      calc Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹
          ≤ Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)) *
              (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹ :=
            mul_le_mul_of_nonneg_right hvm (inv_nonneg.mpr hlog_pos.le)
        _ = 1 := mul_inv_cancel₀ hlog_pos.ne'
    calc (∑ m ∈ F_pp, Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹)
        ≤ F_pp.card • (1 : ℝ) := Finset.sum_le_card_nsmul _ _ _ hterm_le1
      _ = (F_pp.card : ℝ) := by rw [nsmul_eq_mul, mul_one]
      _ ≤ (T_pp.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
  rw [hsplit, hpr_eq, add_sub_cancel_left, abs_of_nonneg hnp_nn]
  exact hnp_le

/-! ### 2. Prefix Shifted Beatty von Mangoldt Estimate and Abel Summation -/

private lemma prefix_shiftedSet_vonMangoldt_sub_le
    {β C₁ κ₁ : ℝ} (hβ1 : 1 < β)
    (hUnif : ∀ γ : ℝ, 0 ≤ γ → γ < β → ∀ N : ℝ, 2 ≤ N →
      ∀ (q₁ q₂ : ℕ) (a₁ : ℤ) (a₂ : ℕ),
        1 ≤ q₁ → (q₁ : ℝ) ≤ N ^ κ₁ → 1 ≤ q₂ → (q₂ : ℝ) ≤ N ^ κ₁ → a₂ ≤ q₂ →
        |(∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
              ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]),
            Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) -
          β⁻¹ * (∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
            Λ (q₂ * m + a₂))| ≤ C₁ * N ^ (1 - κ₁))
    {γ₀ : ℝ} (hγ₀_nn : 0 ≤ γ₀) (hγ₀_lt : γ₀ < β)
    {M q₁ q₂ a₂ : ℕ} (hM_ge : 3 * β ≤ (M : ℝ))
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (ha₂ : a₂ ≤ q₂) (a₁ : ℤ)
    (hN_q₁ : (q₁ : ℝ) ≤ (((M : ℝ) + 1 - γ₀) / β) ^ κ₁)
    (hN_q₂ : (q₂ : ℝ) ≤ (((M : ℝ) + 1 - γ₀) / β) ^ κ₁) :
    |(∑ m ∈ (by classical exact (Finset.Icc 1 M).filter (fun m : ℕ ↦
          (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)])),
        Λ (q₂ * m + a₂)) -
      β⁻¹ * (∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
        Λ (q₂ * m + a₂))| ≤
      C₁ * (((M : ℝ) + 1 - γ₀) / β) ^ (1 - κ₁) +
        (1 + β⁻¹) * Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) := by
  classical
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  set N : ℝ := ((M : ℝ) + 1 - γ₀) / β
  have hN_ge2 : 2 ≤ N := by
    dsimp [N]
    rw [le_div_iff₀ hβ_pos]
    linarith
  have hUnif_N := hUnif γ₀ hγ₀_nn hγ₀_lt N hN_ge2 q₁ q₂ a₁ a₂ hq₁ hN_q₁ hq₂ hN_q₂ ha₂
  have hβN_eq : β * N + γ₀ = (M : ℝ) + 1 := by
    dsimp [N]
    field_simp [hβ_pos.ne']
    ring
  have hfl_βN : ⌊β * N + γ₀⌋₊ = M + 1 := by
    rw [hβN_eq]
    exact_mod_cast Nat.floor_natCast (M + 1)
  rw [hfl_βN] at hUnif_N
  set S_N : Finset ℕ := (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
    ⌊β * (n : ℝ) + γ₀⌋ ≡ a₁ [ZMOD (q₁ : ℤ)])
  set S_M : Finset ℕ := (Finset.Icc 1 M).filter (fun m : ℕ ↦
    (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)])
  set S_M' : Finset ℕ := S_N.image (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ₀⌋₊)
  have hinj_fl : Function.Injective (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ₀⌋₊) := by
    intro n₁ n₂ heq
    have hnn₁ : 0 ≤ β * (n₁ : ℝ) + γ₀ := by positivity
    have hnn₂ : 0 ≤ β * (n₂ : ℝ) + γ₀ := by positivity
    have hZ₁ : (⌊β * (n₁ : ℝ) + γ₀⌋₊ : ℤ) = ⌊β * (n₁ : ℝ) + γ₀⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn₁)
    have hZ₂ : (⌊β * (n₂ : ℝ) + γ₀⌋₊ : ℤ) = ⌊β * (n₂ : ℝ) + γ₀⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn₂)
    have heqZ : ⌊β * (n₁ : ℝ) + γ₀⌋ = ⌊β * (n₂ : ℝ) + γ₀⌋ := by
      rw [← hZ₁, ← hZ₂]
      exact_mod_cast heq
    rw [← shiftedSeq_def, ← shiftedSeq_def] at heqZ
    exact shiftedSeq_injective hβ1 γ₀ heqZ
  have hLHS_img :
      (∑ n ∈ S_N, Λ (q₂ * ⌊β * (n : ℝ) + γ₀⌋₊ + a₂)) = ∑ m ∈ S_M', Λ (q₂ * m + a₂) := by
    symm
    exact Finset.sum_image (fun n₁ _ n₂ _ h ↦ hinj_fl h)
  have hS_sub : S_M ⊆ S_M' := by
    intro m hm
    obtain ⟨hm_Icc, hm_shift, hm_mod⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm_Icc
    obtain ⟨n, hn1, hn_eq⟩ := (mem_shiftedSet_iff).mp hm_shift
    have hnn : 0 ≤ β * (n : ℝ) + γ₀ := by positivity
    have hflZ : (⌊β * (n : ℝ) + γ₀⌋₊ : ℤ) = ⌊β * (n : ℝ) + γ₀⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
    have hfl_m : ⌊β * (n : ℝ) + γ₀⌋₊ = m := by
      have : (⌊β * (n : ℝ) + γ₀⌋₊ : ℤ) = (m : ℤ) := hflZ.trans hn_eq
      exact_mod_cast this
    have hn_le_N : n ≤ ⌊N⌋₊ := by
      refine Nat.le_floor ?_
      have hlt_m1 : β * (n : ℝ) + γ₀ < (m : ℝ) + 1 := by
        have h := Nat.lt_floor_add_one (β * (n : ℝ) + γ₀)
        rwa [hfl_m] at h
      have hm_le_R : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmM
      have hlt_M1 : β * (n : ℝ) + γ₀ < β * N + γ₀ := by linarith
      exact (lt_of_mul_lt_mul_left (by linarith : β * (n : ℝ) < β * N) hβ_pos.le).le
    have hn_SN : n ∈ S_N :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn_le_N⟩, hn_eq.symm ▸ hm_mod⟩
    exact Finset.mem_image.mpr ⟨n, hn_SN, hfl_m⟩
  have hS_diff_sub : S_M' \ S_M ⊆ {M + 1} := by
    intro m hm
    rw [Finset.mem_sdiff] at hm
    rcases Finset.mem_image.mp hm.1 with ⟨n, hn_SN, rfl⟩
    obtain ⟨hn_Icc, hn_mod⟩ := Finset.mem_filter.mp hn_SN
    obtain ⟨hn1, hn_fl⟩ := Finset.mem_Icc.mp hn_Icc
    have hnn : 0 ≤ β * (n : ℝ) + γ₀ := by positivity
    have hflZ : (⌊β * (n : ℝ) + γ₀⌋₊ : ℤ) = ⌊β * (n : ℝ) + γ₀⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
    have hn_le_N : (n : ℝ) ≤ N := (Nat.cast_le.mpr hn_fl).trans (Nat.floor_le (by linarith))
    have hm_le_M1 : ⌊β * (n : ℝ) + γ₀⌋₊ ≤ M + 1 := by
      refine Nat.floor_le_of_le ?_
      have h1 : β * (n : ℝ) + γ₀ ≤ β * N + γ₀ := by
        linarith [mul_le_mul_of_nonneg_left hn_le_N hβ_pos.le]
      rw [hβN_eq] at h1
      push_cast
      exact h1
    have hm_ge1 : 1 ≤ ⌊β * (n : ℝ) + γ₀⌋₊ := by
      have h1 : (1 : ℝ) ≤ β * (n : ℝ) + γ₀ := by
        have hn1_R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith
      exact Nat.le_floor (by push_cast; exact h1)
    have hmem_shift : (⌊β * (n : ℝ) + γ₀⌋₊ : ℤ) ∈ shiftedSet β γ₀ := by
      rw [hflZ, mem_shiftedSet_iff]
      exact ⟨n, hn1, rfl⟩
    have hnot_le_M : ¬ ⌊β * (n : ℝ) + γ₀⌋₊ ≤ M := fun hle ↦
      hm.2 (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm_ge1, hle⟩, hmem_shift, hflZ.symm ▸ hn_mod⟩)
    exact Finset.mem_singleton.mpr (by omega)
  have hM1_ge2 : 2 ≤ q₂ * (M + 1) + a₂ := by
    have hM1 : 1 ≤ M := by
      have : (1 : ℝ) ≤ (M : ℝ) := by linarith
      exact_mod_cast this
    nlinarith
  have hlog_bd : Λ (q₂ * (M + 1) + a₂) ≤ Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) := by
    have h := ArithmeticFunction.vonMangoldt_le_log (n := q₂ * (M + 1) + a₂)
    push_cast at h
    exact h
  have hlog_nn : 0 ≤ Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) := by
    have hge : (2 : ℝ) ≤ (q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ) := by exact_mod_cast hM1_ge2
    exact (Real.log_pos (by linarith)).le
  have hLHS_diff :
      |(∑ m ∈ S_M', Λ (q₂ * m + a₂)) - (∑ m ∈ S_M, Λ (q₂ * m + a₂))| ≤
        Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) := by
    rw [← Finset.sum_sdiff_eq_sub hS_sub,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)]
    have hterm : ∀ m ∈ S_M' \ S_M,
        Λ (q₂ * m + a₂) ≤ Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) := fun m hm ↦ by
      rcases Finset.mem_singleton.mp (hS_diff_sub hm) with rfl
      exact hlog_bd
    have hcard : (S_M' \ S_M).card ≤ 1 := (Finset.card_le_card hS_diff_sub).trans (by simp)
    calc ∑ m ∈ S_M' \ S_M, Λ (q₂ * m + a₂)
        ≤ (S_M' \ S_M).card • Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((S_M' \ S_M).card : ℝ) * Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) :=
          nsmul_eq_mul _ _
      _ ≤ 1 * Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_nn
      _ = Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) := one_mul _
  set R_M := (Finset.Icc 1 M).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)])
  set R_M1 := (Finset.Icc 1 (M + 1)).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)])
  have hR_sub : R_M ⊆ R_M1 := fun m hm ↦ by
    obtain ⟨hm_Icc, hm_mod⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_Icc] at hm_Icc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_Icc.1, by omega⟩, hm_mod⟩
  have hR_diff_sub : R_M1 \ R_M ⊆ {M + 1} := fun m hm ↦ by
    rw [Finset.mem_sdiff] at hm
    obtain ⟨hm_Icc, hm_mod⟩ := Finset.mem_filter.mp hm.1
    rw [Finset.mem_Icc] at hm_Icc
    have hnot : ¬ m ≤ M := fun hle ↦
      hm.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_Icc.1, hle⟩, hm_mod⟩)
    exact Finset.mem_singleton.mpr (by omega)
  have hRHS_diff :
      |β⁻¹ * (∑ m ∈ R_M1, Λ (q₂ * m + a₂)) - β⁻¹ * (∑ m ∈ R_M, Λ (q₂ * m + a₂))| ≤
        β⁻¹ * Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) := by
    rw [← mul_sub, ← Finset.sum_sdiff_eq_sub hR_sub, abs_mul, abs_of_pos (inv_pos.mpr hβ_pos),
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hβ_pos).le
    have hterm : ∀ m ∈ R_M1 \ R_M,
        Λ (q₂ * m + a₂) ≤ Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) := fun m hm ↦ by
      rcases Finset.mem_singleton.mp (hR_diff_sub hm) with rfl
      exact hlog_bd
    have hcard : (R_M1 \ R_M).card ≤ 1 := (Finset.card_le_card hR_diff_sub).trans (by simp)
    calc ∑ m ∈ R_M1 \ R_M, Λ (q₂ * m + a₂)
        ≤ (R_M1 \ R_M).card • Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((R_M1 \ R_M).card : ℝ) * Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) :=
          nsmul_eq_mul _ _
      _ ≤ 1 * Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_nn
      _ = Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) := one_mul _
  rw [hLHS_img] at hUnif_N
  calc |(∑ m ∈ S_M, Λ (q₂ * m + a₂)) - β⁻¹ * (∑ m ∈ R_M, Λ (q₂ * m + a₂))|
      = |((∑ m ∈ S_M', Λ (q₂ * m + a₂)) - β⁻¹ * (∑ m ∈ R_M1, Λ (q₂ * m + a₂))) -
          ((∑ m ∈ S_M', Λ (q₂ * m + a₂)) - (∑ m ∈ S_M, Λ (q₂ * m + a₂))) +
          (β⁻¹ * (∑ m ∈ R_M1, Λ (q₂ * m + a₂)) - β⁻¹ * (∑ m ∈ R_M, Λ (q₂ * m + a₂)))| := by ring_nf
    _ ≤ |((∑ m ∈ S_M', Λ (q₂ * m + a₂)) - β⁻¹ * (∑ m ∈ R_M1, Λ (q₂ * m + a₂))) -
          ((∑ m ∈ S_M', Λ (q₂ * m + a₂)) - (∑ m ∈ S_M, Λ (q₂ * m + a₂)))| +
          |β⁻¹ * (∑ m ∈ R_M1, Λ (q₂ * m + a₂)) - β⁻¹ * (∑ m ∈ R_M, Λ (q₂ * m + a₂))| :=
        abs_add_le _ _
    _ ≤ (|(∑ m ∈ S_M', Λ (q₂ * m + a₂)) - β⁻¹ * (∑ m ∈ R_M1, Λ (q₂ * m + a₂))| +
          |(∑ m ∈ S_M', Λ (q₂ * m + a₂)) - (∑ m ∈ S_M, Λ (q₂ * m + a₂))|) +
          |β⁻¹ * (∑ m ∈ R_M1, Λ (q₂ * m + a₂)) - β⁻¹ * (∑ m ∈ R_M, Λ (q₂ * m + a₂))| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ C₁ * N ^ (1 - κ₁) + Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) +
          β⁻¹ * Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) := by linarith
    _ = C₁ * (((M : ℝ) + 1 - γ₀) / β) ^ (1 - κ₁) +
          (1 + β⁻¹) * Real.log ((q₂ : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) := by
        dsimp [N]
        ring

private lemma abel_summation_shiftedSet_sub_le
    {β γ₀ E : ℝ} (hE : 0 ≤ E) {A B u q a₂ : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B)
    (hu : 1 ≤ u) (a₁ : ℤ)
    (hpre : ∀ M ∈ Finset.Icc A B,
      |(∑ m ∈ (by classical exact (Finset.Icc 1 M).filter (fun m : ℕ ↦
            (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)])),
          Λ (u * m + a₂)) -
        β⁻¹ * (∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)]),
          Λ (u * m + a₂))| ≤ E) :
    |(∑ m ∈ (by classical exact (Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
          (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)])),
        Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹) -
      β⁻¹ * (∑ m ∈ (Finset.Icc (A + 1) B).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)]),
        Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹)| ≤
      2 * (Real.log 2)⁻¹ * E := by
  classical
  let c₁ : ℤ → ℝ := fun m ↦
    if 1 ≤ m ∧ m ∈ shiftedSet β γ₀ ∧ m ≡ a₁ [ZMOD (q : ℤ)] then Λ (u * m.toNat + a₂) else 0
  let c₂ : ℤ → ℝ := fun m ↦
    if 1 ≤ m ∧ m ≡ a₁ [ZMOD (q : ℤ)] then Λ (u * m.toNat + a₂) else 0
  let c : ℤ → ℝ := fun m ↦ c₁ m - β⁻¹ * c₂ m
  let g : ℝ → ℝ := fun x ↦ (Real.log ((u : ℝ) * x + (a₂ : ℝ)))⁻¹
  let g' : ℝ → ℝ := fun x ↦
    -((u : ℝ) / (((u : ℝ) * x + (a₂ : ℝ)) * (Real.log ((u : ℝ) * x + (a₂ : ℝ))) ^ 2))
  have hAB_R : (A : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hAB
  have hA_R : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have ha₂_nn : (0 : ℝ) ≤ (a₂ : ℝ) := Nat.cast_nonneg a₂
  have harg_ge2 : ∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), (2 : ℝ) ≤ (u : ℝ) * x + (a₂ : ℝ) := fun x hx ↦ by
    have h1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have h2 : (2 : ℝ) ≤ x := hA_R.trans hx.1
    nlinarith
  have hlog_pos_Icc : ∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), 0 < Real.log ((u : ℝ) * x + (a₂ : ℝ)) :=
    fun x hx ↦ Real.log_pos (by linarith [harg_ge2 x hx])
  have hg_deriv : ∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have harg_ne : (u : ℝ) * x + (a₂ : ℝ) ≠ 0 := by linarith [harg_ge2 x hx]
    have hlog_ne : Real.log ((u : ℝ) * x + (a₂ : ℝ)) ≠ 0 := (hlog_pos_Icc x hx).ne'
    have hlin : HasDerivAt (fun y : ℝ ↦ (u : ℝ) * y + (a₂ : ℝ)) (u : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (u : ℝ)).add_const (a₂ : ℝ)
    have hlogd : HasDerivAt (fun y : ℝ ↦ Real.log ((u : ℝ) * y + (a₂ : ℝ)))
        ((u : ℝ) / ((u : ℝ) * x + (a₂ : ℝ))) x := hlin.log harg_ne
    have hinv := hlogd.inv hlog_ne
    convert hinv using 1
    dsimp [g']
    field_simp [harg_ne, hlog_ne]
  have hg'_cont : ContinuousOn g' (Set.Icc (A : ℝ) (B : ℝ)) := by
    have hlin : ContinuousOn (fun x : ℝ ↦ (u : ℝ) * x + (a₂ : ℝ)) (Set.Icc (A : ℝ) (B : ℝ)) :=
      (continuousOn_const.mul continuousOn_id).add continuousOn_const
    have hlog : ContinuousOn (fun x : ℝ ↦ Real.log ((u : ℝ) * x + (a₂ : ℝ)))
        (Set.Icc (A : ℝ) (B : ℝ)) :=
      hlin.log fun x hx ↦ by linarith [harg_ge2 x hx]
    refine (continuousOn_const.div (hlin.mul (hlog.pow 2)) fun x hx ↦ ?_).neg
    have h1 : (u : ℝ) * x + (a₂ : ℝ) ≠ 0 := by linarith [harg_ge2 x hx]
    have h2 : Real.log ((u : ℝ) * x + (a₂ : ℝ)) ≠ 0 := (hlog_pos_Icc x hx).ne'
    exact mul_ne_zero h1 (pow_ne_zero 2 h2)
  have hg'_int : IntervalIntegrable g' MeasureTheory.volume (A : ℝ) (B : ℝ) :=
    hg'_cont.intervalIntegrable_of_Icc hAB_R
  have habel := Asymptotics.sum_Ioc_mul_eq_partialSumIoc_mul_sub_integral_of_hasDerivAt
    c hAB_R hg_deriv hg'_int
  have hprefix_M : ∀ M ∈ Finset.Icc A B,
      |∑ m ∈ Finset.Icc 1 M, c (m : ℤ)| ≤ E := by
    intro M hM
    have hpreM := hpre M hM
    have hc1 :
        (∑ m ∈ Finset.Icc 1 M, c₁ (m : ℤ)) =
          ∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦
            (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)]), Λ (u * m + a₂) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      dsimp [c₁]
      simp [hm1]
    have hc2 :
        (∑ m ∈ Finset.Icc 1 M, c₂ (m : ℤ)) =
          ∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)]),
            Λ (u * m + a₂) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      dsimp [c₂]
      simp [hm1]
    have hc_eq : (∑ m ∈ Finset.Icc 1 M, c (m : ℤ)) =
        (∑ m ∈ Finset.Icc 1 M, c₁ (m : ℤ)) - β⁻¹ * ∑ m ∈ Finset.Icc 1 M, c₂ (m : ℤ) := by
      simp only [c, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hc_eq, hc1, hc2]
    convert hpreM
  have hpartial_bd : ∀ x ∈ Set.Icc (A : ℝ) (B : ℝ),
      |Asymptotics.partialSumIoc c (A : ℝ) x| ≤ 2 * E := by
    intro x hx
    rw [Asymptotics.partialSumIoc_apply, Int.floor_natCast]
    have hx_nn : 0 ≤ x := (by linarith : (0 : ℝ) ≤ (A : ℝ)).trans hx.1
    set M : ℕ := ⌊x⌋.toNat
    have hM_cast : (M : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx_nn)
    have hAM : A ≤ M := by
      have h1 : (A : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr hx.1
      rw [← hM_cast] at h1
      exact_mod_cast h1
    have hMB : M ≤ B := by
      have h1 : ⌊x⌋ ≤ (B : ℤ) := (Int.floor_mono hx.2).trans_eq (Int.floor_natCast B)
      rw [← hM_cast] at h1
      exact_mod_cast h1
    rw [← hM_cast, sum_Ioc_int_eq_sum_Icc A M c]
    have hsplit : (∑ m ∈ Finset.Icc (A + 1) M, c (m : ℤ)) =
        (∑ m ∈ Finset.Icc 1 M, c (m : ℤ)) - ∑ m ∈ Finset.Icc 1 A, c (m : ℤ) := by
      have hsub : Finset.Icc 1 A ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right hAM
      have hsdiff : Finset.Icc 1 M \ Finset.Icc 1 A = Finset.Icc (A + 1) M := by
        ext m; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
      rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
    rw [hsplit]
    have h1 := hprefix_M M (Finset.mem_Icc.mpr ⟨hAM, hMB⟩)
    have h2 := hprefix_M A (Finset.mem_Icc.mpr ⟨le_rfl, hAB⟩)
    calc |(∑ m ∈ Finset.Icc 1 M, c (m : ℤ)) - ∑ m ∈ Finset.Icc 1 A, c (m : ℤ)|
        ≤ |∑ m ∈ Finset.Icc 1 M, c (m : ℤ)| + |∑ m ∈ Finset.Icc 1 A, c (m : ℤ)| :=
          abs_sub _ _
      _ ≤ E + E := add_le_add h1 h2
      _ = 2 * E := by ring
  have hg_nn : ∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), 0 ≤ g x := fun x hx ↦ by
    dsimp [g]
    exact inv_nonneg.mpr (hlog_pos_Icc x hx).le
  have hg'_nonpos : ∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), g' x ≤ 0 := fun x hx ↦ by
    dsimp [g']
    have hden_pos : 0 < ((u : ℝ) * x + (a₂ : ℝ)) * (Real.log ((u : ℝ) * x + (a₂ : ℝ))) ^ 2 :=
      mul_pos (by linarith [harg_ge2 x hx]) (pow_pos (hlog_pos_Icc x hx) 2)
    linarith [div_nonneg hu_pos.le hden_pos.le]
  have hB_mem : (B : ℝ) ∈ Set.Icc (A : ℝ) (B : ℝ) := ⟨hAB_R, le_rfl⟩
  have hA_mem : (A : ℝ) ∈ Set.Icc (A : ℝ) (B : ℝ) := ⟨le_rfl, hAB_R⟩
  have hbd_top : |Asymptotics.partialSumIoc c (A : ℝ) (B : ℝ) * g (B : ℝ)| ≤
      2 * E * g (B : ℝ) := by
    rw [abs_mul, abs_of_nonneg (hg_nn (B : ℝ) hB_mem)]
    exact mul_le_mul_of_nonneg_right (hpartial_bd (B : ℝ) hB_mem) (hg_nn (B : ℝ) hB_mem)
  have hint_eq : ∫ x in (A : ℝ)..(B : ℝ), g' x = g (B : ℝ) - g (A : ℝ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hg_deriv x (Set.uIcc_of_le hAB_R ▸ hx)) hg'_int
  have hint_prod_int :
      IntervalIntegrable (fun x ↦ Asymptotics.partialSumIoc c (A : ℝ) x * g' x)
        MeasureTheory.volume (A : ℝ) (B : ℝ) :=
    Asymptotics.intervalIntegrable_partialSumIoc_mul c hAB_R hg'_int
  have hbd_int :
      |∫ x in (A : ℝ)..(B : ℝ), Asymptotics.partialSumIoc c (A : ℝ) x * g' x| ≤
        2 * E * (g (A : ℝ) - g (B : ℝ)) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ x in (A : ℝ)..(B : ℝ), Asymptotics.partialSumIoc c (A : ℝ) x * g' x‖
        ≤ ∫ x in (A : ℝ)..(B : ℝ), ‖Asymptotics.partialSumIoc c (A : ℝ) x * g' x‖ :=
          intervalIntegral.norm_integral_le_integral_norm hAB_R
      _ ≤ ∫ x in (A : ℝ)..(B : ℝ), 2 * E * (-g' x) := by
          refine intervalIntegral.integral_mono_on hAB_R hint_prod_int.norm
            (hg'_int.neg.const_mul (2 * E)) fun x hx ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (hg'_nonpos x hx)]
          exact mul_le_mul_of_nonneg_right (hpartial_bd x hx) (neg_nonneg.mpr (hg'_nonpos x hx))
      _ = 2 * E * (-(∫ x in (A : ℝ)..(B : ℝ), g' x)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]
      _ = 2 * E * (g (A : ℝ) - g (B : ℝ)) := by rw [hint_eq]; ring
  have hgA_le : g (A : ℝ) ≤ (Real.log 2)⁻¹ := by
    dsimp [g]
    have hlogA : Real.log 2 ≤ Real.log ((u : ℝ) * (A : ℝ) + (a₂ : ℝ)) :=
      Real.log_le_log zero_lt_two (harg_ge2 (A : ℝ) hA_mem)
    exact inv_anti₀ hlog2_pos hlogA
  have hLHS_rew :
      (∑ m ∈ Finset.Ioc (⌊(A : ℝ)⌋) (⌊(B : ℝ)⌋), c m * g (m : ℝ)) =
        (∑ m ∈ (by classical exact (Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
              (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)])),
            Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹) -
          β⁻¹ * (∑ m ∈ (Finset.Icc (A + 1) B).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)]),
            Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹) := by
    rw [Int.floor_natCast, Int.floor_natCast, sum_Ioc_int_eq_sum_Icc A B (fun m ↦ c m * g (m : ℝ))]
    have hsplit_c :
        (∑ m ∈ Finset.Icc (A + 1) B, c (m : ℤ) * g ((m : ℤ) : ℝ)) =
          (∑ m ∈ Finset.Icc (A + 1) B, c₁ (m : ℤ) * g (m : ℝ)) -
            β⁻¹ * (∑ m ∈ Finset.Icc (A + 1) B, c₂ (m : ℤ) * g (m : ℝ)) := by
      simp only [c, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, Int.cast_natCast]
    rw [hsplit_c]
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega)
      by_cases hmod : (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)]
      · simp only [c₁, g, hm1, hmod, and_self, ↓reduceIte, Int.toNat_natCast]
      · simp only [c₁, g, hm1, hmod, and_false, ↓reduceIte, zero_mul]
    · rw [Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega)
      by_cases hmod : (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)]
      · simp only [c₂, g, hm1, hmod, and_self, ↓reduceIte, Int.toNat_natCast]
      · simp only [c₂, g, hm1, hmod, and_false, ↓reduceIte, zero_mul]
  rw [← hLHS_rew, habel]
  calc |Asymptotics.partialSumIoc c (A : ℝ) (B : ℝ) * g (B : ℝ) -
          ∫ x in (A : ℝ)..(B : ℝ), Asymptotics.partialSumIoc c (A : ℝ) x * g' x|
      ≤ |Asymptotics.partialSumIoc c (A : ℝ) (B : ℝ) * g (B : ℝ)| +
          |∫ x in (A : ℝ)..(B : ℝ), Asymptotics.partialSumIoc c (A : ℝ) x * g' x| :=
        abs_sub _ _
    _ ≤ 2 * E * g (B : ℝ) + 2 * E * (g (A : ℝ) - g (B : ℝ)) := add_le_add hbd_top hbd_int
    _ = 2 * E * g (A : ℝ) := by ring
    _ ≤ 2 * E * (Real.log 2)⁻¹ := mul_le_mul_of_nonneg_left hgA_le (by positivity)
    _ = 2 * (Real.log 2)⁻¹ * E := by ring

/-! ### 3. Core Transfer Estimate and Public Dyadic Prime-Count Theorems -/

private lemma hpp_card_bound_aux {X κ₂ : ℝ} {u A B a₂ : ℕ}
    (hX : 2 ≤ X) (hκ₂_le_100 : κ₂ ≤ 1 / 100)
    (hu : 1 ≤ u) (hu_le : (u : ℝ) ≤ X ^ κ₂) (ha₂_le_u : a₂ ≤ u)
    (hA_ge2 : 2 ≤ A) (hAB : A ≤ B) (hB_hi : (B : ℝ) + 1 ≤ (5 / 2 : ℝ) * X + 1) :
    (((Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
      IsPrimePow (u * m + a₂) ∧ ¬ (u * m + a₂).Prime)).card : ℝ) ≤
      (36 * (Real.log 4 + 2) / Real.log 2) * X ^ (1 - κ₂) := by
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4_pos : 0 ≤ Real.log 4 + 2 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hcard_le := card_filter_isPrimePow_not_prime_le (A := A) (B := B) (a₂ := a₂) hu
  let L : ℕ := u * B + a₂
  have hL_ne : L ≠ 0 := by dsimp [L]; nlinarith
  have hL_le : (L : ℝ) ≤ 4 * X ^ (1 + κ₂) := by
    dsimp [L]
    push_cast
    have hB_le_52 : (B : ℝ) ≤ (5 / 2 : ℝ) * X := by linarith
    have ha₂_le_uR : (a₂ : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr ha₂_le_u
    have hXκ₂_le : X ^ κ₂ ≤ X ^ (1 + κ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h1 : (u : ℝ) * (B : ℝ) ≤ X ^ κ₂ * ((5 / 2 : ℝ) * X) :=
      mul_le_mul hu_le hB_le_52 (Nat.cast_nonneg B) (by positivity)
    have hmul_eq : X ^ κ₂ * X = X ^ (1 + κ₂) := by
      rw [mul_comm]; nth_rw 1 [← Real.rpow_one X]; rw [← Real.rpow_add hX_pos]
    linarith
  have hsqrt_le : (Nat.sqrt L : ℝ) ≤ 2 * X ^ ((1 + κ₂) / 2) := by
    have hsq : ((Nat.sqrt L : ℝ)) ^ 2 ≤ (L : ℝ) := by
      have : Nat.sqrt L * Nat.sqrt L ≤ L := Nat.sqrt_le L
      exact_mod_cast (by nlinarith : (Nat.sqrt L) ^ 2 ≤ L)
    have h1 : (Nat.sqrt L : ℝ) ≤ Real.sqrt (L : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg _)]; exact Real.sqrt_le_sqrt hsq
    have h2 : Real.sqrt (L : ℝ) ≤ Real.sqrt (4 * X ^ (1 + κ₂)) := Real.sqrt_le_sqrt hL_le
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h3 : Real.sqrt (4 * X ^ (1 + κ₂)) = 2 * X ^ ((1 + κ₂) / 2) := by
      rw [Real.sqrt_mul (by norm_num), hsqrt4, Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
      congr 2; ring
    exact h1.trans (h2.trans_eq h3)
  have hlog_nat_le : (Nat.log 2 L : ℝ) ≤ ((18 * (Real.log 4 + 2)) / Real.log 2) *
      X ^ (1 / 8 : ℝ) := by
    have hpow : ((2 : ℕ) ^ Nat.log 2 L : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hL_ne
    have hlog_pow : (Nat.log 2 L : ℝ) * Real.log 2 ≤ Real.log (L : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at h
    have hlogL_le : Real.log (L : ℝ) ≤ (Real.log 4 + 2) * (1 + Real.log X) := by
      have h := Real.log_le_log (by positivity) hL_le
      have hX_pow_pos : 0 < X ^ (1 + κ₂) := Real.rpow_pos_of_pos hX_pos _
      rw [Real.log_mul (by norm_num) hX_pow_pos.ne', Real.log_rpow hX_pos] at h
      have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX1
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith
    have h1log_le : 1 + Real.log X ≤ 9 * X ^ (1 / 8 : ℝ) := by
      have h := one_add_log_le_rpow hX1 (by norm_num : (0 : ℝ) < 1 / 8)
      have hc : (1 : ℝ) + 1 / (1 / 8 : ℝ) = 9 := by norm_num
      rwa [hc] at h
    have hlogL_pow : Real.log (L : ℝ) ≤ 9 * (Real.log 4 + 2) * X ^ (1 / 8 : ℝ) := by
      calc Real.log (L : ℝ) ≤ (Real.log 4 + 2) * (1 + Real.log X) := hlogL_le
        _ ≤ (Real.log 4 + 2) * (9 * X ^ (1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1log_le hlog4_pos
        _ = 9 * (Real.log 4 + 2) * X ^ (1 / 8 : ℝ) := by ring
    rw [← le_div_iff₀ hlog2_pos] at hlog_pow
    have hdiv_le : Real.log (L : ℝ) / Real.log 2 ≤
        (9 * (Real.log 4 + 2) * X ^ (1 / 8 : ℝ)) / Real.log 2 :=
      div_le_div_of_nonneg_right hlogL_pow hlog2_pos.le
    have h2_le : (9 * (Real.log 4 + 2) * X ^ (1 / 8 : ℝ)) / Real.log 2 ≤
        ((18 * (Real.log 4 + 2)) / Real.log 2) * X ^ (1 / 8 : ℝ) := by
      have hnn : 0 ≤ ((Real.log 4 + 2) / Real.log 2) * X ^ (1 / 8 : ℝ) := by positivity
      calc (9 * (Real.log 4 + 2) * X ^ (1 / 8 : ℝ)) / Real.log 2
          = 9 * (((Real.log 4 + 2) / Real.log 2) * X ^ (1 / 8 : ℝ)) := by ring
        _ ≤ 18 * (((Real.log 4 + 2) / Real.log 2) * X ^ (1 / 8 : ℝ)) := by linarith
        _ = ((18 * (Real.log 4 + 2)) / Real.log 2) * X ^ (1 / 8 : ℝ) := by ring
    exact hlog_pow.trans (hdiv_le.trans h2_le)
  have hX_exp_le : X ^ ((1 + κ₂) / 2) * X ^ (1 / 8 : ℝ) ≤ X ^ (1 - κ₂) := by
    rw [← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  calc (((Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
          IsPrimePow (u * m + a₂) ∧ ¬ (u * m + a₂).Prime)).card : ℝ)
      ≤ (Nat.sqrt L : ℝ) * (Nat.log 2 L : ℝ) := hcard_le
    _ ≤ (2 * X ^ ((1 + κ₂) / 2)) *
          (((18 * (Real.log 4 + 2)) / Real.log 2) * X ^ (1 / 8 : ℝ)) :=
        mul_le_mul hsqrt_le hlog_nat_le (Nat.cast_nonneg _) (by positivity)
    _ = (36 * (Real.log 4 + 2) / Real.log 2) * (X ^ ((1 + κ₂) / 2) * X ^ (1 / 8 : ℝ)) := by ring
    _ ≤ (36 * (Real.log 4 + 2) / Real.log 2) * X ^ (1 - κ₂) :=
        mul_le_mul_of_nonneg_left hX_exp_le (by positivity)

private lemma combine_prime_transfer_aux
    {β γ₀ X κ₂ C_pre C_pp : ℝ} {A B u q a₂ : ℕ} {a₁ : ℤ}
    (hβ1 : 1 < β) (hX1 : 1 ≤ X)
    (hA_ge2 : 2 ≤ A) (hAB : A ≤ B) (hu : 1 ≤ u) (hC_pre_nn : 0 ≤ C_pre)
    (hpre_M : ∀ M ∈ Finset.Icc A B,
      |(∑ m ∈ (by classical exact (Finset.Icc 1 M).filter (fun m : ℕ ↦
            (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)])),
          Λ (u * m + a₂)) -
        β⁻¹ * (∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)]),
          Λ (u * m + a₂))| ≤ C_pre * X ^ (1 - κ₂))
    (hpp_bd : (((Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
        IsPrimePow (u * m + a₂) ∧ ¬ (u * m + a₂).Prime)).card : ℝ) ≤ C_pp * X ^ (1 - κ₂)) :
    |(((by classical exact (Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
        (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)] ∧
          (u * m + a₂).Prime) : Finset ℕ).card : ℝ) -
      β⁻¹ * (((Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
        (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)] ∧ (u * m + a₂).Prime)).card : ℝ))| ≤
      (2 * (Real.log 2)⁻¹ * C_pre + 2 * C_pp) * X ^ (1 - κ₂) := by
  classical
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  have hX_pow_nn : 0 ≤ X ^ (1 - κ₂) := Real.rpow_nonneg (zero_le_one.trans hX1) _
  have habel_bd := abel_summation_shiftedSet_sub_le (mul_nonneg hC_pre_nn hX_pow_nn)
    hA_ge2 hAB hu a₁ hpre_M
  let F₁ : Finset ℕ := (Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
    (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)])
  let F₂ : Finset ℕ := (Finset.Icc (A + 1) B).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)])
  have hpp₁ := abs_sum_vonMangoldt_mul_inv_log_sub_card_le (a₂ := a₂) hA_ge2 hu F₁
    (fun m hm ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)
    (fun m hm ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2)
  have hpp₂ := abs_sum_vonMangoldt_mul_inv_log_sub_card_le (a₂ := a₂) hA_ge2 hu F₂
    (fun m hm ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)
    (fun m hm ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2)
  let C₁_set : Finset ℕ := (Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
    (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)] ∧ (u * m + a₂).Prime)
  let C₂_set : Finset ℕ := (Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
    (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)] ∧ (u * m + a₂).Prime)
  have hF₁_filt : F₁.filter (fun m : ℕ ↦ (u * m + a₂).Prime) = C₁_set := by
    ext m; simp only [F₁, C₁_set, Finset.mem_filter]; tauto
  have hF₂_filt : F₂.filter (fun m : ℕ ↦ (u * m + a₂).Prime) = C₂_set := by
    ext m; simp only [F₂, C₂_set, Finset.mem_filter]; tauto
  rw [hF₁_filt] at hpp₁
  rw [hF₂_filt] at hpp₂
  let S₁_log : ℝ := ∑ m ∈ F₁, Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹
  let S₂_log : ℝ := ∑ m ∈ F₂, Λ (u * m + a₂) * (Real.log ((u : ℝ) * (m : ℝ) + (a₂ : ℝ)))⁻¹
  have habel_bd' : |S₁_log - β⁻¹ * S₂_log| ≤ 2 * (Real.log 2)⁻¹ * (C_pre * X ^ (1 - κ₂)) := by
    convert habel_bd using 4
  have hinv_le1 : β⁻¹ ≤ 1 := (inv_le_one₀ hβ_pos).mpr hβ1.le
  have hpp₂_scaled : |β⁻¹ * (S₂_log - (C₂_set.card : ℝ))| ≤ C_pp * X ^ (1 - κ₂) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hβ_pos)]
    calc β⁻¹ * |S₂_log - (C₂_set.card : ℝ)|
        ≤ 1 * (C_pp * X ^ (1 - κ₂)) :=
          mul_le_mul hinv_le1 (hpp₂.trans hpp_bd) (abs_nonneg _) zero_le_one
      _ = C_pp * X ^ (1 - κ₂) := one_mul _
  have hid : (C₁_set.card : ℝ) - β⁻¹ * (C₂_set.card : ℝ) =
      (S₁_log - β⁻¹ * S₂_log) - (S₁_log - (C₁_set.card : ℝ)) +
        β⁻¹ * (S₂_log - (C₂_set.card : ℝ)) := by
    ring
  have h1 : |(C₁_set.card : ℝ) - β⁻¹ * (C₂_set.card : ℝ)| ≤
      |S₁_log - β⁻¹ * S₂_log| + |S₁_log - (C₁_set.card : ℝ)| +
        |β⁻¹ * (S₂_log - (C₂_set.card : ℝ))| := by
    rw [hid]
    calc |(S₁_log - β⁻¹ * S₂_log) - (S₁_log - (C₁_set.card : ℝ)) +
            β⁻¹ * (S₂_log - (C₂_set.card : ℝ))|
        ≤ |(S₁_log - β⁻¹ * S₂_log) - (S₁_log - (C₁_set.card : ℝ))| +
            |β⁻¹ * (S₂_log - (C₂_set.card : ℝ))| := abs_add_le _ _
      _ ≤ (|S₁_log - β⁻¹ * S₂_log| + |S₁_log - (C₁_set.card : ℝ)|) +
            |β⁻¹ * (S₂_log - (C₂_set.card : ℝ))| := add_le_add (abs_sub _ _) le_rfl
  convert
    (calc |(C₁_set.card : ℝ) - β⁻¹ * (C₂_set.card : ℝ)|
        ≤ |S₁_log - β⁻¹ * S₂_log| + |S₁_log - (C₁_set.card : ℝ)| +
            |β⁻¹ * (S₂_log - (C₂_set.card : ℝ))| := h1
      _ ≤ 2 * (Real.log 2)⁻¹ * (C_pre * X ^ (1 - κ₂)) +
            C_pp * X ^ (1 - κ₂) + C_pp * X ^ (1 - κ₂) :=
          add_le_add (add_le_add habel_bd' (hpp₁.trans hpp_bd)) hpp₂_scaled
      _ = (2 * (Real.log 2)⁻¹ * C_pre + 2 * C_pp) * X ^ (1 - κ₂) := by ring)
    using 4

private lemma abs_linearFormPrimeModCount_shiftedSet_sub_le_core
    {β t G : ℝ} (hβ1 : 1 < β) (ht : Real.IsIrrationalOfType β t) (hG : 0 ≤ G) :
    ∃ κ₂ : ℝ, 0 < κ₂ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, |γ| ≤ G →
        ∀ X : ℝ, 2 ≤ X →
          ∀ (u q : ℕ) (v a : ℤ),
            1 ≤ u → (u : ℝ) ≤ X ^ κ₂ →
            1 ≤ q → (q : ℝ) ≤ X ^ κ₂ →
            |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v (shiftedSet β γ) X q a : ℝ) -
              β⁻¹ * (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a : ℝ)| ≤
              C * X ^ (1 - κ₂) + C * (((v / (u : ℤ)).natAbs : ℝ) + 1) := by
  classical
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  obtain ⟨κ₁, hκ₁_pos, C₁, hC₁_pos, hUnif⟩ :=
    exists_kappa_sum_shiftedSeq_modEq_vonMangoldt_sub_le_uniform hβ_pos ht
  set κ₂ : ℝ := min (κ₁ / 2) (1 / 100)
  have hκ₂_pos : 0 < κ₂ := lt_min (by positivity) (by norm_num)
  have hκ₂_le_half : κ₂ ≤ κ₁ / 2 := min_le_left _ _
  have hκ₂_le_100 : κ₂ ≤ 1 / 100 := min_le_right _ _
  have h1κ₂_pos : 0 < 1 - κ₂ := by linarith
  have hκ₂_le_κ₁ : κ₂ ≤ κ₁ := hκ₂_le_half.trans (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_pre : ℝ := 4 * C₁ + 3 * (1 + β⁻¹) * (2 + Real.log 5)
  have hC_pre_pos : 0 < C_pre := by
    have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    dsimp [C_pre]
    positivity
  set C_pp : ℝ := 36 * (Real.log 4 + 2) / Real.log 2
  have hC_pp_pos : 0 < C_pp := by
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    dsimp [C_pp]
    positivity
  set C_small : ℝ := max (64 * β ^ 2 + 2 * G + 2 * β + 17) 2
  set C_large : ℝ := 2 * (Real.log 2)⁻¹ * C_pre + 2 * C_pp
  set C : ℝ := max C_small C_large
  have hC_pos : 0 < C := by
    have h1 : 2 ≤ C_small := le_max_right _ _
    exact lt_of_lt_of_le (by norm_num) (h1.trans (le_max_left _ _))
  refine ⟨κ₂, hκ₂_pos, C, hC_pos, fun γ hγG X hX u q v a hu hu_le hq hq_le ↦ ?_⟩
  set k₀ : ℤ := v / (u : ℤ)
  set a₂ : ℕ := (v % (u : ℤ)).toNat
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hX_pow_ge1 : 1 ≤ X ^ (1 - κ₂) := Real.one_le_rpow hX1 h1κ₂_pos.le
  set X_cut : ℝ := max (64 * β ^ 2) (2 * (G + (k₀.natAbs : ℝ) + β + 8))
  rcases lt_or_ge X X_cut with hX_small | hX_large
  · have hLHS_le :
        (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v (shiftedSet β γ) X q a : ℝ) ≤
          X + 1 := by
      have h1 : Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v (shiftedSet β γ) X q a ≤
          Int.dyadicCount (shiftedSet β γ) X :=
        Int.linearFormPrimeModCount_le_dyadicModCount _ _ _ _ _ _ _ |>.trans
          (Int.dyadicModCount_le_dyadicCount _ _ _ _)
      have h2 : Int.dyadicCount (shiftedSet β γ) X ≤ Int.dyadicCount Set.univ X := by
        rw [Int.dyadicCount_def, Int.dyadicCount_def]
        exact Finset.card_le_card fun n hn ↦ by
          rw [Int.mem_dyadicFinset_iff] at hn ⊢
          exact ⟨hn.1, hn.2.1, Set.mem_univ _⟩
      exact (Nat.cast_le.mpr (h1.trans h2)).trans (Int.dyadicCount_univ_le_add_one hX_pos.le)
    have hRHS_le :
        β⁻¹ * (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a : ℝ) ≤
          X + 1 := by
      have h1 : Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a ≤
          Int.dyadicCount Set.univ X :=
        Int.linearFormPrimeModCount_le_dyadicModCount _ _ _ _ _ _ _ |>.trans
          (Int.dyadicModCount_le_dyadicCount _ _ _ _)
      have h2 : (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a : ℝ) ≤
          X + 1 := (Nat.cast_le.mpr h1).trans (Int.dyadicCount_univ_le_add_one hX_pos.le)
      have hinv_le1 : β⁻¹ ≤ 1 := (inv_le_one₀ hβ_pos).mpr hβ1.le
      calc β⁻¹ * (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a : ℝ)
          ≤ 1 * (X + 1) := mul_le_mul hinv_le1 h2 (Nat.cast_nonneg _) zero_le_one
        _ = X + 1 := one_mul _
    have hX1_le : X + 1 ≤ C_small * X ^ (1 - κ₂) + C_small * ((k₀.natAbs : ℝ) + 1) := by
      have hX_bd : X ≤ 64 * β ^ 2 + 2 * (G + (k₀.natAbs : ℝ) + β + 8) :=
        hX_small.le.trans (max_le (le_add_of_nonneg_right (by positivity))
          (le_add_of_nonneg_left (by positivity)))
      have hc1 : 64 * β ^ 2 + 2 * G + 2 * β + 17 ≤ C_small := le_max_left _ _
      have hc2 : 2 ≤ C_small := le_max_right _ _
      have h1 : 64 * β ^ 2 + 2 * G + 2 * β + 17 ≤ C_small * X ^ (1 - κ₂) :=
        hc1.trans (le_mul_of_one_le_right (by positivity) hX_pow_ge1)
      have h2 : 2 * (k₀.natAbs : ℝ) ≤ C_small * ((k₀.natAbs : ℝ) + 1) := by
        have hk_nn : (0 : ℝ) ≤ (k₀.natAbs : ℝ) := Nat.cast_nonneg _
        calc 2 * (k₀.natAbs : ℝ) ≤ C_small * (k₀.natAbs : ℝ) :=
              mul_le_mul_of_nonneg_right hc2 hk_nn
          _ ≤ C_small * ((k₀.natAbs : ℝ) + 1) := by linarith [hc2]
      linarith
    have habs :
        |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v (shiftedSet β γ) X q a : ℝ) -
          β⁻¹ * (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a : ℝ)| ≤
          X + 1 := by
      have hnn1 : (0 : ℝ) ≤
          Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v (shiftedSet β γ) X q a :=
        Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤
          β⁻¹ * (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a : ℝ) :=
        mul_nonneg (inv_nonneg.mpr hβ_pos.le) (Nat.cast_nonneg _)
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hC_small_le : C_small ≤ C := le_max_left _ _
    calc |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v (shiftedSet β γ) X q a : ℝ) -
            β⁻¹ * (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a : ℝ)|
        ≤ X + 1 := habs
      _ ≤ C_small * X ^ (1 - κ₂) + C_small * ((k₀.natAbs : ℝ) + 1) := hX1_le
      _ ≤ C * X ^ (1 - κ₂) + C * ((k₀.natAbs : ℝ) + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right hC_small_le (by positivity))
            (mul_le_mul_of_nonneg_right hC_small_le (by positivity))
  · have hX_beta : 64 * β ^ 2 ≤ X := (le_max_left _ _).trans hX_large
    have hX_shift : 2 * (G + (k₀.natAbs : ℝ) + β + 8) ≤ X := (le_max_right _ _).trans hX_large
    have huz_pos : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
    have ha₂_lt_u : a₂ < u := by
      dsimp [a₂]
      have hnn : 0 ≤ v % (u : ℤ) := Int.emod_nonneg v huz_pos.ne'
      have hlt : v % (u : ℤ) < (u : ℤ) := Int.emod_lt_of_pos v huz_pos
      omega
    have ha₂_le_u : a₂ ≤ u := ha₂_lt_u.le
    have hv_decomp : v = (u : ℤ) * k₀ + (a₂ : ℤ) := by
      have hnn : 0 ≤ v % (u : ℤ) := Int.emod_nonneg v huz_pos.ne'
      have hcast : ((a₂ : ℕ) : ℤ) = v % (u : ℤ) := Int.toNat_of_nonneg hnn
      rw [hcast]
      exact (Int.mul_ediv_add_emod v (u : ℤ)).symm
    set γ₀ : ℝ := shiftRem β γ (-k₀)
    have hγ₀_nn : 0 ≤ γ₀ := shiftRem_nonneg hβ_pos γ (-k₀)
    have hγ₀_lt : γ₀ < β := shiftRem_lt hβ_pos γ (-k₀)
    set a₁ : ℤ := a + k₀
    have hk₀_abs : -(k₀.natAbs : ℝ) ≤ (k₀ : ℝ) ∧ (k₀ : ℝ) ≤ (k₀.natAbs : ℝ) := by
      have hnn : (0 : ℝ) ≤ (k₀.natAbs : ℝ) := Nat.cast_nonneg _
      rcases Int.natAbs_eq k₀ with h | h
      · have hR : (k₀ : ℝ) = ((k₀.natAbs : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) h
        simp only [Int.cast_natCast] at hR
        exact ⟨by linarith, by linarith⟩
      · have hR : (k₀ : ℝ) = -((k₀.natAbs : ℤ) : ℝ) := by
          have := congrArg (Int.cast : ℤ → ℝ) h
          simpa [Int.cast_neg] using this
        simp only [Int.cast_natCast] at hR
        exact ⟨by linarith, by linarith⟩
    have hγ_abs : -G ≤ γ ∧ γ ≤ G := abs_le.mp hγG
    have hX_ge_64 : 64 ≤ X := by nlinarith [hβ1]
    set M₁ : ℝ := X + (k₀ : ℝ)
    set M₂ : ℝ := 2 * X + (k₀ : ℝ)
    have hM₁_lo : X / 2 + G + β + 8 ≤ M₁ := by dsimp [M₁]; linarith
    have hM₁_ge_half : X / 2 ≤ M₁ := by linarith
    have hM₂_hi : M₂ ≤ (5 / 2 : ℝ) * X := by dsimp [M₂]; linarith
    set I₁ : ℤ := ⌈M₁⌉
    set I₂ : ℤ := ⌈M₂⌉
    have hI₁_lo : X / 2 + β + 8 ≤ (I₁ : ℝ) := by
      have hceil : M₁ ≤ (I₁ : ℝ) := Int.le_ceil M₁
      linarith
    have hI₁_ge2 : (3 : ℤ) ≤ I₁ := by
      have h : (3 : ℝ) ≤ (I₁ : ℝ) := by linarith
      exact_mod_cast h
    have hI₂_ge : I₁ + 2 ≤ I₂ := by
      have h1 : (I₁ : ℝ) < M₁ + 1 := Int.ceil_lt_add_one M₁
      have h2 : M₂ ≤ (I₂ : ℝ) := Int.le_ceil M₂
      have h3 : (I₁ : ℝ) + 2 ≤ (I₂ : ℝ) := by dsimp [M₁, M₂] at h1 h2; linarith
      exact_mod_cast h3
    set A : ℕ := I₁.toNat - 1
    set B : ℕ := I₂.toNat - 1
    have hA_cast : (A : ℤ) = I₁ - 1 := by omega
    have hB_cast : (B : ℤ) = I₂ - 1 := by omega
    have hA_ge2 : 2 ≤ A := by omega
    have hAB : A ≤ B := by omega
    have hA_lo : X / 4 ≤ (A : ℝ) := by
      have h1 : (A : ℝ) = (I₁ : ℝ) - 1 := by exact_mod_cast hA_cast
      linarith
    have hA_3beta : 3 * β ≤ (A : ℝ) := by
      have h1 : (A : ℝ) = (I₁ : ℝ) - 1 := by exact_mod_cast hA_cast
      have h3 : 32 * β ^ 2 ≤ X / 2 := by linarith
      have h4 : 3 * β ≤ 32 * β ^ 2 := by nlinarith [hβ1]
      linarith
    have hB_hi : (B : ℝ) + 1 ≤ (5 / 2 : ℝ) * X + 1 := by
      have h1 : (B : ℝ) + 1 = (I₂ : ℝ) := by exact_mod_cast (by omega : (B : ℤ) + 1 = I₂)
      have h2 : (I₂ : ℝ) < M₂ + 1 := Int.ceil_lt_add_one M₂
      linarith
    have hB_3X : (B : ℝ) + 1 ≤ 3 * X := by linarith
    have hsqrt_X_le : 8 * β ≤ Real.sqrt X := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * β)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hX_sqrt_div : Real.sqrt X ≤ X / (8 * β) := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.sqrt X * (8 * β) ≤ Real.sqrt X * Real.sqrt X :=
            mul_le_mul_of_nonneg_left hsqrt_X_le (Real.sqrt_nonneg _)
        _ = X := Real.mul_self_sqrt hX_pos.le
    have hN_lo : X ^ (1 / 2 : ℝ) ≤ ((A : ℝ) + 1 - γ₀) / β := by
      rw [Real.sqrt_eq_rpow] at hX_sqrt_div
      refine hX_sqrt_div.trans ?_
      rw [div_le_div_iff₀ (by positivity) hβ_pos]
      have hA1 : (A : ℝ) + 1 = (I₁ : ℝ) := by exact_mod_cast (by omega : (A : ℤ) + 1 = I₁)
      have h1 : X / 4 ≤ (A : ℝ) + 1 - γ₀ := by linarith
      calc X * β = (4 * β) * (X / 4) := by ring
        _ ≤ (8 * β) * ((A : ℝ) + 1 - γ₀) :=
            mul_le_mul (by linarith) h1 (by positivity) (by positivity)
        _ = ((A : ℝ) + 1 - γ₀) * (8 * β) := by ring
    have hN_hi : ((B : ℝ) + 1 - γ₀) / β ≤ 4 * X := by
      rw [div_le_iff₀ hβ_pos]
      have h1 : (B : ℝ) + 1 - γ₀ ≤ 3 * X := by linarith
      have h2 : 3 * X ≤ 4 * X * β := by
        calc 3 * X ≤ 4 * X * 1 := by linarith
          _ ≤ 4 * X * β := mul_le_mul_of_nonneg_left hβ1.le (by positivity)
      linarith
    have hcard_beatty :
        (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v (shiftedSet β γ) X q a : ℝ) =
          (((Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
              (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)] ∧
                (u * m + a₂).Prime)).card : ℝ) := by
      rw [Int.linearFormPrimeModCount_def]
      congr 1
      refine Finset.card_bij (fun n _ ↦ (n + k₀).toNat) ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn_dyad, hn_mod, p, hp_prime, hp_eq⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn_lo, hn_hi, hn_shift⟩ := Int.mem_dyadicFinset_iff.mp hn_dyad
        have hnk_lo : M₁ ≤ ((n + k₀ : ℤ) : ℝ) := by push_cast; dsimp [M₁]; linarith
        have hnk_hi : ((n + k₀ : ℤ) : ℝ) < M₂ := by push_cast; dsimp [M₂]; linarith
        have hnk_nn : 0 ≤ n + k₀ := by
          have : (0 : ℝ) < ((n + k₀ : ℤ) : ℝ) := by linarith
          exact_mod_cast this.le
        have hnk_cast : (((n + k₀).toNat : ℕ) : ℤ) = n + k₀ := Int.toNat_of_nonneg hnk_nn
        have hIcc : (n + k₀).toNat ∈ Finset.Icc (A + 1) B := by
          have hI₁_le : I₁ ≤ n + k₀ := Int.ceil_le.mpr hnk_lo
          have hI₂_lt : n + k₀ < I₂ := Int.lt_ceil.mpr hnk_hi
          rw [Finset.mem_Icc]
          omega
        have hm1 : γ - ((-k₀ : ℤ) : ℝ) < ((n + k₀ : ℤ) : ℝ) := by
          push_cast
          linarith
        have hm2 : β ≤ ((n + k₀ : ℤ) : ℝ) := by
          have h1 : 3 * β ≤ (A : ℝ) := hA_3beta
          have h2 : M₁ ≤ ((n + k₀ : ℤ) : ℝ) := hnk_lo
          linarith
        have hshift_m : (((n + k₀).toNat : ℕ) : ℤ) ∈ shiftedSet β γ₀ := by
          rw [hnk_cast]
          have hred := add_mem_shiftedSet_iff hβ_pos γ (-k₀) (n + k₀) hm1 hm2
          have hn_add : n + k₀ + -k₀ = n := by ring
          rw [hn_add] at hred
          exact hred.mp hn_shift
        have hmod_m : (((n + k₀).toNat : ℕ) : ℤ) ≡ a₁ [ZMOD (q : ℤ)] := by
          rw [hnk_cast]
          exact hn_mod.add_right k₀
        have hp_lin : ((u * (n + k₀).toNat + a₂ : ℕ) : ℤ) = (p : ℤ) := by
          push_cast
          rw [hnk_cast, ← hp_eq, hv_decomp]
          ring
        have hp_eq_nat : u * (n + k₀).toNat + a₂ = p := by exact_mod_cast hp_lin
        have hp_mem : p ∈ ({p : ℕ | p.Prime} : Set ℕ) := hp_prime
        rw [Set.mem_ofPred_eq] at hp_mem
        exact Finset.mem_filter.mpr ⟨hIcc, hshift_m, hmod_m, hp_eq_nat ▸ hp_mem⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        have hn₁_nn : 0 ≤ n₁ + k₀ := by
          have h := (Int.mem_dyadicFinset_iff.mp (Finset.mem_filter.mp hn₁).1).1
          have : (0 : ℝ) < ((n₁ + k₀ : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this.le
        have hn₂_nn : 0 ≤ n₂ + k₀ := by
          have h := (Int.mem_dyadicFinset_iff.mp (Finset.mem_filter.mp hn₂).1).1
          have : (0 : ℝ) < ((n₂ + k₀ : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this.le
        have heqZ : (((n₁ + k₀).toNat : ℕ) : ℤ) = (((n₂ + k₀).toNat : ℕ) : ℤ) := by
          exact_mod_cast heq
        rw [Int.toNat_of_nonneg hn₁_nn, Int.toNat_of_nonneg hn₂_nn] at heqZ
        omega
      · intro m hm
        obtain ⟨hm_Icc, hm_shift, hm_mod, hm_prime⟩ := Finset.mem_filter.mp hm
        rw [Finset.mem_Icc] at hm_Icc
        have hI₁_le : I₁ ≤ (m : ℤ) := by omega
        have hI₂_lt : (m : ℤ) < I₂ := by omega
        have hm_lo : M₁ ≤ (m : ℝ) := (Int.ceil_le.mp hI₁_le)
        have hm_hi : (m : ℝ) < M₂ := (Int.lt_ceil.mp hI₂_lt)
        set n : ℤ := (m : ℤ) - k₀
        have hn_lo : X ≤ (n : ℝ) := by dsimp [n]; push_cast; dsimp [M₁] at hm_lo; linarith
        have hn_hi : (n : ℝ) < 2 * X := by dsimp [n]; push_cast; dsimp [M₂] at hm_hi; linarith
        have hm1 : γ - ((-k₀ : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
        have hm2 : β ≤ (m : ℝ) := by linarith
        have hn_shift : n ∈ shiftedSet β γ := by
          have hred := add_mem_shiftedSet_iff hβ_pos γ (-k₀) (m : ℤ) hm1 hm2
          have heq : (m : ℤ) + -k₀ = n := by dsimp [n]; ring
          rw [heq] at hred
          exact hred.mpr hm_shift
        have hn_mod : n ≡ a [ZMOD (q : ℤ)] := by
          have hsub := hm_mod.sub_right k₀
          simpa [n, a₁] using hsub
        have hn_prime : ∃ p ∈ ({p : ℕ | p.Prime} : Set ℕ), (u : ℤ) * n + v = (p : ℤ) := by
          refine ⟨u * m + a₂, hm_prime, ?_⟩
          dsimp [n]
          rw [hv_decomp]
          ring
        refine ⟨n, Finset.mem_filter.mpr
          ⟨Int.mem_dyadicFinset_iff.mpr ⟨hn_lo, hn_hi, hn_shift⟩, hn_mod, hn_prime⟩, ?_⟩
        have heq : n + k₀ = (m : ℤ) := by dsimp [n]; ring
        rw [heq, Int.toNat_natCast]
    have hcard_univ :
        (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a : ℝ) =
          (((Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)] ∧ (u * m + a₂).Prime)).card : ℝ) := by
      rw [Int.linearFormPrimeModCount_def]
      congr 1
      refine Finset.card_bij (fun n _ ↦ (n + k₀).toNat) ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn_dyad, hn_mod, p, hp_prime, hp_eq⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn_lo, hn_hi, _⟩ := Int.mem_dyadicFinset_iff.mp hn_dyad
        have hnk_lo : M₁ ≤ ((n + k₀ : ℤ) : ℝ) := by push_cast; dsimp [M₁]; linarith
        have hnk_hi : ((n + k₀ : ℤ) : ℝ) < M₂ := by push_cast; dsimp [M₂]; linarith
        have hnk_nn : 0 ≤ n + k₀ := by
          have : (0 : ℝ) < ((n + k₀ : ℤ) : ℝ) := by linarith
          exact_mod_cast this.le
        have hnk_cast : (((n + k₀).toNat : ℕ) : ℤ) = n + k₀ := Int.toNat_of_nonneg hnk_nn
        have hIcc : (n + k₀).toNat ∈ Finset.Icc (A + 1) B := by
          have hI₁_le : I₁ ≤ n + k₀ := Int.ceil_le.mpr hnk_lo
          have hI₂_lt : n + k₀ < I₂ := Int.lt_ceil.mpr hnk_hi
          rw [Finset.mem_Icc]
          omega
        have hmod_m : (((n + k₀).toNat : ℕ) : ℤ) ≡ a₁ [ZMOD (q : ℤ)] := by
          rw [hnk_cast]
          exact hn_mod.add_right k₀
        have hp_lin : ((u * (n + k₀).toNat + a₂ : ℕ) : ℤ) = (p : ℤ) := by
          push_cast
          rw [hnk_cast, ← hp_eq, hv_decomp]
          ring
        have hp_eq_nat : u * (n + k₀).toNat + a₂ = p := by exact_mod_cast hp_lin
        have hp_mem : p ∈ ({p : ℕ | p.Prime} : Set ℕ) := hp_prime
        rw [Set.mem_ofPred_eq] at hp_mem
        exact Finset.mem_filter.mpr ⟨hIcc, hmod_m, hp_eq_nat ▸ hp_mem⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        have hn₁_nn : 0 ≤ n₁ + k₀ := by
          have h := (Int.mem_dyadicFinset_iff.mp (Finset.mem_filter.mp hn₁).1).1
          have : (0 : ℝ) < ((n₁ + k₀ : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this.le
        have hn₂_nn : 0 ≤ n₂ + k₀ := by
          have h := (Int.mem_dyadicFinset_iff.mp (Finset.mem_filter.mp hn₂).1).1
          have : (0 : ℝ) < ((n₂ + k₀ : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this.le
        have heqZ : (((n₁ + k₀).toNat : ℕ) : ℤ) = (((n₂ + k₀).toNat : ℕ) : ℤ) := by
          exact_mod_cast heq
        rw [Int.toNat_of_nonneg hn₁_nn, Int.toNat_of_nonneg hn₂_nn] at heqZ
        omega
      · intro m hm
        obtain ⟨hm_Icc, hm_mod, hm_prime⟩ := Finset.mem_filter.mp hm
        rw [Finset.mem_Icc] at hm_Icc
        have hI₁_le : I₁ ≤ (m : ℤ) := by omega
        have hI₂_lt : (m : ℤ) < I₂ := by omega
        have hm_lo : M₁ ≤ (m : ℝ) := (Int.ceil_le.mp hI₁_le)
        have hm_hi : (m : ℝ) < M₂ := (Int.lt_ceil.mp hI₂_lt)
        set n : ℤ := (m : ℤ) - k₀
        have hn_lo : X ≤ (n : ℝ) := by dsimp [n]; push_cast; dsimp [M₁] at hm_lo; linarith
        have hn_hi : (n : ℝ) < 2 * X := by dsimp [n]; push_cast; dsimp [M₂] at hm_hi; linarith
        have hn_mod : n ≡ a [ZMOD (q : ℤ)] := by
          have hsub := hm_mod.sub_right k₀
          simpa [n, a₁] using hsub
        have hn_prime : ∃ p ∈ ({p : ℕ | p.Prime} : Set ℕ), (u : ℤ) * n + v = (p : ℤ) := by
          refine ⟨u * m + a₂, hm_prime, ?_⟩
          dsimp [n]
          rw [hv_decomp]
          ring
        refine ⟨n, Finset.mem_filter.mpr
          ⟨Int.mem_dyadicFinset_iff.mpr ⟨hn_lo, hn_hi, Set.mem_univ _⟩, hn_mod, hn_prime⟩, ?_⟩
        have heq : n + k₀ = (m : ℤ) := by dsimp [n]; ring
        rw [heq, Int.toNat_natCast]
    have hpre_M : ∀ M ∈ Finset.Icc A B,
        |(∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦
              (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)]),
            Λ (u * m + a₂)) -
          β⁻¹ * (∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)]),
            Λ (u * m + a₂))| ≤ C_pre * X ^ (1 - κ₂) := by
      intro M hM
      have hMA : A ≤ M := (Finset.mem_Icc.mp hM).1
      have hMB : M ≤ B := (Finset.mem_Icc.mp hM).2
      have hM_3beta : 3 * β ≤ (M : ℝ) := hA_3beta.trans (Nat.cast_le.mpr hMA)
      have hN_M_lo : X ^ (1 / 2 : ℝ) ≤ ((M : ℝ) + 1 - γ₀) / β :=
        hN_lo.trans (div_le_div_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr hMA])
          hβ_pos.le)
      have hN_M_hi : ((M : ℝ) + 1 - γ₀) / β ≤ 4 * X :=
        (div_le_div_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr hMB])
          hβ_pos.le).trans hN_hi
      have hN_M_pow_q : (q : ℝ) ≤ (((M : ℝ) + 1 - γ₀) / β) ^ κ₁ := by
        calc (q : ℝ) ≤ X ^ κ₂ := hq_le
          _ ≤ X ^ (κ₁ / 2) := Real.rpow_le_rpow_of_exponent_le hX1 hκ₂_le_half
          _ = (X ^ (1 / 2 : ℝ)) ^ κ₁ := by
              rw [← Real.rpow_mul hX_pos.le]
              congr 1
              ring
          _ ≤ (((M : ℝ) + 1 - γ₀) / β) ^ κ₁ :=
              Real.rpow_le_rpow (Real.rpow_nonneg hX_pos.le _) hN_M_lo hκ₁_pos.le
      have hN_M_pow_u : (u : ℝ) ≤ (((M : ℝ) + 1 - γ₀) / β) ^ κ₁ := by
        calc (u : ℝ) ≤ X ^ κ₂ := hu_le
          _ ≤ X ^ (κ₁ / 2) := Real.rpow_le_rpow_of_exponent_le hX1 hκ₂_le_half
          _ = (X ^ (1 / 2 : ℝ)) ^ κ₁ := by
              rw [← Real.rpow_mul hX_pos.le]
              congr 1
              ring
          _ ≤ (((M : ℝ) + 1 - γ₀) / β) ^ κ₁ :=
              Real.rpow_le_rpow (Real.rpow_nonneg hX_pos.le _) hN_M_lo hκ₁_pos.le
      have hpre_bd := prefix_shiftedSet_vonMangoldt_sub_le hβ1 hUnif hγ₀_nn hγ₀_lt
        hM_3beta hq hu ha₂_le_u a₁ hN_M_pow_q hN_M_pow_u
      have hpow_err : (((M : ℝ) + 1 - γ₀) / β) ^ (1 - κ₁) ≤ 4 * X ^ (1 - κ₂) := by
        rcases le_or_gt (1 - κ₁) 0 with hneg | hpos_exp
        · have hN1 : 1 ≤ ((M : ℝ) + 1 - γ₀) / β :=
            (Real.one_le_rpow hX1 (by norm_num)).trans hN_M_lo
          have h1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 hneg
          linarith [hX_pow_ge1]
        · have hN_nn : 0 ≤ ((M : ℝ) + 1 - γ₀) / β := div_nonneg (by linarith) hβ_pos.le
          have h1 : (((M : ℝ) + 1 - γ₀) / β) ^ (1 - κ₁) ≤ (4 * X) ^ (1 - κ₁) :=
            Real.rpow_le_rpow hN_nn hN_M_hi hpos_exp.le
          have h2 : (4 * X) ^ (1 - κ₁) = (4 : ℝ) ^ (1 - κ₁) * X ^ (1 - κ₁) :=
            Real.mul_rpow (by norm_num) hX_pos.le
          have h4_le : (4 : ℝ) ^ (1 - κ₁) ≤ 4 := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
              (by norm_num : (1 : ℝ) ≤ 4) (by linarith : 1 - κ₁ ≤ 1)
          have hX_le : X ^ (1 - κ₁) ≤ X ^ (1 - κ₂) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
          calc (((M : ℝ) + 1 - γ₀) / β) ^ (1 - κ₁)
              ≤ (4 : ℝ) ^ (1 - κ₁) * X ^ (1 - κ₁) := h1.trans_eq h2
            _ ≤ 4 * X ^ (1 - κ₂) := mul_le_mul h4_le hX_le (by positivity) (by norm_num)
      have hlog_err : Real.log ((u : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) ≤
          3 * (2 + Real.log 5) * X ^ (1 - κ₂) := by
        have hu_le_X : (u : ℝ) ≤ X :=
          hu_le.trans
            ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hκ₂_le_100])).trans_eq
              (Real.rpow_one X))
        have hM1_le_3X : (M : ℝ) + 1 ≤ 3 * X :=
          (by linarith only [Nat.cast_le (α := ℝ).mpr hMB] :
            (M : ℝ) + 1 ≤ (B : ℝ) + 1).trans hB_3X
        have ha₂_le_X : (a₂ : ℝ) ≤ X := (Nat.cast_le.mpr ha₂_le_u).trans hu_le_X
        have harg_le : (u : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ) ≤ 5 * X ^ 2 := by
          have h1 : (u : ℝ) * ((M : ℝ) + 1) ≤ X * (3 * X) :=
            mul_le_mul hu_le_X hM1_le_3X (by positivity) hX_pos.le
          have hX_le_sq : X ≤ X ^ 2 := by nlinarith only [hX1]
          linarith only [h1, ha₂_le_X, hX_le_sq]
        have harg_pos : 0 < (u : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ) := by positivity
        have hlog1 := Real.log_le_log harg_pos harg_le
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at hlog1
        have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX1
        have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
        have hlog_comb : Real.log ((u : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) ≤
            (2 + Real.log 5) * (1 + Real.log X) := by
          nlinarith only [hlog1, hlogX_nn, hlog5_nn]
        have h1log_le : 1 + Real.log X ≤ 3 * X ^ (1 - κ₂) := by
          have h := one_add_log_le_rpow hX1 h1κ₂_pos
          have hcoef : 1 + 1 / (1 - κ₂) ≤ 3 := by
            have hinv : 1 / (1 - κ₂) ≤ 2 := by
              rw [div_le_iff₀ h1κ₂_pos]
              linarith only [hκ₂_le_100]
            linarith only [hinv]
          exact h.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
        calc Real.log ((u : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ))
            ≤ (2 + Real.log 5) * (1 + Real.log X) := hlog_comb
          _ ≤ (2 + Real.log 5) * (3 * X ^ (1 - κ₂)) :=
              mul_le_mul_of_nonneg_left h1log_le (by positivity)
          _ = 3 * (2 + Real.log 5) * X ^ (1 - κ₂) := by ring
      calc |(∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦
              (m : ℤ) ∈ shiftedSet β γ₀ ∧ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)]),
            Λ (u * m + a₂)) -
            β⁻¹ * (∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q : ℤ)]),
              Λ (u * m + a₂))|
          ≤ C₁ * (((M : ℝ) + 1 - γ₀) / β) ^ (1 - κ₁) +
              (1 + β⁻¹) * Real.log ((u : ℝ) * ((M : ℝ) + 1) + (a₂ : ℝ)) := hpre_bd
        _ ≤ C₁ * (4 * X ^ (1 - κ₂)) +
              (1 + β⁻¹) * (3 * (2 + Real.log 5) * X ^ (1 - κ₂)) :=
            add_le_add (mul_le_mul_of_nonneg_left hpow_err hC₁_pos.le)
              (mul_le_mul_of_nonneg_left hlog_err (by positivity))
        _ = C_pre * X ^ (1 - κ₂) := by dsimp [C_pre]; ring
    have hpp_bd :
        (((Finset.Icc (A + 1) B).filter (fun m : ℕ ↦
          IsPrimePow (u * m + a₂) ∧ ¬ (u * m + a₂).Prime)).card : ℝ) ≤
          C_pp * X ^ (1 - κ₂) :=
      hpp_card_bound_aux hX hκ₂_le_100 hu hu_le ha₂_le_u hA_ge2 hAB hB_hi
    have hcomb_aux := combine_prime_transfer_aux hβ1 hX1 hA_ge2 hAB hu hC_pre_pos.le
      hpre_M hpp_bd
    have hcomb :
        |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v (shiftedSet β γ) X q a : ℝ) -
          β⁻¹ * (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a : ℝ)| ≤
          C_large * X ^ (1 - κ₂) := by
      rw [hcard_beatty, hcard_univ]
      dsimp [C_large]
      convert hcomb_aux using 4
    have hC_large_le : C_large ≤ C := le_max_right _ _
    have hrem_nn : 0 ≤ C * ((k₀.natAbs : ℝ) + 1) := by positivity
    calc |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v (shiftedSet β γ) X q a : ℝ) -
            β⁻¹ * (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a : ℝ)|
        ≤ C_large * X ^ (1 - κ₂) := hcomb
      _ ≤ C * X ^ (1 - κ₂) := mul_le_mul_of_nonneg_right hC_large_le (by positivity)
      _ ≤ C * X ^ (1 - κ₂) + C * ((k₀.natAbs : ℝ) + 1) := le_add_of_nonneg_right hrem_nn

/-- **Uniform dyadic Beatty prime-count transfer for finite-type irrational slopes**: for any
$\beta > 1$ of finite irrationality type $t \ge 1$, there exist $\kappa_2 > 0$ and $C > 0$
depending only on $\beta$ such that uniformly for all $0 \le \gamma < \beta$, all $X \ge 2$,
all $1 \le u, q \le X^{\kappa_2}$, and all $v, a \in \mathbb{Z}$,
$$
  \left| \mathcal{P}_{L, \mathcal{A}}[X; q, a] - \beta^{-1} \mathcal{P}_{L, \mathbb{Z}}[X; q, a]
  \right| \le C X^{1 - \kappa_2} + C \bigl(|\lfloor v / u \rfloor| + 1\bigr),
$$
where $L(n) = u n + v$ and $\mathcal{A} = \mathrm{shiftedSet}(\beta, \gamma)$. -/
theorem exists_kappa_abs_linearFormPrimeModCount_shiftedSet_sub_le_uniform {β t : ℝ}
    (hβ1 : 1 < β) (ht : Real.IsIrrationalOfType β t) :
    ∃ κ₂ : ℝ, 0 < κ₂ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, 0 ≤ γ → γ < β →
        ∀ X : ℝ, 2 ≤ X →
          ∀ (u q : ℕ) (v a : ℤ),
            1 ≤ u → (u : ℝ) ≤ X ^ κ₂ →
            1 ≤ q → (q : ℝ) ≤ X ^ κ₂ →
            |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v (shiftedSet β γ) X q a : ℝ) -
              β⁻¹ * (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a : ℝ)| ≤
              C * X ^ (1 - κ₂) + C * (((v / (u : ℤ)).natAbs : ℝ) + 1) := by
  obtain ⟨κ₂, hκ₂, C, hC, h⟩ :=
    abs_linearFormPrimeModCount_shiftedSet_sub_le_core hβ1 ht (by linarith : 0 ≤ β)
  refine ⟨κ₂, hκ₂, C, hC, fun γ hγ0 hγβ X hX u q v a hu hu_le hq hq_le ↦ ?_⟩
  have hγ_abs : |γ| ≤ β := abs_le.mpr ⟨by linarith, hγβ.le⟩
  exact h γ hγ_abs X hX u q v a hu hu_le hq hq_le

/-- **Fixed-shift dyadic Beatty prime-count transfer for finite-type irrational slopes**: for any
$\beta > 1$ of finite irrationality type $t \ge 1$ and any fixed $\gamma \in \mathbb{R}$, there
exist $\kappa_2 > 0$ depending only on $\beta$ and $C > 0$ depending only on $\beta$ and $\gamma$
such that for all $X \ge 2$, $1 \le u, q \le X^{\kappa_2}$, and $v, a \in \mathbb{Z}$,
$$
  \left| \mathcal{P}_{L, \mathcal{A}}[X; q, a] - \beta^{-1} \mathcal{P}_{L, \mathbb{Z}}[X; q, a]
  \right| \le C X^{1 - \kappa_2} + C \bigl(|\lfloor v / u \rfloor| + 1\bigr).
$$ -/
theorem exists_kappa_abs_linearFormPrimeModCount_shiftedSet_sub_le_of_type {β t : ℝ}
    (hβ1 : 1 < β) (ht : Real.IsIrrationalOfType β t) (γ : ℝ) :
    ∃ κ₂ : ℝ, 0 < κ₂ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, 2 ≤ X →
        ∀ (u q : ℕ) (v a : ℤ),
          1 ≤ u → (u : ℝ) ≤ X ^ κ₂ →
          1 ≤ q → (q : ℝ) ≤ X ^ κ₂ →
          |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v (shiftedSet β γ) X q a : ℝ) -
            β⁻¹ * (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a : ℝ)| ≤
            C * X ^ (1 - κ₂) + C * (((v / (u : ℤ)).natAbs : ℝ) + 1) := by
  obtain ⟨κ₂, hκ₂, C, hC, h⟩ :=
    abs_linearFormPrimeModCount_shiftedSet_sub_le_core hβ1 ht (abs_nonneg γ)
  exact ⟨κ₂, hκ₂, C, hC, h γ le_rfl⟩

/-- **Dyadic Beatty prime-count transfer in arithmetic progressions**: for any $\beta > 1$ with
bounded partial quotients and any fixed $\gamma \in \mathbb{R}$, there exist $\kappa_2 > 0$
depending only on $\beta$ and $C > 0$ depending only on $\beta$ and $\gamma$ such that for all
$X \ge 2$, $1 \le u, q \le X^{\kappa_2}$, and $v, a \in \mathbb{Z}$,
$$
  \left| \mathcal{P}_{L, \mathcal{A}}[X; q, a] - \beta^{-1} \mathcal{P}_{L, \mathbb{Z}}[X; q, a]
  \right| \le C X^{1 - \kappa_2} + C \bigl(|\lfloor v / u \rfloor| + 1\bigr),
$$
where $L(n) = u n + v$ and $\mathcal{A} = \mathrm{shiftedSet}(\beta, \gamma)$. -/
theorem exists_kappa_abs_linearFormPrimeModCount_shiftedSet_sub_le {β : ℝ}
    (hβ1 : 1 < β) (hbpq : Real.HasBoundedPartialQuotients β) (γ : ℝ) :
    ∃ κ₂ : ℝ, 0 < κ₂ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, 2 ≤ X →
        ∀ (u q : ℕ) (v a : ℤ),
          1 ≤ u → (u : ℝ) ≤ X ^ κ₂ →
          1 ≤ q → (q : ℝ) ≤ X ^ κ₂ →
          |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v (shiftedSet β γ) X q a : ℝ) -
            β⁻¹ * (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ X q a : ℝ)| ≤
            C * X ^ (1 - κ₂) + C * (((v / (u : ℤ)).natAbs : ℝ) + 1) :=
  exists_kappa_abs_linearFormPrimeModCount_shiftedSet_sub_le_of_type hβ1
    (isIrrationalOfType_one_of_hasBoundedPartialQuotients hbpq) γ

/-- **Unfiltered dyadic Beatty prime-count transfer**: for any $\beta > 1$ with bounded partial
quotients and any fixed $\gamma \in \mathbb{R}$, there exist $\kappa_2 > 0$ depending only on
$\beta$ and $C > 0$ depending only on $\beta$ and $\gamma$ such that for all $X \ge 2$,
$1 \le u \le X^{\kappa_2}$, and $v \in \mathbb{Z}$,
$$
  \left| \mathcal{P}_{L, \mathcal{A}}[X] - \beta^{-1} \mathcal{P}_{L, \mathbb{Z}}[X] \right|
  \le C X^{1 - \kappa_2} + C \bigl(|\lfloor v / u \rfloor| + 1\bigr).
$$ -/
theorem exists_kappa_abs_linearFormPrimeCount_shiftedSet_sub_le {β : ℝ}
    (hβ1 : 1 < β) (hbpq : Real.HasBoundedPartialQuotients β) (γ : ℝ) :
    ∃ κ₂ : ℝ, 0 < κ₂ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, 2 ≤ X →
        ∀ (u : ℕ) (v : ℤ),
          1 ≤ u → (u : ℝ) ≤ X ^ κ₂ →
          |(Int.linearFormPrimeCount {p : ℕ | p.Prime} u v (shiftedSet β γ) X : ℝ) -
            β⁻¹ * (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ X : ℝ)| ≤
            C * X ^ (1 - κ₂) + C * (((v / (u : ℤ)).natAbs : ℝ) + 1) := by
  obtain ⟨κ₂, hκ₂, C, hC, h⟩ :=
    exists_kappa_abs_linearFormPrimeModCount_shiftedSet_sub_le hβ1 hbpq γ
  refine ⟨κ₂, hκ₂, C, hC, fun X hX u v hu hu_le ↦ ?_⟩
  have h1 : ((1 : ℕ) : ℝ) ≤ X ^ κ₂ := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by linarith) hκ₂.le
  have hspec := h X hX u 1 v 0 hu hu_le le_rfl h1
  rwa [Int.linearFormPrimeModCount_one_right, Int.linearFormPrimeModCount_one_right] at hspec

end Beatty

end Papers.arxiv_2204_12287

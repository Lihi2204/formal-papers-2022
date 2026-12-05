module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James A. Sellers, Nicolas Allen Smoot, "On the Divisibility of 7-Elongated Plane Partition
Diamonds by Powers of 8", arXiv:2207.06712 (v2), https://arxiv.org/abs/2207.06712. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Data.Nat.ModEq

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generating Series and Operators for $7$-Elongated Plane Partition Diamonds

Formal power series definitions over $\mathbb{Z}\llbracket q \rrbracket$ for the $k$-elongated
plane partition diamond generating function $D_k(q) = \sum_{n=0}^\infty d_k(n) q^n$, the index
sequence $\lambda_\alpha$, the generating series $L_\alpha$, the operator
$U(f) = U_4(\mathcal{A} f)$, the Hauptmodul $x$, and the modular equation coefficients $a_j$.

## Main declarations

- `Papers.arxiv_2207_06712.eulerProd`: the $q$-Pochhammer product $(q^m; q^m)_\infty$ in
  $\mathbb{Z}\llbracket q \rrbracket$.
- `Papers.arxiv_2207_06712.diamondSeries`, `Papers.arxiv_2207_06712.diamondCoeff`,
  `Papers.arxiv_2207_06712.diamondCount`,
  `Papers.arxiv_2207_06712.diamondCount_zero_eq_card_partition`:
  generating series $D_k(q)$ and partition counts $d_k(n)$, with $d_0(n) = p(n)$.
- `Papers.arxiv_2207_06712.lambdaSeq`: minimum positive solution
  $\lambda_\alpha = (4^\alpha \cdot 2 + 1)/3$ to $3y \equiv 1 \pmod{4^\alpha}$.
- `Papers.arxiv_2207_06712.LSeries`, `Papers.arxiv_2207_06712.ASeries`,
  `Papers.arxiv_2207_06712.U4Op`, `Papers.arxiv_2207_06712.UOp`,
  `Papers.arxiv_2207_06712.UOp_LSeries`: the sequence $L_\alpha$, linear operator $U$, and the
  recurrence $U(L_\alpha) = L_{\alpha + 1}$.
- `Papers.arxiv_2207_06712.xSeries`, `Papers.arxiv_2207_06712.aSeries`,
  `Papers.arxiv_2207_06712.phiExp`, `Papers.arxiv_2207_06712.aCoeff`:
  the Hauptmodul $x$ and modular-equation coefficients $a_j$.

## Source correspondence

- `main.tex` (arXiv:2207.06712v2):
  - Section 1 (Eq. (1.1), Eq. (1.2)): `diamondSeries`, `diamondCount`,
    `lambdaSeq`, `LSeries`.
  - Section 2 (Lemma 2.1; Eq. (2.1)–(2.5), Eq. (2.7)–(2.8)): `U4Op`, `ASeries`, `UOp`,
    `UOp_LSeries`, `xSeries`, `aSeries`, `phiExp`, `aCoeff`.
-/

public section

namespace Papers.arxiv_2207_06712

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### 1. $q$-Pochhammer Products and $D_k(q)$ -/

/-- The infinite $q$-Pochhammer product $(q^m; q^m)_\infty = \prod_{r=1}^\infty (1 - q^{mr})$
as a formal power series over $\mathbb{Z}$. -/
noncomputable def eulerProd (m : ℕ) (hm : m ≠ 0) : PowerSeries ℤ :=
  PowerSeries.expand m hm (PowerSeries.pentagonalSeries ℤ)

/-- Explicit defining formula for `Papers.arxiv_2207_06712.eulerProd`. -/
theorem eulerProd_def (m : ℕ) (hm : m ≠ 0) :
    eulerProd m hm = PowerSeries.expand m hm (PowerSeries.pentagonalSeries ℤ) := by rfl

/-- Constant coefficient of `eulerProd m hm` equals $1$. -/
@[simp, grind =]
theorem constantCoeff_eulerProd (m : ℕ) (hm : m ≠ 0) :
    PowerSeries.constantCoeff (eulerProd m hm) = 1 := by
  rw [eulerProd_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    show (0 : ℕ) = m * 0 from (mul_zero m).symm, PowerSeries.coeff_expand_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_pentagonalSeries]

/-- Every `eulerProd m hm` is a unit in $\mathbb{Z}\llbracket q \rrbracket$. -/
theorem isUnit_eulerProd (m : ℕ) (hm : m ≠ 0) : IsUnit (eulerProd m hm) :=
  PowerSeries.isUnit_expand_pentagonalSeries ℤ hm

/-- The product `eulerProd m hm` equals $\prod'_{n \ge 0} (1 - X^{m(n+1)})$ in the coefficientwise
topology on $\mathbb{Z}\llbracket q \rrbracket$. -/
theorem eulerProd_eq_tprod (m : ℕ) (hm : m ≠ 0) :
    let : TopologicalSpace ℤ := ⊥
    eulerProd m hm = ∏' n : ℕ, (1 - (X : PowerSeries ℤ) ^ (m * (n + 1))) := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  rw [eulerProd_def]
  exact PowerSeries.expand_pentagonalSeries_eq_tprod (R := ℤ) hm

/-- Dilation identity `expand d hd (eulerProd m hm) = eulerProd (d * m)`. -/
theorem expand_eulerProd {d m : ℕ} (hd : d ≠ 0) (hm : m ≠ 0) :
    PowerSeries.expand d hd (eulerProd m hm) = eulerProd (d * m) (mul_ne_zero hd hm) := by
  rw [eulerProd_def, eulerProd_def]
  ext n
  by_cases h : d * m ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul (p := d * m)]
    rw [mul_assoc, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd (d * m) _ _ h]
    by_cases hd' : d ∣ n
    · obtain ⟨r, rfl⟩ := hd'
      rw [PowerSeries.coeff_expand_mul]
      exact PowerSeries.coeff_expand_of_not_dvd m hm _ fun ⟨k, hk⟩ ↦
        h ⟨k, by rw [hk, mul_assoc]⟩
    · exact PowerSeries.coeff_expand_of_not_dvd d hd _ hd'

/-- Generating series $D_k(q) = \prod_{m=1}^\infty \frac{(1 - q^{2m})^k}{(1 - q^m)^{3k+1}}$
of $k$-elongated plane partition diamonds. -/
noncomputable def diamondSeries (k : ℕ) : PowerSeries ℤ :=
  eulerProd 2 (NeZero.ne 2) ^ k *
    PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1 ^ (3 * k + 1)

/-- Explicit defining formula for `Papers.arxiv_2207_06712.diamondSeries`. -/
theorem diamondSeries_def (k : ℕ) :
    diamondSeries k = eulerProd 2 (NeZero.ne 2) ^ k *
      PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1 ^ (3 * k + 1) := by rfl

/-- The $n$-th coefficient $d_k(n) \in \mathbb{Z}$ of $D_k(q)$. -/
noncomputable def diamondCoeff (k n : ℕ) : ℤ :=
  (diamondSeries k).coeff n

/-- Explicit defining formula for `Papers.arxiv_2207_06712.diamondCoeff`. -/
theorem diamondCoeff_def (k n : ℕ) :
    diamondCoeff k n = (diamondSeries k).coeff n := by rfl

@[simp, grind =]
theorem coeff_diamondSeries (k n : ℕ) :
    (diamondSeries k).coeff n = diamondCoeff k n := by rfl

private lemma coeff_nonneg_of_mul {f g : PowerSeries ℤ}
    (hf : ∀ n, 0 ≤ f.coeff n) (hg : ∀ n, 0 ≤ g.coeff n) (n : ℕ) :
    0 ≤ (f * g).coeff n := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

private lemma coeff_nonneg_of_pow {f : PowerSeries ℤ}
    (hf : ∀ n, 0 ≤ f.coeff n) (k n : ℕ) :
    0 ≤ (f ^ k).coeff n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact coeff_nonneg_of_mul ih hf n

private lemma coeff_nonneg_of_hasProd_one_add_X_pow {a : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop) (n : ℕ) :
    let : TopologicalSpace ℤ := ⊥
    0 ≤ (∏' m : ℕ, (1 + (X : PowerSeries ℤ) ^ a m)).coeff n := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hord : Filter.Tendsto (fun m : ℕ ↦ ((X : PowerSeries ℤ) ^ a m).order) Filter.atTop
      (nhds ⊤) := by
    simp only [PowerSeries.order_X_pow]
    exact ENat.tendsto_natCast_nhds_top.comp ha
  have hm : Multipliable fun m : ℕ ↦ (1 + (X : PowerSeries ℤ) ^ a m) :=
    PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ hord
  have ht := (PowerSeries.WithPiTopology.continuous_coeff ℤ n).continuousAt.tendsto.comp
    hm.hasProd
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop,
      0 ≤ (∏ m ∈ s, (1 + (X : PowerSeries ℤ) ^ a m)).coeff n :=
    Filter.Eventually.of_forall fun s ↦ by
      suffices h : ∀ r, 0 ≤ (∏ m ∈ s, (1 + (X : PowerSeries ℤ) ^ a m)).coeff r from h n
      induction s using Finset.induction_on with
      | empty =>
        intro r
        rw [Finset.prod_empty, PowerSeries.coeff_one]
        split_ifs <;> norm_num
      | insert m s hms ih =>
        intro r
        rw [Finset.prod_insert hms]
        refine coeff_nonneg_of_mul (fun k ↦ ?_) ih r
        rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        positivity
  exact ge_of_tendsto ht hev

private lemma invOfUnit_eulerProd_one_eq_genFun :
    PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1 =
      Nat.Partition.genFun (fun _ _ ↦ (1 : ℤ)) := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hgen : eulerProd 1 one_ne_zero * Nat.Partition.genFun (fun _ _ ↦ (1 : ℤ)) = 1 := by
    rw [eulerProd_eq_tprod 1 one_ne_zero, Nat.Partition.genFun_eq_tprod]
    have hm1 : Multipliable fun i : ℕ ↦ (1 - (X : PowerSeries ℤ) ^ (1 * (i + 1))) := by
      simpa [one_mul] using (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ).multipliable
    have hm2 : Multipliable fun i : ℕ ↦
        (1 + ∑' j : ℕ, (1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) :=
      Nat.Partition.multipliable_genFun (R := ℤ) (fun _ _ ↦ 1)
    have hmul : (∏' i : ℕ, (1 - (X : PowerSeries ℤ) ^ (1 * (i + 1)))) *
        (∏' i : ℕ, (1 + ∑' j : ℕ, (1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)))) =
        ∏' i : ℕ, ((1 - (X : PowerSeries ℤ) ^ (i + 1)) *
          (1 + ∑' j : ℕ, (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)))) := by
      rw [← (hm1.hasProd.mul hm2.hasProd).tprod_eq]
      congr 1; funext i; simp [one_mul]
    calc (∏' n : ℕ, (1 - (X : PowerSeries ℤ) ^ (1 * (n + 1)))) *
          (∏' i : ℕ, (1 + ∑' j : ℕ, (1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))))
        = ∏' i : ℕ, ((1 - (X : PowerSeries ℤ) ^ (i + 1)) *
            (1 + ∑' j : ℕ, (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)))) := hmul
      _ = ∏' _ : ℕ, (1 : PowerSeries ℤ) := by
        congr 1; funext i
        set Y : PowerSeries ℤ := X ^ (i + 1)
        have hpow : (∑' j : ℕ, (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) =
            ∑' j : ℕ, Y ^ (j + 1) := by
          simp_rw [Y, pow_mul]
        have hs : Summable fun j : ℕ ↦ Y ^ (j + 1) := by
          have hs0 := Nat.Partition.summable_genFun_term (R := ℤ) (fun _ _ ↦ 1) i
          refine hs0.congr fun j ↦ ?_
          change ((1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) = Y ^ (j + 1)
          rw [one_zsmul]
          dsimp only [Y]
          rw [pow_mul]
        have hshift : (∑' j : ℕ, Y ^ (j + 1)) * Y = ∑' j : ℕ, Y ^ (j + 2) := by
          rw [← hs.tsum_mul_right]
          simp only [← pow_succ]
        have htail : Y + ∑' j : ℕ, Y ^ (j + 2) = ∑' j : ℕ, Y ^ (j + 1) := by
          simpa [pow_one] using hs.tsum_eq_zero_add.symm
        rw [hpow]
        calc (1 - Y) * (1 + ∑' j : ℕ, Y ^ (j + 1))
            = 1 + (∑' j : ℕ, Y ^ (j + 1)) - Y - (∑' j : ℕ, Y ^ (j + 1)) * Y := by ring
          _ = 1 + (∑' j : ℕ, Y ^ (j + 1)) - (Y + ∑' j : ℕ, Y ^ (j + 2)) := by
              rw [hshift]; ring
          _ = 1 := by rw [htail]; ring
      _ = 1 := tprod_one
  calc PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1
      = (PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1 * eulerProd 1 one_ne_zero) *
          Nat.Partition.genFun (fun _ _ ↦ (1 : ℤ)) := by
        rw [mul_assoc, hgen, mul_one]
    _ = Nat.Partition.genFun (fun _ _ ↦ (1 : ℤ)) := by
        rw [PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]

/-- Every coefficient $d_k(n)$ of $D_k(q)$ is nonnegative. -/
theorem diamondCoeff_nonneg (k n : ℕ) : 0 ≤ diamondCoeff k n := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  rw [diamondCoeff_def, diamondSeries_def]
  have he2 : eulerProd 2 (NeZero.ne 2) =
      (∏' m : ℕ, (1 + (X : PowerSeries ℤ) ^ (m + 1))) * eulerProd 1 one_ne_zero := by
    rw [eulerProd_def 2, eulerProd_def 1, PowerSeries.expand_one, AlgHom.id_apply]
    exact (PowerSeries.tprod_one_add_succ_mul_pentagonalSeries (R := ℤ)).symm
  have hsimp : eulerProd 2 (NeZero.ne 2) ^ k *
      PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1 ^ (3 * k + 1) =
      (∏' m : ℕ, (1 + (X : PowerSeries ℤ) ^ (m + 1))) ^ k *
      PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1 ^ (2 * k + 1) := by
    set E1 := eulerProd 1 one_ne_zero
    set E1inv := PowerSeries.invOfUnit E1 1
    have hinv : E1 * E1inv = 1 := PowerSeries.mul_invOfUnit E1 1 (by simp [E1])
    calc (eulerProd 2 (NeZero.ne 2)) ^ k * E1inv ^ (3 * k + 1)
        = ((∏' m : ℕ, (1 + (X : PowerSeries ℤ) ^ (m + 1))) * E1) ^ k *
            (E1inv ^ k * E1inv ^ (2 * k + 1)) := by
          rw [he2, ← pow_add, show k + (2 * k + 1) = 3 * k + 1 by omega]
      _ = (∏' m : ℕ, (1 + (X : PowerSeries ℤ) ^ (m + 1))) ^ k * (E1 * E1inv) ^ k *
            E1inv ^ (2 * k + 1) := by ring
      _ = (∏' m : ℕ, (1 + (X : PowerSeries ℤ) ^ (m + 1))) ^ k * E1inv ^ (2 * k + 1) := by
          rw [hinv, one_pow, mul_one]
  rw [hsimp]
  refine coeff_nonneg_of_mul (coeff_nonneg_of_pow (fun r ↦ ?_) k)
    (coeff_nonneg_of_pow (fun r ↦ ?_) (2 * k + 1)) n
  · exact coeff_nonneg_of_hasProd_one_add_X_pow (Filter.tendsto_add_atTop_nat 1) r
  · rw [invOfUnit_eulerProd_one_eq_genFun, Nat.Partition.coeff_genFun]
    exact Finset.sum_nonneg fun p _ ↦ by simp

/-- The natural-number $k$-elongated plane partition diamond count $d_k(n) \in \mathbb{N}$. -/
noncomputable def diamondCount (k n : ℕ) : ℕ :=
  (diamondCoeff k n).toNat

/-- Explicit defining formula for `Papers.arxiv_2207_06712.diamondCount`. -/
theorem diamondCount_def (k n : ℕ) :
    diamondCount k n = (diamondCoeff k n).toNat := by rfl

/-- Casting `diamondCount k n` to `ℤ` recovers `diamondCoeff k n`. -/
@[simp, grind =]
theorem coe_diamondCount (k n : ℕ) : (diamondCount k n : ℤ) = diamondCoeff k n :=
  Int.toNat_of_nonneg (diamondCoeff_nonneg k n)

/-- Specialization at $k = 0$: $d_0(n) = p(n)$, the unrestricted partition count. -/
theorem diamondCount_zero_eq_card_partition (n : ℕ) :
    diamondCount 0 n = Fintype.card n.Partition := by
  apply Nat.cast_injective (R := ℤ)
  rw [coe_diamondCount, diamondCoeff_def, diamondSeries_def, pow_zero, one_mul,
    mul_zero, zero_add, pow_one, invOfUnit_eulerProd_one_eq_genFun, Nat.Partition.coeff_genFun]
  simp

/-! ### 2. Index Sequence $\lambda_\alpha$, Series $L_\alpha$, and Operator $U$ -/

/-- Exact divisibility $3 \mid 4^\alpha \cdot 2 + 1$ for every $\alpha \in \mathbb{N}$. -/
theorem three_dvd_four_pow_mul_two_add_one (α : ℕ) : 3 ∣ 4 ^ α * 2 + 1 := by
  induction α with
  | zero => norm_num
  | succ α ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨4 * m - 1, ?_⟩
    have hm1 : 1 ≤ m := by omega
    have h4m : 1 ≤ 4 * m := by omega
    zify [h4m] at hm ⊢
    calc (4 : ℤ) ^ (α + 1) * 2 + 1
        = 4 * (4 ^ α * 2 + 1) - 3 := by ring
      _ = 3 * (4 * m - 1) := by linarith

/-- The index sequence $\lambda_\alpha = \frac{4^\alpha \cdot 2 + 1}{3}$. -/
@[expose] def lambdaSeq (α : ℕ) : ℕ := (4 ^ α * 2 + 1) / 3

/-- Explicit defining formula for `Papers.arxiv_2207_06712.lambdaSeq`. -/
theorem lambdaSeq_def (α : ℕ) : lambdaSeq α = (4 ^ α * 2 + 1) / 3 := by rfl

@[simp, grind =]
theorem three_mul_lambdaSeq (α : ℕ) : 3 * lambdaSeq α = 4 ^ α * 2 + 1 :=
  Nat.mul_div_cancel' (three_dvd_four_pow_mul_two_add_one α)

/-- Positivity $\lambda_\alpha \ge 1$ for every $\alpha \in \mathbb{N}$. -/
theorem lambdaSeq_pos (α : ℕ) : 1 ≤ lambdaSeq α := by
  have h := three_mul_lambdaSeq α
  have h4 : 1 ≤ 4 ^ α := Nat.one_le_pow α 4 (by norm_num)
  omega

/-- Upper bound $\lambda_\alpha < 4^\alpha$ for $\alpha \ge 1$. -/
theorem lambdaSeq_lt (α : ℕ) (hα : 1 ≤ α) : lambdaSeq α < 4 ^ α := by
  have h := three_mul_lambdaSeq α
  have h4 : 4 ≤ 4 ^ α := by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ α := Nat.pow_le_pow_right (by norm_num) hα
  omega

/-- Congruence $3 \lambda_\alpha \equiv 1 \pmod{4^\alpha}$. -/
theorem three_mul_lambdaSeq_modEq (α : ℕ) : 3 * lambdaSeq α ≡ 1 [MOD 4 ^ α] := by
  rw [three_mul_lambdaSeq, Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]

/-- Minimality: $\lambda_\alpha$ is the smallest positive solution to
$3y \equiv 1 \pmod{4^\alpha}$ for $\alpha \ge 1$. -/
theorem lambdaSeq_le_of_modEq {α y : ℕ} (hα : 1 ≤ α) (hy : 1 ≤ y) (hmod : 3 * y ≡ 1 [MOD 4 ^ α]) :
    lambdaSeq α ≤ y := by
  by_contra hlt
  push Not at hlt
  have hlt2 : lambdaSeq α < 4 ^ α := lambdaSeq_lt α hα
  have hsub : 3 * (lambdaSeq α - y) % 4 ^ α = 0 := by
    have h3 : 3 * (lambdaSeq α - y) = 3 * lambdaSeq α - 3 * y := Nat.mul_sub_left_distrib 3 _ _
    have h1 : 3 * lambdaSeq α % 4 ^ α = 1 % 4 ^ α := three_mul_lambdaSeq_modEq α
    have h2 : 3 * y % 4 ^ α = 1 % 4 ^ α := hmod
    have hdvd : 4 ^ α ∣ 3 * lambdaSeq α - 3 * y := by
      have hle : 3 * y ≤ 3 * lambdaSeq α := by omega
      exact (Nat.modEq_iff_dvd' hle).mp (h2.trans h1.symm)
    rw [h3]
    exact Nat.mod_eq_zero_of_dvd hdvd
  have hcop : Nat.Coprime 3 (4 ^ α) := (by decide : Nat.Coprime 3 4).pow_right α
  have hdvd_diff : 4 ^ α ∣ lambdaSeq α - y :=
    hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hsub)
  have hpos_diff : 0 < lambdaSeq α - y := by omega
  have hle_diff : 4 ^ α ≤ lambdaSeq α - y := Nat.le_of_dvd hpos_diff hdvd_diff
  omega

/-- Recurrence $4^{\alpha+1} - 2 \cdot 4^\alpha + \lambda_\alpha = \lambda_{\alpha+1}$. -/
theorem four_pow_succ_sub_two_mul_add_lambdaSeq (α : ℕ) :
    4 ^ (α + 1) - 2 * 4 ^ α + lambdaSeq α = lambdaSeq (α + 1) := by
  have h1 := three_mul_lambdaSeq α
  have h2 := three_mul_lambdaSeq (α + 1)
  have h4 : 2 * 4 ^ α ≤ 4 ^ (α + 1) := by
    rw [pow_succ]; omega
  have h4p : 4 ^ (α + 1) = 4 * 4 ^ α := by rw [pow_succ]; ring
  omega

/-- The $q$-Pochhammer prefactor
$\frac{(q;q)_\infty^{26}(q^4;q^4)_\infty^2}{(q^2;q^2)_\infty^{13}}$
in the definition of $L_\alpha$. -/
noncomputable def prefactorLSeries : PowerSeries ℤ :=
  eulerProd 1 one_ne_zero ^ 26 * eulerProd 4 (NeZero.ne 4) ^ 2 *
    PowerSeries.invOfUnit (eulerProd 2 (NeZero.ne 2)) 1 ^ 13

/-- Explicit defining formula for `Papers.arxiv_2207_06712.prefactorLSeries`. -/
theorem prefactorLSeries_def :
    prefactorLSeries = eulerProd 1 one_ne_zero ^ 26 * eulerProd 4 (NeZero.ne 4) ^ 2 *
      PowerSeries.invOfUnit (eulerProd 2 (NeZero.ne 2)) 1 ^ 13 := by rfl

/-- Constant coefficient of `prefactorLSeries` equals $1$. -/
@[simp, grind =]
theorem constantCoeff_prefactorLSeries :
    PowerSeries.constantCoeff prefactorLSeries = 1 := by
  simp [prefactorLSeries_def]

/-- `prefactorLSeries` is a unit in $\mathbb{Z}\llbracket q \rrbracket$. -/
theorem isUnit_prefactorLSeries : IsUnit prefactorLSeries := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_prefactorLSeries]
  exact isUnit_one

/-- The generating series $L_\alpha$: product of `prefactorLSeries` with
$\sum_{n=0}^\infty d_7(4^\alpha n + \lambda_\alpha) q^{n+1}$. -/
noncomputable def LSeries (α : ℕ) : PowerSeries ℤ :=
  prefactorLSeries * (PowerSeries.X * PowerSeries.dissect (4 ^ α) (lambdaSeq α) (diamondSeries 7))

/-- Explicit defining formula for `Papers.arxiv_2207_06712.LSeries`. -/
theorem LSeries_def (α : ℕ) :
    LSeries α = prefactorLSeries *
      (PowerSeries.X * PowerSeries.dissect (4 ^ α) (lambdaSeq α) (diamondSeries 7)) := by rfl

/-- The $U_4$ operator on formal power series: $U_4(\sum a(n) q^n) = \sum a(4n) q^n$. -/
noncomputable def U4Op : PowerSeries ℤ →ₗ[ℤ] PowerSeries ℤ where
  toFun := PowerSeries.dissect 4 0
  map_add' := PowerSeries.dissect_add 4 0
  map_smul' c f := PowerSeries.dissect_smul 4 0 c f

/-- Explicit defining formula for `Papers.arxiv_2207_06712.U4Op`. -/
theorem U4Op_def (f : PowerSeries ℤ) : U4Op f = PowerSeries.dissect 4 0 f := by rfl

@[simp, grind =]
theorem coeff_U4Op (f : PowerSeries ℤ) (n : ℕ) : (U4Op f).coeff n = f.coeff (4 * n) := by
  rw [U4Op_def, PowerSeries.coeff_dissect, add_zero]

/-- Projection property $U_4(f(q^4) g(q)) = f(q) U_4(g(q))$. -/
theorem U4Op_expand_four_mul (f g : PowerSeries ℤ) :
    U4Op (PowerSeries.expand 4 (NeZero.ne 4) f * g) = f * U4Op g :=
  PowerSeries.dissect_expand_mul (NeZero.ne 4) (by norm_num) f g

/-- The weight-preserving multiplier series
$\mathcal{A} = q \frac{(q^2;q^2)_\infty^{13}(q^4;q^4)_\infty^{24}
(q^{16};q^{16})_\infty^2}{(q;q)_\infty^{26}(q^8;q^8)_\infty^{13}}$. -/
noncomputable def ASeries : PowerSeries ℤ :=
  PowerSeries.X * eulerProd 2 (NeZero.ne 2) ^ 13 * eulerProd 4 (NeZero.ne 4) ^ 24 *
    eulerProd 16 (NeZero.ne 16) ^ 2 *
    PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1 ^ 26 *
    PowerSeries.invOfUnit (eulerProd 8 (NeZero.ne 8)) 1 ^ 13

/-- Explicit defining formula for `Papers.arxiv_2207_06712.ASeries`. -/
theorem ASeries_def :
    ASeries = PowerSeries.X * eulerProd 2 (NeZero.ne 2) ^ 13 * eulerProd 4 (NeZero.ne 4) ^ 24 *
      eulerProd 16 (NeZero.ne 16) ^ 2 *
      PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1 ^ 26 *
      PowerSeries.invOfUnit (eulerProd 8 (NeZero.ne 8)) 1 ^ 13 := by rfl

/-- Factorization
$\mathcal{A} \cdot \mathrm{prefactorLSeries} =
q \cdot \mathrm{expand}\,4\,(\mathrm{prefactorLSeries})$. -/
theorem ASeries_mul_prefactorLSeries :
    ASeries * prefactorLSeries =
      PowerSeries.X * PowerSeries.expand 4 (NeZero.ne 4) prefactorLSeries := by
  have hexp1 : PowerSeries.expand 4 (NeZero.ne 4) (eulerProd 1 one_ne_zero) =
      eulerProd 4 (NeZero.ne 4) := by
    simpa using expand_eulerProd (NeZero.ne 4) one_ne_zero
  have hexp4 : PowerSeries.expand 4 (NeZero.ne 4) (eulerProd 4 (NeZero.ne 4)) =
      eulerProd 16 (NeZero.ne 16) := by
    simpa using expand_eulerProd (NeZero.ne 4) (NeZero.ne 4)
  have hexp2 : PowerSeries.expand 4 (NeZero.ne 4) (eulerProd 2 (NeZero.ne 2)) =
      eulerProd 8 (NeZero.ne 8) := by
    simpa using expand_eulerProd (NeZero.ne 4) (NeZero.ne 2)
  have hexp_inv : PowerSeries.expand 4 (NeZero.ne 4)
      (PowerSeries.invOfUnit (eulerProd 2 (NeZero.ne 2)) 1) =
      PowerSeries.invOfUnit (eulerProd 8 (NeZero.ne 8)) 1 := by
    have hmul : eulerProd 8 (NeZero.ne 8) *
        PowerSeries.expand 4 (NeZero.ne 4)
          (PowerSeries.invOfUnit (eulerProd 2 (NeZero.ne 2)) 1) = 1 := by
      rw [← hexp2, ← map_mul, PowerSeries.mul_invOfUnit _ 1 (by simp), map_one]
    calc PowerSeries.expand 4 (NeZero.ne 4)
          (PowerSeries.invOfUnit (eulerProd 2 (NeZero.ne 2)) 1)
        = (PowerSeries.invOfUnit (eulerProd 8 (NeZero.ne 8)) 1 * eulerProd 8 (NeZero.ne 8)) *
            PowerSeries.expand 4 (NeZero.ne 4)
              (PowerSeries.invOfUnit (eulerProd 2 (NeZero.ne 2)) 1) := by
          rw [PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]
      _ = PowerSeries.invOfUnit (eulerProd 8 (NeZero.ne 8)) 1 := by
          rw [mul_assoc, hmul, mul_one]
  rw [ASeries_def, prefactorLSeries_def, map_mul, map_mul, map_pow, map_pow, map_pow,
    hexp1, hexp4, hexp_inv]
  have h1 : eulerProd 1 one_ne_zero * PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have h2 : eulerProd 2 (NeZero.ne 2) * PowerSeries.invOfUnit (eulerProd 2 (NeZero.ne 2)) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  calc PowerSeries.X * eulerProd 2 (NeZero.ne 2) ^ 13 * eulerProd 4 (NeZero.ne 4) ^ 24 *
        eulerProd 16 (NeZero.ne 16) ^ 2 *
        PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1 ^ 26 *
        PowerSeries.invOfUnit (eulerProd 8 (NeZero.ne 8)) 1 ^ 13 *
        (eulerProd 1 one_ne_zero ^ 26 * eulerProd 4 (NeZero.ne 4) ^ 2 *
          PowerSeries.invOfUnit (eulerProd 2 (NeZero.ne 2)) 1 ^ 13)
      = PowerSeries.X * eulerProd 4 (NeZero.ne 4) ^ 26 * eulerProd 16 (NeZero.ne 16) ^ 2 *
          PowerSeries.invOfUnit (eulerProd 8 (NeZero.ne 8)) 1 ^ 13 *
          ((eulerProd 1 one_ne_zero * PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1) ^ 26 *
            (eulerProd 2 (NeZero.ne 2) *
              PowerSeries.invOfUnit (eulerProd 2 (NeZero.ne 2)) 1) ^ 13) := by
          ring
    _ = PowerSeries.X * (eulerProd 4 (NeZero.ne 4) ^ 26 * eulerProd 16 (NeZero.ne 16) ^ 2 *
          PowerSeries.invOfUnit (eulerProd 8 (NeZero.ne 8)) 1 ^ 13) := by
          rw [h1, h2]; ring

/-- The linear operator $U(f) := U_4(\mathcal{A} \cdot f)$. -/
noncomputable def UOp : PowerSeries ℤ →ₗ[ℤ] PowerSeries ℤ where
  toFun f := U4Op (ASeries * f)
  map_add' f g := by rw [mul_add, map_add]
  map_smul' c f := by
    change U4Op (ASeries * (c • f)) = c • U4Op (ASeries * f)
    rw [mul_smul_comm, map_smul]

/-- Explicit defining formula for `Papers.arxiv_2207_06712.UOp`. -/
theorem UOp_def (f : PowerSeries ℤ) : UOp f = U4Op (ASeries * f) := by rfl

/-- Recurrence $U(L_\alpha) = L_{\alpha+1}$ for all $\alpha \in \mathbb{N}$
(generalizing the $\alpha \ge 1$ lemma in the source paper). -/
theorem UOp_LSeries (α : ℕ) : UOp (LSeries α) = LSeries (α + 1) := by
  rw [UOp_def, LSeries_def,
    show ASeries * (prefactorLSeries *
        (PowerSeries.X * PowerSeries.dissect (4 ^ α) (lambdaSeq α) (diamondSeries 7))) =
      PowerSeries.expand 4 (NeZero.ne 4) prefactorLSeries *
        (PowerSeries.X ^ 2 * PowerSeries.dissect (4 ^ α) (lambdaSeq α) (diamondSeries 7)) by
      rw [← mul_assoc, ASeries_mul_prefactorLSeries]; ring,
    U4Op_expand_four_mul, LSeries_def]
  congr 1
  ext n
  rcases n with _ | m
  · simp [PowerSeries.coeff_X_pow_mul']
  · rw [coeff_U4Op, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
    have h4 : 2 ≤ 4 * (m + 1) := by omega
    simp only [h4, ↓reduceIte, PowerSeries.coeff_dissect]
    have hidx : 4 ^ α * (4 * (m + 1) - 2) + lambdaSeq α =
        4 ^ (α + 1) * m + lambdaSeq (α + 1) := by
      have hlam := four_pow_succ_sub_two_mul_add_lambdaSeq α
      have hle : 2 * 4 ^ α ≤ 4 ^ (α + 1) := by rw [pow_succ]; omega
      have h4m : 2 ≤ 4 * (m + 1) := by omega
      zify [hle, h4m] at hlam ⊢
      calc (4 : ℤ) ^ α * (4 * ((m : ℤ) + 1) - 2) + (lambdaSeq α : ℤ)
          = 4 ^ (α + 1) * (m : ℤ) + (4 ^ (α + 1) - 2 * 4 ^ α + (lambdaSeq α : ℤ)) := by
            rw [pow_succ]; ring
        _ = 4 ^ (α + 1) * (m : ℤ) + (lambdaSeq (α + 1) : ℤ) := by rw [hlam]
    rw [hidx]

/-! ### 3. Hauptmodul $x$ and Modular Equation Coefficients $a_j$ -/

/-- The Hauptmodul
$x = q \frac{(q^2;q^2)_\infty^2 (q^8;q^8)_\infty^4}{(q;q)_\infty^4 (q^4;q^4)_\infty^2}$
on $\Gamma_0(8)$. -/
noncomputable def xSeries : PowerSeries ℤ :=
  PowerSeries.X * eulerProd 2 (NeZero.ne 2) ^ 2 * eulerProd 8 (NeZero.ne 8) ^ 4 *
    PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1 ^ 4 *
    PowerSeries.invOfUnit (eulerProd 4 (NeZero.ne 4)) 1 ^ 2

/-- Explicit defining formula for `Papers.arxiv_2207_06712.xSeries`. -/
theorem xSeries_def :
    xSeries = PowerSeries.X * eulerProd 2 (NeZero.ne 2) ^ 2 * eulerProd 8 (NeZero.ne 8) ^ 4 *
      PowerSeries.invOfUnit (eulerProd 1 one_ne_zero) 1 ^ 4 *
      PowerSeries.invOfUnit (eulerProd 4 (NeZero.ne 4)) 1 ^ 2 := by rfl

/-- Constant coefficient of `xSeries` is $0$. -/
@[simp, grind =]
theorem constantCoeff_xSeries : PowerSeries.constantCoeff xSeries = 0 := by
  simp [xSeries_def]

/-- Linear coefficient of `xSeries` is $1$. -/
@[simp, grind =]
theorem coeff_one_xSeries : xSeries.coeff 1 = 1 := by
  rw [xSeries_def, mul_assoc PowerSeries.X, mul_assoc PowerSeries.X, mul_assoc PowerSeries.X,
    ← pow_one (PowerSeries.X : PowerSeries ℤ), PowerSeries.coeff_X_pow_mul']
  simp

/-- The modular equation coefficient polynomials $a_j(\tau)$ for $0 \le j \le 3$. -/
noncomputable def aSeries (j : Fin 4) : PowerSeries ℤ :=
  let base := -(xSeries + 20 • xSeries ^ 2 + 128 • xSeries ^ 3 + 256 • xSeries ^ 4)
  match j with
  | ⟨0, _⟩ => base
  | ⟨1, _⟩ => 16 • base
  | ⟨2, _⟩ => 80 • base
  | ⟨3, _⟩ => 128 • base

/-- Explicit defining formula for `Papers.arxiv_2207_06712.aSeries`. -/
theorem aSeries_def (j : Fin 4) :
    aSeries j =
      let base := -(xSeries + 20 • xSeries ^ 2 + 128 • xSeries ^ 3 + 256 • xSeries ^ 4)
      match j with
      | ⟨0, _⟩ => base
      | ⟨1, _⟩ => 16 • base
      | ⟨2, _⟩ => 80 • base
      | ⟨3, _⟩ => 128 • base := by rfl

/-- The $2$-adic valuation exponent function $\phi(j, k)$ for $0 \le j \le 3$ and $1 \le k \le 4$.
-/
@[expose] def phiExp (j k : ℕ) : ℕ :=
  if j = 0 then
    match k with
    | 1 => 0
    | 2 => 2
    | 3 => 7
    | 4 => 8
    | _ => 0
  else (4 * k + 2 * j + 1) / 2

/-- Explicit defining formula for `Papers.arxiv_2207_06712.phiExp`. -/
theorem phiExp_def (j k : ℕ) :
    phiExp j k =
      if j = 0 then
        match k with
        | 1 => 0
        | 2 => 2
        | 3 => 7
        | 4 => 8
        | _ => 0
      else (4 * k + 2 * j + 1) / 2 := by rfl

/-- Integer multipliers $a(j, k)$ in $a_j = \sum_{k=1}^4 a(j, k) 2^{\phi(j, k)} x^k$. -/
@[expose] def aCoeff (j k : ℕ) : ℤ :=
  let c0 : ℤ := match k with
    | 1 => -1
    | 2 => -5
    | 3 => -1
    | 4 => -1
    | _ => 0
  match j with
  | 0 => c0
  | 1 => match k with
    | 1 => -2
    | 2 => -10
    | 3 => -16
    | 4 => -8
    | _ => 0
  | 2 => match k with
    | 1 => -5
    | 2 => -25
    | 3 => -40
    | 4 => -20
    | _ => 0
  | 3 => match k with
    | 1 => -4
    | 2 => -20
    | 3 => -32
    | 4 => -16
    | _ => 0
  | _ => 0

/-- Expansion $a_j = \sum_{k=1}^4 a(j, k) 2^{\phi(j, k)} x^k$. -/
theorem aSeries_eq_sum (j : Fin 4) :
    aSeries j = ∑ k ∈ Finset.Icc 1 4, (aCoeff j.1 k * (2 : ℤ) ^ phiExp j.1 k) • xSeries ^ k := by
  rw [show (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide]
  fin_cases j <;>
    · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, aSeries_def, aCoeff,
        phiExp_def, pow_one, zsmul_eq_mul, nsmul_eq_mul]
      norm_num
      ring

end Papers.arxiv_2207_06712

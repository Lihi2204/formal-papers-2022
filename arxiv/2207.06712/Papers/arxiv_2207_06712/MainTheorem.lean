module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James A. Sellers, Nicolas Allen Smoot, "On the Divisibility of 7-Elongated Plane Partition
Diamonds by Powers of 8", arXiv:2207.06712 (v1), https://arxiv.org/abs/2207.06712. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_06712.MainLemma
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Tactic.Ring

/-!
# Divisibility of $7$-Elongated Plane Partition Diamonds by Powers of $8$

Defines the exponent $\theta(n) = \lfloor (8n - 5)/4 \rfloor$ and the $U$-stable integer
polynomial subspace $\mathcal{V}$, and proves the three main theorems of `arXiv:2207.06712v1`:
Theorem 4.1 (`bigtheorem`), Theorem 1.2 (`Thmmaintoc`), and Theorem 1.1 (`Thm12`), together with
concrete non-vacuity checks including $d_7(3) = 2376$.

## Main declarations

- `Papers.arxiv_2207_06712.thetaExp`: $2$-adic valuation exponent
  $\theta(n) = \lfloor (8n - 5)/4 \rfloor$.
- `Papers.arxiv_2207_06712.VSpace`: submodule $\mathcal{V}$ of integer polynomials
  $\sum_{n=1}^N s(n) 2^{\theta(n)} x^n$.
- `Papers.arxiv_2207_06712.bigtheorem`: **Theorem 4.1** ($\frac{1}{8} U(f) \in \mathcal{V}$ for
  every $f \in \mathcal{V}$).
- `Papers.arxiv_2207_06712.Thmmaintoc`, `Papers.arxiv_2207_06712.LSeries_mem_eight_pow_VSpace`:
  **Theorem 1.2** ($\frac{1}{8^\alpha} L_\alpha \in \mathcal{V} \subseteq \mathbb{Z}[x]$ for
  all $\alpha \ge 1$).
- `Papers.arxiv_2207_06712.Thm12`, `Papers.arxiv_2207_06712.Thm12_int`: **Theorem 1.1**
  ($3n \equiv 1 \pmod{4^\alpha} \implies 8^\alpha \mid d_7(n)$ for all $n, \alpha \ge 1$).
- `Papers.arxiv_2207_06712.xSeries_mem_VSpace`,
  `Papers.arxiv_2207_06712.diamondCount_seven_three_eq`,
  `Papers.arxiv_2207_06712.LSeries_one_ne_zero`:
  non-vacuity and concrete arithmetic witnesses.

## Source correspondence

- `main.tex` (arXiv:2207.06712v1):
  - Section 1: Theorem 1.1, Theorem 1.2.
  - Section 4: $\theta(n)$, $\mathcal{V}$, Theorem 4.1, proofs of Theorems 1.2 and 1.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_06712

open PowerSeries

/-! ### 1. The Exponent $\theta(n)$ and Subspace $\mathcal{V}$ -/

/-- Exponent $\theta(n) = \lfloor (8n - 5)/4 \rfloor$ defining the $2$-adic filtration on
$\mathcal{V}$. -/
@[expose] def thetaExp (n : ℕ) : ℕ := (8 * n - 5) / 4

/-- Explicit defining formula for `Papers.arxiv_2207_06712.thetaExp`. -/
theorem thetaExp_def (n : ℕ) : thetaExp n = (8 * n - 5) / 4 := rfl

@[simp, grind =]
theorem thetaExp_one : thetaExp 1 = 0 := by decide

@[simp, grind =]
theorem thetaExp_two : thetaExp 2 = 2 := by decide

/-- Valuation compatibility $\pi(n, r) + \theta(n) \ge \theta(r) + 3$ for all $n \ge 1$ and
$r \ge \lceil (n + 1)/4 \rceil$. -/
theorem piExp_add_thetaExp_ge {n r : ℕ} (hn : 1 ≤ n) (hr : (n + 4) / 4 ≤ r) :
    thetaExp r + 3 ≤ piExp n r + thetaExp n := by
  by_cases hn1 : n = 1
  · subst hn1; simp [piExp_one, thetaExp_def]
  · by_cases hn2 : n = 2
    · subst hn2; simp [piExp_two, thetaExp_def]
    · have hn3 : 3 ≤ n := by omega
      rw [piExp_ge_three hn3]
      simp only [thetaExp_def]
      omega

/-- The subspace $\mathcal{V} \subseteq \mathbb{Z}\llbracket q \rrbracket$ of finite linear
combinations $\sum_{n=1}^N s(n) 2^{\theta(n)} x^n$. -/
def VSpace : Submodule ℤ (PowerSeries ℤ) where
  carrier :=
    {f | ∃ (N : ℕ) (s : ℕ → ℤ),
      f = ∑ n ∈ Finset.Icc 1 N, (s n * (2 : ℤ) ^ thetaExp n) • xSeries ^ n}
  zero_mem' := ⟨0, fun _ ↦ 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨N₁, s₁, rfl⟩ ⟨N₂, s₂, rfl⟩
    refine ⟨max N₁ N₂,
      fun n ↦ (if n ≤ N₁ then s₁ n else 0) + (if n ≤ N₂ then s₂ n else 0), ?_⟩
    have hsplit : ∀ (M K : ℕ) (hMK : M ≤ K) (t : ℕ → ℤ),
        ∑ n ∈ Finset.Icc 1 M, (t n * (2 : ℤ) ^ thetaExp n) • xSeries ^ n =
          ∑ n ∈ Finset.Icc 1 K,
            ((if n ≤ M then t n else 0) * (2 : ℤ) ^ thetaExp n) • xSeries ^ n := by
      intro M K hMK t
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hMK)]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.mem_Icc] at hn
        simp only [hn.2, ↓reduceIte]
      · intro n hn hnot
        simp only [Finset.mem_Icc] at hn hnot
        have hgt : ¬ n ≤ M := fun hle ↦ hnot ⟨hn.1, hle⟩
        simp [hgt]
    rw [hsplit N₁ (max N₁ N₂) (le_max_left _ _) s₁,
      hsplit N₂ (max N₁ N₂) (le_max_right _ _) s₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← add_smul, add_mul]
  smul_mem' := by
    rintro c _ ⟨N, s, rfl⟩
    refine ⟨N, fun n ↦ c * s n, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_smul, mul_assoc]

/-- Characterization of membership in `Papers.arxiv_2207_06712.VSpace`. -/
theorem mem_VSpace_iff {f : PowerSeries ℤ} :
    f ∈ VSpace ↔
      ∃ (N : ℕ) (s : ℕ → ℤ),
        f = ∑ n ∈ Finset.Icc 1 N, (s n * (2 : ℤ) ^ thetaExp n) • xSeries ^ n := by
  rfl

/-- Every scaled power `(c * (2 : ℤ) ^ thetaExp n) • xSeries ^ n` with `1 ≤ n` belongs to
`VSpace`. -/
theorem basis_mem_VSpace {n : ℕ} (hn : 1 ≤ n) (c : ℤ) :
    (c * (2 : ℤ) ^ thetaExp n) • xSeries ^ n ∈ VSpace := by
  rw [mem_VSpace_iff]
  refine ⟨n, fun m ↦ if m = n then c else 0, ?_⟩
  have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hfun : ∀ m ∈ Finset.Icc 1 n,
      ((if m = n then c else 0) * (2 : ℤ) ^ thetaExp m) • xSeries ^ m =
        if m = n then (c * (2 : ℤ) ^ thetaExp n) • xSeries ^ n else 0 := by
    intro m _
    split_ifs with hm
    · subst hm; rfl
    · simp
  rw [Finset.sum_congr rfl hfun, Finset.sum_ite_eq']
  simp [hmem]

/-! ### 2. Stability of $\mathcal{V}$ under $\frac{1}{8} U$ and Induction on $\alpha$ -/

private lemma bigtheorem_basis {n : ℕ} (hn : 1 ≤ n) (c : ℤ) :
    ∃ g ∈ VSpace, UOp ((c * (2 : ℤ) ^ thetaExp n) • xSeries ^ n) = (8 : ℤ) • g := by
  obtain ⟨N, h, hh⟩ := mainlemmag n
  let g : PowerSeries ℤ :=
    ∑ r ∈ Finset.Icc ((n + 4) / 4) N,
      ((c * h r * (2 : ℤ) ^ (piExp n r + thetaExp n - (thetaExp r + 3))) *
        (2 : ℤ) ^ thetaExp r) • xSeries ^ r
  refine ⟨g, ?_, ?_⟩
  · refine VSpace.sum_mem fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hr1 : 1 ≤ r := by omega
    exact basis_mem_VSpace hr1 _
  · rw [LinearMap.map_smul, hh, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hge := piExp_add_thetaExp_ge hn hr.1
    rw [smul_smul, smul_smul]
    congr 1
    calc (c * (2 : ℤ) ^ thetaExp n) * (h r * (2 : ℤ) ^ piExp n r)
        = (c * h r) * (2 : ℤ) ^ (piExp n r + thetaExp n) := by
          rw [pow_add]; ring
      _ = (c * h r) *
            ((2 : ℤ) ^ (piExp n r + thetaExp n - (thetaExp r + 3) + (thetaExp r + 3))) := by
          rw [Nat.sub_add_cancel hge]
      _ = 8 * (c * h r * (2 : ℤ) ^ (piExp n r + thetaExp n - (thetaExp r + 3)) *
            (2 : ℤ) ^ thetaExp r) := by
          rw [pow_add, pow_add (2 : ℤ) (thetaExp r) 3, show (2 : ℤ) ^ 3 = 8 by norm_num]
          ring

/-- Stability of $\mathcal{V}$ under $\frac{1}{8} U$: for every $f \in \mathcal{V}$,
$U(f) = 8 g$ for some $g \in \mathcal{V}$. -/
theorem bigtheorem {f : PowerSeries ℤ} (hf : f ∈ VSpace) :
    ∃ g ∈ VSpace, UOp f = (8 : ℤ) • g := by
  rw [mem_VSpace_iff] at hf
  obtain ⟨N, s, rfl⟩ := hf
  have hterm : ∀ n : ℕ,
      ∃ g_n ∈ VSpace,
        1 ≤ n → UOp ((s n * (2 : ℤ) ^ thetaExp n) • xSeries ^ n) = (8 : ℤ) • g_n := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨g_n, hgV, hgU⟩ := bigtheorem_basis hn (s n)
      exact ⟨g_n, hgV, fun _ ↦ hgU⟩
    · exact ⟨0, VSpace.zero_mem, fun h ↦ absurd h hn⟩
  choose g_fn hg_mem hg_eq using hterm
  refine ⟨∑ n ∈ Finset.Icc 1 N, g_fn n,
    VSpace.sum_mem fun n _ ↦ hg_mem n, ?_⟩
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n hn ↦ hg_eq n (Finset.mem_Icc.mp hn).1

/-- Base case $\alpha = 1$: $\frac{1}{8} L_1 \in \mathcal{V}$. -/
theorem LSeries_one_mem_eight_VSpace :
    ∃ g ∈ VSpace, LSeries 1 = (8 : ℤ) • g := by
  have hl1_sum : LSeries 1 =
      ∑ r ∈ Finset.Icc 1 18, (l1Coeffs.getD r 0) • xSeries ^ r := by
    rw [LSeries_one_eq, evalIntList_eq_sum, show l1Coeffs.length = 18 + 1 by decide,
      Finset.sum_range_succ', show l1Coeffs.getD 0 0 = 0 by decide, zero_smul, add_zero,
      ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm 1]
  have hdvd : ∀ r : ℕ,
      ∃ q : ℤ, r ∈ Finset.Icc 1 18 → l1Coeffs.getD r 0 = 8 * (q * (2 : ℤ) ^ thetaExp r) := by
    intro r
    by_cases hr : r ∈ Finset.Icc 1 18
    · obtain ⟨q, hq⟩ := two_pow_dvd_l1Coeffs r hr
      refine ⟨q, fun _ ↦ ?_⟩
      rw [hq, show (8 * r - 5) / 4 = thetaExp r from rfl, pow_add, show (2 : ℤ) ^ 3 = 8 by norm_num]
      ring
    · exact ⟨0, fun h ↦ absurd h hr⟩
  choose q hq using hdvd
  let g : PowerSeries ℤ :=
    ∑ r ∈ Finset.Icc 1 18, (q r * (2 : ℤ) ^ thetaExp r) • xSeries ^ r
  refine ⟨g, ?_, ?_⟩
  · refine VSpace.sum_mem fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    exact basis_mem_VSpace hr.1 _
  · rw [hl1_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [smul_smul, hq r hr]

/-- Inductive membership: for all $\alpha \ge 1$, $L_\alpha = 8^\alpha g$ for some
$g \in \mathcal{V}$. -/
theorem LSeries_mem_eight_pow_VSpace :
    ∀ {α : ℕ}, 1 ≤ α → ∃ g ∈ VSpace, LSeries α = (8 : ℤ) ^ α • g := by
  intro α hα
  induction α, hα using Nat.le_induction with
  | base =>
    simpa using LSeries_one_mem_eight_VSpace
  | succ k _ ih =>
    obtain ⟨g, hgV, hgL⟩ := ih
    obtain ⟨g', hg'V, hg'U⟩ := bigtheorem hgV
    refine ⟨g', hg'V, ?_⟩
    rw [← UOp_LSeries k, hgL, LinearMap.map_smul, hg'U, smul_smul, pow_succ]

/-! ### 3. Main Theorems (Theorems 1.2 and 1.1) and Concrete Non-Vacuity -/

/-- Polynomial membership in powers of $8$: for all $\alpha \ge 1$,
$\frac{1}{8^\alpha} L_\alpha \in \mathbb{Z}[x]$, realized via an explicit polynomial
$p \in \mathbb{Z}[X]$ satisfying $L_\alpha = 8^\alpha p(x)$. -/
theorem Thmmaintoc {α : ℕ} (hα : 1 ≤ α) :
    ∃ p : Polynomial ℤ, LSeries α = (8 : ℤ) ^ α • Polynomial.aeval xSeries p := by
  obtain ⟨g, hgV, hgL⟩ := LSeries_mem_eight_pow_VSpace hα
  rw [mem_VSpace_iff] at hgV
  obtain ⟨N, s, rfl⟩ := hgV
  refine ⟨∑ n ∈ Finset.Icc 1 N,
    Polynomial.C (s n * (2 : ℤ) ^ thetaExp n) * Polynomial.X ^ n, ?_⟩
  rw [hgL, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, zsmul_eq_mul]

/-- Coefficient-wise divisibility over $\mathbb{Z}$:
for $n, \alpha \ge 1$ with $3n \equiv 1 \pmod{4^\alpha}$, $8^\alpha \mid d_7(n)$. -/
theorem Thm12_int {n α : ℕ} (hn : 1 ≤ n) (hα : 1 ≤ α) (hmod : 3 * n ≡ 1 [MOD 4 ^ α]) :
    (8 : ℤ) ^ α ∣ diamondCoeff 7 n := by
  obtain ⟨g, _, hgL⟩ := LSeries_mem_eight_pow_VSpace hα
  have hle : lambdaSeq α ≤ n := lambdaSeq_le_of_modEq hα hn hmod
  have hcop : Nat.Coprime 3 (4 ^ α) := (by decide : Nat.Coprime 3 4).pow_right α
  have hdvd_diff : 4 ^ α ∣ n - lambdaSeq α := by
    have hmod_lam : 3 * n ≡ 3 * lambdaSeq α [MOD 4 ^ α] :=
      hmod.trans (three_mul_lambdaSeq_modEq α).symm
    have hmul_dvd : 4 ^ α ∣ 3 * n - 3 * lambdaSeq α :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 3 hle)).mp hmod_lam.symm
    rw [← Nat.mul_sub_left_distrib] at hmul_dvd
    exact hcop.symm.dvd_of_dvd_mul_left hmul_dvd
  obtain ⟨m, hm⟩ := hdvd_diff
  have hn_eq : n = 4 ^ α * m + lambdaSeq α := by omega
  have hS : PowerSeries.X * PowerSeries.dissect (4 ^ α) (lambdaSeq α) (diamondSeries 7) =
      (8 : ℤ) ^ α • (PowerSeries.invOfUnit prefactorLSeries 1 * g) := by
    have hinv : PowerSeries.invOfUnit prefactorLSeries 1 * prefactorLSeries = 1 :=
      PowerSeries.invOfUnit_mul _ 1 (by simp)
    calc PowerSeries.X * PowerSeries.dissect (4 ^ α) (lambdaSeq α) (diamondSeries 7)
        = (PowerSeries.invOfUnit prefactorLSeries 1 * prefactorLSeries) *
            (PowerSeries.X * PowerSeries.dissect (4 ^ α) (lambdaSeq α) (diamondSeries 7)) := by
          rw [hinv, one_mul]
      _ = PowerSeries.invOfUnit prefactorLSeries 1 * LSeries α := by
          rw [mul_assoc, ← LSeries_def]
      _ = PowerSeries.invOfUnit prefactorLSeries 1 * ((8 : ℤ) ^ α • g) := by rw [hgL]
      _ = (8 : ℤ) ^ α • (PowerSeries.invOfUnit prefactorLSeries 1 * g) := by
          rw [mul_smul_comm]
  have hcoeff := congrArg (fun s : PowerSeries ℤ ↦ s.coeff (m + 1)) hS
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_dissect, ← hn_eq, ← diamondCoeff_def,
    map_smul, smul_eq_mul] at hcoeff
  exact ⟨_, hcoeff⟩

/-- Divisibility of $7$-elongated plane partition diamonds by powers of $8$: for
$n, \alpha \in \mathbb{Z}_{\ge 1}$ with $3n \equiv 1 \pmod{4^\alpha}$, $8^\alpha \mid d_7(n)$. -/
theorem Thm12 {n α : ℕ} (hn : 1 ≤ n) (hα : 1 ≤ α) (hmod : 3 * n ≡ 1 [MOD 4 ^ α]) :
    8 ^ α ∣ diamondCount 7 n := by
  have hdvd : ((8 ^ α : ℕ) : ℤ) ∣ (diamondCount 7 n : ℤ) := by
    rw [coe_diamondCount]
    exact_mod_cast Thm12_int hn hα hmod
  exact Int.natCast_dvd_natCast.mp hdvd

private lemma LSeries_one_coeff_one : (LSeries 1).coeff 1 = diamondCoeff 7 3 := by
  rw [LSeries_def, PowerSeries.coeff_mul,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide)]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_prefactorLSeries,
    show lambdaSeq 1 = 3 by decide]

/-- Non-vacuity and concrete arithmetic check: $d_7(3) = 2376$ and $8 \mid d_7(3)$. -/
theorem diamondCount_seven_three_eq : diamondCount 7 3 = 2376 ∧ 8 ∣ diamondCount 7 3 := by
  have h2 : (evalIntList l1Coeffs xSeries).coeff 1 = 2376 := by
    rw [l1Coeffs_def, evalIntList_cons, map_zero, zero_add, evalIntList_cons,
      PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide)]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_xSeries, coeff_one_xSeries,
      map_ofNat]
  have hd : diamondCoeff 7 3 = 2376 := by
    rw [← LSeries_one_coeff_one, LSeries_one_eq, h2]
  have hc : diamondCount 7 3 = 2376 := by
    apply Nat.cast_injective (R := ℤ)
    rw [coe_diamondCount, hd]
    norm_num
  refine ⟨hc, ?_⟩
  simpa using Thm12 (n := 3) (α := 1) (by decide) (by decide) (by decide)

/-- Explicit non-triviality witness for `VSpace`: $x \in \mathcal{V}$ and $x \ne 0$. -/
theorem xSeries_mem_VSpace : xSeries ∈ VSpace ∧ xSeries ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have hb := basis_mem_VSpace (n := 1) le_rfl 1
    simpa [thetaExp_one] using hb
  · intro h
    have hc := congrArg (fun s : PowerSeries ℤ ↦ s.coeff 1) h
    simp [coeff_one_xSeries] at hc

/-- Non-vacuity check: $L_1 \neq 0$ in $\mathbb{Z}\llbracket q \rrbracket$. -/
theorem LSeries_one_ne_zero : LSeries 1 ≠ 0 := by
  intro h
  have hc := congrArg (fun s : PowerSeries ℤ ↦ s.coeff 1) h
  have hd : diamondCoeff 7 3 = 2376 := by
    rw [← coe_diamondCount, diamondCount_seven_three_eq.1]
    norm_num
  rw [LSeries_one_coeff_one, hd] at hc
  simp at hc

end Papers.arxiv_2207_06712

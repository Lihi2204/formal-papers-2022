module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyam Murthy, Srinivas Vivek, "Driver
   Locations Harvesting Attack on pRide", arXiv:2210.13263, https://arxiv.org/abs/2210.13263,
   DOI: https://doi.org/10.1007/978-3-031-23020-2_36. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Asymptotic Coprimality Probability (`1 / ζ(k)` and `6 / π²`)

Formalizes the number-theoretic remark in Section 3.1 (`tvt:retr_dist`, `main.tex:552-555`) of
Shyam Murthy and Srinivas Vivek, *Driver Locations Harvesting Attack on pRide* (`arXiv:2210.13263`),
which cites that the probability that `k` randomly chosen positive integers are mutually coprime
is `1 / ζ(k)` (`6 / π² ≈ 60.8%` for `k = 2`).

## Main definitions

* `Papers.arxiv_2210_13263.coprimeTupleCount`: the number of `k`-tuples in `{1, ..., N}^k`
  whose greatest common divisor is `1`.
* `Papers.arxiv_2210_13263.riemannZetaNat`: the real Riemann zeta series
  `ζ(k) = ∑' n : ℕ, 1 / (n : ℝ)^k` for natural arguments `k ≥ 2`.

## Main results

* `Papers.arxiv_2210_13263.coprimeTupleCount_eq_sum_moebius`: exact Möbius-inversion identity
  `coprimeTupleCount k N = ∑ d ∈ Finset.Icc 1 N, μ(d) * (N / d)^k`.
* `Papers.arxiv_2210_13263.tsum_moebius_div_pow_eq_inv_zeta`: Dirichlet-product inversion
  `∑' d : ℕ, μ(d) / d^k = (riemannZetaNat k)⁻¹` for every `k ≥ 2`.
* `Papers.arxiv_2210_13263.tendsto_coprime_density`: for every `k ≥ 2`, the asymptotic natural
  density of coprime `k`-tuples in `{1, ..., N}^k` equals `(riemannZetaNat k)⁻¹`
  (`main.tex:552-553`).
* `Papers.arxiv_2210_13263.riemannZetaNat_two` and
  `Papers.arxiv_2210_13263.tendsto_coprime_pair_density`: for `k = 2`, `ζ(2) = π² / 6` and the
  asymptotic density of coprime pairs equals `6 / π²` (`main.tex:553-554`).
* `Papers.arxiv_2210_13263.six_div_pi_sq_bounds`: `60 / 100 < 6 / π² < 61 / 100`
  ("about 60% of cases", `main.tex:554`).
-/

public section

namespace Papers.arxiv_2210_13263

open Filter Topology
open scoped ArithmeticFunction.Moebius

/-- Number of `k`-tuples `(v₀, ..., v_{k-1}) ∈ {1, ..., N}^k` (indexed via `Fin N` shifted by `1`)
whose greatest common divisor equals `1`. -/
def coprimeTupleCount (k N : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin k → Fin N =>
    Finset.univ.gcd (fun i => (v i).val + 1) = 1).card

/-- The real Riemann zeta series `ζ(k) = ∑' n : ℕ, 1 / (n : ℝ) ^ k` (for `k ≥ 2`, the `n = 0`
term is `0`). -/
noncomputable def riemannZetaNat (k : ℕ) : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ k

private lemma sum_moebius_divisors (m : ℕ) :
    ∑ d ∈ m.divisors, (μ d : ℤ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [← h, ← Nat.sum_divisorsAntidiagonal (f := fun d _ => (μ d : ℤ))]
  apply Finset.sum_congr rfl
  intro x hx
  rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hmul, hm0⟩
  have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul (by rwa [hmul])
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]

private lemma card_fin_multiples (N d : ℕ) (hd : 1 ≤ d) :
    (Finset.univ.filter fun a : Fin N => d ∣ a.val + 1).card = N / d := by
  have hd0 : 0 < d := hd
  refine (Fintype.card_coe _).symm.trans ((Fintype.card_congr ?_).trans (Fintype.card_fin (N / d)))
  refine
    { toFun := fun ⟨a, ha⟩ =>
        ⟨(a.val + 1) / d - 1, by
          have hdvd : d ∣ a.val + 1 := (Finset.mem_filter.mp ha).2
          have hpos : 0 < (a.val + 1) / d :=
            Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdvd) hd0
          have hle : (a.val + 1) / d ≤ N / d := Nat.div_le_div_right a.isLt
          omega⟩
      invFun := fun (j : Fin (N / d)) =>
        ⟨⟨(j.val + 1) * d - 1, by
          have hmul : (j.val + 1) * d ≤ (N / d) * d := Nat.mul_le_mul_right d j.isLt
          have hle : (N / d) * d ≤ N := Nat.div_mul_le_self N d
          have hpos : 0 < (j.val + 1) * d := Nat.mul_pos (Nat.succ_pos _) hd0
          omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hpos : 0 < (j.val + 1) * d := Nat.mul_pos (Nat.succ_pos _) hd0
          rw [Nat.sub_add_cancel hpos]
          exact dvd_mul_left d _⟩
      left_inv := fun ⟨a, ha⟩ => by
        ext
        dsimp only
        have hdvd : d ∣ a.val + 1 := (Finset.mem_filter.mp ha).2
        have hpos : 0 < (a.val + 1) / d :=
          Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdvd) hd0
        rw [Nat.sub_add_cancel hpos, Nat.div_mul_cancel hdvd]
        omega
      right_inv := fun j => by
        ext
        dsimp only
        have hpos : 0 < (j.val + 1) * d := Nat.mul_pos (Nat.succ_pos _) hd0
        rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel _ hd0]
        omega }

private lemma card_tuple_multiples (k N d : ℕ) (hd : 1 ≤ d) :
    (Finset.univ.filter fun v : Fin k → Fin N =>
      ∀ i : Fin k, d ∣ (v i).val + 1).card = (N / d) ^ k := by
  have heq : (Finset.univ.filter fun v : Fin k → Fin N => ∀ i : Fin k, d ∣ (v i).val + 1) =
      Fintype.piFinset fun _ : Fin k => Finset.univ.filter fun a : Fin N => d ∣ a.val + 1 := by
    ext v
    simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset_const, card_fin_multiples N d hd]

/-- Exact Möbius-inversion formula for the count of coprime `k`-tuples in `{1, ..., N}^k`:
for every `k ≥ 1` and `N : ℕ`,
`coprimeTupleCount k N = ∑ d ∈ Finset.Icc 1 N, μ(d) * (N / d)^k`. -/
theorem coprimeTupleCount_eq_sum_moebius {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (coprimeTupleCount k N : ℤ) =
      ∑ d ∈ Finset.Icc 1 N, (μ d : ℤ) * ((N / d : ℕ) : ℤ) ^ k := by
  unfold coprimeTupleCount
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hstep1 :
      (∑ v : Fin k → Fin N,
          if Finset.univ.gcd (fun i => (v i).val + 1) = 1 then (1 : ℤ) else 0) =
      ∑ v : Fin k → Fin N,
        ∑ d ∈ Finset.Icc 1 N,
          if d ∣ Finset.univ.gcd (fun i => (v i).val + 1) then (μ d : ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro v _
    set g := Finset.univ.gcd (fun i => (v i).val + 1)
    rw [← sum_moebius_divisors g]
    have hg_le : g ≤ N := by
      have i0 : Fin k := ⟨0, hk⟩
      have hdvd : g ∣ (v i0).val + 1 := Finset.gcd_dvd (Finset.mem_univ i0)
      exact le_trans (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (v i0).isLt
    have hg_ne : g ≠ 0 := by
      intro h0
      have i0 : Fin k := ⟨0, hk⟩
      have hdvd : g ∣ (v i0).val + 1 := Finset.gcd_dvd (Finset.mem_univ i0)
      rw [h0, zero_dvd_iff] at hdvd
      omega
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, _⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hg_ne)
      exact ⟨⟨hd_pos, le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hg_ne) hdvd) hg_le⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, hg_ne⟩
  rw [hstep1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  simp only [Finset.dvd_gcd_iff, Finset.mem_univ, forall_true_left]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_tuple_multiples k N d hd1,
      mul_comm]
  push_cast
  rfl

private lemma abs_moebius_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

/-- For every `k ≥ 2`, the Dirichlet series of the Möbius function at `k` equals
`(riemannZetaNat k)⁻¹`. -/
theorem tsum_moebius_div_pow_eq_inv_zeta {k : ℕ} (hk : 2 ≤ k) :
    (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ k) = (riemannZetaNat k)⁻¹ := by
  have hk0 : k ≠ 0 := by omega
  have hs1 : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ k) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hs1_norm : Summable (fun m : ℕ => ‖(1 : ℝ) / (m : ℝ) ^ k‖) :=
    hs1.congr fun m => (Real.norm_of_nonneg (by positivity)).symm
  have hs2_norm : Summable (fun d : ℕ => ‖(μ d : ℝ) / (d : ℝ) ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) hs1
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (abs_moebius_le_one d) (by positivity)
  have hprod_eq_one : riemannZetaNat k * (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ k) = 1 := by
    unfold riemannZetaNat
    rw [tsum_mul_tsum_of_summable_norm hs1_norm hs2_norm]
    let F : ℕ × ℕ → ℝ := fun p => ((1 : ℝ) / (p.1 : ℝ) ^ k) * ((μ p.2 : ℝ) / (p.2 : ℝ) ^ k)
    have hF_sum : Summable F :=
      Summable.of_norm_bounded (hs1_norm.mul_of_nonneg hs2_norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) fun p => by
        dsimp only [F]
        rw [norm_mul]
    have hF_eq : ∀ p : ℕ × ℕ, F p = (μ p.2 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ k := by
      intro p
      dsimp only [F]
      rw [Nat.cast_mul, mul_pow]
      ring
    rw [← (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 * p.2)).tsum_eq F]
    have hsig_sum : Summable (F ∘ Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 * p.2)) :=
      (Equiv.sigmaFiberEquiv _).summable_iff.mpr hF_sum
    change ∑' c, (F ∘ Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 * p.2)) c = 1
    rw [hsig_sum.tsum_sigma' (fun b => hsig_sum.comp_injective sigma_mk_injective)]
    have hfiber : ∀ n : ℕ,
        (∑' q : {p : ℕ × ℕ // p.1 * p.2 = n}, F q.1) = if n = 1 then (1 : ℝ) else 0 := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0
        simp only [zero_ne_one, ↓reduceIte]
        convert tsum_zero with q
        rw [hF_eq q.1, q.2]
        simp [hk0]
      · let e : {d : ℕ // d ∈ n.divisors} ≃ {p : ℕ × ℕ // p.1 * p.2 = n} :=
          { toFun := fun ⟨d, hd⟩ =>
              ⟨(n / d, d), Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)⟩
            invFun := fun ⟨p, hp⟩ =>
              ⟨p.2, Nat.mem_divisors.mpr ⟨⟨p.1, by rw [mul_comm, hp]⟩, hn0⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨p, hp⟩ => by
              ext
              · dsimp only
                have hp2 : 0 < p.2 := by
                  rcases Nat.eq_zero_or_pos p.2 with h | h
                  · rw [h, mul_zero] at hp; exact absurd hp.symm hn0
                  · exact h
                rw [← hp, Nat.mul_div_cancel _ hp2]
              · rfl }
        rw [← e.tsum_eq, tsum_fintype]
        have hsum :
            (∑ d : {d : ℕ // d ∈ n.divisors}, F (e d).1) =
            (∑ d ∈ n.divisors, (μ d : ℝ)) / (n : ℝ) ^ k := by
          rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_coe_sort n.divisors]
          apply Finset.sum_congr rfl
          intro d _
          rw [hF_eq (e d).1, (e d).2, div_eq_mul_inv]
          rfl
        rw [hsum]
        have hmob : (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then (1 : ℝ) else 0 := by
          have hZ := congrArg (Int.cast : ℤ → ℝ) (sum_moebius_divisors n)
          simpa using hZ
        rw [hmob]
        split_ifs with h1
        · subst h1; norm_num
        · rw [zero_div]
    simp_rw [Function.comp_apply, Equiv.sigmaFiberEquiv_apply, hfiber]
    exact tsum_ite_eq 1 (fun _ => (1 : ℝ))
  exact eq_inv_of_mul_eq_one_right hprod_eq_one

/-- **Asymptotic Coprimality Probability Theorem (`main.tex:552-553`)**:
for every `k ≥ 2`, the proportion of coprime `k`-tuples in `{1, ..., N}^k` converges to
`(riemannZetaNat k)⁻¹` as `N → ∞`. -/
theorem tendsto_coprime_density {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ => (coprimeTupleCount k N : ℝ) / (N : ℝ) ^ k) atTop
      (𝓝 ((riemannZetaNat k)⁻¹)) := by
  let f : ℕ → ℕ → ℝ := fun N d =>
    if 1 ≤ d ∧ d ≤ N then (μ d : ℝ) * ((N / d : ℕ) : ℝ) ^ k / (N : ℝ) ^ k else 0
  let g : ℕ → ℝ := fun d => (μ d : ℝ) / (d : ℝ) ^ k
  let bound : ℕ → ℝ := fun d => 1 / (d : ℝ) ^ k
  have hk1 : 1 ≤ k := by omega
  have hk0 : k ≠ 0 := by omega
  have hsum_bound : Summable bound :=
    Real.summable_one_div_nat_pow.mpr (by omega : 1 < k)
  have hbound : ∀ᶠ N in atTop, ∀ d : ℕ, ‖f N d‖ ≤ bound d := by
    filter_upwards [eventually_ge_atTop 1] with N hN d
    dsimp only [f, bound]
    split_ifs with hd
    · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd.1
      have hdiv_le : ((N / d : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (d : ℝ) := by
        rw [div_le_div_iff₀ hNpos hdpos, one_mul]
        exact_mod_cast Nat.div_mul_le_self N d
      have hpow_le : (((N / d : ℕ) : ℝ) / (N : ℝ)) ^ k ≤ (1 / (d : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) hdiv_le k
      rw [Real.norm_eq_abs, mul_div_assoc, abs_mul, ← div_pow, abs_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N / d : ℕ) : ℝ) / (N : ℝ))]
      calc |(μ d : ℝ)| * (((N / d : ℕ) : ℝ) / (N : ℝ)) ^ k
          ≤ 1 * (1 / (d : ℝ)) ^ k :=
            mul_le_mul (abs_moebius_le_one d) hpow_le (by positivity) zero_le_one
        _ = 1 / (d : ℝ) ^ k := by rw [one_mul, one_div_pow]
    · rw [norm_zero]
      positivity
  have hpt : ∀ d : ℕ, Tendsto (fun N => f N d) atTop (𝓝 (g d)) := by
    intro d
    by_cases hd0 : d = 0
    · subst hd0
      have h0 : (fun N => f N 0) = fun _ => 0 := by ext N; simp [f]
      rw [h0]
      simp only [g, ArithmeticFunction.map_zero, Int.cast_zero, zero_div]
      exact tendsto_const_nhds
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hreal : Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / (N : ℝ)) atTop
          (𝓝 (1 / (d : ℝ))) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun N : ℕ => 1 / (d : ℝ) - 1 / (N : ℝ)) (h := fun _ => 1 / (d : ℝ)) ?_
          tendsto_const_nhds ?_ ?_
        · simpa using (tendsto_const_nhds (x := (1 / (d : ℝ)))).sub
            tendsto_one_div_atTop_nhds_zero_nat
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          have hlt : N < (N / d) * d + d := Nat.lt_div_mul_add (Nat.pos_of_ne_zero hd0)
          have hltR : (N : ℝ) < ((N / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast hlt
          rw [sub_le_iff_le_add]
          have h1 : 1 / (d : ℝ) ≤ (((N / d : ℕ) : ℝ) + 1) / (N : ℝ) := by
            rw [div_le_div_iff₀ hdpos hNpos]
            nlinarith
          linarith [add_div ((N / d : ℕ) : ℝ) 1 (N : ℝ)]
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          rw [div_le_div_iff₀ hNpos hdpos, one_mul]
          exact_mod_cast Nat.div_mul_le_self N d
      have hmul : Tendsto (fun N : ℕ => (μ d : ℝ) * (((N / d : ℕ) : ℝ) / (N : ℝ)) ^ k)
          atTop (𝓝 ((μ d : ℝ) * (1 / (d : ℝ)) ^ k)) :=
        tendsto_const_nhds.mul (hreal.pow k)
      have heq_lim : (μ d : ℝ) * (1 / (d : ℝ)) ^ k = g d := by
        simp only [g, one_div_pow, mul_one_div]
      rw [heq_lim] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop d] with N hNd
      simp only [f, hd1, hNd, and_self, ↓reduceIte, div_pow, mul_div_assoc]
  have htsum := tendsto_tsum_of_dominated_convergence hsum_bound hpt hbound
  rw [tsum_moebius_div_pow_eq_inv_zeta hk] at htsum
  refine htsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  have hfin : ∑' d : ℕ, f N d = ∑ d ∈ Finset.Icc 1 N, f N d := by
    apply tsum_eq_sum
    intro d hd
    simp only [Finset.mem_Icc] at hd
    simp [f, hd]
  rw [hfin]
  have hcount : (coprimeTupleCount k N : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) ^ k := by
    have hZ := coprimeTupleCount_eq_sum_moebius hk1 N
    have hR := congrArg (Int.cast : ℤ → ℝ) hZ
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow] at hR
    exact hR
  rw [hcount, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [Finset.mem_Icc] at hd
  simp only [f, hd.1, hd.2, and_self, ↓reduceIte, div_eq_mul_inv]

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ r ∈ Finset.range (2 * n), f r =
      ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, add_assoc]

private lemma deMoivre_real (θ : ℝ) (n : ℕ) :
    ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ n =
      (Real.cos ((n : ℝ) * θ) : ℂ) + (Real.sin ((n : ℝ) * θ) : ℂ) * Complex.I := by
  induction n with
  | zero => simp
  | succ n ih =>
    have harg : ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ := by push_cast; ring
    rw [pow_succ, ih, harg, Real.cos_add, Real.sin_add]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
      ring

private lemma complex_I_pow_even_im (j : ℕ) : (Complex.I ^ (2 * j)).im = 0 := by
  rw [pow_mul, Complex.I_sq]
  have h : ((-1 : ℂ) ^ j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.ofReal_im]

private lemma complex_I_pow_odd_im (j : ℕ) :
    (Complex.I ^ (2 * j + 1)).im = (-1 : ℝ) ^ j := by
  rw [pow_succ, pow_mul, Complex.I_sq]
  have h : ((-1 : ℂ) ^ j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma sin_odd_mul_eq_sum (m : ℕ) (θ : ℝ) :
    Real.sin (((2 * m + 1 : ℕ) : ℝ) * θ) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℝ) *
          Real.cos θ ^ (2 * (m - j)) * Real.sin θ ^ (2 * j + 1) := by
  have hdm := congrArg Complex.im (deMoivre_real θ (2 * m + 1))
  have hlhs : ((Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ) : ℂ) +
      (Real.sin (((2 * m + 1 : ℕ) : ℝ) * θ) : ℂ) * Complex.I).im =
      Real.sin (((2 * m + 1 : ℕ) : ℝ) * θ) := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
    ring
  rw [hlhs] at hdm
  rw [← hdm, add_comm (Real.cos θ : ℂ), add_pow]
  have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  rw [h2, Complex.im_sum, sum_range_two_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hterm : ∀ r : ℕ,
      (((Real.sin θ : ℂ) * Complex.I) ^ r * (Real.cos θ : ℂ) ^ (2 * m + 1 - r) *
        ((2 * m + 1).choose r : ℂ)).im =
      Real.sin θ ^ r * Real.cos θ ^ (2 * m + 1 - r) * ((2 * m + 1).choose r : ℝ) *
        (Complex.I ^ r).im := by
    intro r
    have hmul : ((Real.sin θ : ℂ) * Complex.I) ^ r * (Real.cos θ : ℂ) ^ (2 * m + 1 - r) *
        ((2 * m + 1).choose r : ℂ) =
        (((Real.sin θ ^ r * Real.cos θ ^ (2 * m + 1 - r) *
          ((2 * m + 1).choose r : ℝ) : ℝ) : ℂ) * Complex.I ^ r) := by
      rw [mul_pow]
      push_cast
      ring
    rw [hmul, Complex.im_ofReal_mul]
  rw [hterm (2 * j), hterm (2 * j + 1), complex_I_pow_even_im, complex_I_pow_odd_im]
  have hsub : 2 * m + 1 - (2 * j + 1) = 2 * (m - j) := by omega
  rw [hsub]
  ring

private noncomputable def cotPoly (m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    Polynomial.C ((-1 : ℝ) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℝ)) *
      Polynomial.X ^ (m - j)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  simp

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, Polynomial.eval_add, ih]

private lemma cotPoly_coeff_of_le (m d : ℕ) (hd : d ≤ m) :
    (cotPoly m).coeff d =
      (-1 : ℝ) ^ (m - d) * ((2 * m + 1).choose (2 * (m - d) + 1) : ℝ) := by
  unfold cotPoly
  rw [coeff_finset_sum]
  have hmem : m - d ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (m - d)]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · exact mul_one _
    · omega
  · intro j hj hne
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · omega
    · exact mul_zero _
  · intro hnot; exact absurd hmem hnot

private lemma cotPoly_coeff_of_gt (m d : ℕ) (hd : m < d) : (cotPoly m).coeff d = 0 := by
  unfold cotPoly
  rw [coeff_finset_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs
  · omega
  · exact mul_zero _

private lemma cotPoly_natDegree (m : ℕ) : (cotPoly m).natDegree = m := by
  apply le_antisymm
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => cotPoly_coeff_of_gt m d hd
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [cotPoly_coeff_of_le m m le_rfl, Nat.sub_self, pow_zero, one_mul, mul_zero, zero_add,
        Nat.choose_one_right]
    positivity

private lemma cotPoly_ne_zero (m : ℕ) : cotPoly m ≠ 0 := by
  intro h
  have hc := cotPoly_coeff_of_le m m le_rfl
  rw [h, Polynomial.coeff_zero, Nat.sub_self, pow_zero, one_mul, mul_zero, zero_add,
      Nat.choose_one_right] at hc
  have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  linarith

private lemma cotPoly_leadingCoeff (m : ℕ) : (cotPoly m).leadingCoeff = (2 * m + 1 : ℝ) := by
  rw [Polynomial.leadingCoeff, cotPoly_natDegree, cotPoly_coeff_of_le m m le_rfl, Nat.sub_self,
      pow_zero, one_mul, mul_zero, zero_add, Nat.choose_one_right]
  push_cast
  ring

private lemma cotPoly_eval_cot_sq (m : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    (cotPoly m).eval ((Real.cos θ / Real.sin θ) ^ 2) * Real.sin θ ^ (2 * m + 1) =
      Real.sin (((2 * m + 1 : ℕ) : ℝ) * θ) := by
  rw [sin_odd_mul_eq_sum]
  unfold cotPoly
  rw [eval_finset_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← pow_mul, div_pow]
  have hexp : 2 * (m - j) + (2 * j + 1) = 2 * m + 1 := by omega
  have hsin_pow : Real.sin θ ^ (2 * (m - j)) ≠ 0 := pow_ne_zero _ hsin
  calc (-1 : ℝ) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℝ) *
          (Real.cos θ ^ (2 * (m - j)) / Real.sin θ ^ (2 * (m - j))) * Real.sin θ ^ (2 * m + 1)
      = (-1 : ℝ) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℝ) *
          (Real.cos θ ^ (2 * (m - j)) / Real.sin θ ^ (2 * (m - j))) *
          (Real.sin θ ^ (2 * (m - j)) * Real.sin θ ^ (2 * j + 1)) := by
            rw [← pow_add, hexp]
    _ = (-1 : ℝ) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℝ) *
          Real.cos θ ^ (2 * (m - j)) * Real.sin θ ^ (2 * j + 1) := by
            field_simp [hsin_pow]

private lemma natDegree_prod_X_sub_C (t : Multiset ℝ) :
    (t.map fun a => Polynomial.X - Polynomial.C a).prod.natDegree = t.card := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [(Polynomial.monic_X_sub_C a).natDegree_mul (Polynomial.monic_multisetProd_X_sub_C t),
        Polynomial.natDegree_X_sub_C, ih, add_comm]

private lemma coeff_prod_X_sub_C_card (t : Multiset ℝ) :
    (t.map fun a => Polynomial.X - Polynomial.C a).prod.coeff t.card = 1 := by
  rw [← natDegree_prod_X_sub_C t]
  exact (Polynomial.monic_multisetProd_X_sub_C t).leadingCoeff

private lemma coeff_prod_X_sub_C_pred (t : Multiset ℝ) (ht : 1 ≤ t.card) :
    (t.map fun a => Polynomial.X - Polynomial.C a).prod.coeff (t.card - 1) = -t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp at ht
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_sub_cancel,
        Multiset.sum_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        coeff_prod_X_sub_C_card t, mul_one]
    by_cases ht0 : t.card = 0
    · have hte : t = 0 := Multiset.card_eq_zero.mp ht0
      subst hte
      simp
    · have ht1 : 1 ≤ t.card := Nat.pos_of_ne_zero ht0
      have hcard : t.card = (t.card - 1) + 1 := by omega
      rw [hcard, Polynomial.coeff_X_mul, ih ht1]
      ring

private lemma choose_three_mul_six (n : ℕ) (hn : 2 ≤ n) :
    (6 : ℝ) * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have hN : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose n 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h1
    have hfac : Nat.factorial 3 = 6 := by decide
    rw [hfac] at h1
    linarith
  have hR : ((6 * n.choose 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
    exact_mod_cast hN
  have hn1 : 1 ≤ n := by omega
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hn1
  have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by simpa using Nat.cast_sub (R := ℝ) hn
  push_cast at hR
  rw [h1, h2] at hR
  exact hR

private lemma sum_cot_sq_eq (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m,
      (Real.cos ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) /
        Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1))) ^ 2 =
      (m : ℝ) * (2 * (m : ℝ) - 1) / 3 := by
  let θ : ℕ → ℝ := fun k => (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)
  let r : ℕ → ℝ := fun k => (Real.cos (θ k) / Real.sin (θ k)) ^ 2
  have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hθ_bounds : ∀ k ∈ Finset.Icc 1 m, 0 < θ k ∧ θ k < Real.pi / 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.2
    have hpi : 0 < Real.pi := Real.pi_pos
    constructor
    · dsimp only [θ]; positivity
    · dsimp only [θ]
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      nlinarith
  have hinj : Set.InjOn r (Finset.Icc 1 m : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hreq
    by_contra hne
    have htan_lt : ∀ a b : ℕ, a ∈ Finset.Icc 1 m → b ∈ Finset.Icc 1 m → a < b → r b < r a := by
      intro a b ha hb hab
      have haB := hθ_bounds a ha
      have hbB := hθ_bounds b hb
      have hθab : θ a < θ b := by
        dsimp only [θ]
        have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right habR Real.pi_pos) hden
      have ht_lt : Real.tan (θ a) < Real.tan (θ b) :=
        Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) hbB.2 hθab
      have hsin_a : 0 < Real.sin (θ a) := Real.sin_pos_of_pos_of_lt_pi haB.1 (by linarith)
      have hcos_a : 0 < Real.cos (θ a) := Real.cos_pos_of_mem_Ioo ⟨by linarith, haB.2⟩
      have hsin_b : 0 < Real.sin (θ b) := Real.sin_pos_of_pos_of_lt_pi hbB.1 (by linarith)
      have hcos_b : 0 < Real.cos (θ b) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hbB.2⟩
      have hta_pos : 0 < Real.tan (θ a) := by
        rw [Real.tan_eq_sin_div_cos]; positivity
      have htb_pos : 0 < Real.tan (θ b) := by
        rw [Real.tan_eq_sin_div_cos]; positivity
      have hcot_a : Real.cos (θ a) / Real.sin (θ a) = (Real.tan (θ a))⁻¹ := by
        rw [Real.tan_eq_sin_div_cos, inv_div]
      have hcot_b : Real.cos (θ b) / Real.sin (θ b) = (Real.tan (θ b))⁻¹ := by
        rw [Real.tan_eq_sin_div_cos, inv_div]
      have hinv : (Real.tan (θ b))⁻¹ < (Real.tan (θ a))⁻¹ :=
        inv_strictAnti₀ hta_pos ht_lt
      have hpos_b : 0 ≤ (Real.tan (θ b))⁻¹ := by positivity
      dsimp only [r]
      rw [hcot_a, hcot_b]
      nlinarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hreq (ne_of_gt (htan_lt k₁ k₂ hk₁ hk₂ hlt))
    · exact absurd hreq (ne_of_lt (htan_lt k₂ k₁ hk₂ hk₁ hgt))
  let s : Finset ℝ := (Finset.Icc 1 m).image r
  have hs_card : s.card = m := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hs_sub : ∀ x ∈ s, x ∈ (cotPoly m).roots := by
    intro x hx
    rw [Polynomial.mem_roots (cotPoly_ne_zero m), Polynomial.IsRoot]
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hB := hθ_bounds k hk
    have hsin_pos : 0 < Real.sin (θ k) := Real.sin_pos_of_pos_of_lt_pi hB.1 (by linarith)
    have hsin_ne : Real.sin (θ k) ≠ 0 := ne_of_gt hsin_pos
    have hev := cotPoly_eval_cot_sq m hsin_ne
    have hmul : ((2 * m + 1 : ℕ) : ℝ) * θ k = (k : ℝ) * Real.pi := by
      dsimp only [θ]
      have hcast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [ne_of_gt hden]
    rw [hmul, Real.sin_nat_mul_pi] at hev
    exact (mul_eq_zero.mp hev).resolve_right (pow_ne_zero _ hsin_ne)
  have hs_le : s.val ≤ (cotPoly m).roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ s
    · rw [Multiset.count_eq_one_of_mem s.nodup ha]
      exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (hs_sub a ha))
    · rw [Multiset.count_eq_zero_of_notMem ha]
      exact Nat.zero_le _
  have hroots_eq : s.val = (cotPoly m).roots := by
    apply Multiset.eq_of_le_of_card_le hs_le
    calc Multiset.card (cotPoly m).roots
        ≤ (cotPoly m).natDegree := Polynomial.card_roots' (cotPoly m)
      _ = m := cotPoly_natDegree m
      _ = s.val.card := hs_card.symm
  have hroots_card : Multiset.card (cotPoly m).roots = (cotPoly m).natDegree := by
    rw [← hroots_eq, cotPoly_natDegree]
    exact hs_card
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots_card
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (m - 1)) hfac
  rw [Polynomial.coeff_C_mul] at hcoeff
  have hcard_m : Multiset.card (cotPoly m).roots = m := by
    rw [hroots_card, cotPoly_natDegree]
  have hvieta :
      ((cotPoly m).roots.map fun a => Polynomial.X - Polynomial.C a).prod.coeff (m - 1) =
        -(cotPoly m).roots.sum := by
    have h1 : 1 ≤ Multiset.card (cotPoly m).roots := by omega
    simpa [hcard_m] using coeff_prod_X_sub_C_pred (cotPoly m).roots h1
  rw [hvieta, cotPoly_leadingCoeff, cotPoly_coeff_of_le m (m - 1) (Nat.sub_le m 1)] at hcoeff
  have hsub1 : m - (m - 1) = 1 := by omega
  rw [hsub1, pow_one, mul_one] at hcoeff
  have hsum_eq : (cotPoly m).roots.sum = ∑ k ∈ Finset.Icc 1 m, r k := by
    rw [← hroots_eq]
    have hsval : s.val.sum = ∑ x ∈ s, x := by
      rw [Finset.sum_eq_multiset_sum]
      simp
    rw [hsval]
    exact Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)
  rw [hsum_eq] at hcoeff
  have hch := choose_three_mul_six (2 * m + 1) (by omega)
  have hcast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hch
  have hden_ne : (2 * (m : ℝ) + 1) ≠ 0 := ne_of_gt hden
  have hlin : (2 * (m : ℝ) + 1) * (3 * ∑ k ∈ Finset.Icc 1 m, r k) =
      (2 * (m : ℝ) + 1) * ((m : ℝ) * (2 * (m : ℝ) - 1)) := by
    nlinarith [hcoeff, hch]
  have h3 := mul_left_cancel₀ hden_ne hlin
  linarith

private lemma sum_one_div_sin_sq_eq (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m,
      (1 : ℝ) / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 =
      2 * (m : ℝ) * ((m : ℝ) + 1) / 3 := by
  have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hsplit :
      ∑ k ∈ Finset.Icc 1 m,
        (1 : ℝ) / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 =
      ∑ k ∈ Finset.Icc 1 m,
        ((Real.cos ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) /
            Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1))) ^ 2 + 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.2
    have hpi : 0 < Real.pi := Real.pi_pos
    have hθ_pos : 0 < (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) := by positivity
    have hθ_lt : (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) < Real.pi := by
      rw [div_lt_iff₀ hden]
      nlinarith
    have hsin_ne : Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
    have hpyth := Real.sin_sq_add_cos_sq ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1))
    field_simp [hsin_ne]
    linarith
  rw [hsplit, Finset.sum_add_distrib, sum_cot_sq_eq m hm, Finset.sum_const, Nat.card_Icc]
  have hm_card : m + 1 - 1 = m := by omega
  rw [hm_card, nsmul_eq_mul, mul_one]
  ring

/-- Exact value `ζ(2) = π² / 6` (Euler's Basel theorem, proved directly via Cauchy's 1821
cotangent-squared polynomial squeeze). -/
theorem riemannZetaNat_two : riemannZetaNat 2 = Real.pi ^ 2 / 6 := by
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have htend_zeta :
      Tendsto (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2) atTop
        (𝓝 (riemannZetaNat 2)) := by
    have h1 := (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun m => ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]
    have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := rfl
    rw [hIco]
    simp
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlo : Tendsto (fun m : ℕ =>
      Real.pi ^ 2 * ((m : ℝ) * (2 * (m : ℝ) - 1)) / (3 * (2 * (m : ℝ) + 1) ^ 2)) atTop
      (𝓝 (Real.pi ^ 2 / 6)) := by
    have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hnum : Tendsto (fun m : ℕ => Real.pi ^ 2 * (2 - 1 / (m : ℝ))) atTop
        (𝓝 (Real.pi ^ 2 * (2 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
    have hden : Tendsto (fun m : ℕ => 3 * (2 + 1 / (m : ℝ)) ^ 2) atTop
        (𝓝 (3 * (2 + 0) ^ 2)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add hinv).pow 2)
    have hq := hnum.div hden (by norm_num)
    have hval : Real.pi ^ 2 * (2 - 0) / (3 * (2 + 0) ^ 2) = Real.pi ^ 2 / 6 := by ring
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    dsimp only [Pi.div_apply]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne]
  have hhi : Tendsto (fun m : ℕ =>
      Real.pi ^ 2 * (2 * (m : ℝ) * ((m : ℝ) + 1)) / (3 * (2 * (m : ℝ) + 1) ^ 2)) atTop
      (𝓝 (Real.pi ^ 2 / 6)) := by
    have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hnum : Tendsto (fun m : ℕ => Real.pi ^ 2 * (2 * (1 + 1 / (m : ℝ)))) atTop
        (𝓝 (Real.pi ^ 2 * (2 * (1 + 0)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.add hinv))
    have hden : Tendsto (fun m : ℕ => 3 * (2 + 1 / (m : ℝ)) ^ 2) atTop
        (𝓝 (3 * (2 + 0) ^ 2)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add hinv).pow 2)
    have hq := hnum.div hden (by norm_num)
    have hval : Real.pi ^ 2 * (2 * (1 + 0)) / (3 * (2 + 0) ^ 2) = Real.pi ^ 2 / 6 := by ring
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    dsimp only [Pi.div_apply]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne]
  have hsqueeze :
      Tendsto (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2) atTop
        (𝓝 (Real.pi ^ 2 / 6)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      have hsum_cot := sum_cot_sq_eq m hm
      have hle_sum :
          ∑ k ∈ Finset.Icc 1 m,
            (Real.cos ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) /
              Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1))) ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 m,
            (1 : ℝ) / ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.2
        let θ := (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)
        have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
        have hθ_lt : θ < Real.pi / 2 := by
          dsimp only [θ]
          rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
          nlinarith
        have hlt_tan : θ < Real.tan θ := Real.lt_tan hθ_pos hθ_lt
        have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
        have hcot_le : Real.cos θ / Real.sin θ ≤ 1 / θ := by
          rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos] at hlt_tan
          rw [div_le_div_iff₀ hsin_pos hθ_pos, one_mul]
          linarith
        have hcot_nonneg : 0 ≤ Real.cos θ / Real.sin θ := by positivity
        have hsq := pow_le_pow_left₀ hcot_nonneg hcot_le 2
        simpa [one_div_pow] using hsq
      rw [hsum_cot] at hle_sum
      have hrhs_eq :
          ∑ k ∈ Finset.Icc 1 m,
            (1 : ℝ) / ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 =
          ((2 * (m : ℝ) + 1) ^ 2 / Real.pi ^ 2) *
            ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk_pos : 0 < k := by omega
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk_ne, ne_of_gt hpi_pos, ne_of_gt hden]
      rw [hrhs_eq] at hle_sum
      have hfac_pos : 0 < Real.pi ^ 2 / (2 * (m : ℝ) + 1) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hle_sum (le_of_lt hfac_pos)
      have hcancel :
          Real.pi ^ 2 / (2 * (m : ℝ) + 1) ^ 2 *
            ((2 * (m : ℝ) + 1) ^ 2 / Real.pi ^ 2 *
              ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2) =
          ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 := by
        field_simp [ne_of_gt hpi_pos, ne_of_gt hden]
      have hlhs_eq :
          Real.pi ^ 2 / (2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) * (2 * (m : ℝ) - 1) / 3) =
          Real.pi ^ 2 * ((m : ℝ) * (2 * (m : ℝ) - 1)) / (3 * (2 * (m : ℝ) + 1) ^ 2) := by
        field_simp [ne_of_gt hden]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      have hsum_csc := sum_one_div_sin_sq_eq m hm
      have hle_sum :
          ∑ k ∈ Finset.Icc 1 m,
            (1 : ℝ) / ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 m,
            (1 : ℝ) / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.2
        let θ := (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)
        have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
        have hθ_lt : θ < Real.pi / 2 := by
          dsimp only [θ]
          rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
          nlinarith
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
        have hsin_lt : Real.sin θ < θ := Real.sin_lt hθ_pos
        have hsq : Real.sin θ ^ 2 ≤ θ ^ 2 := by nlinarith
        exact one_div_le_one_div_of_le (by positivity) hsq
      rw [hsum_csc] at hle_sum
      have hlhs_eq :
          ∑ k ∈ Finset.Icc 1 m,
            (1 : ℝ) / ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 =
          ((2 * (m : ℝ) + 1) ^ 2 / Real.pi ^ 2) *
            ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk_pos : 0 < k := by omega
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk_ne, ne_of_gt hpi_pos, ne_of_gt hden]
      rw [hlhs_eq] at hle_sum
      have hfac_pos : 0 < Real.pi ^ 2 / (2 * (m : ℝ) + 1) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hle_sum (le_of_lt hfac_pos)
      have hcancel :
          Real.pi ^ 2 / (2 * (m : ℝ) + 1) ^ 2 *
            ((2 * (m : ℝ) + 1) ^ 2 / Real.pi ^ 2 *
              ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2) =
          ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 := by
        field_simp [ne_of_gt hpi_pos, ne_of_gt hden]
      have hrhs_eq :
          Real.pi ^ 2 / (2 * (m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) * ((m : ℝ) + 1) / 3) =
          Real.pi ^ 2 * (2 * (m : ℝ) * ((m : ℝ) + 1)) / (3 * (2 * (m : ℝ) + 1) ^ 2) := by
        field_simp [ne_of_gt hden]
      linarith
  exact tendsto_nhds_unique htend_zeta hsqueeze

/-- **Asymptotic Coprimality Probability for Two Integers (`main.tex:553-554`)**:
the proportion of coprime pairs in `{1, ..., N}²` converges to `6 / π²` as `N → ∞`. -/
theorem tendsto_coprime_pair_density :
    Tendsto (fun N : ℕ => (coprimeTupleCount 2 N : ℝ) / (N : ℝ) ^ 2) atTop
      (𝓝 (6 / Real.pi ^ 2)) := by
  have h := tendsto_coprime_density (k := 2) (by omega)
  rwa [riemannZetaNat_two, inv_div] at h

/-- Numerical validation of "about 60% of cases" (`main.tex:554`): `0.60 < 6 / π² < 0.61`. -/
theorem six_div_pi_sq_bounds : (60 / 100 : ℝ) < 6 / Real.pi ^ 2 ∧ 6 / Real.pi ^ 2 < 61 / 100 := by
  have hlo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hhi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi2_pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpi2_pos]
    nlinarith
  · rw [div_lt_iff₀ hpi2_pos]
    nlinarith

end Papers.arxiv_2210_13263

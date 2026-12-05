module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kyle Hammer, Kevin McGown, and Skip Moses, "Euclidean rings of $S$-integers in complex quadratic
fields", arXiv:2203.15223 (v1), https://arxiv.org/abs/2203.15223. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15223.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boosted Circle Radii and the Exceptional Field $\mathbb{Q}(\sqrt{-35})$

Radius-boosting inequalities for $S$-norms when $-d \equiv 1 \pmod{4}$ and an odd prime $p \in S$
ramifies ($p \mid d$), together with the explicit finite circle coverings establishing that
$\mathbb{Q}(\sqrt{-35})$ is $\{5\}$-norm-Euclidean and $\{7\}$-norm-Euclidean, following Hammer,
McGown, and Moses (`arXiv:2203.15223v1`).

## Main declarations

- `sNorm_sub_le_sq_div_prime_mul_norm`: boosted upper bound
  $N_S(\xi - \alpha) \le (c^2 / p) N(\xi - \alpha)$ when $-d \equiv 1 \pmod{4}$, $p \in S$,
  $2 \notin S$, $p \mid d$, $p \mid c$, and $p \mid 2a + b$.
- `denomS_eq_prime_of_not_dvd`: minimal $S$-denominator
  $\mathrm{denom}_S((a + b w) / p) = p$ whenever $p \in S$ is prime and $p \nmid b$.
- `isSNormEuclidean_of_forall_mem_fundamentalDomain_boosted`: fundamental-domain
  covering criterion combining ordinary balls of radius $1 / c$ and boosted balls of radius
  $\sqrt{p} / c$.
- `thirtyFiveFiveCircles`, `thirtyFiveSevenCircles`: the 14
  covering circles for $(d, p) = (35, 5)$ and 20 covering circles for $(d, p) = (35, 7)$.
- `fundamentalDomain_thirtyFive_covered_by_fiveCircles`,
  `fundamentalDomain_thirtyFive_covered_by_sevenCircles`: explicit covering of
  $K \cap \mathcal{F}$ for $d = 35$ by `thirtyFiveFiveCircles` and `thirtyFiveSevenCircles`.
- `isSNormEuclidean_thirtyFive_five`,
  `isSNormEuclidean_thirtyFive_seven`,
  `isSNormEuclidean_thirtyFive_five_and_seven`: $\mathbb{Q}(\sqrt{-35})$ is
  $\{5\}$-norm-Euclidean and $\{7\}$-norm-Euclidean.

## Source correspondence

- `S_Euclidean_paper_arxiv.tex` (`arXiv:2203.15223v1`):
  - , , :
    `sNorm_sub_le_sq_div_prime_mul_norm`,
    `denomS_eq_prime_of_not_dvd`,
    `isSNormEuclidean_of_forall_mem_fundamentalDomain_boosted`.
  - , , :
    `thirtyFiveFiveCircles`,
    `thirtyFiveSevenCircles`,
    `fundamentalDomain_thirtyFive_covered_by_fiveCircles`,
    `fundamentalDomain_thirtyFive_covered_by_sevenCircles`,
    `isSNormEuclidean_thirtyFive_five`,
    `isSNormEuclidean_thirtyFive_seven`,
    `isSNormEuclidean_thirtyFive_five_and_seven`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_15223

open QuadraticAlgebra
open scoped Papers.arxiv_2203_15223

/-! ### Boosted $S$-norm upper bound and covering criterion -/

/-- When $-d \equiv 1 \pmod{4}$, an odd prime $p \in S$ (ensured by $2 \notin S$) divides both $d$
and $c \in T(S)$, $\xi = (x + y w) / z$ has $z \neq 0$ coprime to every prime in $S$, and
$\alpha = (a + b w) / c$ satisfies $p \mid 2a + b$, the $S$-norm obeys the boosted bound
$N_S(\xi - \alpha) \le (c^2 / p) N(\xi - \alpha)$. -/
theorem sNorm_sub_le_sq_div_prime_mul_norm {d p : ℕ} {S : Finset ℕ}
    {ξ α : QuadraticAlgebra ℚ (-(d : ℚ)) 0} {x y z a b : ℤ} {c : ℕ}
    (hp : p.Prime) (hpS : p ∈ S) (h2S : 2 ∉ S) (hd4 : (-(d : ℤ)) % 4 = 1) (hpd : p ∣ d)
    (hz : z ≠ 0) (hzS : ∀ q ∈ S, q.Prime → ¬ (q : ℤ) ∣ z) (hc : c ∈ sProdSubmonoid S)
    (hpc : p ∣ c) (hpab : (p : ℤ) ∣ 2 * a + b)
    (hξ : ξ = ((x : _) + (y : _) * intGen d) / (z : _))
    (hα : α = ((a : _) + (b : _) * intGen d) / (c : _)) :
    sNorm d S (ξ - α) ≤ ((c : ℚ) ^ 2 / (p : ℚ)) * Algebra.norm ℚ (ξ - α) := by
  have hd_ne : NeZero d := ⟨by omega⟩
  have hc0 : c ≠ 0 := ne_zero_of_mem_sProdSubmonoid hc
  have hzQ : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hzK : (z : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hcK : (c : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  let A : ℤ := (c : ℤ) * x - z * a
  let B : ℤ := (c : ℤ) * y - z * b
  let β : QuadraticAlgebra ℚ (-(d : ℚ)) 0 := (A : _) + (B : _) * intGen d
  have hmul : (((c : ℤ) * z : ℤ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) * (ξ - α) = β := by
    rw [hξ, hα]; push_cast; field_simp [hzK, hcK]; dsimp only [A, B, β]; push_cast; ring
  have hnorm_eq : (c : ℚ) ^ 2 * (z : ℚ) ^ 2 * Algebra.norm ℚ (ξ - α) = Algebra.norm ℚ β := by
    have hcz : Algebra.norm ℚ (((c : ℤ) * z : ℤ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) =
        (c : ℚ) ^ 2 * (z : ℚ) ^ 2 := by rw [norm_eq_re_sq_add_im_sq]; simp; ring
    rw [← hcz, ← map_mul, hmul]
  obtain ⟨n, hn⟩ := exists_nat_norm_int_add_mul_intGen d A B
  have hpn : p ∣ n := by
    have h4Q := four_mul_norm_int_add_mul_intGen_of_neg_mod_four_eq_one hd4 A B
    rw [show ((A : QuadraticAlgebra ℚ (-(d : ℚ)) 0) + (B : _) * intGen d) = β from rfl, hn] at h4Q
    have h4Z : 4 * (n : ℤ) = (2 * A + B) ^ 2 + (d : ℤ) * B ^ 2 := by exact_mod_cast h4Q
    have hp2AB : (p : ℤ) ∣ 2 * A + B := by
      have hlin : 2 * A + B = (c : ℤ) * (2 * x + y) - z * (2 * a + b) := by
        dsimp only [A, B]; ring
      rw [hlin]
      exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpc) _)
        (dvd_mul_of_dvd_right hpab z)
    have hp_rhs : (p : ℤ) ∣ (2 * A + B) ^ 2 + (d : ℤ) * B ^ 2 :=
      dvd_add (by rw [sq]; exact dvd_mul_of_dvd_left hp2AB _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpd) _)
    have hp4n : p ∣ 4 * n :=
      Int.natCast_dvd_natCast.mp (by rw [← h4Z] at hp_rhs; exact_mod_cast hp_rhs)
    have hp_ne_two : p ≠ 2 := fun h ↦ h2S (h ▸ hpS)
    have hcop2 : p.Coprime 2 :=
      hp.coprime_iff_not_dvd.mpr fun h ↦
        hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    exact (hcop2.pow_right 2 : p.Coprime 4).dvd_of_dvd_mul_left hp4n
  obtain ⟨m, rfl⟩ := hpn
  have hden_ne : c ^ 2 * z.natAbs ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hc0) (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hz))
  have hz_sq : ((z.natAbs : ℚ) ^ 2) = (z : ℚ) ^ 2 := by
    have habs : (z.natAbs : ℚ) = |(z : ℚ)| := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    rw [habs, sq_abs]
  have hnorm_div :
      Algebra.norm ℚ (ξ - α) = ((p * m : ℕ) : ℚ) / ((c ^ 2 * z.natAbs ^ 2 : ℕ) : ℚ) := by
    have hdenQ : ((c ^ 2 * z.natAbs ^ 2 : ℕ) : ℚ) = (c : ℚ) ^ 2 * (z : ℚ) ^ 2 := by
      push_cast; rw [hz_sq]
    rw [hdenQ, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hcQ) (pow_ne_zero 2 hzQ)),
      mul_comm, hnorm_eq, hn]
  have hz_strip : natStripPrimes S z.natAbs = z.natAbs :=
    natStripPrimes_eq_self_of_forall_not_dvd fun q hqS hq hpz ↦
      hzS q hqS hq (Int.natCast_dvd.mpr hpz)
  rw [sNorm_def, hnorm_div, ratStripPrimes_div_natCast S (p * m) hden_ne, natStripPrimes_mul,
    natStripPrimes_of_prime_mem hp hpS, one_mul, natStripPrimes_mul, natStripPrimes_pow,
    natStripPrimes_pow, natStripPrimes_eq_one_of_mem_sProdSubmonoid hc, hz_strip, one_pow,
    one_mul, Nat.cast_pow, hz_sq]
  have hrhs : ((c : ℚ) ^ 2 / (p : ℚ)) * (((p * m : ℕ) : ℚ) / ((c ^ 2 * z.natAbs ^ 2 : ℕ) : ℚ)) =
      (m : ℚ) / (z : ℚ) ^ 2 := by push_cast; rw [hz_sq]; field_simp [hcQ, hzQ, hpQ]
  rw [hrhs]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (natStripPrimes_le S m)) (sq_nonneg _)

/-- For a prime $p \in S$ and integers $a, b$ with $p \nmid b$, the minimal $S$-denominator of
$(a + b w) / p \in \mathcal{O}_S$ is equal to $p$. -/
theorem denomS_eq_prime_of_not_dvd {d p : ℕ} [NeZero d] {S : Finset ℕ} {a b : ℤ}
    (hp : p.Prime) (hpS : p ∈ S) (hb : ¬ (p : ℤ) ∣ b) :
    denomS d S ⟨((a : _) + (b : _) * intGen d) / (p : _),
      ⟨a, b, p, mem_sProdSubmonoid_of_mem hpS hp, rfl⟩⟩ = p := by
  let α : sIntSubring d S := ⟨((a : _) + (b : _) * intGen d) / (p : _),
    ⟨a, b, p, mem_sProdSubmonoid_of_mem hpS hp, rfl⟩⟩
  have hle : denomS d S α ≤ p := denomS_le α (mem_sProdSubmonoid_of_mem hpS hp) rfl
  obtain ⟨a', b', hα_eq⟩ := exists_eq_div_denomS d S α
  set c := denomS d S α
  have hc_pos : 0 < c := denomS_pos d S α
  have hpK : (p : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcK : (c : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  change ((a : QuadraticAlgebra ℚ (-(d : ℚ)) 0) + (b : _) * intGen d) / (p : _) =
      ((a' : _) + (b' : _) * intGen d) / (c : _) at hα_eq
  rw [div_eq_div_iff hpK hcK, mul_comm _ (c : QuadraticAlgebra ℚ (-(d : ℚ)) 0),
    mul_comm _ (p : QuadraticAlgebra ℚ (-(d : ℚ)) 0)] at hα_eq
  have hy := congrArg (coordY d) hα_eq
  have hcast_lhs : (c : QuadraticAlgebra ℚ (-(d : ℚ)) 0) * ((a : _) + (b : _) * intGen d) =
      ((c : ℚ) : _) * (((a : ℚ) : _) + ((b : ℚ) : _) * intGen d) := by push_cast; rfl
  have hcast_rhs : (p : QuadraticAlgebra ℚ (-(d : ℚ)) 0) * ((a' : _) + (b' : _) * intGen d) =
      ((p : ℚ) : _) * (((a' : ℚ) : _) + ((b' : ℚ) : _) * intGen d) := by push_cast; rfl
  rw [hcast_lhs, hcast_rhs, coordY_ratCast_mul, coordY_ratCast_mul, coordY_add_mul_intGen,
    coordY_add_mul_intGen] at hy
  have hmulZ : (c : ℤ) * b = (p : ℤ) * b' := by exact_mod_cast hy
  have hdvd : (p : ℤ) ∣ b * (c : ℤ) := ⟨b', by linarith⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with hpb | hpc
  · exact absurd hpb hb
  · exact le_antisymm hle (Nat.le_of_dvd hc_pos (Int.natCast_dvd_natCast.mp hpc))

/-- Boosted fundamental-domain covering criterion: when $-d \equiv 1 \pmod{4}$ and a prime
$p \in S$ with $2 \notin S$ satisfies $p \mid d$, $K = \mathbb{Q}(\sqrt{-d})$ is
$S$-norm-Euclidean whenever every $\xi \in K \cap \mathcal{F}$ lies either within complex distance
$1 / c$ of some $(a + b w) / c$ ($c \in T(S)$) or within complex distance $\sqrt{p} / c$ of some
$(a + b w) / c$ ($c \in T(S)$, $p \mid c$, $p \mid 2a + b$). -/
theorem isSNormEuclidean_of_forall_mem_fundamentalDomain_boosted {d p : ℕ} [NeZero d]
    {S : Finset ℕ} (hp : p.Prime) (hpS : p ∈ S) (h2S : 2 ∉ S) (hd4 : (-(d : ℤ)) % 4 = 1)
    (hpd : p ∣ d)
    (h : ∀ ξ : QuadraticAlgebra ℚ (-(d : ℚ)) 0,
      canonComplexEmbedding d ξ ∈ fundamentalDomain d →
      (∃ (a b : ℤ) (c : ℕ), c ∈ sProdSubmonoid S ∧
        ‖canonComplexEmbedding d (ξ - ((a : _) + (b : _) * intGen d) / (c : _))‖ <
          1 / (c : ℝ)) ∨
      (∃ (a b : ℤ) (c : ℕ), c ∈ sProdSubmonoid S ∧ p ∣ c ∧ (p : ℤ) ∣ 2 * a + b ∧
        ‖canonComplexEmbedding d (ξ - ((a : _) + (b : _) * intGen d) / (c : _))‖ <
          Real.sqrt p / (c : ℝ))) :
    IsSNormEuclidean d S := by
  rw [isSNormEuclidean_iff]
  intro ξ
  have hcoord : ∃ (x₁ y₁ : ℤ) (m : ℕ), 0 < m ∧
      ξ = ((x₁ : _) + (y₁ : _) * intGen d) / (m : _) := by
    let x := coordX d ξ
    let y := coordY d ξ
    refine ⟨x.num * y.den, y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos, ?_⟩
    have hx0 : (x.den : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hy0 : (y.den : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    have hx : (coordX d ξ : QuadraticAlgebra ℚ (-(d : ℚ)) 0) = (x.num : _) / (x.den : _) := by
      have hxQ : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hq : x * (x.den : ℚ) = (x.num : ℚ) := ((div_eq_iff hxQ).mp (Rat.num_div_den x)).symm
      rw [eq_div_iff hx0]; ext <;> simp [x, hq]
    have hy : (coordY d ξ : QuadraticAlgebra ℚ (-(d : ℚ)) 0) = (y.num : _) / (y.den : _) := by
      have hyQ : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
      have hq : y * (y.den : ℚ) = (y.num : ℚ) := ((div_eq_iff hyQ).mp (Rat.num_div_den y)).symm
      rw [eq_div_iff hy0]; ext <;> simp [y, hq]
    conv_lhs => rw [eq_coordX_add_coordY_mul_intGen d ξ]
    rw [hx, hy]; push_cast; field_simp [hx0, hy0]
  obtain ⟨x₁, y₁, m, hm_pos, hξ⟩ := hcoord
  obtain ⟨u, hu, hm_eq, hz₀S⟩ :=
    exists_eq_natStripPrimes_mul_mem_sProdSubmonoid (S := S) hm_pos.ne'
  set z₀ := natStripPrimes S m
  have hz₀_pos : 0 < z₀ := natStripPrimes_pos hm_pos
  have hu0 : (u : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_zero_of_mem_sProdSubmonoid hu)
  have hz₀0 : (z₀ : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 := Nat.cast_ne_zero.mpr hz₀_pos.ne'
  set ξ₁ : QuadraticAlgebra ℚ (-(d : ℚ)) 0 := (u : _) * ξ with hξ₁_def
  have hξ₁ : ξ₁ = ((x₁ : _) + (y₁ : _) * intGen d) / ((z₀ : ℤ) : _) := by
    rw [hξ₁_def, hξ, hm_eq, Nat.cast_mul, Int.cast_natCast]
    field_simp [hu0, hz₀0]
  obtain ⟨p_a, p_b, hξ₂_mem⟩ := exists_sub_int_mem_fundamentalDomain d ξ₁
  set δ : QuadraticAlgebra ℚ (-(d : ℚ)) 0 := (p_a : _) + (p_b : _) * intGen d with hδ_def
  set ξ₂ : QuadraticAlgebra ℚ (-(d : ℚ)) 0 := ξ₁ - δ with hξ₂_def
  have hξ₂ : ξ₂ =
      (((x₁ - (z₀ : ℤ) * p_a : ℤ) : _) + (((y₁ - (z₀ : ℤ) * p_b : ℤ) : _) * intGen d)) /
        ((z₀ : ℤ) : _) := by
    rw [hξ₂_def, hξ₁, hδ_def]; push_cast; field_simp [hz₀0]; ring
  have hzS_int : ∀ q ∈ S, q.Prime → ¬ (q : ℤ) ∣ (z₀ : ℤ) :=
    fun q hqS hq hpz ↦ hz₀S q hqS hq (Int.natCast_dvd_natCast.mp hpz)
  have hξ₂_cov : ∃ α ∈ sIntSubring d S, sNorm d S (ξ₂ - α) < 1 := by
    rcases h ξ₂ hξ₂_mem with ⟨a, b, c, hc, hdist⟩ | ⟨a, b, c, hc, hpc, hpab, hdist⟩
    · set α : QuadraticAlgebra ℚ (-(d : ℚ)) 0 :=
        ((a : _) + (b : _) * intGen d) / (c : _) with hα_eq
      have hα_mem : α ∈ sIntSubring d S := ⟨a, b, c, hc, rfl⟩
      have hle := sNorm_sub_le_sq_mul_norm (Int.natCast_ne_zero.mpr hz₀_pos.ne')
        hzS_int hc hξ₂ hα_eq
      have hc_pos : 0 < (c : ℝ) := Nat.cast_pos.mpr (pos_of_mem_sProdSubmonoid hc)
      have hnorm_lt : (c : ℚ) ^ 2 * Algebra.norm ℚ (ξ₂ - α) < 1 := by
        rw [← Rat.cast_lt (K := ℝ)]; push_cast; rw [norm_eq_norm_canonComplexEmbedding_sq]
        have hsq_lt : ‖canonComplexEmbedding d (ξ₂ - α)‖ ^ 2 < (1 / (c : ℝ)) ^ 2 :=
          sq_lt_sq' (by linarith [_root_.norm_nonneg (canonComplexEmbedding d (ξ₂ - α))]) hdist
        calc (c : ℝ) ^ 2 * ‖canonComplexEmbedding d (ξ₂ - α)‖ ^ 2
            < (c : ℝ) ^ 2 * (1 / (c : ℝ)) ^ 2 := mul_lt_mul_of_pos_left hsq_lt (pow_pos hc_pos 2)
          _ = 1 := by field_simp [hc_pos.ne']
      exact ⟨α, hα_mem, hle.trans_lt hnorm_lt⟩
    · let α : QuadraticAlgebra ℚ (-(d : ℚ)) 0 := ((a : _) + (b : _) * intGen d) / (c : _)
      have hα_mem : α ∈ sIntSubring d S := ⟨a, b, c, hc, rfl⟩
      have hle := sNorm_sub_le_sq_div_prime_mul_norm hp hpS h2S hd4 hpd
        (Int.natCast_ne_zero.mpr hz₀_pos.ne') hzS_int hc hpc hpab hξ₂ rfl
      have hc_pos : 0 < (c : ℝ) := Nat.cast_pos.mpr (pos_of_mem_sProdSubmonoid hc)
      have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hnorm_lt : ((c : ℚ) ^ 2 / (p : ℚ)) * Algebra.norm ℚ (ξ₂ - α) < 1 := by
        rw [← Rat.cast_lt (K := ℝ)]; push_cast; rw [norm_eq_norm_canonComplexEmbedding_sq]
        have hsq_lt : ‖canonComplexEmbedding d (ξ₂ - α)‖ ^ 2 < (Real.sqrt p / (c : ℝ)) ^ 2 :=
          sq_lt_sq' (by linarith [_root_.norm_nonneg (canonComplexEmbedding d (ξ₂ - α))]) hdist
        have hcoef_pos : 0 < (c : ℝ) ^ 2 / (p : ℝ) := div_pos (pow_pos hc_pos 2) hp_pos
        calc ((c : ℝ) ^ 2 / (p : ℝ)) * ‖canonComplexEmbedding d (ξ₂ - α)‖ ^ 2
            < ((c : ℝ) ^ 2 / (p : ℝ)) * (Real.sqrt p / (c : ℝ)) ^ 2 :=
              mul_lt_mul_of_pos_left hsq_lt hcoef_pos
          _ = 1 := by
              rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
              field_simp [hc_pos.ne', hp_pos.ne']
      exact ⟨α, hα_mem, hle.trans_lt hnorm_lt⟩
  obtain ⟨α, hα_mem, hsNorm_ξ₂⟩ := hξ₂_cov
  have hδ_mem : δ ∈ sIntSubring d S :=
    add_mem (intCast_mem_sIntSubring d S p_a)
      (mul_mem (intCast_mem_sIntSubring d S p_b) (intGen_mem_sIntSubring d S))
  refine ⟨(δ + α) / (u : _), div_mem_sIntSubring (add_mem hδ_mem hα_mem) hu, ?_⟩
  have hu_mul : (u : QuadraticAlgebra ℚ (-(d : ℚ)) 0) * (ξ - (δ + α) / (u : _)) = ξ₂ - α := by
    rw [mul_sub, mul_div_cancel₀ _ hu0, hξ₂_def, hξ₁_def]; ring
  have hsNorm_eq : sNorm d S (ξ - (δ + α) / (u : _)) = sNorm d S (ξ₂ - α) := by
    calc sNorm d S (ξ - (δ + α) / (u : _))
        = sNorm d S (u : _) * sNorm d S (ξ - (δ + α) / (u : _)) := by
          rw [sNorm_natCast_of_mem_sProdSubmonoid hu, one_mul]
      _ = sNorm d S ((u : _) * (ξ - (δ + α) / (u : _))) := (sNorm_mul d S _ _).symm
      _ = sNorm d S (ξ₂ - α) := by rw [hu_mul]
  rwa [hsNorm_eq]

/-! ### Explicit circle coverings for $d = 35$, $S = \{5\}$ and $S = \{7\}$ -/

/-- The 14 covering circles $(a, b, c, \mathrm{boosted})$ for $K = \mathbb{Q}(\sqrt{-35})$ and
$S = \{5\}$, representing centers $\alpha = (a + b w) / c \in \mathcal{O}_{\{5\}}$ of radius
$1 / c$ when `boosted = false` and boosted radius $\sqrt{5} / c$ when `boosted = true`. -/
def thirtyFiveFiveCircles : List (ℤ × ℤ × ℕ × Bool) :=
  [(0, 0, 1, false), (1, 0, 1, false), (0, 1, 1, false), (1, 1, 1, false),
   (1, 2, 5, false), (2, 2, 5, false), (3, 3, 5, false), (4, 3, 5, false),
   (2, 1, 5, true), (-1, 2, 5, true), (6, 3, 5, true),
   (3, 4, 5, true), (4, 2, 5, true), (1, 3, 5, true)]

/-- Definitional list of the 14 covering circles for $(d, p) = (35, 5)$. -/
lemma thirtyFiveFiveCircles_def :
    thirtyFiveFiveCircles =
      [(0, 0, 1, false), (1, 0, 1, false), (0, 1, 1, false), (1, 1, 1, false),
       (1, 2, 5, false), (2, 2, 5, false), (3, 3, 5, false), (4, 3, 5, false),
       (2, 1, 5, true), (-1, 2, 5, true), (6, 3, 5, true),
       (3, 4, 5, true), (4, 2, 5, true), (1, 3, 5, true)] := rfl

/-- `thirtyFiveFiveCircles` contains 14 circles. -/
@[simp] theorem thirtyFiveFiveCircles_length : thirtyFiveFiveCircles.length = 14 := rfl

/-- The 20 covering circles $(a, b, c, \mathrm{boosted})$ for $K = \mathbb{Q}(\sqrt{-35})$ and
$S = \{7\}$, representing centers $\alpha = (a + b w) / c \in \mathcal{O}_{\{7\}}$ of radius
$1 / c$ when `boosted = false` and boosted radius $\sqrt{7} / c$ when `boosted = true`. -/
def thirtyFiveSevenCircles : List (ℤ × ℤ × ℕ × Bool) :=
  [(0, 0, 1, false), (1, 0, 1, false), (0, 1, 1, false), (1, 1, 1, false),
   (3, 2, 7, false), (5, 3, 7, false), (6, 3, 7, false), (7, 3, 7, false),
   (0, 4, 7, false), (1, 4, 7, false), (2, 4, 7, false), (5, 5, 7, false),
   (3, 1, 7, true), (-1, 2, 7, true), (6, 2, 7, true), (2, 3, 7, true),
   (5, 4, 7, true), (1, 5, 7, true), (8, 5, 7, true), (4, 6, 7, true)]

/-- Definitional list of the 20 covering circles for $(d, p) = (35, 7)$. -/
lemma thirtyFiveSevenCircles_def :
    thirtyFiveSevenCircles =
      [(0, 0, 1, false), (1, 0, 1, false), (0, 1, 1, false), (1, 1, 1, false),
       (3, 2, 7, false), (5, 3, 7, false), (6, 3, 7, false), (7, 3, 7, false),
       (0, 4, 7, false), (1, 4, 7, false), (2, 4, 7, false), (5, 5, 7, false),
       (3, 1, 7, true), (-1, 2, 7, true), (6, 2, 7, true), (2, 3, 7, true),
       (5, 4, 7, true), (1, 5, 7, true), (8, 5, 7, true), (4, 6, 7, true)] := rfl

/-- `thirtyFiveSevenCircles` contains 20 circles. -/
@[simp] theorem thirtyFiveSevenCircles_length : thirtyFiveSevenCircles.length = 20 := rfl

/-! ### Convexity and integer kd-tree verification engine -/

private lemma quad_lt_of_endpoints {A B C R t₁ t₂ t : ℚ}
    (hA : 0 ≤ A) (ht₁ : t₁ ≤ t) (ht₂ : t ≤ t₂)
    (hf₁ : A * t₁ ^ 2 + B * t₁ + C < R) (hf₂ : A * t₂ ^ 2 + B * t₂ + C < R) :
    A * t ^ 2 + B * t + C < R := by
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_lt
  · exact hf₁
  rcases eq_or_lt_of_le ht₂ with rfl | ht₂_lt
  · exact hf₂
  have hlt : t₁ < t₂ := ht₁_lt.trans ht₂_lt
  have hident : (t₂ - t₁) * (A * t ^ 2 + B * t + C) =
      (t₂ - t) * (A * t₁ ^ 2 + B * t₁ + C) + (t - t₁) * (A * t₂ ^ 2 + B * t₂ + C) -
        A * (t - t₁) * (t₂ - t) * (t₂ - t₁) := by ring
  have h₁ : (t₂ - t) * (A * t₁ ^ 2 + B * t₁ + C) < (t₂ - t) * R :=
    mul_lt_mul_of_pos_left hf₁ (sub_pos.mpr ht₂_lt)
  have h₂ : (t - t₁) * (A * t₂ ^ 2 + B * t₂ + C) < (t - t₁) * R :=
    mul_lt_mul_of_pos_left hf₂ (sub_pos.mpr ht₁_lt)
  have h₃ : 0 ≤ A * (t - t₁) * (t₂ - t) * (t₂ - t₁) := by
    have hpos₁ : 0 < t - t₁ := sub_pos.mpr ht₁_lt
    have hpos₂ : 0 < t₂ - t := sub_pos.mpr ht₂_lt
    have hpos₃ : 0 < t₂ - t₁ := sub_pos.mpr hlt
    positivity
  have hmul : (t₂ - t₁) * (A * t ^ 2 + B * t + C) < (t₂ - t₁) * R := by linarith [hident]
  exact lt_of_mul_lt_mul_left hmul (sub_nonneg.mpr hlt.le)

private def scaledFormQ (M : ℕ) (a b : ℤ) (c : ℕ) (X Y : ℚ) : ℚ :=
  (2 * (c : ℚ) * X + (c : ℚ) * Y - (M : ℚ) * (2 * (a : ℚ) + (b : ℚ))) ^ 2 +
    35 * ((c : ℚ) * Y - (M : ℚ) * (b : ℚ)) ^ 2

private def scaledCornerLt (M p : ℕ) (a b : ℤ) (c : ℕ) (boosted : Bool) (X₀ Y₀ : ℤ) : Bool :=
  let U : ℤ := 2 * (c : ℤ) * X₀ + (c : ℤ) * Y₀ - (M : ℤ) * (2 * a + b)
  let V : ℤ := (c : ℤ) * Y₀ - (M : ℤ) * b
  let k : ℤ := if boosted then (p : ℤ) else 1
  decide (U ^ 2 + 35 * V ^ 2 < 4 * (M : ℤ) ^ 2 * k)

private lemma scaledFormQ_lt_of_scaledCornerLt {M p : ℕ} {a b : ℤ} {c : ℕ} {boosted : Bool}
    {X₀ Y₀ : ℤ} (h : scaledCornerLt M p a b c boosted X₀ Y₀ = true) :
    scaledFormQ M a b c (X₀ : ℚ) (Y₀ : ℚ) <
      4 * (M : ℚ) ^ 2 * (if boosted then (p : ℚ) else 1) := by
  dsimp only [scaledCornerLt] at h
  have hZ := of_decide_eq_true h
  have hQ : (((2 * (c : ℤ) * X₀ + (c : ℤ) * Y₀ - (M : ℤ) * (2 * a + b)) ^ 2 +
      35 * ((c : ℤ) * Y₀ - (M : ℤ) * b) ^ 2 : ℤ) : ℚ) <
      ((4 * (M : ℤ) ^ 2 * (if boosted then (p : ℤ) else 1) : ℤ) : ℚ) := by
    exact_mod_cast hZ
  dsimp only [scaledFormQ]
  cases boosted <;> simpa using hQ

private lemma scaledFormQ_lt_of_rect {M p : ℕ} {a b : ℤ} {c : ℕ} {boosted : Bool}
    {x₁ x₂ y₁ y₂ : ℤ} {X Y : ℚ}
    (hx₁ : (x₁ : ℚ) ≤ X) (hx₂ : X ≤ (x₂ : ℚ)) (hy₁ : (y₁ : ℚ) ≤ Y) (hy₂ : Y ≤ (y₂ : ℚ))
    (hc11 : scaledCornerLt M p a b c boosted x₁ y₁ = true)
    (hc12 : scaledCornerLt M p a b c boosted x₁ y₂ = true)
    (hc21 : scaledCornerLt M p a b c boosted x₂ y₁ = true)
    (hc22 : scaledCornerLt M p a b c boosted x₂ y₂ = true) :
    scaledFormQ M a b c X Y < 4 * (M : ℚ) ^ 2 * (if boosted then (p : ℚ) else 1) := by
  set R : ℚ := 4 * (M : ℚ) ^ 2 * (if boosted then (p : ℚ) else 1)
  have h11 := scaledFormQ_lt_of_scaledCornerLt hc11
  have h12 := scaledFormQ_lt_of_scaledCornerLt hc12
  have h21 := scaledFormQ_lt_of_scaledCornerLt hc21
  have h22 := scaledFormQ_lt_of_scaledCornerLt hc22
  have hy_expand : ∀ X₀ Y₀ : ℚ, scaledFormQ M a b c X₀ Y₀ =
      (36 * (c : ℚ) ^ 2) * Y₀ ^ 2 +
        (2 * (c : ℚ) * (2 * (c : ℚ) * X₀ - (M : ℚ) * (2 * (a : ℚ) + (b : ℚ))) -
          70 * (c : ℚ) * (M : ℚ) * (b : ℚ)) * Y₀ +
        ((2 * (c : ℚ) * X₀ - (M : ℚ) * (2 * (a : ℚ) + (b : ℚ))) ^ 2 +
          35 * (M : ℚ) ^ 2 * (b : ℚ) ^ 2) := fun _ _ ↦ by
    dsimp only [scaledFormQ]; ring
  have hx_left : scaledFormQ M a b c (x₁ : ℚ) Y < R := by
    rw [hy_expand] at h11 h12 ⊢
    exact quad_lt_of_endpoints (by positivity) hy₁ hy₂ h11 h12
  have hx_right : scaledFormQ M a b c (x₂ : ℚ) Y < R := by
    rw [hy_expand] at h21 h22 ⊢
    exact quad_lt_of_endpoints (by positivity) hy₁ hy₂ h21 h22
  have hx_expand : ∀ X₀ : ℚ, scaledFormQ M a b c X₀ Y =
      (4 * (c : ℚ) ^ 2) * X₀ ^ 2 +
        (4 * (c : ℚ) * ((c : ℚ) * Y - (M : ℚ) * (2 * (a : ℚ) + (b : ℚ)))) * X₀ +
        (((c : ℚ) * Y - (M : ℚ) * (2 * (a : ℚ) + (b : ℚ))) ^ 2 +
          35 * ((c : ℚ) * Y - (M : ℚ) * (b : ℚ)) ^ 2) := fun _ ↦ by
    dsimp only [scaledFormQ]; ring
  rw [hx_expand] at hx_left hx_right ⊢
  exact quad_lt_of_endpoints (by positivity) hx₁ hx₂ hx_left hx_right

private lemma natCast_mul_div_cancel_qa {a : ℚ} {c : ℕ} (hc : c ≠ 0)
    (ξ : QuadraticAlgebra ℚ a 0) :
    (c : QuadraticAlgebra ℚ a 0) * (ξ / (c : QuadraticAlgebra ℚ a 0)) = ξ := by
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hinv : ((c : QuadraticAlgebra ℚ a 0))⁻¹ = (((c : ℚ)⁻¹ : ℚ) : QuadraticAlgebra ℚ a 0) := by
    have hre : ∀ q : ℚ, (q : QuadraticAlgebra ℚ a 0).re = q := fun _ ↦ rfl
    have him : ∀ q : ℚ, (q : QuadraticAlgebra ℚ a 0).im = 0 := fun _ ↦ rfl
    ext
    · simp only [inv_def, norm_def, re_smul, re_star, re_natCast, im_natCast, hre, mul_zero,
        sub_zero, add_zero, smul_eq_mul]
      rw [mul_inv, inv_mul_cancel_right₀ hcQ]
    · simp [inv_def, norm_def, him]
  rw [div_def, hinv]
  ext <;> simp [← div_eq_mul_inv, mul_div_cancel₀ _ hcQ]

private lemma scaledFormQ_eq_norm_thirtyFive {M : ℕ}
    (ξ : QuadraticAlgebra ℚ (-(35 : ℚ)) 0) (a b : ℤ) {c : ℕ} (hc : 0 < c) :
    scaledFormQ M a b c ((M : ℚ) * coordX 35 ξ) ((M : ℚ) * coordY 35 ξ) =
      4 * (c : ℚ) ^ 2 * (M : ℚ) ^ 2 *
        Algebra.norm ℚ (ξ - ((a : _) + (b : _) * intGen 35) / (c : _)) := by
  have hw : intGen 35 = ⟨1 / 2, 1 / 2⟩ := by
    rw [intGen_def]
    split_ifs with hd4
    · rfl
    · exact absurd (by decide : (-((35 : ℕ) : ℤ)) % 4 = 1) hd4
  set x := coordX 35 ξ
  set y := coordY 35 ξ
  let η : QuadraticAlgebra ℚ (-(35 : ℚ)) 0 :=
    (2 * (c : _) * ((M : _) * (x : _)) - 2 * (M : _) * (a : _)) +
      (2 * (c : _) * ((M : _) * (y : _)) - 2 * (M : _) * (b : _)) * intGen 35
  have hmul : (2 * (c : QuadraticAlgebra ℚ (-(35 : ℚ)) 0) * (M : _)) *
      (ξ - ((a : _) + (b : _) * intGen 35) / (c : _)) = η := by
    have hcancel : (c : QuadraticAlgebra ℚ (-(35 : ℚ)) 0) *
        (((a : _) + (b : _) * intGen 35) / (c : _)) = (a : _) + (b : _) * intGen 35 :=
      natCast_mul_div_cancel_qa hc.ne' _
    have hsub : (2 * (c : QuadraticAlgebra ℚ (-(35 : ℚ)) 0) * (M : _)) *
        (ξ - ((a : _) + (b : _) * intGen 35) / (c : _)) =
        2 * (c : _) * (M : _) * ξ - 2 * (M : _) *
          ((c : _) * (((a : _) + (b : _) * intGen 35) / (c : _))) := by ring
    rw [hsub, hcancel]
    conv_lhs => rw [eq_coordX_add_coordY_mul_intGen 35 ξ]
    dsimp only [x, y, η]
    ring
  have hnorm_mul : Algebra.norm ℚ η =
      4 * (c : ℚ) ^ 2 * (M : ℚ) ^ 2 *
        Algebra.norm ℚ (ξ - ((a : _) + (b : _) * intGen 35) / (c : _)) := by
    have hscalar : Algebra.norm ℚ
        (2 * (c : QuadraticAlgebra ℚ (-(35 : ℚ)) 0) * (M : _)) =
        4 * (c : ℚ) ^ 2 * (M : ℚ) ^ 2 := by
      rw [norm_eq_re_sq_add_im_sq]; simp; ring
    rw [← hmul, map_mul, hscalar]
  have hnorm_η : Algebra.norm ℚ η = scaledFormQ M a b c ((M : ℚ) * x) ((M : ℚ) * y) := by
    dsimp only [η, scaledFormQ]
    rw [hw, norm_eq_re_sq_add_im_sq]
    have hre : ∀ q : ℚ, (q : QuadraticAlgebra ℚ (-(35 : ℚ)) 0).re = q := fun _ ↦ rfl
    have him : ∀ q : ℚ, (q : QuadraticAlgebra ℚ (-(35 : ℚ)) 0).im = 0 := fun _ ↦ rfl
    simp only [re_add, im_add, re_sub, im_sub, re_mul, im_mul, re_ofNat, im_ofNat,
      re_natCast, im_natCast, re_intCast, im_intCast, hre, him]
    ring
  linarith

private inductive RectTree where
  | leaf (idx : ℕ)
  | splitX (mx : ℤ) (left right : RectTree)
  | splitY (my : ℤ) (bot top : RectTree)

private def checkLeaf (M p : ℕ) (circles : List (ℤ × ℤ × ℕ × Bool))
    (x₁ x₂ y₁ y₂ : ℤ) (idx : ℕ) : Bool :=
  match circles[idx]? with
  | none => false
  | some (a, b, c, boosted) =>
    (decide (c = 1 ∨ c = p)) &&
    (if boosted then decide (p ∣ c ∧ ¬ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ 2 * a + b) else true) &&
    scaledCornerLt M p a b c boosted x₁ y₁ &&
    scaledCornerLt M p a b c boosted x₁ y₂ &&
    scaledCornerLt M p a b c boosted x₂ y₁ &&
    scaledCornerLt M p a b c boosted x₂ y₂

private def checkRectTree (M p : ℕ) (circles : List (ℤ × ℤ × ℕ × Bool))
    (x₁ x₂ y₁ y₂ : ℤ) : RectTree → Bool
  | .leaf idx => checkLeaf M p circles x₁ x₂ y₁ y₂ idx
  | .splitX mx left right =>
    checkRectTree M p circles x₁ mx y₁ y₂ left &&
      checkRectTree M p circles mx x₂ y₁ y₂ right
  | .splitY my bot top =>
    checkRectTree M p circles x₁ x₂ y₁ my bot &&
      checkRectTree M p circles x₁ x₂ my y₂ top

private def CircleCoversPoint (p : ℕ) (ξ : QuadraticAlgebra ℚ (-(35 : ℚ)) 0)
    (entry : ℤ × ℤ × ℕ × Bool) : Prop :=
  let (a, b, c, boosted) := entry
  c ∈ sProdSubmonoid {p} ∧
    if boosted then
      p ∣ c ∧ ¬ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ 2 * a + b ∧
        ‖canonComplexEmbedding 35 (ξ - ((a : _) + (b : _) * intGen 35) / (c : _))‖ <
          Real.sqrt p / (c : ℝ)
    else
      ‖canonComplexEmbedding 35 (ξ - ((a : _) + (b : _) * intGen 35) / (c : _))‖ < 1 / (c : ℝ)

private lemma exists_circle_of_checkRectTree {M p : ℕ} (hM : 0 < M) (hp : p.Prime)
    {circles : List (ℤ × ℤ × ℕ × Bool)} {ξ : QuadraticAlgebra ℚ (-(35 : ℚ)) 0} :
    ∀ {t : RectTree} {x₁ x₂ y₁ y₂ : ℤ},
      checkRectTree M p circles x₁ x₂ y₁ y₂ t = true →
      (x₁ : ℚ) ≤ (M : ℚ) * coordX 35 ξ → (M : ℚ) * coordX 35 ξ ≤ (x₂ : ℚ) →
      (y₁ : ℚ) ≤ (M : ℚ) * coordY 35 ξ → (M : ℚ) * coordY 35 ξ ≤ (y₂ : ℚ) →
      ∃ entry ∈ circles, CircleCoversPoint p ξ entry
  | .leaf idx, x₁, x₂, y₁, y₂, hchk, hx₁, hx₂, hy₁, hy₂ => by
    dsimp only [checkRectTree, checkLeaf] at hchk
    cases hget : circles[idx]? with
    | none => simp [hget] at hchk
    | some entry =>
      rcases entry with ⟨a, b, c, boosted⟩
      rw [hget] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hc_or, hboost_cond⟩, hc11⟩, hc12⟩, hc21⟩, hc22⟩
      have hmem : (a, b, c, boosted) ∈ circles := List.mem_of_getElem? hget
      have hc_mem : c ∈ sProdSubmonoid {p} := by
        rcases hc_or with rfl | hcp
        · exact one_mem _
        · rw [hcp]; exact mem_sProdSubmonoid_of_mem (Finset.mem_singleton_self p) hp
      have hc_pos : 0 < c := pos_of_mem_sProdSubmonoid hc_mem
      have hform_lt := scaledFormQ_lt_of_rect hx₁ hx₂ hy₁ hy₂ hc11 hc12 hc21 hc22
      rw [scaledFormQ_eq_norm_thirtyFive ξ a b hc_pos] at hform_lt
      have h4M_pos : (0 : ℚ) < 4 * (M : ℚ) ^ 2 := by positivity
      have hcQ_pos : (0 : ℚ) < (c : ℚ) ^ 2 := by positivity
      have hnormQ : Algebra.norm ℚ (ξ - ((a : _) + (b : _) * intGen 35) / (c : _)) <
          (if boosted then (p : ℚ) else 1) / (c : ℚ) ^ 2 := by
        rw [lt_div_iff₀ hcQ_pos]
        have hcancel : 4 * (M : ℚ) ^ 2 *
            (Algebra.norm ℚ (ξ - ((a : _) + (b : _) * intGen 35) / (c : _)) * (c : ℚ) ^ 2) <
            4 * (M : ℚ) ^ 2 * (if boosted then (p : ℚ) else 1) := by linarith
        exact lt_of_mul_lt_mul_left hcancel h4M_pos.le
      have hnormR : ‖canonComplexEmbedding 35
          (ξ - ((a : _) + (b : _) * intGen 35) / (c : _))‖ ^ 2 <
          ((if boosted then (p : ℝ) else 1) / (c : ℝ) ^ 2) := by
        rw [← norm_eq_norm_canonComplexEmbedding_sq]
        cases boosted
        · simp only [Bool.false_eq_true, ↓reduceIte] at hnormQ ⊢
          rw [← Rat.cast_lt (K := ℝ)] at hnormQ; simpa using hnormQ
        · simp only [↓reduceIte] at hnormQ ⊢
          rw [← Rat.cast_lt (K := ℝ)] at hnormQ; simpa using hnormQ
      have hcR_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc_pos
      refine ⟨(a, b, c, boosted), hmem, hc_mem, ?_⟩
      cases boosted with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hnormR ⊢
        have hrw : (1 : ℝ) / (c : ℝ) ^ 2 = (1 / (c : ℝ)) ^ 2 := by ring
        rw [hrw] at hnormR
        have hpos_rhs : 0 ≤ 1 / (c : ℝ) := by positivity
        nlinarith [_root_.norm_nonneg
          (canonComplexEmbedding 35 (ξ - ((a : _) + (b : _) * intGen 35) / (c : _)))]
      | true =>
        simp only [↓reduceIte, decide_eq_true_eq] at hboost_cond hnormR ⊢
        refine ⟨hboost_cond.1, hboost_cond.2.1, hboost_cond.2.2, ?_⟩
        have hrw : (p : ℝ) / (c : ℝ) ^ 2 = (Real.sqrt p / (c : ℝ)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
        rw [hrw] at hnormR
        have hpos_rhs : 0 ≤ Real.sqrt p / (c : ℝ) := by positivity
        nlinarith [_root_.norm_nonneg
          (canonComplexEmbedding 35 (ξ - ((a : _) + (b : _) * intGen 35) / (c : _)))]
  | .splitX mx left right, x₁, x₂, y₁, y₂, hchk, hx₁, hx₂, hy₁, hy₂ => by
    dsimp only [checkRectTree] at hchk
    rw [Bool.and_eq_true] at hchk
    rcases le_total ((M : ℚ) * coordX 35 ξ) (mx : ℚ) with hle | hge
    · exact exists_circle_of_checkRectTree hM hp hchk.1 hx₁ hle hy₁ hy₂
    · exact exists_circle_of_checkRectTree hM hp hchk.2 hge hx₂ hy₁ hy₂
  | .splitY my bot top, x₁, x₂, y₁, y₂, hchk, hx₁, hx₂, hy₁, hy₂ => by
    dsimp only [checkRectTree] at hchk
    rw [Bool.and_eq_true] at hchk
    rcases le_total ((M : ℚ) * coordY 35 ξ) (my : ℚ) with hle | hge
    · exact exists_circle_of_checkRectTree hM hp hchk.1 hx₁ hx₂ hy₁ hle
    · exact exists_circle_of_checkRectTree hM hp hchk.2 hx₁ hx₂ hge hy₂

private def tree35Five : RectTree :=
  .splitY 50 (.splitY 25 (.splitX 21 (.leaf 0) (.leaf 1)) (.splitX 50 (.splitY 29 (.leaf 8)
    (.splitX 8 (.leaf 9) (.splitY 32 (.leaf 8) (.splitY 48 (.splitX 13 (.leaf 9) (.splitX 47
    (.splitY 47 (.splitX 16 (.leaf 9) (.splitY 33 (.leaf 8) (.splitX 44 (.splitY 40 (.splitX 23
    (.leaf 9) (.splitY 38 (.splitY 34 (.leaf 8) (.splitX 34 (.splitX 32 (.leaf 4) (.splitY 35
    (.leaf 8) (.leaf 4))) (.leaf 5))) (.leaf 5))) (.splitX 37 (.splitY 42 (.leaf 4) (.splitY 46
    (.splitX 26 (.leaf 4) (.splitX 28 (.splitY 45 (.leaf 4) (.leaf 13)) (.leaf 5))) (.leaf 13)))
    (.leaf 12))) (.leaf 12)))) (.leaf 13)) (.leaf 12))) (.leaf 13))))) (.splitY 31 (.leaf 1)
    (.leaf 12)))) (.splitY 75 (.splitX 50 (.splitY 69 (.leaf 13) (.leaf 2)) (.splitY 71 (.splitX
    92 (.splitY 68 (.splitY 52 (.leaf 12) (.splitX 87 (.splitX 53 (.leaf 13) (.splitY 67
    (.splitX 56 (.leaf 13) (.splitY 53 (.leaf 12) (.splitX 84 (.splitY 60 (.splitX 63 (.leaf 13)
    (.splitY 58 (.splitY 54 (.leaf 12) (.splitX 74 (.splitX 72 (.leaf 6) (.splitY 55 (.leaf 12)
    (.leaf 6))) (.leaf 7))) (.leaf 7))) (.splitX 77 (.splitY 62 (.leaf 6) (.splitY 66 (.splitX
    66 (.leaf 6) (.splitX 68 (.splitY 65 (.leaf 6) (.leaf 11)) (.leaf 7))) (.leaf 11))) (.leaf
    10))) (.leaf 10)))) (.leaf 11))) (.leaf 10))) (.leaf 11)) (.leaf 10)) (.leaf 11))) (.splitX
    79 (.leaf 2) (.leaf 3)))

private def tree35Seven : RectTree :=
  .splitY 500 (.splitY 250 (.splitX 202 (.leaf 0) (.leaf 1)) (.splitX 500 (.splitY 361 (.splitX
    124 (.leaf 13) (.splitY 324 (.splitX 198 (.leaf 13) (.splitY 262 (.leaf 0) (.splitY 313
    (.splitX 316 (.splitY 299 (.leaf 0) (.splitX 221 (.leaf 0) (.splitY 308 (.splitX 258 (.leaf
    0) (.splitX 291 (.splitY 303 (.leaf 0) (.splitY 305 (.splitX 278 (.leaf 0) (.splitX 279
    (.splitY 304 (.leaf 0) (.leaf 15)) (.leaf 15))) (.leaf 15))) (.leaf 4))) (.leaf 15))))
    (.leaf 4)) (.leaf 15)))) (.leaf 15))) (.leaf 15)) (.splitY 317 (.leaf 1) (.splitY 351 (.leaf
    14) (.splitY 479 (.splitX 607 (.leaf 15) (.splitY 394 (.leaf 14) (.splitY 472 (.splitX 918
    (.splitY 457 (.splitX 775 (.splitY 403 (.splitX 632 (.leaf 15) (.leaf 5)) (.leaf 5)) (.leaf
    6)) (.leaf 16)) (.leaf 7)) (.leaf 16)))) (.leaf 16)))))) (.splitY 750 (.splitX 500 (.splitY
    683 (.splitY 649 (.splitY 521 (.leaf 15) (.splitX 393 (.splitY 606 (.splitY 528 (.leaf 15)
    (.splitX 82 (.leaf 8) (.splitY 543 (.leaf 15) (.splitX 225 (.leaf 9) (.splitY 597 (.leaf 10)
    (.splitX 368 (.leaf 10) (.leaf 16))))))) (.leaf 17)) (.leaf 16))) (.leaf 17)) (.leaf 2))
    (.splitY 639 (.leaf 16) (.splitX 876 (.splitY 676 (.leaf 16) (.splitX 802 (.splitY 738
    (.splitX 647 (.splitY 708 (.splitY 687 (.leaf 16) (.splitX 611 (.splitY 701 (.splitX 534
    (.leaf 2) (.splitY 692 (.leaf 16) (.splitX 566 (.leaf 2) (.splitY 695 (.leaf 16) (.splitX
    593 (.splitY 697 (.splitX 583 (.leaf 2) (.leaf 16)) (.leaf 2)) (.leaf 11)))))) (.leaf 2))
    (.leaf 11))) (.leaf 2)) (.leaf 11)) (.leaf 3)) (.leaf 18))) (.leaf 18)))) (.splitX 798
    (.leaf 2) (.leaf 3)))

private lemma covered_by_circle_list_of_tree {M p : ℕ} (hM : 0 < M) (hp : p.Prime)
    {circles : List (ℤ × ℤ × ℕ × Bool)} {t : RectTree}
    (ht : checkRectTree M p circles 0 (M : ℤ) 0 (M : ℤ) t = true)
    {ξ : QuadraticAlgebra ℚ (-(35 : ℚ)) 0}
    (hξ : canonComplexEmbedding 35 ξ ∈ fundamentalDomain 35) :
    ∃ entry ∈ circles, CircleCoversPoint p ξ entry := by
  rw [canonComplexEmbedding_mem_fundamentalDomain_iff] at hξ
  rcases hξ with ⟨hx0, hx1, hy0, hy1⟩
  have hMQ : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
  exact exists_circle_of_checkRectTree hM hp ht
    (by simpa using mul_nonneg hMQ hx0)
    (by simpa using mul_le_of_le_one_right hMQ hx1)
    (by simpa using mul_nonneg hMQ hy0)
    (by simpa using mul_le_of_le_one_right hMQ hy1)

/-- Every $\xi \in \mathbb{Q}(\sqrt{-35})$ whose complex image lies in the fundamental domain
$\mathcal{F}$ is covered by one of the 14 circles in `thirtyFiveFiveCircles`: either within radius
$1 / c$ of $(a + b w) / c$, or within boosted radius $\sqrt{5} / c$ with $5 \mid c$, $5 \nmid b$,
and $5 \mid 2a + b$. -/
theorem fundamentalDomain_thirtyFive_covered_by_fiveCircles
    {ξ : QuadraticAlgebra ℚ (-(35 : ℚ)) 0}
    (hξ : canonComplexEmbedding 35 ξ ∈ fundamentalDomain 35) :
    ∃ entry ∈ thirtyFiveFiveCircles, entry.2.2.1 ∈ sProdSubmonoid {5} ∧
      (if entry.2.2.2 then
        5 ∣ entry.2.2.1 ∧ ¬ (5 : ℤ) ∣ entry.2.1 ∧ (5 : ℤ) ∣ 2 * entry.1 + entry.2.1 ∧
          ‖canonComplexEmbedding 35
            (ξ - ((entry.1 : _) + (entry.2.1 : _) * intGen 35) / (entry.2.2.1 : _))‖ <
            Real.sqrt 5 / (entry.2.2.1 : ℝ)
      else
        ‖canonComplexEmbedding 35
          (ξ - ((entry.1 : _) + (entry.2.1 : _) * intGen 35) / (entry.2.2.1 : _))‖ <
          1 / (entry.2.2.1 : ℝ)) := by
  have hp : Nat.Prime 5 := by decide
  have hchk : checkRectTree 100 5 thirtyFiveFiveCircles 0 100 0 100 tree35Five = true := by decide
  obtain ⟨⟨a, b, c, boosted⟩, hmem, hcov⟩ :=
    covered_by_circle_list_of_tree (by norm_num) hp hchk hξ
  exact ⟨(a, b, c, boosted), hmem, hcov⟩

/-- Every $\xi \in \mathbb{Q}(\sqrt{-35})$ whose complex image lies in the fundamental domain
$\mathcal{F}$ is covered by one of the 20 circles in `thirtyFiveSevenCircles`: either within radius
$1 / c$ of $(a + b w) / c$, or within boosted radius $\sqrt{7} / c$ with $7 \mid c$, $7 \nmid b$,
and $7 \mid 2a + b$. -/
theorem fundamentalDomain_thirtyFive_covered_by_sevenCircles
    {ξ : QuadraticAlgebra ℚ (-(35 : ℚ)) 0}
    (hξ : canonComplexEmbedding 35 ξ ∈ fundamentalDomain 35) :
    ∃ entry ∈ thirtyFiveSevenCircles, entry.2.2.1 ∈ sProdSubmonoid {7} ∧
      (if entry.2.2.2 then
        7 ∣ entry.2.2.1 ∧ ¬ (7 : ℤ) ∣ entry.2.1 ∧ (7 : ℤ) ∣ 2 * entry.1 + entry.2.1 ∧
          ‖canonComplexEmbedding 35
            (ξ - ((entry.1 : _) + (entry.2.1 : _) * intGen 35) / (entry.2.2.1 : _))‖ <
            Real.sqrt 7 / (entry.2.2.1 : ℝ)
      else
        ‖canonComplexEmbedding 35
          (ξ - ((entry.1 : _) + (entry.2.1 : _) * intGen 35) / (entry.2.2.1 : _))‖ <
          1 / (entry.2.2.1 : ℝ)) := by
  have hp : Nat.Prime 7 := by decide
  have hchk : checkRectTree 1000 7 thirtyFiveSevenCircles 0 1000 0 1000 tree35Seven = true := by
    decide
  obtain ⟨⟨a, b, c, boosted⟩, hmem, hcov⟩ :=
    covered_by_circle_list_of_tree (by norm_num) hp hchk hξ
  exact ⟨(a, b, c, boosted), hmem, hcov⟩

/-- The complex quadratic field $\mathbb{Q}(\sqrt{-35})$ is $\{5\}$-norm-Euclidean. -/
theorem isSNormEuclidean_thirtyFive_five : IsSNormEuclidean 35 {5} := by
  refine isSNormEuclidean_of_forall_mem_fundamentalDomain_boosted (p := 5)
    (by decide) (Finset.mem_singleton_self 5) (by decide) (by decide) (by decide) fun ξ hξ ↦ ?_
  obtain ⟨⟨a, b, c, boosted⟩, _, hc, hcov⟩ :=
    fundamentalDomain_thirtyFive_covered_by_fiveCircles hξ
  cases boosted with
  | false => exact Or.inl ⟨a, b, c, hc, hcov⟩
  | true => exact Or.inr ⟨a, b, c, hc, hcov.1, hcov.2.2.1, hcov.2.2.2⟩

/-- The complex quadratic field $\mathbb{Q}(\sqrt{-35})$ is $\{7\}$-norm-Euclidean. -/
theorem isSNormEuclidean_thirtyFive_seven : IsSNormEuclidean 35 {7} := by
  refine isSNormEuclidean_of_forall_mem_fundamentalDomain_boosted (p := 7)
    (by decide) (Finset.mem_singleton_self 7) (by decide) (by decide) (by decide) fun ξ hξ ↦ ?_
  obtain ⟨⟨a, b, c, boosted⟩, _, hc, hcov⟩ :=
    fundamentalDomain_thirtyFive_covered_by_sevenCircles hξ
  cases boosted with
  | false => exact Or.inl ⟨a, b, c, hc, hcov⟩
  | true => exact Or.inr ⟨a, b, c, hc, hcov.1, hcov.2.2.1, hcov.2.2.2⟩

/-- The complex quadratic field $\mathbb{Q}(\sqrt{-35})$ is both $\{5\}$-norm-Euclidean and
$\{7\}$-norm-Euclidean. -/
theorem isSNormEuclidean_thirtyFive_five_and_seven :
    IsSNormEuclidean 35 {5} ∧ IsSNormEuclidean 35 {7} :=
  ⟨isSNormEuclidean_thirtyFive_five, isSNormEuclidean_thirtyFive_seven⟩

end Papers.arxiv_2203_15223

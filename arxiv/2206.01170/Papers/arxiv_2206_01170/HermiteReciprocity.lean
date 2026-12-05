module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "Hermite's identity and
   the quadratic reciprocity law", arXiv:2206.01170 (v1), https://arxiv.org/abs/2206.01170.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01170.GaussHalfSystem

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hermite's Identity and the Quadratic Reciprocity Law

This module formalizes the second half of Franz Lemmermeyer's note *"Hermite's identity and the
quadratic reciprocity law"* (`arXiv:2206.01170v1`, compiled lines 115–164 of `main.tex`),
proving Hermite's floor identity via periodicity and deducing Eisenstein's sum identity
$\mu + \nu = \frac{p-1}{2}\frac{q-1}{2}$ and the quadratic reciprocity law.

## Main declarations

- `hermiteDiscrepancy`: the discrepancy function
  $f_n(x) = \sum_{k=0}^{n-1} \lfloor x + k/n \rfloor - \lfloor nx \rfloor$.
- `hermiteDiscrepancy_add_inv`, `hermiteDiscrepancy_eq_zero_of_Ico`, `hermite_identity`:
  $1/n$-periodicity of $f_n$, its vanishing on $[0, 1/n)$, and Hermite's identity
  $\sum_{k=0}^{n-1} \lfloor x + k/n \rfloor = \lfloor nx \rfloor$ for all $x \in \mathbb{R}$ and
  $n \ge 1$.
- `floor_div_add_div_eq_zero`, `eisensteinFloorSum_eq_double_sum`: Hermite expansion
  $\mu(p, q) = \sum_{a \in A} \sum_{b \in B} \lfloor a/p - b/q + 1 \rfloor$.
- `floor_sub_add_one_add_symm`, `eisensteinFloorSum_add_symm`: the pairing identity
  $\lfloor a/p - b/q + 1 \rfloor + \lfloor b/q - a/p + 1 \rfloor = 1$ and the evaluation
  $\mu(p, q) + \mu(q, p) = \frac{p-1}{2}\frac{q-1}{2}$.
- `quadratic_reciprocity`: the quadratic reciprocity law
  $\left(\frac{p}{q}\right)\left(\frac{q}{p}\right) = (-1)^{\frac{p-1}{2}\cdot\frac{q-1}{2}}$
  for distinct odd primes $p, q$.
- `quadratic_reciprocity_three_five`, `quadratic_reciprocity_three_seven`: concrete
  intended-domain evaluations on $(3, 5)$ and $(3, 7)$.

## Source correspondence

- `main.tex` (`arXiv:2206.01170v1`):
  - Lines 115–135 (, Lemma and proof): `hermiteDiscrepancy`,
    `hermiteDiscrepancy_add_inv`, `hermiteDiscrepancy_eq_zero_of_Ico`,
    `hermiteDiscrepancy_add_zsmul_inv`, `hermiteDiscrepancy_eq_zero`, `hermite_identity`.
  - Lines 137–154: `floor_div_add_div_eq_zero`, `eisensteinFloorSum_eq_double_sum`.
  - Lines 155–163: `floor_sub_add_one_add_symm`, `eisensteinFloorSum_add_symm`,
    `quadratic_reciprocity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_01170

section HermiteIdentity

/-- The periodic discrepancy function
$f_n(x) = \sum_{k=0}^{n-1} \lfloor x + k/n \rfloor - \lfloor nx \rfloor$. -/
noncomputable def hermiteDiscrepancy (n : ℕ) (x : ℝ) : ℤ :=
  (∑ k ∈ Finset.range n, ⌊x + (k : ℝ) / n⌋) - ⌊(n : ℝ) * x⌋

/-- Definitional unfolding of `hermiteDiscrepancy`. -/
theorem hermiteDiscrepancy_def (n : ℕ) (x : ℝ) :
    hermiteDiscrepancy n x = (∑ k ∈ Finset.range n, ⌊x + (k : ℝ) / n⌋) - ⌊(n : ℝ) * x⌋ := by
  rfl

/-- `1/n`-periodicity of `hermiteDiscrepancy n`: for `1 ≤ n`,
`hermiteDiscrepancy n (x + 1 / n) = hermiteDiscrepancy n x`. -/
theorem hermiteDiscrepancy_add_inv {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    hermiteDiscrepancy n (x + 1 / (n : ℝ)) = hermiteDiscrepancy n x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hermiteDiscrepancy_def, hermiteDiscrepancy_def]
  have hsum_lhs :
      ∑ k ∈ Finset.range (m + 1), ⌊x + 1 / ((m + 1 : ℕ) : ℝ) + (k : ℝ) / ((m + 1 : ℕ) : ℝ)⌋ =
        (∑ k ∈ Finset.range m, ⌊x + ((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)⌋) + (⌊x⌋ + 1) := by
    have hcongr :
        ∑ k ∈ Finset.range (m + 1),
            ⌊x + 1 / ((m + 1 : ℕ) : ℝ) + (k : ℝ) / ((m + 1 : ℕ) : ℝ)⌋ =
          ∑ k ∈ Finset.range (m + 1), ⌊x + ((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)⌋ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      push_cast
      ring
    rw [hcongr, Finset.sum_range_succ]
    have htop : ⌊x + ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)⌋ = ⌊x⌋ + 1 := by
      rw [div_self hm_ne, Int.floor_add_one]
    rw [htop]
  have hsum_rhs :
      ∑ k ∈ Finset.range (m + 1), ⌊x + (k : ℝ) / ((m + 1 : ℕ) : ℝ)⌋ =
        ⌊x⌋ + ∑ k ∈ Finset.range m, ⌊x + ((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)⌋ := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_div, add_zero]
    ring
  have hmul : ⌊((m + 1 : ℕ) : ℝ) * (x + 1 / ((m + 1 : ℕ) : ℝ))⌋ =
      ⌊((m + 1 : ℕ) : ℝ) * x⌋ + 1 := by
    have harg : ((m + 1 : ℕ) : ℝ) * (x + 1 / ((m + 1 : ℕ) : ℝ)) =
        ((m + 1 : ℕ) : ℝ) * x + 1 := by
      field_simp [hm_ne]
    rw [harg, Int.floor_add_one]
  rw [hsum_lhs, hsum_rhs, hmul]
  ring

/-- Vanishing of `hermiteDiscrepancy n` on the fundamental interval `[0, 1 / n)`. -/
theorem hermiteDiscrepancy_eq_zero_of_Ico {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1 / (n : ℝ)) : hermiteDiscrepancy n x = 0 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [hermiteDiscrepancy_def]
  have hterms : ∀ k ∈ Finset.range n, ⌊x + (k : ℝ) / n⌋ = 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Int.floor_eq_zero_iff, Set.mem_Ico]
    refine ⟨by positivity, ?_⟩
    have hlt_k1 : x + (k : ℝ) / n < ((k + 1 : ℕ) : ℝ) / n := by
      have hk_add : 1 / (n : ℝ) + (k : ℝ) / n = ((k + 1 : ℕ) : ℝ) / n := by
        push_cast
        ring
      linarith
    have hk_le : ((k + 1 : ℕ) : ℝ) / n ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast hk
    exact lt_of_lt_of_le hlt_k1 hk_le
  have hmul : ⌊(n : ℝ) * x⌋ = 0 := by
    rw [Int.floor_eq_zero_iff, Set.mem_Ico]
    refine ⟨by positivity, ?_⟩
    calc
      (n : ℝ) * x < (n : ℝ) * (1 / (n : ℝ)) := by gcongr
      _ = 1 := mul_one_div_cancel hn_pos.ne'
  rw [Finset.sum_eq_zero hterms, hmul, sub_zero]

/-- Natural-multiple shift invariance along `1 / n`: for `1 ≤ n` and `k : ℕ`,
`hermiteDiscrepancy n (x + k / n) = hermiteDiscrepancy n x`. -/
theorem hermiteDiscrepancy_add_natCast_inv {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (k : ℕ) :
    hermiteDiscrepancy n (x + (k : ℝ) / n) = hermiteDiscrepancy n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrew : x + ((k + 1 : ℕ) : ℝ) / n = (x + (k : ℝ) / n) + 1 / (n : ℝ) := by
      push_cast
      ring
    rw [hrew, hermiteDiscrepancy_add_inv hn, ih]

/-- Integer-multiple shift invariance along `1 / n`: for `1 ≤ n` and `z : ℤ`,
`hermiteDiscrepancy n (x + z / n) = hermiteDiscrepancy n x`. -/
theorem hermiteDiscrepancy_add_zsmul_inv {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (z : ℤ) :
    hermiteDiscrepancy n (x + (z : ℝ) / n) = hermiteDiscrepancy n x := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
  · simpa using hermiteDiscrepancy_add_natCast_inv hn x k
  · have hrew : (x + ((-(k : ℤ) : ℤ) : ℝ) / n) + (k : ℝ) / n = x := by
      push_cast
      ring
    have hpos := hermiteDiscrepancy_add_natCast_inv hn (x + ((-(k : ℤ) : ℤ) : ℝ) / n) k
    rw [hrew] at hpos
    exact hpos.symm

/-- For every `n ≥ 1` and every real number `x : ℝ`, `hermiteDiscrepancy n x = 0`. -/
theorem hermiteDiscrepancy_eq_zero {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    hermiteDiscrepancy n x = 0 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  set m : ℤ := ⌊(n : ℝ) * x⌋
  set y : ℝ := x - (m : ℝ) / n
  have hm_le : (m : ℝ) ≤ (n : ℝ) * x := Int.floor_le ((n : ℝ) * x)
  have hm_lt : (n : ℝ) * x < (m : ℝ) + 1 := Int.lt_floor_add_one ((n : ℝ) * x)
  have hy0 : 0 ≤ y := by
    dsimp [y]
    rw [sub_nonneg, div_le_iff₀ hn_pos]
    linarith
  have hy1 : y < 1 / (n : ℝ) := by
    dsimp [y]
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn_pos]
    linarith
  have hx : x = y + (m : ℝ) / n := by
    dsimp [y]
    ring
  rw [hx, hermiteDiscrepancy_add_zsmul_inv hn y m, hermiteDiscrepancy_eq_zero_of_Ico hn hy0 hy1]

/-- **Hermite's identity**: for every natural number `n ≥ 1` and every real number `x : ℝ`,
$\sum_{k=0}^{n-1} \lfloor x + k/n \rfloor = \lfloor nx \rfloor$. -/
theorem hermite_identity {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ Finset.range n, ⌊x + (k : ℝ) / n⌋ = ⌊(n : ℝ) * x⌋ :=
  sub_eq_zero.mp (hermiteDiscrepancy_eq_zero hn x)

end HermiteIdentity

section Reciprocity

/-- For odd primes `p, q`, `a ∈ halfSystem p`, and `0 ≤ b ≤ q / 2`, we have
`⌊a / p + b / q⌋ = 0`. -/
theorem floor_div_add_div_eq_zero {p q a b : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (ha : a ∈ halfSystem p) (hb : b ≤ q / 2) :
    ⌊(a : ℝ) / p + (b : ℝ) / q⌋ = 0 := by
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr hp2
  have hq_odd : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hq.out).mpr hq2
  rw [mem_halfSystem] at ha
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.out.pos
  have ha_lt : (a : ℝ) / p < 1 / 2 := by
    rw [div_lt_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
    norm_cast
    omega
  have hb_lt : (b : ℝ) / q < 1 / 2 := by
    rw [div_lt_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
    norm_cast
    omega
  rw [Int.floor_eq_zero_iff, Set.mem_Ico]
  refine ⟨by positivity, by linarith⟩

/-- Hermite double-sum representation of `eisensteinFloorSum`: for odd primes `p, q`,
$\mu(p, q) = \sum_{a \in A} \sum_{b \in B} \lfloor a/p - b/q + 1 \rfloor$. -/
theorem eisensteinFloorSum_eq_double_sum {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    eisensteinFloorSum p q =
      ∑ a ∈ halfSystem p, ∑ b ∈ halfSystem q, ⌊(a : ℝ) / p - (b : ℝ) / q + 1⌋ := by
  have hq_odd : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hq.out).mpr hq2
  have hq_pos : 0 < q := hq.out.pos
  have hq_real_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  rw [eisensteinFloorSum_def]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hmul_eq : ((q : ℝ) * a) / p = (q : ℝ) * ((a : ℝ) / p) := by ring
  rw [hmul_eq, ← hermite_identity (Nat.succ_le_of_lt hq_pos) ((a : ℝ) / p)]
  have hrange :
      ∑ b ∈ Finset.range q, ⌊(a : ℝ) / p + (b : ℝ) / q⌋ =
        (∑ b ∈ Finset.Ico 0 (q / 2 + 1), ⌊(a : ℝ) / p + (b : ℝ) / q⌋) +
          ∑ b ∈ Finset.Ico (q / 2 + 1) q, ⌊(a : ℝ) / p + (b : ℝ) / q⌋ := by
    rw [← Nat.Ico_zero_eq_range]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)).symm
  have hzero : ∑ b ∈ Finset.Ico 0 (q / 2 + 1), ⌊(a : ℝ) / p + (b : ℝ) / q⌋ = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_Ico] at hb
    exact floor_div_add_div_eq_zero hp2 hq2 ha (by omega)
  have hshift :
      ∑ b ∈ Finset.Ico (q / 2 + 1) q, ⌊(a : ℝ) / p + (b : ℝ) / q⌋ =
        ∑ b ∈ halfSystem q, ⌊(a : ℝ) / p - (b : ℝ) / q + 1⌋ := by
    refine Finset.sum_bij' (fun c _ ↦ q - c) (fun b _ ↦ q - b) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_Ico] at hc
      rw [mem_halfSystem]
      omega
    · intro b hb
      rw [mem_halfSystem] at hb
      rw [Finset.mem_Ico]
      omega
    · intro c hc
      rw [Finset.mem_Ico] at hc
      omega
    · intro b hb
      rw [mem_halfSystem] at hb
      omega
    · intro c hc
      rw [Finset.mem_Ico] at hc
      congr 1
      rw [Nat.cast_sub (by omega : c ≤ q)]
      field_simp [hq_real_ne]
      ring
  rw [hrange, hzero, zero_add, hshift]

/-- Pointwise pairing identity: for distinct odd primes `p ≠ q`, `a ∈ halfSystem p`, and
`b ∈ halfSystem q`, $\lfloor a/p - b/q + 1 \rfloor + \lfloor b/q - a/p + 1 \rfloor = 1$. -/
theorem floor_sub_add_one_add_symm {p q a b : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (ha : a ∈ halfSystem p) (hb : b ∈ halfSystem q) :
    ⌊(a : ℝ) / p - (b : ℝ) / q + 1⌋ + ⌊(b : ℝ) / q - (a : ℝ) / p + 1⌋ = 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.out.pos
  have ha_bounds := pos_and_lt_of_mem_halfSystem hp.out.two_le ha
  have hb_bounds := pos_and_lt_of_mem_halfSystem hq.out.two_le hb
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr hp2
  have hq_odd : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hq.out).mpr hq2
  rw [mem_halfSystem] at ha hb
  have ha_lt : (a : ℝ) / p < 1 / 2 := by
    rw [div_lt_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
    norm_cast
    omega
  have hb_lt : (b : ℝ) / q < 1 / 2 := by
    rw [div_lt_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
    norm_cast
    omega
  have ha_pos : 0 < (a : ℝ) / p := div_pos (Nat.cast_pos.mpr ha_bounds.1) hp_pos
  have hb_pos : 0 < (b : ℝ) / q := div_pos (Nat.cast_pos.mpr hb_bounds.1) hq_pos
  have hne : (a : ℝ) / p ≠ (b : ℝ) / q := by
    intro heq
    have hmul_real : (a : ℝ) * q = (b : ℝ) * p := by
      have := (div_eq_div_iff hp_pos.ne' hq_pos.ne').mp heq
      linarith
    have hmul_nat : a * q = b * p := by exact_mod_cast hmul_real
    have hdvd : p ∣ a * q := ⟨b, by linarith⟩
    have hndvd_q : ¬ p ∣ q := fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
    have hdvd_a : p ∣ a := (hp.out.dvd_mul.mp hdvd).resolve_right hndvd_q
    exact Nat.not_dvd_of_pos_of_lt ha_bounds.1 ha_bounds.2 hdvd_a
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : ⌊(a : ℝ) / p - (b : ℝ) / q + 1⌋ = 0 := by
      rw [Int.floor_eq_zero_iff, Set.mem_Ico]
      constructor <;> linarith
    have h2 : ⌊(b : ℝ) / q - (a : ℝ) / p + 1⌋ = 1 := by
      rw [Int.floor_eq_iff, Int.cast_one]
      constructor <;> linarith
    rw [h1, h2]
    norm_num
  · have h1 : ⌊(a : ℝ) / p - (b : ℝ) / q + 1⌋ = 1 := by
      rw [Int.floor_eq_iff, Int.cast_one]
      constructor <;> linarith
    have h2 : ⌊(b : ℝ) / q - (a : ℝ) / p + 1⌋ = 0 := by
      rw [Int.floor_eq_zero_iff, Set.mem_Ico]
      constructor <;> linarith
    rw [h1, h2]
    norm_num

/-- Sum evaluation $\mu + \nu = \frac{p-1}{2}\frac{q-1}{2}$ for distinct odd primes `p` and `q`. -/
theorem eisensteinFloorSum_add_symm {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    eisensteinFloorSum p q + eisensteinFloorSum q p = ((p / 2 * (q / 2) : ℕ) : ℤ) := by
  rw [eisensteinFloorSum_eq_double_sum hp2 hq2, eisensteinFloorSum_eq_double_sum hq2 hp2,
    Finset.sum_comm (s := halfSystem q) (t := halfSystem p), ← Finset.sum_add_distrib]
  calc
    ∑ a ∈ halfSystem p,
        ((∑ b ∈ halfSystem q, ⌊(a : ℝ) / p - (b : ℝ) / q + 1⌋) +
          ∑ b ∈ halfSystem q, ⌊(b : ℝ) / q - (a : ℝ) / p + 1⌋)
        = ∑ a ∈ halfSystem p, ∑ b ∈ halfSystem q,
            (⌊(a : ℝ) / p - (b : ℝ) / q + 1⌋ + ⌊(b : ℝ) / q - (a : ℝ) / p + 1⌋) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact Finset.sum_add_distrib.symm
    _ = ∑ _a ∈ halfSystem p, ∑ _b ∈ halfSystem q, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      exact floor_sub_add_one_add_symm hp2 hq2 hpq ha hb
    _ = ((p / 2 * (q / 2) : ℕ) : ℤ) := by
      simp [Finset.sum_const, card_halfSystem]

/-- **Quadratic Reciprocity Law**: for distinct odd primes `p` and `q`,
$\left(\frac{p}{q}\right)\left(\frac{q}{p}\right) = (-1)^{\frac{p-1}{2}\cdot\frac{q-1}{2}}$. -/
theorem quadratic_reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ (p / 2 * (q / 2)) := by
  rw [legendreSym_mul_symm_eq_neg_one_pow hp hq hpq, add_comm (eisensteinFloorSum q p),
    eisensteinFloorSum_add_symm hp hq hpq, Int.toNat_natCast]

end Reciprocity

section NonVacuity

/-- Intended-domain verification at `(p, q) = (3, 5)`: all hypotheses of
`eisensteinFloorSum_add_symm` and `quadratic_reciprocity` hold jointly, giving
`eisensteinFloorSum 3 5 + eisensteinFloorSum 5 3 = 2` and
`@legendreSym 5 ⟨by decide⟩ 3 * @legendreSym 3 ⟨by decide⟩ 5 = 1`. -/
theorem quadratic_reciprocity_three_five :
    eisensteinFloorSum 3 5 + eisensteinFloorSum 5 3 = 2 ∧
      @legendreSym 5 ⟨by decide⟩ 3 * @legendreSym 3 ⟨by decide⟩ 5 = 1 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hq5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsum : eisensteinFloorSum 3 5 + eisensteinFloorSum 5 3 = 2 := by
    simpa using @eisensteinFloorSum_add_symm 3 5 hp3 hq5 (by decide) (by decide) (by decide)
  have hqr : @legendreSym 5 hq5 3 * @legendreSym 3 hp3 5 = 1 := by
    simpa using @quadratic_reciprocity 3 5 hp3 hq5 (by decide) (by decide) (by decide)
  exact ⟨hsum, hqr⟩

/-- Intended-domain verification at `(p, q) = (3, 7)` (both `≡ 3 (mod 4)`):
`eisensteinFloorSum 3 7 + eisensteinFloorSum 7 3 = 3` and
`@legendreSym 7 ⟨by decide⟩ 3 * @legendreSym 3 ⟨by decide⟩ 7 = -1`. -/
theorem quadratic_reciprocity_three_seven :
    eisensteinFloorSum 3 7 + eisensteinFloorSum 7 3 = 3 ∧
      @legendreSym 7 ⟨by decide⟩ 3 * @legendreSym 3 ⟨by decide⟩ 7 = -1 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hq7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hsum : eisensteinFloorSum 3 7 + eisensteinFloorSum 7 3 = 3 := by
    simpa using @eisensteinFloorSum_add_symm 3 7 hp3 hq7 (by decide) (by decide) (by decide)
  have hqr : @legendreSym 7 hq7 3 * @legendreSym 3 hp3 7 = -1 := by
    simpa using @quadratic_reciprocity 3 7 hp3 hq7 (by decide) (by decide) (by decide)
  exact ⟨hsum, hqr⟩

end NonVacuity

end Papers.arxiv_2206_01170

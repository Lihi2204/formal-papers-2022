module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Cristian Cobeli,
   Alexandru Zaharescu, "Visibility phenomena in hypercubes", arXiv:2204.03147v1,
   https://arxiv.org/abs/2204.03147v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03147.PolytopeC
public import Papers.arxiv_2204_03147.PolytopeCGDist

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sections 2.1, 2.3–2.4 & Full `TheoremCG`: Spectra, Mutual Visibility, and Average Distance

This module completes Section 2 of *Visibility phenomena in hypercubes* (`arXiv:2204.03147`) and
also formalizes the limiting visual spectrum $\sigma(\mathcal{W}) \to [0, 1]$ from Section 1:

1. **Section 2.1 (`TheoremCG` part 1)**: combines `lehmer_residue_count` for $q \in \{2, 3\}$ with
   `isVisible_pointC_pointG_of_not_dvd_two_three` to show that for all sufficiently large prime
   $p = d + 1$, every two distinct points in $\mathscr{C} \cup \mathscr{G}$ are mutually visible
   (`isVisible_polytopeC_union_polytopeG_eventually`).
2. **Section 2.3 (`eqDistancesCGZ`, `TheoremCG` parts 6–7)**: proves the origin distance bound for
   $\mathscr{G}$, quantitative asymptotics for ray sines in $\mathscr{G}$ (`raySin_pointG_asymp`)
   and between $\mathscr{C}$ and $\mathscr{G}$ (`raySin_pointC_pointG_asymp`), and the singleton
   limit spectra $\sigma(\mathscr{G}) \to \{\sqrt{7}/4\}$
   (`isLimitSet_visualSpectrumSelf_polytopeG`) and $\sigma(\mathscr{C}, \mathscr{G}) \to
   \{\sqrt{7}/4\}$ (`isLimitSet_visualSpectrum_polytopeCG`), bundled with Parts 1–5 into
   `theoremCG`.
3. **Section 2.4 (`SubsectionAverageCG`, `eqAverageT123`–`eqAverageCGnormalized`)**: proves the
   decomposition $T = T_1 + T_2 + T_3$, the bound $T_2 + T_3 = p^5 / 2 +
   O(p^{29/6} \log^{2/3} p)$, and the asymptotic $A_p(\mathscr{C} \cup \mathscr{G}) =
   1 / \sqrt{6} + O(p^{-1/6} \log^{2/3} p)$ (`normAvgDistCG_asymp`, `tendsto_normAvgDistCG`).
4. **Section 1 (visual spectrum of $\mathcal{W}$)**: proves that for every $N \ge 1$, the limit
   set of $\sigma(\mathcal{W})$ as $d \to \infty$ is $[0, 1]$
   (`isLimitSet_visualSpectrumSelf_hypercubeLattice`).

## Main declarations

- `isVisible_polytopeC_union_polytopeG_eventually`: mutual visibility of $\mathscr{C} \cup
  \mathscr{G}$ for sufficiently large prime $p = d + 1$.
- `abs_polytopeNormDist_zero_pointG_sub_inv_sqrt_three_le`: `eqDistancesCGZ` for $\mathscr{G}$.
- `isLimitSet_visualSpectrumSelf_polytopeG`, `isLimitSet_visualSpectrum_polytopeCG`: `TheoremCG`
  parts 6 and 7.
- `theoremCG`: full Theorem 4 (`TheoremCG`, parts 1–7).
- `avgSqDistCG`, `normAvgDistCG`, `sum_eucDist_sq_polytopeC_union_polytopeG`,
  `sum_eucDist_sq_polytopeG_plus_cross`, `normAvgDistCG_asymp`, `tendsto_normAvgDistCG`:
  Section 2.4 (`SubsectionAverageCG`).
- `isLimitSet_visualSpectrumSelf_hypercubeLattice`: $\sigma(\mathcal{W}) \to [0, 1]$ as
  $d \to \infty$.

## Source correspondence

- `main.tex` (`arXiv:2204.03147`):
  - Section 1 (lines 526–529): `isLimitSet_visualSpectrumSelf_hypercubeLattice`.
  - Section 1 (`TheoremCG`, lines 582–608): `theoremCG`.
  - Section 2.1.2 (lines 794–812): `exists_prime_not_dvd_sub_modInvRep_two_three`,
    `isVisible_polytopeC_union_polytopeG_eventually`.
  - Section 2.3 (`SubsectionSpectrumCG`, `eqDistancesCGZ`, lines 1071–1106):
    `abs_polytopeNormDist_zero_pointG_sub_inv_sqrt_three_le`, `raySin_pointG_asymp`,
    `isLimitSet_visualSpectrumSelf_polytopeG`, `raySin_pointC_pointG_asymp`,
    `isLimitSet_visualSpectrum_polytopeCG` (note that Section 2.3 line 1101 writes
    $\sigma(\mathscr{C}\cup\mathscr{G})$ as a typographical slip for
    $\sigma(\mathscr{C}, \mathscr{G})$ stated in `TheoremCG` part 7).
  - Section 2.4 (`SubsectionAverageCG`, `eqAverageT123`–`eqAverageCGnormalized`, lines 1110–1162):
    `avgSqDistCG`, `normAvgDistCG`, `sum_eucDist_sq_polytopeC_union_polytopeG`,
    `sum_eucDist_sq_polytopeG_plus_cross`, `normAvgDistCG_asymp`, `tendsto_normAvgDistCG`.
-/

public section

namespace Papers.arxiv_2204_03147

open scoped RealInnerProductSpace

/-! ### Elementary logarithm and analytic helpers -/

private theorem half_le_log_prime {p : ℕ} (hp : p.Prime) : (1 / 2 : ℝ) ≤ Real.log p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact hl2.le.trans (Real.log_le_log (by positivity) h2)

private theorem prime_real_log_bounds {q : ℕ} (hq : q.Prime) {p : ℝ} (heq : p = q) :
    (0 : ℝ) < p ∧ (1 : ℝ) ≤ p ∧ (1 / 2 : ℝ) ≤ Real.log p ∧ 0 < Real.log p := by
  subst heq
  exact ⟨Nat.cast_pos.mpr hq.pos, Nat.one_le_cast.mpr hq.one_le, half_le_log_prime hq,
    lt_of_lt_of_le (by norm_num) (half_le_log_prime hq)⟩

private theorem half_le_log_rpow_two_thirds {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) :
    (1 / 2 : ℝ) ≤ x ^ (2 / 3 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hpow : (1 / 2 : ℝ) ^ (3 : ℕ) ≤ (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hx_pos.le]
    norm_num; nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow

private theorem log_le_eight_rpow_eighth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 8 : ℝ))
  rw [Real.log_rpow hx] at h1
  linarith

private theorem log_sq_div_sqrt_le {p : ℕ} (hp : p.Prime) :
    (Real.log (p : ℝ)) ^ 2 / Real.sqrt (p : ℝ) ≤ 64 / (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlog_nn : 0 ≤ Real.log p := (half_le_log_prime hp).trans' (by norm_num)
  have hlog_sq : (Real.log p) ^ 2 ≤ 64 * (p : ℝ) ^ (1 / 4 : ℝ) := by
    have hsq := pow_le_pow_left₀ hlog_nn (log_le_eight_rpow_eighth hp_pos) 2
    have hrp : ((p : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (p : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hp_pos.le]; norm_num
    linarith [show (8 * (p : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = 64 * ((p : ℝ) ^ (1 / 8 : ℝ)) ^ 2 by ring]
  rw [Real.sqrt_eq_rpow]
  have hrp_pos : (0 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
  have hhalf : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hp_pos]; norm_num
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hp_pos _) hrp_pos]
  calc (Real.log p) ^ 2 * (p : ℝ) ^ (1 / 4 : ℝ)
      ≤ 64 * (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by gcongr
    _ = 64 * ((p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = 64 * (p : ℝ) ^ (1 / 2 : ℝ) := by rw [hhalf]

private theorem rpow_neg_sixth_log_le {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (-1 / 6 : ℝ) * (Real.log (p : ℝ)) ^ (2 / 3 : ℝ) ≤
      4 / (p : ℝ) ^ (1 / 12 : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlog_pos : 0 < Real.log p := lt_of_lt_of_le (by norm_num) (half_le_log_prime hp)
  have hlog23 : (Real.log p) ^ (2 / 3 : ℝ) ≤ 4 * (p : ℝ) ^ (1 / 12 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog_pos.le (log_le_eight_rpow_eighth hp_pos)
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp_pos.le] at h1
    have h8 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
      have h3 : ((8 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (4 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((8 : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_left_inj₀ (by positivity) (by norm_num) (by norm_num : 3 ≠ 0)).mp h3
    rw [h8, show (1 / 8 : ℝ) * (2 / 3 : ℝ) = (1 / 12 : ℝ) by norm_num] at h1
    exact h1
  calc (p : ℝ) ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ)
      ≤ (p : ℝ) ^ (-1 / 6 : ℝ) * (4 * (p : ℝ) ^ (1 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog23 (by positivity)
    _ = 4 * ((p : ℝ) ^ (-1 / 6 : ℝ) * (p : ℝ) ^ (1 / 12 : ℝ)) := by ring
    _ = 4 * (p : ℝ) ^ (-1 / 12 : ℝ) := by rw [← Real.rpow_add hp_pos]; norm_num
    _ = 4 / (p : ℝ) ^ (1 / 12 : ℝ) := by
        rw [show (-1 / 12 : ℝ) = -(1 / 12 : ℝ) by norm_num, Real.rpow_neg hp_pos.le,
          div_eq_mul_inv (4 : ℝ)]

/-! ### Part 1: Completion of Section 2.1 (`TheoremCG`, part 1) -/

/-- For every sufficiently large prime $p$, neither $2$ nor $3$ divides all differences
$n - n^{-1}$ for $1 \le n \le p - 1$ (Section 2.1.2, via `lehmer_residue_count`). -/
theorem exists_prime_not_dvd_sub_modInvRep_two_three :
    ∃ p₀ : ℕ, 13 ≤ p₀ ∧ ∀ {p : ℕ}, p₀ ≤ p → p.Prime →
      (¬ ∀ n ∈ Finset.Icc 1 (p - 1), (2 : ℤ) ∣ (n : ℤ) - (modInvRep p n : ℤ)) ∧
      (¬ ∀ n ∈ Finset.Icc 1 (p - 1), (3 : ℤ) ∣ (n : ℤ) - (modInvRep p n : ℤ)) := by
  obtain ⟨C, hC, hleh⟩ := lehmer_residue_count
  let p₀ : ℕ := max 13 (Nat.ceil ((768 * C + 1) ^ 4) + 1)
  refine ⟨p₀, le_max_left _ _, fun {p} hp₀ hp ↦ ?_⟩
  have hp13 : 13 ≤ p := (le_max_left 13 _).trans hp₀
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_gt : (768 * C + 1) ^ 4 < (p : ℝ) := by
    have h1 : (768 * C + 1) ^ 4 < (Nat.ceil ((768 * C + 1) ^ 4) : ℝ) + 1 :=
      lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    have h2 : (Nat.ceil ((768 * C + 1) ^ 4) : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast ((le_max_right 13 _).trans hp₀)
    exact lt_of_lt_of_le h1 h2
  have hrule : ∀ q : ℕ, 2 ≤ q → q ≤ 3 →
      ¬ ∀ n ∈ Finset.Icc 1 (p - 1), (q : ℤ) ∣ (n : ℤ) - (modInvRep p n : ℤ) := by
    intro q hq2 hq3 hall
    have hmod_all : ∀ n ∈ Finset.Icc 1 (p - 1), n % q = modInvRep p n % q := by
      intro n hn
      obtain ⟨k, hk⟩ := hall n hn
      have hz : ((n : ℤ) % (q : ℤ)) = ((modInvRep p n : ℤ) % (q : ℤ)) := by
        have h1 : (n : ℤ) = (modInvRep p n : ℤ) + (q : ℤ) * k := by linarith
        rw [h1, Int.add_mul_emod_self_left]
      exact_mod_cast hz
    have hfilt : (Finset.Icc 1 (p - 1)).filter (fun n ↦ n % q = modInvRep p n % q) =
        Finset.Icc 1 (p - 1) := Finset.filter_true_of_mem hmod_all
    have hbound := hleh hp (by omega : 1 ≤ q)
    rw [hfilt, Nat.card_Icc, show p - 1 + 1 - 1 = p - 1 by omega,
      Nat.cast_sub hp.one_le, Nat.cast_one] at hbound
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 1 ≤ q)
    have hq_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    have hq_le3 : (q : ℝ) ≤ 3 := by exact_mod_cast hq3
    have hp_ge13 : (13 : ℝ) ≤ p := by exact_mod_cast hp13
    have hdiv_le : (p : ℝ) / q ≤ (p : ℝ) / 2 :=
      div_le_div_of_nonneg_left hp_pos.le (by norm_num) hq_ge2
    have hlhs_ge : (p : ℝ) / 4 ≤ |(p : ℝ) - 1 - (p : ℝ) / q| := by
      have hpos : (p : ℝ) / 4 ≤ (p : ℝ) - 1 - (p : ℝ) / q := by linarith
      exact hpos.trans (le_abs_self _)
    have hsqrt_le : Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 ≤ 64 * (p : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 := log_sq_div_sqrt_le hp
      have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
      have hrp_pos : (0 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have hmul : Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 =
          (p : ℝ) * ((Real.log (p : ℝ)) ^ 2 / Real.sqrt (p : ℝ)) := by
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
        field_simp [hsq_pos.ne']
        nlinarith [hsq]
      rw [hmul]
      calc (p : ℝ) * ((Real.log (p : ℝ)) ^ 2 / Real.sqrt (p : ℝ))
          ≤ (p : ℝ) * (64 / (p : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hp_pos.le
        _ = 64 * ((p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (1 / 4 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 64 * (p : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_sub hp_pos]; norm_num
    have hrhs_le : C * (q : ℝ) * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 ≤
        192 * C * (p : ℝ) ^ (3 / 4 : ℝ) := by
      calc C * (q : ℝ) * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2
          = C * (q : ℝ) * (Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by ring
        _ ≤ C * 3 * (64 * (p : ℝ) ^ (3 / 4 : ℝ)) := by
            have hnn : 0 ≤ Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 := by positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hq_le3 hC.le) hsqrt_le hnn (by positivity)
        _ = 192 * C * (p : ℝ) ^ (3 / 4 : ℝ) := by ring
    have hp14_gt : 768 * C + 1 < (p : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hp_gt (by norm_num : (0 : ℝ) < 1 / 4)
      have hlhs : ((768 * C + 1) ^ 4) ^ (1 / 4 : ℝ) = 768 * C + 1 := by
        rw [← Real.rpow_natCast (768 * C + 1) 4, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [hlhs] at h1
    have hsplit : (p : ℝ) = (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hp_pos]; norm_num
    have hcontra : 192 * C * (p : ℝ) ^ (3 / 4 : ℝ) < (p : ℝ) / 4 := by
      rw [hsplit]
      have hrp34 : (0 : ℝ) < (p : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      nlinarith
    linarith
  exact ⟨hrule 2 le_rfl (by norm_num), hrule 3 (by norm_num) le_rfl⟩

/-- **Theorem 4 (`TheoremCG`), part 1 (third claim)**: for all sufficiently large prime
$p = d + 1$, every two distinct points in $\mathscr{C} \cup \mathscr{G}$ are mutually visible. -/
theorem isVisible_polytopeC_union_polytopeG_eventually :
    ∃ p₀ : ℕ, ∀ {d : ℕ}, p₀ ≤ d + 1 → (d + 1).Prime →
      ∀ v ∈ polytopeC d ∪ polytopeG (d + 1), ∀ w ∈ polytopeC d ∪ polytopeG (d + 1),
        v ≠ w → IsVisible v w := by
  obtain ⟨p₀, hp₀13, hndvd⟩ := exists_prime_not_dvd_sub_modInvRep_two_three
  refine ⟨p₀, fun {d} hd hp v hv w hw hne ↦ ?_⟩
  have hd12 : 12 ≤ d := by omega
  have ⟨h2, h3⟩ := hndvd hd hp
  rw [show d + 1 - 1 = d by omega] at h2 h3
  rw [Finset.mem_union] at hv hw
  rcases hv with hvC | hvG <;> rcases hw with hwC | hwG
  · rw [polytopeC_def, Finset.mem_image] at hvC hwC
    obtain ⟨k, -, rfl⟩ := hvC; obtain ⟨l, -, rfl⟩ := hwC
    exact isVisible_pointC_of_prime hp (fun h ↦ hne (h ▸ rfl))
  · rw [polytopeC_def, Finset.mem_image] at hvC
    rw [polytopeG_def, Finset.mem_image] at hwG
    obtain ⟨k, -, rfl⟩ := hvC; obtain ⟨l, -, rfl⟩ := hwG
    by_cases hkl : k = l
    · subst hkl; exact isVisible_pointC_pointG_of_not_dvd_two_three hd12 hp k h2 h3
    · exact isVisible_pointC_pointG_ne hp hkl
  · rw [polytopeG_def, Finset.mem_image] at hvG
    rw [polytopeC_def, Finset.mem_image] at hwC
    obtain ⟨l, -, rfl⟩ := hvG; obtain ⟨k, -, rfl⟩ := hwC
    apply isVisible_symm
    by_cases hkl : k = l
    · subst hkl; exact isVisible_pointC_pointG_of_not_dvd_two_three hd12 hp k h2 h3
    · exact isVisible_pointC_pointG_ne hp hkl
  · rw [polytopeG_def, Finset.mem_image] at hvG hwG
    obtain ⟨k, -, rfl⟩ := hvG; obtain ⟨l, -, rfl⟩ := hwG
    exact isVisible_pointG hp (fun h ↦ hne (h ▸ rfl))

/-! ### Part 2: Section 2.3 (`eqDistancesCGZ` and `TheoremCG`, parts 6–7) -/

/-- Normalized origin distance bound for $\mathscr{G}$ (`eqDistancesCGZ`, Section 2.3): for
prime $p = d + 1$ ($d \ge 2$) and every $k \in \mathrm{Fin}(d + 1)$,
$|\mathfrak{d}_d(\mathbf{0}, \mathfrak{g}_k) - 1/\sqrt{3}| \le 3 / d$. -/
theorem abs_polytopeNormDist_zero_pointG_sub_inv_sqrt_three_le {d : ℕ} (hd : 2 ≤ d)
    (hp : (d + 1).Prime) (k : Fin (d + 1)) :
    |polytopeNormDist d 0 (pointG (d + 1) k) - 1 / Real.sqrt 3| ≤ 3 / (d : ℝ) := by
  have heq : eucDist 0 (pointG (d + 1) k) = eucDist 0 (pointC d k) := by
    have hsq : eucDist 0 (pointG (d + 1) k) ^ 2 = eucDist 0 (pointC d k) ^ 2 := by
      rw [eucDist_sq_zero_pointG hp, eucDist_sq_zero_pointC]; simp
    nlinarith [eucDist_nonneg 0 (pointG (d + 1) k), eucDist_nonneg 0 (pointC d k)]
  simpa [polytopeNormDist_def, heq] using
    abs_polytopeNormDist_zero_pointC_sub_inv_sqrt_three_le hd k

/-- Quantitative Lipschitz conversion from squared Euclidean distance to ray sine for two nonzero
points on the same sphere around the origin:
$|\sin\angle(\mathbf{v}, \mathbf{w}) - \sqrt{7}/4| \le 2 |\mathfrak{d}(\mathbf{v}, \mathbf{w})^2 /
\|\mathbf{v}\|^2 - 1 / 2|$. -/
private theorem abs_raySin_sub_sqrt_seven_div_four_le {d : ℕ} {v w : Fin d → ℤ}
    (hnorm : ‖toEuclidean v‖ = ‖toEuclidean w‖) (hv : v ≠ 0) :
    |raySin v w - Real.sqrt 7 / 4| ≤
      2 * |eucDist v w ^ 2 / ‖toEuclidean v‖ ^ 2 - 1 / 2| := by
  have hnorm_pos : 0 < ‖toEuclidean v‖ := norm_pos_iff.mpr (mt toEuclidean_eq_zero_iff.mp hv)
  set t : ℝ := eucDist v w ^ 2 / ‖toEuclidean v‖ ^ 2
  have ht_nn : 0 ≤ t := by positivity
  have ht_le4 : t ≤ 4 := by
    have hdist_le : eucDist v w ≤ 2 * ‖toEuclidean v‖ := by
      rw [eucDist_def, dist_eq_norm]
      calc ‖toEuclidean v - toEuclidean w‖ ≤ ‖toEuclidean v‖ + ‖toEuclidean w‖ := norm_sub_le _ _
        _ = 2 * ‖toEuclidean v‖ := by rw [hnorm]; ring
    have hsq : eucDist v w ^ 2 ≤ 4 * ‖toEuclidean v‖ ^ 2 := by
      have := pow_le_pow_left₀ (eucDist_nonneg v w) hdist_le 2
      linarith [show (2 * ‖toEuclidean v‖) ^ 2 = 4 * ‖toEuclidean v‖ ^ 2 by ring]
    exact (div_le_iff₀ (pow_pos hnorm_pos 2)).mpr hsq
  have ha_nn : 0 ≤ t * (1 - t / 4) := mul_nonneg ht_nn (by linarith)
  have h7_eq : Real.sqrt 7 / 4 = Real.sqrt (7 / 16) := by
    rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq7_ge : (1 / 2 : ℝ) ≤ Real.sqrt (7 / 16) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hden_pos : 0 < Real.sqrt (t * (1 - t / 4)) + Real.sqrt (7 / 16) := by
    linarith [Real.sqrt_nonneg (t * (1 - t / 4))]
  have hdiff_sqrt :
      |Real.sqrt (t * (1 - t / 4)) - Real.sqrt (7 / 16)| *
        (Real.sqrt (t * (1 - t / 4)) + Real.sqrt (7 / 16)) =
      |t * (1 - t / 4) - 7 / 16| := by
    rw [← abs_of_pos hden_pos, ← abs_mul,
      show (Real.sqrt (t * (1 - t / 4)) - Real.sqrt (7 / 16)) *
          (Real.sqrt (t * (1 - t / 4)) + Real.sqrt (7 / 16)) =
        Real.sqrt (t * (1 - t / 4)) ^ 2 - Real.sqrt (7 / 16) ^ 2 by ring,
      Real.sq_sqrt ha_nn, Real.sq_sqrt (by norm_num)]
  have hfactor : |t * (1 - t / 4) - 7 / 16| ≤ |t - 1 / 2| := by
    rw [show t * (1 - t / 4) - 7 / 16 = (t - 1 / 2) * (7 / 8 - t / 4) by ring, abs_mul]
    have habs : |7 / 8 - t / 4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  rw [raySin_eq_of_norm_eq hnorm hv, h7_eq]
  have hle : |Real.sqrt (t * (1 - t / 4)) - Real.sqrt (7 / 16)| ≤
      |t * (1 - t / 4) - 7 / 16| / (1 / 2) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
    calc |Real.sqrt (t * (1 - t / 4)) - Real.sqrt (7 / 16)| * (1 / 2)
        ≤ |Real.sqrt (t * (1 - t / 4)) - Real.sqrt (7 / 16)| *
            (Real.sqrt (t * (1 - t / 4)) + Real.sqrt (7 / 16)) := by
          gcongr; linarith [Real.sqrt_nonneg (t * (1 - t / 4))]
      _ = |t * (1 - t / 4) - 7 / 16| := hdiff_sqrt
  linarith

/-- Helper turning a squared-distance bound `|eucDist v w ^ 2 - p^3 / 6| ≤ E` for points on the
sphere of squared radius $R = d (d + 1) (2 d + 1) / 6$ ($p = d + 1$, $d \ge 2$) into a bound on
`|\sin\angle(v, w) - \sqrt{7}/4|`. -/
private theorem abs_raySin_sub_sqrt_seven_div_four_of_eucDist_sq {d : ℕ} (hd : 2 ≤ d)
    {v w : Fin (d + 1) → ℤ} {E : ℝ}
    (hvR : ‖toEuclidean v‖ ^ 2 = (d : ℝ) * (d + 1 : ℝ) * (2 * d + 1 : ℝ) / 6)
    (hwR : ‖toEuclidean w‖ ^ 2 = (d : ℝ) * (d + 1 : ℝ) * (2 * d + 1 : ℝ) / 6)
    (hE : |eucDist v w ^ 2 - ((d + 1 : ℕ) : ℝ) ^ 3 / 6| ≤ E) :
    |raySin v w - Real.sqrt 7 / 4| ≤
      12 * E / ((d + 1 : ℕ) : ℝ) ^ 3 + 3 / ((d + 1 : ℕ) : ℝ) := by
  set p : ℝ := ((d + 1 : ℕ) : ℝ)
  have hp_eq : p = (d : ℝ) + 1 := by simp [p]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp3 : (3 : ℝ) ≤ p := by linarith
  have hp_pos : (0 : ℝ) < p := by linarith
  have hR_pos : 0 < ‖toEuclidean v‖ ^ 2 := by rw [hvR]; positivity
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hR_pos
  have hnorm : ‖toEuclidean v‖ = ‖toEuclidean w‖ := by
    nlinarith [norm_nonneg (toEuclidean v), norm_nonneg (toEuclidean w), hvR, hwR]
  have hR_ge : p ^ 3 / 6 ≤ ‖toEuclidean v‖ ^ 2 := by
    rw [hvR, hp_eq]; nlinarith
  have hR_diff : |p ^ 3 / 6 - ‖toEuclidean v‖ ^ 2 / 2| ≤ p ^ 2 / 4 := by
    have heq : p ^ 3 / 6 - ‖toEuclidean v‖ ^ 2 / 2 = (3 * p ^ 2 - p) / 12 := by
      rw [hvR, hp_eq]; ring
    rw [heq, abs_of_nonneg (by nlinarith)]
    nlinarith
  have hratio : |eucDist v w ^ 2 / ‖toEuclidean v‖ ^ 2 - 1 / 2| ≤
      6 * E / p ^ 3 + 3 / (2 * p) := by
    rw [show eucDist v w ^ 2 / ‖toEuclidean v‖ ^ 2 - 1 / 2 =
        (eucDist v w ^ 2 - ‖toEuclidean v‖ ^ 2 / 2) / ‖toEuclidean v‖ ^ 2 by
          rw [sub_div, div_div, mul_comm (2 : ℝ), ← div_div, div_self hR_pos.ne'],
      abs_div, abs_of_pos hR_pos]
    have hnum : |eucDist v w ^ 2 - ‖toEuclidean v‖ ^ 2 / 2| ≤ E + p ^ 2 / 4 := by
      have htri := abs_add_le (eucDist v w ^ 2 - p ^ 3 / 6) (p ^ 3 / 6 - ‖toEuclidean v‖ ^ 2 / 2)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hE_nn : 0 ≤ E := (abs_nonneg _).trans hE
    calc |eucDist v w ^ 2 - ‖toEuclidean v‖ ^ 2 / 2| / ‖toEuclidean v‖ ^ 2
        ≤ (E + p ^ 2 / 4) / (p ^ 3 / 6) :=
          div_le_div₀ (by positivity) hnum (by positivity) hR_ge
      _ = 6 * E / p ^ 3 + 3 / (2 * p) := by field_simp [hp_pos.ne']; ring
  have hsin := abs_raySin_sub_sqrt_seven_div_four_le hnorm hv_ne
  calc |raySin v w - Real.sqrt 7 / 4|
      ≤ 2 * (6 * E / p ^ 3 + 3 / (2 * p)) := by linarith
    _ = 12 * E / p ^ 3 + 3 / p := by field_simp [hp_pos.ne']; ring

/-- Quantitative ray-sine estimate for distinct vertices of $\mathscr{G}$ (Section 2.3):
$\sin\angle(\mathfrak{g}_k, \mathfrak{g}_l) = \sqrt{7}/4 + O(\log^2 p / \sqrt{p})$. -/
theorem raySin_pointG_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 2 ≤ d → (d + 1).Prime →
      ∀ {k l : Fin (d + 1)}, k ≠ l →
      |raySin (pointG (d + 1) k) (pointG (d + 1) l) - Real.sqrt 7 / 4| ≤
        C * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2 / Real.sqrt ((d + 1 : ℕ) : ℝ) := by
  obtain ⟨C₀, hC₀, hsq⟩ := eucDist_sq_pointG
  refine ⟨12 * C₀ + 12, by positivity, fun {d} hd hp {k l} hkl ↦ ?_⟩
  set p : ℝ := ((d + 1 : ℕ) : ℝ)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hp.one_le)
  have h4 : (1 : ℝ) ≤ 4 * (Real.log p) ^ 2 := by nlinarith [half_le_log_prime hp]
  have hvR : ‖toEuclidean (pointG (d + 1) k)‖ ^ 2 =
      (d : ℝ) * (d + 1 : ℝ) * (2 * d + 1 : ℝ) / 6 := by
    simpa [Nat.add_sub_cancel] using norm_sq_toEuclidean_pointG hp k
  have hwR : ‖toEuclidean (pointG (d + 1) l)‖ ^ 2 =
      (d : ℝ) * (d + 1 : ℝ) * (2 * d + 1 : ℝ) / 6 := by
    simpa [Nat.add_sub_cancel] using norm_sq_toEuclidean_pointG hp l
  have h1 := abs_raySin_sub_sqrt_seven_div_four_of_eucDist_sq hd hvR hwR (hsq hd hp hkl)
  have hp52 : p ^ (5 / 2 : ℝ) / p ^ 3 = 1 / Real.sqrt p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast p 3, ← Real.rpow_sub hp_pos,
      show (5 / 2 : ℝ) - ((3 : ℕ) : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hp_pos.le,
      ← one_div]
  have hterm1 : 12 * (C₀ * p ^ (5 / 2 : ℝ) * (Real.log p) ^ 2) / p ^ 3 =
      12 * C₀ * (Real.log p) ^ 2 / Real.sqrt p := by
    calc _ = 12 * C₀ * (Real.log p) ^ 2 * (p ^ (5 / 2 : ℝ) / p ^ 3) := by ring
      _ = 12 * C₀ * (Real.log p) ^ 2 / Real.sqrt p := by rw [hp52]; ring
  have hterm2 : 3 / p ≤ 12 * (Real.log p) ^ 2 / Real.sqrt p := by
    have hsqp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
    rw [div_le_div_iff₀ hp_pos hsqrt_pos]
    calc 3 * Real.sqrt p ≤ 3 * (4 * (Real.log p) ^ 2) * Real.sqrt p := by nlinarith
      _ ≤ 3 * (4 * (Real.log p) ^ 2) * (Real.sqrt p * Real.sqrt p) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = 12 * (Real.log p) ^ 2 * p := by rw [hsqp]; ring
  rw [hterm1] at h1
  calc |raySin (pointG (d + 1) k) (pointG (d + 1) l) - Real.sqrt 7 / 4|
      ≤ 12 * C₀ * (Real.log p) ^ 2 / Real.sqrt p +
          12 * (Real.log p) ^ 2 / Real.sqrt p := by linarith
    _ = (12 * C₀ + 12) * (Real.log p) ^ 2 / Real.sqrt p := by ring

/-- **Theorem 4 (`TheoremCG`), part 6**: as $p = d + 1 \to \infty$ through primes, the limit set of
the visual spectrum $\sigma(\mathscr{G})$ is the singleton $\{\sqrt{7}/4\}$. -/
theorem isLimitSet_visualSpectrumSelf_polytopeG :
    IsLimitSet primeDimFilter
      (fun d ↦ visualSpectrumSelf (polytopeG (d + 1) : Set (Fin (d + 1) → ℤ)))
      {Real.sqrt 7 / 4} := by
  rw [isLimitSet_singleton_iff]
  obtain ⟨C, hC, hsin⟩ := raySin_pointG_asymp
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · rw [eventually_primeDimFilter]
    obtain ⟨D, hD⟩ := exists_nat_gt ((64 * C / ε) ^ 4)
    refine ⟨D, fun d hdD hd2 hp s hs ↦ ?_⟩
    rw [visualSpectrumSelf_def, visualSpectrum_def] at hs
    rcases hs with ⟨m₁, hm₁, m₂, hm₂, hne, rfl⟩
    rw [Finset.mem_coe, polytopeG_def, Finset.mem_image] at hm₁ hm₂
    obtain ⟨k, -, rfl⟩ := hm₁; obtain ⟨l, -, rfl⟩ := hm₂
    have hkl : k ≠ l := fun h ↦ hne (h ▸ rfl)
    set p : ℝ := ((d + 1 : ℕ) : ℝ)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hp_gt : (64 * C / ε) ^ 4 < p := hD.trans (Nat.cast_lt.mpr (by omega : D < d + 1))
    have hrp_gt : 64 * C / ε < p ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hp_gt (by norm_num : (0 : ℝ) < 1 / 4)
      have hlhs : ((64 * C / ε) ^ 4) ^ (1 / 4 : ℝ) = 64 * C / ε := by
        rw [← Real.rpow_natCast (64 * C / ε) 4, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [hlhs] at h1
    have herr_lt : C * (64 / p ^ (1 / 4 : ℝ)) < ε := by
      rw [show C * (64 / p ^ (1 / 4 : ℝ)) = (64 * C) / p ^ (1 / 4 : ℝ) by ring,
        div_lt_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
      linarith [(div_lt_iff₀ hε).mp hrp_gt]
    calc |raySin (pointG (d + 1) k) (pointG (d + 1) l) - Real.sqrt 7 / 4|
        ≤ C * ((Real.log p) ^ 2 / Real.sqrt p) := by
          have := hsin hd2 hp hkl
          linarith [show C * (Real.log p) ^ 2 / Real.sqrt p =
            C * ((Real.log p) ^ 2 / Real.sqrt p) by ring]
      _ ≤ C * (64 / p ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left (log_sq_div_sqrt_le hp) hC.le
      _ < ε := herr_lt
  · rw [eventually_primeDimFilter]
    refine ⟨2, fun d _ hd2 hp ↦ ?_⟩
    have h01 : (⟨0, by omega⟩ : Fin (d + 1)) ≠ ⟨1, by omega⟩ := by simp
    refine ⟨raySin (pointG (d + 1) ⟨0, by omega⟩) (pointG (d + 1) ⟨1, by omega⟩),
      pointG (d + 1) ⟨0, by omega⟩,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      pointG (d + 1) ⟨1, by omega⟩,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      (pointG_injective hp).ne h01, rfl⟩

/-- Quantitative ray-sine estimate between $\mathscr{C}$ and $\mathscr{G}$ (Section 2.3): for
prime $p = d + 1$ ($d \ge 2$) and all $\mathfrak{c}_k \in \mathscr{C}$,
$\mathfrak{g}_l \in \mathscr{G}$,
$\sin\angle(\mathfrak{c}_k, \mathfrak{g}_l) = \sqrt{7}/4 + O(p^{-1/6} \log^{2/3} p)$. -/
theorem raySin_pointC_pointG_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 2 ≤ d → (d + 1).Prime →
      ∀ k l : Fin (d + 1),
      |raySin (pointC d k) (pointG (d + 1) l) - Real.sqrt 7 / 4| ≤
        C * ((d + 1 : ℕ) : ℝ) ^ (-1 / 6 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
  obtain ⟨C₀, hC₀, hsq⟩ := eucDist_sq_pointC_pointG
  refine ⟨12 * C₀ + 6, by positivity, fun {d} hd hp k l ↦ ?_⟩
  set p : ℝ := ((d + 1 : ℕ) : ℝ)
  obtain ⟨hp_pos, hp_ge1, hlog_ge, hlog_pos⟩ := prime_real_log_bounds hp (p := p) rfl
  have hvR : ‖toEuclidean (pointC d k)‖ ^ 2 = (d : ℝ) * (d + 1 : ℝ) * (2 * d + 1 : ℝ) / 6 :=
    norm_sq_toEuclidean_pointC d k
  have hwR : ‖toEuclidean (pointG (d + 1) l)‖ ^ 2 =
      (d : ℝ) * (d + 1 : ℝ) * (2 * d + 1 : ℝ) / 6 := by
    simpa [Nat.add_sub_cancel] using norm_sq_toEuclidean_pointG hp l
  have hsq' : |eucDist (pointC d k) (pointG (d + 1) l) ^ 2 - p ^ 3 / 6| ≤
      C₀ * p ^ (17 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
    rw [eucDist_comm]; exact hsq hd hp k l
  have h1 := abs_raySin_sub_sqrt_seven_div_four_of_eucDist_sq hd hvR hwR hsq'
  have hp_div : p ^ (17 / 6 : ℝ) / p ^ 3 = p ^ (-1 / 6 : ℝ) := by
    rw [← Real.rpow_natCast p 3, ← Real.rpow_sub hp_pos]; norm_num
  have hterm1 : 12 * (C₀ * p ^ (17 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ)) / p ^ 3 =
      12 * C₀ * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
    calc _ = 12 * C₀ * (p ^ (17 / 6 : ℝ) / p ^ 3) * (Real.log p) ^ (2 / 3 : ℝ) := by ring
      _ = _ := by rw [hp_div]
  have hlog23 : (1 / 2 : ℝ) ≤ (Real.log p) ^ (2 / 3 : ℝ) :=
    half_le_log_rpow_two_thirds hlog_ge
  have hp_inv_le : 1 / p ≤ p ^ (-1 / 6 : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one p]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
  have hterm2 : 3 / p ≤ 6 * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
    calc 3 / p = 3 * (1 / p) := by ring
      _ ≤ 3 * p ^ (-1 / 6 : ℝ) := mul_le_mul_of_nonneg_left hp_inv_le (by norm_num)
      _ = 6 * p ^ (-1 / 6 : ℝ) * (1 / 2) := by ring
      _ ≤ 6 * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog23 (by positivity)
  rw [hterm1] at h1
  calc |raySin (pointC d k) (pointG (d + 1) l) - Real.sqrt 7 / 4|
      ≤ 12 * C₀ * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) +
          6 * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by linarith
    _ = (12 * C₀ + 6) * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by ring

/-- **Theorem 4 (`TheoremCG`), part 7**: as $p = d + 1 \to \infty$ through primes, the limit set of
the visual spectrum $\sigma(\mathscr{C}, \mathscr{G})$ is the singleton $\{\sqrt{7}/4\}$. -/
theorem isLimitSet_visualSpectrum_polytopeCG :
    IsLimitSet primeDimFilter
      (fun d ↦ visualSpectrum (polytopeC d : Set (Fin (d + 1) → ℤ))
        (polytopeG (d + 1) : Set (Fin (d + 1) → ℤ)))
      {Real.sqrt 7 / 4} := by
  rw [isLimitSet_singleton_iff]
  obtain ⟨C, hC, hsin⟩ := raySin_pointC_pointG_asymp
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · rw [eventually_primeDimFilter]
    obtain ⟨D, hD⟩ := exists_nat_gt ((4 * C / ε) ^ 12)
    refine ⟨D, fun d hdD hd2 hp s hs ↦ ?_⟩
    rw [visualSpectrum_def] at hs
    rcases hs with ⟨c, hc, g, hg, -, rfl⟩
    rw [Finset.mem_coe, polytopeC_def, Finset.mem_image] at hc
    rw [Finset.mem_coe, polytopeG_def, Finset.mem_image] at hg
    obtain ⟨k, -, rfl⟩ := hc; obtain ⟨l, -, rfl⟩ := hg
    set p : ℝ := ((d + 1 : ℕ) : ℝ)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hp_gt : (4 * C / ε) ^ 12 < p := hD.trans (Nat.cast_lt.mpr (by omega : D < d + 1))
    have hrp_gt : 4 * C / ε < p ^ (1 / 12 : ℝ) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hp_gt (by norm_num : (0 : ℝ) < 1 / 12)
      have hlhs : ((4 * C / ε) ^ 12) ^ (1 / 12 : ℝ) = 4 * C / ε := by
        rw [← Real.rpow_natCast (4 * C / ε) 12, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [hlhs] at h1
    have herr_lt : C * (4 / p ^ (1 / 12 : ℝ)) < ε := by
      rw [show C * (4 / p ^ (1 / 12 : ℝ)) = (4 * C) / p ^ (1 / 12 : ℝ) by ring,
        div_lt_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
      linarith [(div_lt_iff₀ hε).mp hrp_gt]
    calc |raySin (pointC d k) (pointG (d + 1) l) - Real.sqrt 7 / 4|
        ≤ C * (p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ)) := by
          have := hsin hd2 hp k l
          linarith [show C * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) =
            C * (p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ)) by ring]
      _ ≤ C * (4 / p ^ (1 / 12 : ℝ)) :=
          mul_le_mul_of_nonneg_left (rpow_neg_sixth_log_le hp) hC.le
      _ < ε := herr_lt
  · rw [eventually_primeDimFilter]
    refine ⟨4, fun d hd4 _ hp ↦ ?_⟩
    have hdisj := polytopeC_disjoint_polytopeG hd4 hp
    have hc : pointC d ⟨0, Nat.succ_pos d⟩ ∈ polytopeC d :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hg : pointG (d + 1) ⟨0, Nat.succ_pos d⟩ ∈ polytopeG (d + 1) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hne : pointC d ⟨0, Nat.succ_pos d⟩ ≠ pointG (d + 1) ⟨0, Nat.succ_pos d⟩ :=
      fun heq ↦ Finset.disjoint_left.mp hdisj hc (heq ▸ hg)
    exact ⟨raySin (pointC d ⟨0, Nat.succ_pos d⟩) (pointG (d + 1) ⟨0, Nat.succ_pos d⟩),
      pointC d ⟨0, Nat.succ_pos d⟩, Finset.mem_coe.mpr hc,
      pointG (d + 1) ⟨0, Nat.succ_pos d⟩, Finset.mem_coe.mpr hg, hne, rfl⟩

/-- **Theorem 4 (`TheoremCG`, `main.tex` lines 582–608)**: complete seven-part characterization of
visibility, normalized distance limit sets, and visual spectra for the distinguished polytopes
$\mathscr{C}$ and $\mathscr{G}$. -/
theorem theoremCG :
    ((∀ {d : ℕ}, 2 ≤ d → ∀ c ∈ polytopeC d, IsVisible 0 c) ∧
     (∀ {p : ℕ}, p.Prime → ∀ g ∈ polytopeG p, IsVisible 0 g) ∧
     (∀ {p : ℕ}, p.Prime → ∀ g₁ ∈ polytopeG p, ∀ g₂ ∈ polytopeG p, g₁ ≠ g₂ → IsVisible g₁ g₂) ∧
     (∃ p₀ : ℕ, ∀ {d : ℕ}, p₀ ≤ d + 1 → (d + 1).Prime →
       ∀ v ∈ polytopeC d ∪ polytopeG (d + 1), ∀ w ∈ polytopeC d ∪ polytopeG (d + 1),
         v ≠ w → IsVisible v w)) ∧
    IsLimitSet Filter.atTop
      (fun d ↦ {r : ℝ | ∃ c₁ ∈ polytopeC d, ∃ c₂ ∈ polytopeC d,
        c₁ ≠ c₂ ∧ r = polytopeNormDist d c₁ c₂})
      (Set.Icc 0 (1 / 2)) ∧
    IsLimitSet primeDimFilter
      (fun d ↦ {r : ℝ | ∃ g₁ ∈ polytopeG (d + 1), ∃ g₂ ∈ polytopeG (d + 1),
        g₁ ≠ g₂ ∧ r = polytopeNormDist d g₁ g₂})
      {1 / Real.sqrt 6} ∧
    IsLimitSet primeDimFilter
      (fun d ↦ {r : ℝ | ∃ c ∈ polytopeC d, ∃ g ∈ polytopeG (d + 1),
        r = polytopeNormDist d c g})
      {1 / Real.sqrt 6} ∧
    IsLimitSet Filter.atTop
      (fun d ↦ visualSpectrumSelf (polytopeC d : Set (Fin (d + 1) → ℤ)))
      (Set.Icc 0 (Real.sqrt 39 / 8)) ∧
    IsLimitSet primeDimFilter
      (fun d ↦ visualSpectrumSelf (polytopeG (d + 1) : Set (Fin (d + 1) → ℤ)))
      {Real.sqrt 7 / 4} ∧
    IsLimitSet primeDimFilter
      (fun d ↦ visualSpectrum (polytopeC d : Set (Fin (d + 1) → ℤ))
        (polytopeG (d + 1) : Set (Fin (d + 1) → ℤ)))
      {Real.sqrt 7 / 4} := by
  refine ⟨⟨?_, ?_, ?_, isVisible_polytopeC_union_polytopeG_eventually⟩,
    isLimitSet_dist_polytopeC, isLimitSet_dist_polytopeG, isLimitSet_dist_polytopeCG,
    isLimitSet_visualSpectrumSelf_polytopeC, isLimitSet_visualSpectrumSelf_polytopeG,
    isLimitSet_visualSpectrum_polytopeCG⟩
  · intro d hd c hc
    rw [polytopeC_def, Finset.mem_image] at hc
    obtain ⟨k, -, rfl⟩ := hc
    exact isVisible_zero_pointC (by omega) k
  · intro p hp g hg
    rw [polytopeG_def, Finset.mem_image] at hg
    obtain ⟨k, -, rfl⟩ := hg
    exact isVisible_zero_pointG hp k
  · intro p hp g₁ hg₁ g₂ hg₂ hne
    rw [polytopeG_def, Finset.mem_image] at hg₁ hg₂
    obtain ⟨k, -, rfl⟩ := hg₁; obtain ⟨l, -, rfl⟩ := hg₂
    exact isVisible_pointG hp (fun h ↦ hne (h ▸ rfl))

/-! ### Part 3: Section 2.4 (`SubsectionAverageCG`, `eqAverageT123`–`eqAverageCGnormalized`) -/

/-- The average squared Euclidean distance $A(\mathscr{C} \cup \mathscr{G}) = T / (4 p^2)$ over all
ordered pairs in $(\mathscr{C} \cup \mathscr{G})^2$ for $p = d + 1$ (`SubsectionAverageCG`,
`main.tex` line 1117). -/
noncomputable def avgSqDistCG (d : ℕ) : ℝ :=
  (∑ v ∈ polytopeC d ∪ polytopeG (d + 1),
    ∑ w ∈ polytopeC d ∪ polytopeG (d + 1), eucDist v w ^ 2) /
    (4 * ((d + 1 : ℕ) : ℝ) ^ 2)

theorem avgSqDistCG_def (d : ℕ) :
    avgSqDistCG d =
      (∑ v ∈ polytopeC d ∪ polytopeG (d + 1),
        ∑ w ∈ polytopeC d ∪ polytopeG (d + 1), eucDist v w ^ 2) /
        (4 * ((d + 1 : ℕ) : ℝ) ^ 2) := by rfl

theorem avgSqDistCG_nonneg (d : ℕ) : 0 ≤ avgSqDistCG d := by
  rw [avgSqDistCG_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by positivity)

/-- The normalized root-mean-square distance $A_p(\mathscr{C} \cup \mathscr{G}) :=
\sqrt{A(\mathscr{C} \cup \mathscr{G})} / p^{3/2}$ for $p = d + 1$ (`eqAverageCGnormalizedDef`,
`main.tex` line 1148). -/
noncomputable def normAvgDistCG (d : ℕ) : ℝ :=
  Real.sqrt (avgSqDistCG d) / (((d + 1 : ℕ) : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ))

theorem normAvgDistCG_def (d : ℕ) :
    normAvgDistCG d =
      Real.sqrt (avgSqDistCG d) / (((d + 1 : ℕ) : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ)) := by rfl

theorem normAvgDistCG_nonneg (d : ℕ) : 0 ≤ normAvgDistCG d :=
  div_nonneg (Real.sqrt_nonneg _) (by positivity)

/-- For $d \ge 4$ and prime $p = d + 1$, $\#(\mathscr{C} \cup \mathscr{G}) = 2 p$, so the number
of ordered pairs in $(\mathscr{C} \cup \mathscr{G})^2$ is $4 p^2$. -/
theorem card_polytopeC_union_polytopeG {d : ℕ} (hd : 4 ≤ d) (hp : (d + 1).Prime) :
    (polytopeC d ∪ polytopeG (d + 1)).card = 2 * (d + 1) := by
  rw [Finset.card_union_of_disjoint (polytopeC_disjoint_polytopeG hd hp),
    card_polytopeC, card_polytopeG hp]; ring

/-- **Equation `eqAverageT123`** (Section 2.4): for $d \ge 4$ and prime $p = d + 1$, the double
sum of squared distances over $(\mathscr{C} \cup \mathscr{G})^2$ splits as $T = T_1 + T_2 + T_3$. -/
theorem sum_eucDist_sq_polytopeC_union_polytopeG {d : ℕ} (hd : 4 ≤ d) (hp : (d + 1).Prime) :
    ∑ v ∈ polytopeC d ∪ polytopeG (d + 1),
        ∑ w ∈ polytopeC d ∪ polytopeG (d + 1), eucDist v w ^ 2 =
      (∑ c₁ ∈ polytopeC d, ∑ c₂ ∈ polytopeC d, eucDist c₁ c₂ ^ 2) +
      (∑ g₁ ∈ polytopeG (d + 1), ∑ g₂ ∈ polytopeG (d + 1), eucDist g₁ g₂ ^ 2) +
      2 * ∑ c ∈ polytopeC d, ∑ g ∈ polytopeG (d + 1), eucDist c g ^ 2 := by
  have hdisj := polytopeC_disjoint_polytopeG hd hp
  rw [Finset.sum_union hdisj]
  simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
  have hsym : ∑ g ∈ polytopeG (d + 1), ∑ c ∈ polytopeC d, eucDist g c ^ 2 =
      ∑ c ∈ polytopeC d, ∑ g ∈ polytopeG (d + 1), eucDist c g ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun g _ ↦ by rw [eucDist_comm]
  rw [hsym]; ring

/-- **Equation `eqAverageT23`** (Section 2.4): for $d \ge 2$ and prime $p = d + 1$,
$T_2 + T_3 = p^5 / 2 + O(p^{29/6} \log^{2/3} p)$. -/
theorem sum_eucDist_sq_polytopeG_plus_cross :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 2 ≤ d → (d + 1).Prime →
      |(∑ g₁ ∈ polytopeG (d + 1), ∑ g₂ ∈ polytopeG (d + 1), eucDist g₁ g₂ ^ 2) +
        2 * (∑ c ∈ polytopeC d, ∑ g ∈ polytopeG (d + 1), eucDist c g ^ 2) -
        ((d + 1 : ℕ) : ℝ) ^ 5 / 2| ≤
        C * ((d + 1 : ℕ) : ℝ) ^ (29 / 6 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
  obtain ⟨C₂, hC₂, hG⟩ := eucDist_sq_pointG
  obtain ⟨C₃, hC₃, hCG⟩ := eucDist_sq_pointC_pointG
  refine ⟨128 * C₂ + 2 * C₃ + 1, by positivity, fun {d} hd hp ↦ ?_⟩
  set p : ℝ := ((d + 1 : ℕ) : ℝ)
  obtain ⟨hp_pos, hp_ge1, hlog_ge, hlog_pos⟩ := prime_real_log_bounds hp (p := p) rfl
  have hT2_bound :
      |∑ g₁ ∈ polytopeG (d + 1), ∑ g₂ ∈ polytopeG (d + 1), eucDist g₁ g₂ ^ 2 - p ^ 5 / 6| ≤
        (128 * C₂ + 1) * p ^ (29 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
    have hinj := pointG_injective hp
    rw [polytopeG_def, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    simp_rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hsplit :
        ∑ k : Fin (d + 1), ∑ l : Fin (d + 1), eucDist (pointG (d + 1) k) (pointG (d + 1) l) ^ 2 -
          p ^ 5 / 6 =
        (∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
          (if k = l then (0 : ℝ) else
            eucDist (pointG (d + 1) k) (pointG (d + 1) l) ^ 2 - p ^ 3 / 6)) - p ^ 4 / 6 := by
      have hinner : ∀ k : Fin (d + 1),
          ∑ l : Fin (d + 1),
            (if k = l then (0 : ℝ) else
              eucDist (pointG (d + 1) k) (pointG (d + 1) l) ^ 2 - p ^ 3 / 6) =
          (∑ l : Fin (d + 1), eucDist (pointG (d + 1) k) (pointG (d + 1) l) ^ 2) -
            (p - 1) * (p ^ 3 / 6) := fun k ↦ by
        have hsum_ite :
            ∑ l : Fin (d + 1), (if k = l then (0 : ℝ) else p ^ 3 / 6) = (p - 1) * (p ^ 3 / 6) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
            show (Finset.univ.filter fun l : Fin (d + 1) ↦ ¬ k = l) = Finset.univ.erase k by
              ext l; simp [eq_comm],
            Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (Nat.succ_pos d), Nat.cast_one]
        have hdiag :
            ∑ l : Fin (d + 1),
              (if k = l then (0 : ℝ) else eucDist (pointG (d + 1) k) (pointG (d + 1) l) ^ 2) =
            ∑ l : Fin (d + 1), eucDist (pointG (d + 1) k) (pointG (d + 1) l) ^ 2 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs with hkl
          · subst hkl; simp
          · rfl
        have hcongr :
            ∑ l : Fin (d + 1),
              (if k = l then (0 : ℝ) else
                eucDist (pointG (d + 1) k) (pointG (d + 1) l) ^ 2 - p ^ 3 / 6) =
            (∑ l : Fin (d + 1),
              if k = l then (0 : ℝ) else eucDist (pointG (d + 1) k) (pointG (d + 1) l) ^ 2) -
            ∑ l : Fin (d + 1), if k = l then (0 : ℝ) else p ^ 3 / 6 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
        rw [hcongr, hdiag, hsum_ite]
      simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      change _ = _ - p * ((p - 1) * (p ^ 3 / 6)) - p ^ 4 / 6
      ring
    rw [hsplit]
    have hsum_le :
        |∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
          (if k = l then (0 : ℝ) else
            eucDist (pointG (d + 1) k) (pointG (d + 1) l) ^ 2 - p ^ 3 / 6)| ≤
        C₂ * p ^ (9 / 2 : ℝ) * (Real.log p) ^ 2 := by
      calc _ ≤ ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
            |if k = l then (0 : ℝ) else
              eucDist (pointG (d + 1) k) (pointG (d + 1) l) ^ 2 - p ^ 3 / 6| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _k : Fin (d + 1), ∑ _l : Fin (d + 1),
              C₂ * p ^ (5 / 2 : ℝ) * (Real.log p) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
            split_ifs with hkl
            · rw [abs_zero]; positivity
            · exact hG hd hp hkl
        _ = p * (p * (C₂ * p ^ (5 / 2 : ℝ) * (Real.log p) ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul, p]
        _ = C₂ * (p ^ (2 : ℝ) * p ^ (5 / 2 : ℝ)) * (Real.log p) ^ 2 := by
            rw [Real.rpow_two]; ring
        _ = C₂ * p ^ (9 / 2 : ℝ) * (Real.log p) ^ 2 := by
            rw [← Real.rpow_add hp_pos]; norm_num
    have hlog43 : (Real.log p) ^ (4 / 3 : ℝ) ≤ 128 * p ^ (1 / 3 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog_pos.le (log_le_eight_rpow_eighth hp_pos)
        (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp_pos.le] at h1
      have h8 : (8 : ℝ) ^ (4 / 3 : ℝ) = 16 := by
        have h3 : ((8 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = (16 : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast ((8 : ℝ) ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact (pow_left_inj₀ (by positivity) (by norm_num) (by norm_num : 3 ≠ 0)).mp h3
      have hrp_le : p ^ (1 / 6 : ℝ) ≤ p ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
      have hrp_nn : (0 : ℝ) ≤ p ^ (1 / 3 : ℝ) := by positivity
      rw [h8, show (1 / 8 : ℝ) * (4 / 3 : ℝ) = (1 / 6 : ℝ) by norm_num] at h1
      linarith [mul_le_mul_of_nonneg_left hrp_le (by norm_num : (0 : ℝ) ≤ 16)]
    have htermA : C₂ * p ^ (9 / 2 : ℝ) * (Real.log p) ^ 2 ≤
        128 * C₂ * p ^ (29 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
      have hlog_split : (Real.log p) ^ 2 =
          (Real.log p) ^ (4 / 3 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hlog_pos, show (4 / 3 : ℝ) + (2 / 3 : ℝ) = 2 by norm_num,
          Real.rpow_two]
      rw [hlog_split]
      calc C₂ * p ^ (9 / 2 : ℝ) * ((Real.log p) ^ (4 / 3 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ))
          ≤ C₂ * p ^ (9 / 2 : ℝ) * ((128 * p ^ (1 / 3 : ℝ)) * (Real.log p) ^ (2 / 3 : ℝ)) := by
            gcongr
        _ = 128 * C₂ * (p ^ (9 / 2 : ℝ) * p ^ (1 / 3 : ℝ)) * (Real.log p) ^ (2 / 3 : ℝ) := by ring
        _ = 128 * C₂ * p ^ (29 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add hp_pos]; norm_num
    have htermB : p ^ 4 / 6 ≤ p ^ (29 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
      have hlog23 : (1 / 2 : ℝ) ≤ (Real.log p) ^ (2 / 3 : ℝ) :=
        half_le_log_rpow_two_thirds hlog_ge
      have hp4_le : p ^ 4 ≤ p ^ (29 / 6 : ℝ) := by
        rw [← Real.rpow_natCast p 4]
        exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
      calc p ^ 4 / 6 ≤ p ^ 4 * (1 / 2) := by nlinarith [pow_nonneg hp_pos.le 4]
        _ ≤ p ^ (29 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) :=
            mul_le_mul hp4_le hlog23 (by norm_num) (by positivity)
    have htri := abs_sub
      (∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
        (if k = l then (0 : ℝ) else
          eucDist (pointG (d + 1) k) (pointG (d + 1) l) ^ 2 - p ^ 3 / 6))
      (p ^ 4 / 6)
    rw [abs_of_nonneg (by positivity : 0 ≤ p ^ 4 / 6)] at htri
    linarith
  have hT3_bound :
      |2 * (∑ c ∈ polytopeC d, ∑ g ∈ polytopeG (d + 1), eucDist c g ^ 2) - p ^ 5 / 3| ≤
        2 * C₃ * p ^ (29 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
    have hinjC := pointC_injective d
    have hinjG := pointG_injective hp
    rw [polytopeC_def, Finset.sum_image (fun _ _ _ _ h ↦ hinjC h)]
    simp_rw [polytopeG_def, Finset.sum_image (fun _ _ _ _ h ↦ hinjG h)]
    have hrew :
        2 * (∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
          eucDist (pointC d k) (pointG (d + 1) l) ^ 2) - p ^ 5 / 3 =
        2 * ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
          (eucDist (pointC d k) (pointG (d + 1) l) ^ 2 - p ^ 3 / 6) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      change _ = 2 * (_ - p * (p * (p ^ 3 / 6)))
      ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
            (eucDist (pointC d k) (pointG (d + 1) l) ^ 2 - p ^ 3 / 6)|
        ≤ 2 * ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
            |eucDist (pointC d k) (pointG (d + 1) l) ^ 2 - p ^ 3 / 6| := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 2 * ∑ _k : Fin (d + 1), ∑ _l : Fin (d + 1),
            C₃ * p ^ (17 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
          gcongr with k _ l _
          rw [eucDist_comm]; exact hCG hd hp k l
      _ = 2 * C₃ * (p ^ (2 : ℝ) * p ^ (17 / 6 : ℝ)) * (Real.log p) ^ (2 / 3 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Real.rpow_two]; ring
      _ = 2 * C₃ * p ^ (29 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hp_pos]; norm_num
  have htri := abs_add_le
    (∑ g₁ ∈ polytopeG (d + 1), ∑ g₂ ∈ polytopeG (d + 1), eucDist g₁ g₂ ^ 2 - p ^ 5 / 6)
    (2 * (∑ c ∈ polytopeC d, ∑ g ∈ polytopeG (d + 1), eucDist c g ^ 2) - p ^ 5 / 3)
  have halg :
      (∑ g₁ ∈ polytopeG (d + 1), ∑ g₂ ∈ polytopeG (d + 1), eucDist g₁ g₂ ^ 2 - p ^ 5 / 6) +
      (2 * (∑ c ∈ polytopeC d, ∑ g ∈ polytopeG (d + 1), eucDist c g ^ 2) - p ^ 5 / 3) =
      (∑ g₁ ∈ polytopeG (d + 1), ∑ g₂ ∈ polytopeG (d + 1), eucDist g₁ g₂ ^ 2) +
      2 * (∑ c ∈ polytopeC d, ∑ g ∈ polytopeG (d + 1), eucDist c g ^ 2) - p ^ 5 / 2 := by ring
  rw [halg] at htri
  linarith

/-- **Equation `eqAverageCGnormalized`** (Section 2.4): for $d \ge 4$ and prime $p = d + 1$,
$A_p(\mathscr{C} \cup \mathscr{G}) = 1 / \sqrt{6} + O(p^{-1/6} \log^{2/3} p)$. -/
theorem normAvgDistCG_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 4 ≤ d → (d + 1).Prime →
      |normAvgDistCG d - 1 / Real.sqrt 6| ≤
        C * ((d + 1 : ℕ) : ℝ) ^ (-1 / 6 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
  obtain ⟨C₀, hC₀, hT23⟩ := sum_eucDist_sq_polytopeG_plus_cross
  refine ⟨C₀ + 1, by positivity, fun {d} hd hp ↦ ?_⟩
  set p : ℝ := ((d + 1 : ℕ) : ℝ)
  obtain ⟨hp_pos, hp_ge1, hlog_ge, hlog_pos⟩ := prime_real_log_bounds hp (p := p) rfl
  have hT_bound :
      |(∑ v ∈ polytopeC d ∪ polytopeG (d + 1),
          ∑ w ∈ polytopeC d ∪ polytopeG (d + 1), eucDist v w ^ 2) - 2 * p ^ 5 / 3| ≤
        (C₀ + 1) * p ^ (29 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
    rw [sum_eucDist_sq_polytopeC_union_polytopeG hd hp, sum_eucDist_sq_polytopeC]
    have hsplit :
        (p ^ 5 - p ^ 3) / 6 +
          (∑ g₁ ∈ polytopeG (d + 1), ∑ g₂ ∈ polytopeG (d + 1), eucDist g₁ g₂ ^ 2) +
          2 * (∑ c ∈ polytopeC d, ∑ g ∈ polytopeG (d + 1), eucDist c g ^ 2) - 2 * p ^ 5 / 3 =
        ((∑ g₁ ∈ polytopeG (d + 1), ∑ g₂ ∈ polytopeG (d + 1), eucDist g₁ g₂ ^ 2) +
          2 * (∑ c ∈ polytopeC d, ∑ g ∈ polytopeG (d + 1), eucDist c g ^ 2) - p ^ 5 / 2) -
          p ^ 3 / 6 := by ring
    have hp_eq : (d : ℝ) + 1 = p := by simp [p]
    rw [hp_eq, hsplit]
    have htri := abs_sub
      ((∑ g₁ ∈ polytopeG (d + 1), ∑ g₂ ∈ polytopeG (d + 1), eucDist g₁ g₂ ^ 2) +
        2 * (∑ c ∈ polytopeC d, ∑ g ∈ polytopeG (d + 1), eucDist c g ^ 2) - p ^ 5 / 2)
      (p ^ 3 / 6)
    rw [abs_of_nonneg (by positivity : 0 ≤ p ^ 3 / 6)] at htri
    have hp3_le : p ^ 3 / 6 ≤ p ^ (29 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
      have hlog23 : (1 / 2 : ℝ) ≤ (Real.log p) ^ (2 / 3 : ℝ) :=
        half_le_log_rpow_two_thirds hlog_ge
      have hp3' : p ^ 3 ≤ p ^ (29 / 6 : ℝ) := by
        rw [← Real.rpow_natCast p 3]
        exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
      calc p ^ 3 / 6 ≤ p ^ 3 * (1 / 2) := by nlinarith [pow_nonneg hp_pos.le 3]
        _ ≤ p ^ (29 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) :=
            mul_le_mul hp3' hlog23 (by norm_num) (by positivity)
    linarith [hT23 (by omega) hp]
  have hsq : normAvgDistCG d ^ 2 = avgSqDistCG d / p ^ 3 := by
    rw [normAvgDistCG_def, div_pow, Real.sq_sqrt (avgSqDistCG_nonneg d), mul_pow,
      Real.sq_sqrt hp_pos.le]; ring
  have hsq_diff : |normAvgDistCG d ^ 2 - 1 / 6| ≤
      (C₀ + 1) / 4 * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
    rw [hsq, avgSqDistCG_def,
      show (∑ v ∈ polytopeC d ∪ polytopeG (d + 1),
          ∑ w ∈ polytopeC d ∪ polytopeG (d + 1), eucDist v w ^ 2) / (4 * p ^ 2) / p ^ 3 - 1 / 6 =
        ((∑ v ∈ polytopeC d ∪ polytopeG (d + 1),
          ∑ w ∈ polytopeC d ∪ polytopeG (d + 1), eucDist v w ^ 2) - 2 * p ^ 5 / 3) /
          (4 * p ^ 5) by field_simp [hp_pos.ne']; ring,
      abs_div, abs_of_pos (by positivity : 0 < 4 * p ^ 5)]
    have hp_div : p ^ (29 / 6 : ℝ) / p ^ 5 = p ^ (-1 / 6 : ℝ) := by
      rw [← Real.rpow_natCast p 5, ← Real.rpow_sub hp_pos]; norm_num
    calc _ ≤ ((C₀ + 1) * p ^ (29 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ)) / (4 * p ^ 5) :=
          div_le_div_of_nonneg_right hT_bound (by positivity)
      _ = (C₀ + 1) / 4 * (p ^ (29 / 6 : ℝ) / p ^ 5) * (Real.log p) ^ (2 / 3 : ℝ) := by ring
      _ = (C₀ + 1) / 4 * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by rw [hp_div]
  have hsq6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq6_le3 : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsum_pos : 0 < normAvgDistCG d + 1 / Real.sqrt 6 :=
    add_pos_of_nonneg_of_pos (normAvgDistCG_nonneg d) (by positivity)
  have hfactor : |normAvgDistCG d - 1 / Real.sqrt 6| * (normAvgDistCG d + 1 / Real.sqrt 6) =
      |normAvgDistCG d ^ 2 - 1 / 6| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul,
      show (normAvgDistCG d - 1 / Real.sqrt 6) * (normAvgDistCG d + 1 / Real.sqrt 6) =
        normAvgDistCG d ^ 2 - (1 / Real.sqrt 6) ^ 2 by ring,
      div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hle3 : |normAvgDistCG d - 1 / Real.sqrt 6| ≤ 3 * |normAvgDistCG d ^ 2 - 1 / 6| := by
    have h1 : 1 / 3 ≤ normAvgDistCG d + 1 / Real.sqrt 6 := by
      have : 1 / 3 ≤ 1 / Real.sqrt 6 := div_le_div_of_nonneg_left zero_le_one hsq6_pos hsq6_le3
      linarith [normAvgDistCG_nonneg d]
    nlinarith [abs_nonneg (normAvgDistCG d - 1 / Real.sqrt 6)]
  have herr_nn : 0 ≤ p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by positivity
  nlinarith

/-- Limit of the normalized average distance (`SubsectionAverageCG`, `main.tex` lines 636–638):
$A_p(\mathscr{C} \cup \mathscr{G}) \to 1 / \sqrt{6}$ as $p = d + 1 \to \infty$ through primes. -/
theorem tendsto_normAvgDistCG :
    Filter.Tendsto normAvgDistCG primeDimFilter (nhds (1 / Real.sqrt 6)) := by
  rw [Metric.tendsto_nhds]
  obtain ⟨C, hC, hasymp⟩ := normAvgDistCG_asymp
  intro ε hε
  rw [eventually_primeDimFilter]
  obtain ⟨D, hD⟩ := exists_nat_gt ((4 * C / ε) ^ 12)
  refine ⟨max 4 D, fun d hd _ hp ↦ ?_⟩
  rw [Real.dist_eq]
  set p : ℝ := ((d + 1 : ℕ) : ℝ)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_gt : (4 * C / ε) ^ 12 < p :=
    hD.trans (Nat.cast_lt.mpr (lt_of_le_of_lt (le_max_right 4 D) (Nat.lt_succ_of_le hd)))
  have hrp_gt : 4 * C / ε < p ^ (1 / 12 : ℝ) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hp_gt (by norm_num : (0 : ℝ) < 1 / 12)
    have hlhs : ((4 * C / ε) ^ 12) ^ (1 / 12 : ℝ) = 4 * C / ε := by
      rw [← Real.rpow_natCast (4 * C / ε) 12, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [hlhs] at h1
  have herr_lt : C * (4 / p ^ (1 / 12 : ℝ)) < ε := by
    rw [show C * (4 / p ^ (1 / 12 : ℝ)) = (4 * C) / p ^ (1 / 12 : ℝ) by ring,
      div_lt_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
    linarith [(div_lt_iff₀ hε).mp hrp_gt]
  calc |normAvgDistCG d - 1 / Real.sqrt 6|
      ≤ C * (p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ)) := by
        have := hasymp ((le_max_left 4 D).trans hd) hp
        linarith [show C * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) =
          C * (p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ)) by ring]
    _ ≤ C * (4 / p ^ (1 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_left (rpow_neg_sixth_log_le hp) hC.le
    _ < ε := herr_lt

/-! ### Part 4: Limit Visual Spectrum of $\mathcal{W}$ (Section 1, lines 526–529) -/

/-- The indicator vector in $\{0, 1\}^d \subseteq \mathcal{W}$ whose first $a$ coordinates are $1$
and whose remaining coordinates are $0$. -/
private def prefixVec (d a : ℕ) : Fin d → ℤ :=
  fun i ↦ if i.val < a then 1 else 0

private theorem prefixVec_mem_hypercubeLattice {d N a : ℕ} (hN : 1 ≤ N) :
    prefixVec d a ∈ hypercubeLattice d N := by
  rw [mem_hypercubeLattice]
  intro i; dsimp only [prefixVec]; split_ifs <;> omega

private theorem raySin_prefixVec {d a : ℕ} (ha1 : 1 ≤ a) (had : a < d) :
    raySin (prefixVec d a) (prefixVec d d) = Real.sqrt (1 - (a : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hnorm_a : ‖toEuclidean (prefixVec d a)‖ = Real.sqrt a := by
    have hsq : ‖toEuclidean (prefixVec d a)‖ ^ 2 = (a : ℝ) := by
      rw [norm_sq_toEuclidean]
      have hcard : (Finset.univ.filter fun i : Fin d ↦ i.val < a).card = a := by
        have hbij : Finset.univ.filter (fun i : Fin d ↦ i.val < a) =
            (Finset.range a).attach.image fun x ↦
              ⟨x.1, lt_trans (Finset.mem_range.mp x.2) had⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hi ↦ ⟨i.val, hi, rfl⟩, fun ⟨m, hm, heq⟩ ↦ heq ▸ hm⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Finset.card_range]
      calc ∑ i : Fin d, ((prefixVec d a i : ℝ) ^ 2)
          = ∑ i : Fin d, (if i.val < a then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by dsimp only [prefixVec]; split_ifs <;> simp
        _ = (a : ℝ) := by rw [Finset.sum_boole, hcard]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hnorm_d : ‖toEuclidean (prefixVec d d)‖ = Real.sqrt d := by
    have hsq : ‖toEuclidean (prefixVec d d)‖ ^ 2 = (d : ℝ) := by
      rw [norm_sq_toEuclidean]
      calc ∑ i : Fin d, ((prefixVec d d i : ℝ) ^ 2)
          = ∑ _i : Fin d, (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [prefixVec, i.isLt]
        _ = (d : ℝ) := by simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hinner : ⟪toEuclidean (prefixVec d a), toEuclidean (prefixVec d d)⟫ = (a : ℝ) := by
    rw [inner_toEuclidean]
    have hsq : ∑ i : Fin d, ((prefixVec d a i : ℝ) ^ 2) = (a : ℝ) := by
      rw [← norm_sq_toEuclidean, hnorm_a, Real.sq_sqrt ha_pos.le]
    rw [← hsq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [prefixVec, i.isLt]
  have hcos : Real.cos (InnerProductGeometry.angle (toEuclidean (prefixVec d a))
      (toEuclidean (prefixVec d d))) = Real.sqrt ((a : ℝ) / (d : ℝ)) := by
    rw [InnerProductGeometry.cos_angle, hinner, hnorm_a, hnorm_d, Real.sqrt_div ha_pos.le]
    have hsqa : Real.sqrt a * Real.sqrt a = (a : ℝ) := Real.mul_self_sqrt ha_pos.le
    have hsa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
    have hsd_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hsa_ne, hsd_ne]
    nlinarith
  have hsc := Real.sin_sq_add_cos_sq
    (InnerProductGeometry.angle (toEuclidean (prefixVec d a)) (toEuclidean (prefixVec d d)))
  rw [hcos, Real.sq_sqrt (by positivity)] at hsc
  rw [← Real.sqrt_sq (raySin_nonneg _ _), raySin_def]; congr 1; linarith

/-- **Section 1** (`main.tex` lines 526–529): for every $N \ge 1$, the limit set of the visual
spectrum $\sigma(\mathcal{W})$ of the hypercube lattice $\mathcal{W} = [0, N]^d \cap \mathbb{Z}^d$
as $d \to \infty$ is the interval $[0, 1]$. -/
theorem isLimitSet_visualSpectrumSelf_hypercubeLattice {N : ℕ} (hN : 1 ≤ N) :
    IsLimitSet Filter.atTop
      (fun d ↦ visualSpectrumSelf (hypercubeLattice d N : Set (Fin d → ℤ)))
      (Set.Icc 0 1) := by
  rw [isLimitSet_def]
  refine ⟨fun ε hε ↦ Filter.Eventually.of_forall fun d s hs ↦ ?_, fun y hy ε hε ↦ ?_⟩
  · rw [visualSpectrumSelf_def, visualSpectrum_def] at hs
    rcases hs with ⟨m₁, -, m₂, -, -, rfl⟩
    exact ⟨raySin m₁ m₂, ⟨raySin_nonneg _ _, raySin_le_one _ _⟩, by simpa using hε⟩
  · rw [Filter.eventually_atTop]
    refine ⟨max 2 (Nat.ceil (1 / ε ^ 2) + 1), fun d hd ↦ ?_⟩
    have hd2 : 2 ≤ d := (le_max_left 2 _).trans hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hinv_lt : 1 / (d : ℝ) < ε ^ 2 := by
      have h1 : 1 / ε ^ 2 < (Nat.ceil (1 / ε ^ 2) : ℝ) + 1 :=
        lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
      have h2 : (Nat.ceil (1 / ε ^ 2) : ℝ) + 1 ≤ (d : ℝ) := by
        exact_mod_cast ((le_max_right 2 _).trans hd)
      rw [div_lt_iff₀ hd_pos]
      have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp (lt_of_lt_of_le h1 h2)
      linarith
    have hsqrt_lt : Real.sqrt (1 / (d : ℝ)) < ε := by
      rw [Real.sqrt_lt' hε]; exact hinv_lt
    by_cases hy1 : y = 1
    · subst hy1
      let e₀ : Fin d → ℤ := fun i ↦ if i.val = 0 then 1 else 0
      let e₁ : Fin d → ℤ := fun i ↦ if i.val = 1 then 1 else 0
      have he₀ : e₀ ∈ hypercubeLattice d N := by
        rw [mem_hypercubeLattice]; intro i; dsimp only [e₀]; split_ifs <;> omega
      have he₁ : e₁ ∈ hypercubeLattice d N := by
        rw [mem_hypercubeLattice]; intro i; dsimp only [e₁]; split_ifs <;> omega
      have hne : e₀ ≠ e₁ := fun h ↦ by
        have := congr_fun h ⟨0, by omega⟩; simp [e₀, e₁] at this
      have hsin1 : raySin e₀ e₁ = 1 := by
        have hinner : ⟪toEuclidean e₀, toEuclidean e₁⟫ = 0 := by
          rw [inner_toEuclidean]
          exact Finset.sum_eq_zero fun i _ ↦ by
            dsimp only [e₀, e₁]; split_ifs <;> first | omega | norm_num
        have hcos0 :
            Real.cos (InnerProductGeometry.angle (toEuclidean e₀) (toEuclidean e₁)) = 0 := by
          rw [InnerProductGeometry.cos_angle, hinner, zero_div]
        have hsc := Real.sin_sq_add_cos_sq
          (InnerProductGeometry.angle (toEuclidean e₀) (toEuclidean e₁))
        rw [hcos0] at hsc
        rw [← Real.sqrt_sq (raySin_nonneg e₀ e₁), raySin_def]
        have : Real.sin (InnerProductGeometry.angle (toEuclidean e₀) (toEuclidean e₁)) ^ 2 = 1 := by
          linarith
        rw [this, Real.sqrt_one]
      refine ⟨1, ⟨e₀, Finset.mem_coe.mpr he₀, e₁, Finset.mem_coe.mpr he₁, hne, hsin1.symm⟩, ?_⟩
      simpa using hε
    · have hy_lt1 : y < 1 := lt_of_le_of_ne hy.2 hy1
      let x : ℝ := (1 - y ^ 2) * (d : ℝ)
      let a : ℕ := max 1 (min (d - 1) (Nat.floor x))
      have ha1 : 1 ≤ a := le_max_left 1 _
      have had : a < d := by
        have : a ≤ d - 1 := max_le (by omega) (min_le_left _ _)
        omega
      have hne : prefixVec d a ≠ prefixVec d d := fun h ↦ by
        have := congr_fun h ⟨a, had⟩
        simp [prefixVec, had] at this
      have hmem : Real.sqrt (1 - (a : ℝ) / (d : ℝ)) ∈
          visualSpectrumSelf (hypercubeLattice d N : Set (Fin d → ℤ)) :=
        ⟨prefixVec d a, Finset.mem_coe.mpr (prefixVec_mem_hypercubeLattice hN),
          prefixVec d d, Finset.mem_coe.mpr (prefixVec_mem_hypercubeLattice hN),
          hne, (raySin_prefixVec ha1 had).symm⟩
      refine ⟨Real.sqrt (1 - (a : ℝ) / (d : ℝ)), hmem, ?_⟩
      have hdiff_sq : |(1 - (a : ℝ) / (d : ℝ)) - y ^ 2| ≤ 1 / (d : ℝ) := by
        have hx_nn : 0 ≤ x := mul_nonneg (by nlinarith [hy.1, hy.2]) hd_pos.le
        have hx_le : x ≤ (d : ℝ) := by nlinarith [sq_nonneg y, hd_pos]
        have ha_diff : |(a : ℝ) - x| ≤ 1 := by
          have hfl_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx_nn
          have hfl_gt : x - 1 < (Nat.floor x : ℝ) := by linarith [Nat.lt_floor_add_one x]
          by_cases hfl0 : Nat.floor x = 0
          · have ha_eq : a = 1 := by
              dsimp only [a]; rw [hfl0, min_eq_right (Nat.zero_le _)]; rfl
            rw [ha_eq, Nat.cast_one]
            have hx1 : x < 1 := by rw [hfl0, Nat.cast_zero] at hfl_gt; linarith
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · by_cases hfl_ge : d - 1 ≤ Nat.floor x
            · have ha_eq : a = d - 1 := by
                dsimp only [a]; rw [min_eq_left hfl_ge, max_eq_right (by omega)]
              rw [ha_eq, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
              have hd1_le : (d : ℝ) - 1 ≤ x := by
                have : ((d - 1 : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hfl_ge
                rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at this
                linarith
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            · have ha_eq : a = Nat.floor x := by
                dsimp only [a]; rw [min_eq_right (by omega), max_eq_right (by omega)]
              rw [ha_eq]
              exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [show (1 - (a : ℝ) / (d : ℝ)) - y ^ 2 = -(((a : ℝ) - x) / (d : ℝ)) by
              dsimp only [x]; field_simp [hd_pos.ne']; ring,
          abs_neg, abs_div, abs_of_pos hd_pos]
        exact div_le_div_of_nonneg_right ha_diff hd_pos.le
      have hsq_bound : |Real.sqrt (1 - (a : ℝ) / (d : ℝ)) - y| ≤
          Real.sqrt |(1 - (a : ℝ) / (d : ℝ)) - y ^ 2| := by
        have h1_nn : 0 ≤ 1 - (a : ℝ) / (d : ℝ) := by
          have : (a : ℝ) ≤ d := by exact_mod_cast had.le
          rw [sub_nonneg, div_le_one hd_pos]; exact this
        rw [← Real.sqrt_sq (abs_nonneg _)]
        apply Real.sqrt_le_sqrt
        have hle : |Real.sqrt (1 - (a : ℝ) / (d : ℝ)) - y| ≤
            Real.sqrt (1 - (a : ℝ) / (d : ℝ)) + y :=
          abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (1 - (a : ℝ) / (d : ℝ)), hy.1],
            by linarith [Real.sqrt_nonneg (1 - (a : ℝ) / (d : ℝ)), hy.1]⟩
        have hmul : |Real.sqrt (1 - (a : ℝ) / (d : ℝ)) - y| *
            (Real.sqrt (1 - (a : ℝ) / (d : ℝ)) + y) = |(1 - (a : ℝ) / (d : ℝ)) - y ^ 2| := by
          rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hy.1), ← abs_mul,
            show (Real.sqrt (1 - (a : ℝ) / (d : ℝ)) - y) *
                (Real.sqrt (1 - (a : ℝ) / (d : ℝ)) + y) =
              Real.sqrt (1 - (a : ℝ) / (d : ℝ)) ^ 2 - y ^ 2 by ring,
            Real.sq_sqrt h1_nn]
        rw [sq]; exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq hmul
      exact (hsq_bound.trans (Real.sqrt_le_sqrt hdiff_sq)).trans_lt hsqrt_lt

end Papers.arxiv_2204_03147

end

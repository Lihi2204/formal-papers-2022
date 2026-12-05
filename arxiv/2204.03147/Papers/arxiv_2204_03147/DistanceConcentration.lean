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

public import Papers.arxiv_2204_03147.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2204_03147.FirstMoment
import Papers.arxiv_2204_03147.OmegaCount
import Papers.arxiv_2204_03147.SecondMoment
import Mathlib.Data.Fintype.Pi

/-!
# Concentration of Normalized Distances for Visible Pairs and $K$-Polytopes

This module formalizes the distance-concentration results of Section 6
(`\label{SectionProofT1T2C1}`) of *Visibility phenomena in hypercubes* (`arXiv:2204.03147`):
the scaled second-moment estimate about $1 / 6$ (`eqPT1`), the Chebyshev tail bounds (`eqPT2`,
`eqPT3`), `Theorem1` (`eqTh1`), and the uniform $K$-polytope concentration results `TheoremK11`,
`CorollaryK11`, and `Corollary1`.

## Main declarations

- `scaled_secondMoment_about_sixth`: effective scaled second-moment bound around $1 / 6$
  (`eqPT1`).
- `chebyshev_normDist_sq`, `chebyshev_normDist`: Chebyshev tail bounds for $\mathfrak{d}_d^2$
  and $\mathfrak{d}_d$ on $\Omega$ (`eqPT2`, `eqPT3`).
- `theorem1`: concentration of normalized distances on $\Omega$ around $1 / \sqrt{6}$
  (`Theorem1`, `eqTh1`).
- `one_sub_card_visiblePairs_div_le`: non-visible pair density upper bound on
  $\mathcal{W} \times \mathcal{W}$.
- `theoremK11`, `corollaryK11`, `corollary1`: uniform concentration across all pairs of vertices
  of self-visible $K$-polytopes in $\Omega_K$ (`TheoremK11`, `CorollaryK11`, `Corollary1`).

## Source correspondence

- `main.tex` (`arXiv:2204.03147`):
  - Section 1 (`Theorem1`, `Corollary1`, lines 361–421).
  - Section 6 (`SectionProofT1T2C1`, `eqPT1`–`eqPT3`, `TheoremK11`, `CorollaryK11`,
    lines 1687–1794).
-/

public section

namespace Papers.arxiv_2204_03147

/-! ### Reusable finite-set concentration and scaling helpers -/

/-- Finite Markov inequality on a `Finset`: for $f \ge 0$ on $s$ and $c > 0$,
$\#\{x \in s : f(x) \ge c\} \le c^{-1} \sum_{x \in s} f(x)$. -/
theorem card_filter_le_inv_mul_sum {α : Type*} (s : Finset α) (f : α → ℝ) {c : ℝ}
    (hc : 0 < c) (hf : ∀ x ∈ s, 0 ≤ f x) :
    ((s.filter fun x ↦ c ≤ f x).card : ℝ) ≤ c⁻¹ * ∑ x ∈ s, f x := by
  have h1 : c * ((s.filter fun x ↦ c ≤ f x).card : ℝ) ≤ ∑ x ∈ s, f x := by
    calc
      c * ((s.filter fun x ↦ c ≤ f x).card : ℝ)
        = ∑ _x ∈ s.filter (fun x ↦ c ≤ f x), c := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ s.filter (fun x ↦ c ≤ f x), f x :=
            Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x ∈ s, f x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ ↦ hf x hx
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2

/-- Complement proportion identity on a nonempty `Finset`:
$\#\{x \in s : p(x)\} / \#s = 1 - \#\{x \in s : \neg p(x)\} / \#s$. -/
theorem card_filter_div_eq_one_sub {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] (hs : 0 < s.card) :
    ((s.filter p).card : ℝ) / (s.card : ℝ) =
      1 - ((s.filter fun x ↦ ¬ p x).card : ℝ) / (s.card : ℝ) := by
  have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs
  have hsplit : ((s.filter p).card : ℝ) + ((s.filter fun x ↦ ¬ p x).card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := s) (p := p)
  rw [eq_sub_iff_add_eq, ← add_div, hsplit, div_self hs_pos.ne']

/-- Scaling identity relating `normDist` squared to `eucDist` squared. -/
theorem normDist_sq_eq_eucDist_sq_div {d N : ℕ} (v w : Fin d → ℤ) :
    normDist d N v w ^ 2 = eucDist v w ^ 2 / ((d : ℝ) * (N : ℝ) ^ 2) := by
  rw [normDist_def, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm ((N : ℝ) ^ 2)]

private theorem one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := one_sub_mul_le_one_sub_pow hx0 hx1 n
      have hmul : (1 - x) * (1 - (n : ℝ) * x) ≤ (1 - x) * (1 - x) ^ n :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have hquad : 1 - ((n : ℝ) + 1) * x ≤ (1 - x) * (1 - (n : ℝ) * x) := by
        have : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
        nlinarith
      rw [pow_succ']
      push_cast
      linarith

/-! ### Part 1: Scaled second moment, Chebyshev bounds, and `Theorem1` -/

private theorem bias_variance_visiblePairs {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (c : ℝ) :
    ((visiblePairs d N).card : ℝ)⁻¹ *
        ∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - c) ^ 2 =
      secondMomentVis d N + (avgSqDist d N - c) ^ 2 := by
  have hcard_pos : (0 : ℝ) < (visiblePairs d N).card :=
    Nat.cast_pos.mpr (card_visiblePairs_pos hd hN)
  rw [secondMomentVis_def]
  set μ : ℝ := avgSqDist d N
  have hsum_eq :
      ∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - c) ^ 2 =
        (∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - μ) ^ 2) +
          2 * (μ - c) * (∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - μ)) +
          ((visiblePairs d N).card : ℝ) * (μ - c) ^ 2 := by
    have hterm :
        ∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - c) ^ 2 =
          ∑ p ∈ visiblePairs d N,
            ((eucDist p.1 p.2 ^ 2 - μ) ^ 2 +
              2 * (μ - c) * (eucDist p.1 p.2 ^ 2 - μ) + (μ - c) ^ 2) :=
      Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
  have hzero : ∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have havg : ∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 2 =
        ((visiblePairs d N).card : ℝ) * μ := by
      dsimp only [μ]; rw [avgSqDist_def]; field_simp [hcard_pos.ne']
    linarith
  rw [hsum_eq, hzero, mul_zero, add_zero, mul_add]
  field_simp [hcard_pos.ne']

/-- Effective scaled second-moment estimate about $1 / 6$ (`eqPT1`, `main.tex` lines 1706–1710):
there exists an absolute constant $C_3 > 0$ such that for all $d \ge 2$ and $N \ge 3 d$,
$$\frac{1}{\#\Omega} \sum_{(\mathbf{v}, \mathbf{w}) \in \Omega}
  \left(\mathfrak{d}_d(\mathbf{v}, \mathbf{w})^2 - \frac{1}{6}\right)^2
\le C_3 \left(\frac{1}{d} + \frac{d}{N}\right).$$ -/
theorem scaled_secondMoment_about_sixth :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ {d N : ℕ}, 2 ≤ d → 3 * d ≤ N →
      ((visiblePairs d N).card : ℝ)⁻¹ *
          ∑ p ∈ visiblePairs d N, (normDist d N p.1 p.2 ^ 2 - 1 / 6) ^ 2 ≤
        C₃ * (1 / (d : ℝ) + (d : ℝ) / N) := by
  obtain ⟨C₁, hC₁_pos, hAvis⟩ := lemmaEstimateAvis
  obtain ⟨C₂, hC₂_pos, hM2⟩ := lemmaEstimateM2vis
  let C₃ : ℝ := max 2 (C₂ + C₁)
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le (by norm_num) (le_max_left 2 (C₂ + C₁))
  refine ⟨C₃, hC₃_pos, fun {d N} hd hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hcard_pos : (0 : ℝ) < (visiblePairs d N).card :=
    Nat.cast_pos.mpr (card_visiblePairs_pos (by omega) hN1)
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hsum_le :
        ∑ p ∈ visiblePairs 2 N, (normDist 2 N p.1 p.2 ^ 2 - 1 / 6) ^ 2 ≤
          ((visiblePairs 2 N).card : ℝ) := by
      calc
        ∑ p ∈ visiblePairs 2 N, (normDist 2 N p.1 p.2 ^ 2 - 1 / 6) ^ 2
          ≤ ∑ _p ∈ visiblePairs 2 N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hp' := mem_visiblePairs.mp hp
              have h0 := normDist_nonneg 2 N p.1 p.2
              have h1 := normDist_le_one hp'.1 hp'.2.1
              have hsq1 : normDist 2 N p.1 p.2 ^ 2 ≤ 1 := by nlinarith
              have hsq0 : 0 ≤ normDist 2 N p.1 p.2 ^ 2 := sq_nonneg _
              nlinarith
        _ = ((visiblePairs 2 N).card : ℝ) := by simp
    have hmean_le :
        ((visiblePairs 2 N).card : ℝ)⁻¹ *
            ∑ p ∈ visiblePairs 2 N, (normDist 2 N p.1 p.2 ^ 2 - 1 / 6) ^ 2 ≤ 1 := by
      calc
        ((visiblePairs 2 N).card : ℝ)⁻¹ *
            ∑ p ∈ visiblePairs 2 N, (normDist 2 N p.1 p.2 ^ 2 - 1 / 6) ^ 2
          ≤ ((visiblePairs 2 N).card : ℝ)⁻¹ * ((visiblePairs 2 N).card : ℝ) := by gcongr
        _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
    have hN_nn : (0 : ℝ) ≤ (2 : ℝ) / N := by positivity
    have h2_le : (2 : ℝ) ≤ C₃ := le_max_left 2 (C₂ + C₁)
    have hrhs_ge : (1 : ℝ) ≤ 2 * (1 / (2 : ℝ) + (2 : ℝ) / N) := by linarith
    have hrhs_C : 2 * (1 / (2 : ℝ) + (2 : ℝ) / N) ≤ C₃ * (1 / (2 : ℝ) + (2 : ℝ) / N) := by
      gcongr
    simpa only [Nat.cast_ofNat] using (hmean_le.trans hrhs_ge).trans hrhs_C
  · have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 1 ≤ d)
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    set M : ℝ := (d : ℝ) * (N : ℝ) ^ 2
    have hM_pos : 0 < M := by positivity
    have hscale :
        ((visiblePairs d N).card : ℝ)⁻¹ *
            ∑ p ∈ visiblePairs d N, (normDist d N p.1 p.2 ^ 2 - 1 / 6) ^ 2 =
          secondMomentVis d N / M ^ 2 + ((avgSqDist d N - M / 6) / M) ^ 2 := by
      have hterm :
          ∑ p ∈ visiblePairs d N, (normDist d N p.1 p.2 ^ 2 - 1 / 6) ^ 2 =
            (∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - M / 6) ^ 2) / M ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [normDist_sq_eq_eucDist_sq_div]
        dsimp only [M]
        field_simp [hM_pos.ne']
      rw [hterm, ← mul_div_assoc, bias_variance_visiblePairs (by omega) hN1 (M / 6), add_div,
        div_pow]
    have hterm1 : secondMomentVis d N / M ^ 2 ≤ C₂ * (1 / (d : ℝ) + (d : ℝ) / N) := by
      have hm := hM2 hd hN
      calc
        secondMomentVis d N / M ^ 2
          ≤ (C₂ * ((d : ℝ) * (N : ℝ) ^ 4 + (d : ℝ) ^ 3 * (N : ℝ) ^ 3)) / M ^ 2 := by gcongr
        _ = C₂ * (1 / (d : ℝ) + (d : ℝ) / N) := by
              dsimp only [M]; field_simp [hd_pos.ne', hN_pos.ne']
    have hterm2 : ((avgSqDist d N - M / 6) / M) ^ 2 ≤ C₁ * (1 / (d : ℝ) + (d : ℝ) / N) := by
      have hne2 : d ≠ 2 := by omega
      have ha := hAvis hd hN
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at ha
      have hA0 := avgSqDist_nonneg d N
      have hAle : avgSqDist d N ≤ M := avgSqDist_le d N
      have habs_le1 : |(avgSqDist d N - M / 6) / M| ≤ 1 := by
        rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos, abs_le]
        constructor <;> linarith
      have habs_bound : |(avgSqDist d N - M / 6) / M| ≤ C₁ * ((d : ℝ) / N) := by
        rw [abs_div, abs_of_pos hM_pos]
        calc
          |avgSqDist d N - M / 6| / M
            ≤ (C₁ * (d : ℝ) ^ 2 * (N : ℝ)) / M := by gcongr
          _ = C₁ * ((d : ℝ) / N) := by
                dsimp only [M]; field_simp [hd_pos.ne', hN_pos.ne']
      calc
        ((avgSqDist d N - M / 6) / M) ^ 2
          = |(avgSqDist d N - M / 6) / M| * |(avgSqDist d N - M / 6) / M| := by
              rw [← sq, sq_abs]
        _ ≤ 1 * (C₁ * ((d : ℝ) / N)) :=
              mul_le_mul habs_le1 habs_bound (abs_nonneg _) zero_le_one
        _ = C₁ * ((d : ℝ) / N) := one_mul _
        _ ≤ C₁ * (1 / (d : ℝ) + (d : ℝ) / N) := by
              gcongr; linarith [show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity]
    have hC12 : C₂ + C₁ ≤ C₃ := le_max_right 2 (C₂ + C₁)
    rw [hscale]
    calc
      secondMomentVis d N / M ^ 2 + ((avgSqDist d N - M / 6) / M) ^ 2
        ≤ C₂ * (1 / (d : ℝ) + (d : ℝ) / N) + C₁ * (1 / (d : ℝ) + (d : ℝ) / N) :=
            add_le_add hterm1 hterm2
      _ = (C₂ + C₁) * (1 / (d : ℝ) + (d : ℝ) / N) := by ring
      _ ≤ C₃ * (1 / (d : ℝ) + (d : ℝ) / N) := by gcongr

/-- Chebyshev tail bound for squared normalized distances $\mathfrak{d}_d(\mathbf{v}, \mathbf{w})^2$
on $\Omega$ (`eqPT2`, `main.tex` lines 1728–1734). -/
theorem chebyshev_normDist_sq :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ {d N : ℕ}, 2 ≤ d → 3 * d ≤ N → ∀ {a T : ℝ}, 0 < a → 0 < T →
      (((visiblePairs d N).filter fun p ↦
          1 / (a * T) ≤ |normDist d N p.1 p.2 ^ 2 - 1 / 6|).card : ℝ) /
        ((visiblePairs d N).card : ℝ) ≤
      C₃ * a ^ 2 * T ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := by
  obtain ⟨C₃, hC₃_pos, hM⟩ := scaled_secondMoment_about_sixth
  refine ⟨C₃, hC₃_pos, fun {d N} hd hN {a T} ha hT ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < (visiblePairs d N).card :=
    Nat.cast_pos.mpr (card_visiblePairs_pos (by omega) (by omega))
  have hc_pos : 0 < (1 / (a * T)) ^ 2 := by positivity
  have hsub :
      (visiblePairs d N).filter (fun p ↦ 1 / (a * T) ≤ |normDist d N p.1 p.2 ^ 2 - 1 / 6|) ⊆
        (visiblePairs d N).filter
          (fun p ↦ (1 / (a * T)) ^ 2 ≤ (normDist d N p.1 p.2 ^ 2 - 1 / 6) ^ 2) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    rw [← sq_abs (normDist d N p.1 p.2 ^ 2 - 1 / 6)]
    exact pow_le_pow_left₀ (by positivity) hp.2 2
  have hmark := card_filter_le_inv_mul_sum (visiblePairs d N)
    (fun p ↦ (normDist d N p.1 p.2 ^ 2 - 1 / 6) ^ 2) hc_pos fun _ _ ↦ sq_nonneg _
  have hcard_le :
      (((visiblePairs d N).filter fun p ↦
          1 / (a * T) ≤ |normDist d N p.1 p.2 ^ 2 - 1 / 6|).card : ℝ) ≤
        ((1 / (a * T)) ^ 2)⁻¹ *
          ∑ p ∈ visiblePairs d N, (normDist d N p.1 p.2 ^ 2 - 1 / 6) ^ 2 :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hmark
  have hinv_eq : ((1 / (a * T)) ^ 2)⁻¹ = a ^ 2 * T ^ 2 := by
    field_simp [ha.ne', hT.ne']
  calc
    (((visiblePairs d N).filter fun p ↦
          1 / (a * T) ≤ |normDist d N p.1 p.2 ^ 2 - 1 / 6|).card : ℝ) /
        ((visiblePairs d N).card : ℝ)
      ≤ (((1 / (a * T)) ^ 2)⁻¹ *
            ∑ p ∈ visiblePairs d N, (normDist d N p.1 p.2 ^ 2 - 1 / 6) ^ 2) /
          ((visiblePairs d N).card : ℝ) := by gcongr
    _ = (a ^ 2 * T ^ 2) *
          (((visiblePairs d N).card : ℝ)⁻¹ *
            ∑ p ∈ visiblePairs d N, (normDist d N p.1 p.2 ^ 2 - 1 / 6) ^ 2) := by
          rw [hinv_eq, div_eq_mul_inv]; ring
    _ ≤ (a ^ 2 * T ^ 2) * (C₃ * (1 / (d : ℝ) + (d : ℝ) / N)) :=
          mul_le_mul_of_nonneg_left (hM hd hN) (by positivity)
    _ = C₃ * a ^ 2 * T ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := by ring

/-- Chebyshev tail bound for normalized distances $\mathfrak{d}_d(\mathbf{v}, \mathbf{w})$ on
$\Omega$ (`eqPT3`, `main.tex` lines 1744–1749). -/
theorem chebyshev_normDist :
    ∃ C : ℝ, 0 < C ∧ ∀ {d N : ℕ}, 2 ≤ d → 3 * d ≤ N → ∀ {T : ℝ}, 0 < T →
      (((visiblePairs d N).filter fun p ↦
          1 / T ≤ |normDist d N p.1 p.2 - 1 / Real.sqrt 6|).card : ℝ) /
        ((visiblePairs d N).card : ℝ) ≤
      C * T ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := by
  obtain ⟨C₃, hC₃_pos, hsq⟩ := chebyshev_normDist_sq
  refine ⟨6 * C₃, by positivity, fun {d N} hd hN {T} hT ↦ ?_⟩
  have hs6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsub :
      (visiblePairs d N).filter (fun p ↦ 1 / T ≤ |normDist d N p.1 p.2 - 1 / Real.sqrt 6|) ⊆
        (visiblePairs d N).filter
          (fun p ↦ 1 / (Real.sqrt 6 * T) ≤ |normDist d N p.1 p.2 ^ 2 - 1 / 6|) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have hnn : 0 ≤ normDist d N p.1 p.2 := normDist_nonneg d N p.1 p.2
    have hfac : normDist d N p.1 p.2 ^ 2 - 1 / 6 =
        (normDist d N p.1 p.2 - 1 / Real.sqrt 6) * (normDist d N p.1 p.2 + 1 / Real.sqrt 6) := by
      have hs6 : (1 / Real.sqrt 6) ^ 2 = (1 : ℝ) / 6 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      linarith [sq_sub_sq (normDist d N p.1 p.2) (1 / Real.sqrt 6)]
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ normDist d N p.1 p.2 + 1 / Real.sqrt 6)]
    calc
      1 / (Real.sqrt 6 * T) = (1 / T) * (1 / Real.sqrt 6) := by ring
      _ ≤ |normDist d N p.1 p.2 - 1 / Real.sqrt 6| * (normDist d N p.1 p.2 + 1 / Real.sqrt 6) :=
            mul_le_mul hp.2 (by linarith) (by positivity) (abs_nonneg _)
  have h1 :
      (((visiblePairs d N).filter fun p ↦
            1 / T ≤ |normDist d N p.1 p.2 - 1 / Real.sqrt 6|).card : ℝ) /
          ((visiblePairs d N).card : ℝ) ≤
        (((visiblePairs d N).filter fun p ↦
            1 / (Real.sqrt 6 * T) ≤ |normDist d N p.1 p.2 ^ 2 - 1 / 6|).card : ℝ) /
          ((visiblePairs d N).card : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)
  have h2 := hsq hd hN hs6_pos hT
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at h2
  calc
    (((visiblePairs d N).filter fun p ↦
          1 / T ≤ |normDist d N p.1 p.2 - 1 / Real.sqrt 6|).card : ℝ) /
        ((visiblePairs d N).card : ℝ)
      ≤ C₃ * 6 * T ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := h1.trans h2
    _ = 6 * C₃ * T ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := by ring

/-- **Theorem 1** (`Theorem1`, `eqTh1`, `main.tex` lines 361–371): for every $\varepsilon > 0$,
there exists $C \ge 3$ such that for all $d \ge C$ and $N \ge C d$, at least a $1 - \varepsilon$
proportion of mutually visible pairs $(\mathbf{v}, \mathbf{w}) \in \Omega$ satisfy
$\mathfrak{d}_d(\mathbf{v}, \mathbf{w}) \in [1 / \sqrt{6} - \varepsilon, 1 / \sqrt{6} +
\varepsilon]$. -/
theorem theorem1 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, 3 ≤ C ∧ ∀ {d N : ℕ}, C ≤ d → C * d ≤ N →
      (((visiblePairs d N).filter fun p ↦
          normDist d N p.1 p.2 ∈ Set.Icc (1 / Real.sqrt 6 - ε) (1 / Real.sqrt 6 + ε)).card : ℝ) /
        ((visiblePairs d N).card : ℝ) ≥ 1 - ε := by
  obtain ⟨C₀, hC₀_pos, hcheb⟩ := chebyshev_normDist
  intro ε hε
  let C : ℕ := max 3 (Nat.ceil (2 * C₀ / ε ^ 3))
  have hC3 : 3 ≤ C := le_max_left 3 _
  refine ⟨C, hC3, fun {d N} hd hN ↦ ?_⟩
  have hC_ge : 2 * C₀ / ε ^ 3 ≤ (C : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 3 _))
  have hd3 : 3 ≤ d := hC3.trans hd
  have h3dN : 3 * d ≤ N := (Nat.mul_le_mul_right d hC3).trans hN
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast (by omega : 1 ≤ C)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
  have hcard_pos : 0 < (visiblePairs d N).card := card_visiblePairs_pos (by omega) (by omega)
  have hbad_sub :
      (visiblePairs d N).filter (fun p ↦
          ¬ normDist d N p.1 p.2 ∈ Set.Icc (1 / Real.sqrt 6 - ε) (1 / Real.sqrt 6 + ε)) ⊆
        (visiblePairs d N).filter
          (fun p ↦ 1 / (1 / ε) ≤ |normDist d N p.1 p.2 - 1 / Real.sqrt 6|) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    rw [one_div_one_div]
    by_contra hlt
    push Not at hlt
    exact hp.2 (Set.mem_Icc.mpr ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩)
  have hrate : 1 / (d : ℝ) + (d : ℝ) / N ≤ 2 / (C : ℝ) := by
    have h1d : 1 / (d : ℝ) ≤ 1 / (C : ℝ) := one_div_le_one_div_of_le hC_pos (by exact_mod_cast hd)
    have hdN : (d : ℝ) / N ≤ 1 / (C : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hC_pos, one_mul]
      exact_mod_cast (by linarith : d * C ≤ N)
    have h2C : 1 / (C : ℝ) + 1 / (C : ℝ) = 2 / (C : ℝ) := by ring
    linarith
  have hbad_le :
      (((visiblePairs d N).filter fun p ↦
          ¬ normDist d N p.1 p.2 ∈ Set.Icc (1 / Real.sqrt 6 - ε) (1 / Real.sqrt 6 + ε)).card : ℝ) /
        ((visiblePairs d N).card : ℝ) ≤ ε := by
    have hstep := (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hbad_sub))
      (Nat.cast_nonneg _)).trans (hcheb (by omega) h3dN (one_div_pos.mpr hε))
    have hCε : C₀ * (1 / ε) ^ 2 * (2 / (C : ℝ)) ≤ ε := by
      have h1 : 2 * C₀ ≤ (C : ℝ) * ε ^ 3 := (div_le_iff₀ (by positivity)).mp hC_ge
      have hden : 0 < ε ^ 2 * (C : ℝ) := by positivity
      have hlhs : C₀ * (1 / ε) ^ 2 * (2 / (C : ℝ)) = (2 * C₀) / (ε ^ 2 * (C : ℝ)) := by ring
      rw [hlhs, div_le_iff₀ hden]
      linarith
    calc
      _ ≤ C₀ * (1 / ε) ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := hstep
      _ ≤ C₀ * (1 / ε) ^ 2 * (2 / (C : ℝ)) := by gcongr
      _ ≤ ε := hCε
  rw [ge_iff_le, card_filter_div_eq_one_sub (visiblePairs d N) _ hcard_pos]
  linarith

/-! ### Part 2: `TheoremK11`, `CorollaryK11`, and `Corollary1` -/

/-- Upper bound on the density of non-visible pairs in $\mathcal{W} \times \mathcal{W}$ for
$d \ge 3$ and $N \ge 3 d$. -/
theorem one_sub_card_visiblePairs_div_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {d N : ℕ}, 3 ≤ d → 3 * d ≤ N →
      1 - ((visiblePairs d N).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ 2 ≤
        (C₀ + 2) * (1 / (d : ℝ) + (d : ℝ) / N) := by
  obtain ⟨C₀, hC₀_pos, hOmega⟩ := lemmaEstimateOmega
  refine ⟨C₀, hC₀_pos, fun {d N} hd hN ↦ ?_⟩
  have hne2 : d ≠ 2 := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 1 ≤ d)
  have hz_gt1 : 1 < realZeta d := one_lt_realZeta (by omega)
  have hOm := hOmega (by omega) hN
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at hOm
  have hlb : (N : ℝ) ^ (2 * d) / realZeta d - C₀ * (d : ℝ) * (N : ℝ) ^ (2 * d - 1) ≤
      ((visiblePairs d N).card : ℝ) := by
    linarith [(abs_le.mp hOm).1]
  have hW2 : ((hypercubeLattice d N).card : ℝ) ^ 2 = ((N : ℝ) + 1) ^ (2 * d) := by
    rw [card_hypercubeLattice]; push_cast; rw [← pow_mul, mul_comm d 2]
  rw [hW2]
  have hpow_pos : (0 : ℝ) < ((N : ℝ) + 1) ^ (2 * d) := by positivity
  have hbern : 1 - 2 * (d : ℝ) / N ≤ (N : ℝ) ^ (2 * d) / ((N : ℝ) + 1) ^ (2 * d) := by
    have hbase : (N : ℝ) / ((N : ℝ) + 1) = 1 - 1 / ((N : ℝ) + 1) := by
      field_simp [hN1_pos.ne']; ring
    have h1 := one_sub_mul_le_one_sub_pow (x := 1 / ((N : ℝ) + 1)) (by positivity)
      (by rw [div_le_one hN1_pos]; linarith) (2 * d)
    rw [← div_pow, hbase]
    have h2 : (2 * d : ℕ) * (1 / ((N : ℝ) + 1)) ≤ 2 * (d : ℝ) / N := by
      push_cast
      rw [mul_one_div, div_le_div_iff₀ hN1_pos hN_pos]
      nlinarith
    linarith
  have hzeta_inv : 1 - 2 / (d : ℝ) ≤ (realZeta d)⁻¹ := by
    have hz_sub : realZeta d - 1 ≤ 2 / (2 : ℝ) ^ d := realZeta_sub_one_le_of_three_le hd
    have hd2pow : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2div : 2 / (2 : ℝ) ^ d ≤ 2 / (d : ℝ) := by gcongr
    have h1 : 1 - (realZeta d - 1) ≤ (realZeta d)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (realZeta d - 1)]
    linarith
  have hprod : 1 - 2 / (d : ℝ) - 2 * (d : ℝ) / N ≤
      ((N : ℝ) ^ (2 * d) / ((N : ℝ) + 1) ^ (2 * d)) * (realZeta d)⁻¹ := by
    have hA_nn : 0 ≤ 1 - 2 * (d : ℝ) / N := by
      have : 2 * (d : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * d ≤ N)
      rw [sub_nonneg, div_le_one hN_pos]; exact this
    have hB_nn : 0 ≤ 1 - 2 / (d : ℝ) := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
      rw [sub_nonneg, div_le_one hd_pos]; exact this
    have hmul := mul_le_mul hbern hzeta_inv hB_nn (by positivity)
    have hab : 0 ≤ (2 * (d : ℝ) / N) * (2 / (d : ℝ)) := by positivity
    nlinarith
  have herr :
      C₀ * (d : ℝ) * (N : ℝ) ^ (2 * d - 1) / ((N : ℝ) + 1) ^ (2 * d) ≤ C₀ * (d : ℝ) / N := by
    have hNpow : (N : ℝ) ^ (2 * d) ≤ ((N : ℝ) + 1) ^ (2 * d) :=
      pow_le_pow_left₀ hN_pos.le (by linarith) (2 * d)
    have hpow_eq : (N : ℝ) ^ (2 * d) = (N : ℝ) ^ (2 * d - 1) * (N : ℝ) := by
      have hexp : 2 * d = (2 * d - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ]
    calc
      C₀ * (d : ℝ) * (N : ℝ) ^ (2 * d - 1) / ((N : ℝ) + 1) ^ (2 * d)
        ≤ C₀ * (d : ℝ) * (N : ℝ) ^ (2 * d - 1) / (N : ℝ) ^ (2 * d) := by gcongr
      _ = C₀ * (d : ℝ) / N := by rw [hpow_eq]; field_simp [hN_pos.ne']
  have hdiv := div_le_div_of_nonneg_right hlb hpow_pos.le
  rw [sub_div, div_div, mul_comm (realZeta d), ← div_div, div_eq_mul_inv _ (realZeta d)] at hdiv
  have hsum_eq :
      2 / (d : ℝ) + 2 * (d : ℝ) / N + C₀ * (d : ℝ) / N =
        2 * (1 / (d : ℝ)) + (C₀ + 2) * ((d : ℝ) / N) := by ring
  have h1d_nn : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hfinal : 2 * (1 / (d : ℝ)) + (C₀ + 2) * ((d : ℝ) / N) ≤
      (C₀ + 2) * (1 / (d : ℝ) + (d : ℝ) / N) := by nlinarith
  linarith

/-- Two-coordinate marginal counting identity on $\mathcal{W}^K$. -/
private theorem card_piFinset_filter_pair {d N K : ℕ} {m n : Fin K} (hmn : m ≠ n)
    (Q : (Fin d → ℤ) × (Fin d → ℤ) → Prop) [DecidablePred Q] :
    ((Fintype.piFinset fun _ : Fin K ↦ hypercubeLattice d N).filter
        fun P ↦ Q (P m, P n)).card =
      ((hypercubeLattice d N ×ˢ hypercubeLattice d N).filter Q).card *
        (hypercubeLattice d N).card ^ (K - 2) := by
  let W := hypercubeLattice d N
  let R : Finset (Fin K) := (Finset.univ.erase m).erase n
  have hn_mem : n ∈ (Finset.univ : Finset (Fin K)).erase m :=
    Finset.mem_erase.mpr ⟨hmn.symm, Finset.mem_univ n⟩
  have hR_card : R.card = K - 2 := by
    simp only [R, Finset.card_erase_of_mem hn_mem, Finset.card_erase_of_mem (Finset.mem_univ m),
      Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  let T := ((W ×ˢ W).filter Q) ×ˢ Fintype.piFinset (fun _ : R ↦ W)
  have hbij :
      ((Fintype.piFinset fun _ : Fin K ↦ W).filter fun P ↦ Q (P m, P n)).card = T.card := by
    refine Finset.card_bij (fun P _ ↦ ((P m, P n), fun i : R ↦ P i.1)) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hP
      simp only [T, Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨⟨⟨hP.1 m, hP.1 n⟩, hP.2⟩, fun i ↦ hP.1 i.1⟩
    · intro P₁ _ P₂ _ heq
      have hp1 : P₁ m = P₂ m := congrArg (fun x ↦ x.1.1) heq
      have hp2 : P₁ n = P₂ n := congrArg (fun x ↦ x.1.2) heq
      have hpr : ∀ i : R, P₁ i.1 = P₂ i.1 := fun i ↦ congrArg (fun x ↦ x.2 i) heq
      funext i
      by_cases him : i = m
      · exact him ▸ hp1
      · by_cases hin : i = n
        · exact hin ▸ hp2
        · have hiR : i ∈ R :=
            Finset.mem_erase.mpr ⟨hin, Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩⟩
          exact hpr ⟨i, hiR⟩
    · rintro ⟨⟨v, w⟩, f⟩ hvwf
      simp only [T, Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset] at hvwf
      let P : Fin K → Fin d → ℤ := fun i ↦
        if him : i = m then v
        else if hin : i = n then w
        else f ⟨i, Finset.mem_erase.mpr ⟨hin, Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩⟩⟩
      refine ⟨P, ?_, ?_⟩
      · simp only [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i ↦ ?_, ?_⟩
        · dsimp only [P]
          split_ifs
          · exact hvwf.1.1.1
          · exact hvwf.1.1.2
          · exact hvwf.2 _
        · have hPm : P m = v := by simp [P]
          have hPn : P n = w := by simp [P, hmn.symm]
          rw [hPm, hPn]
          exact hvwf.1.2
      · ext : 1
        · ext : 1 <;> simp [P, hmn.symm]
        · funext ⟨i, hi⟩
          have hin : i ≠ n := (Finset.mem_erase.mp hi).1
          have him : i ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [P, him, hin]
  rw [hbij]
  simp only [T, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, hR_card]
  rfl

/-- Union-bound lower estimate for `#Ω_K` in terms of the non-visible pair density on
$\mathcal{W} \times \mathcal{W}$. -/
private theorem card_selfVisiblePolytopes_ge_of_density {d N K : ℕ} (hK : 2 ≤ K)
    (hdens : (K : ℝ) ^ 2 *
      (1 - ((visiblePairs d N).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ 2) ≤ 1 / 2) :
    (1 / 2 : ℝ) * ((hypercubeLattice d N).card : ℝ) ^ K ≤
      ((selfVisiblePolytopes d N K).card : ℝ) := by
  let W := hypercubeLattice d N
  let WK := Fintype.piFinset fun _ : Fin K ↦ W
  have hW_pos : (0 : ℝ) < W.card := by rw [card_hypercubeLattice]; positivity
  have hWK_card : (WK.card : ℝ) = (W.card : ℝ) ^ K := by
    simp only [WK, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow]
  have hpowK : (W.card : ℝ) ^ K = (W.card : ℝ) ^ 2 * (W.card : ℝ) ^ (K - 2) := by
    rw [← pow_add, show 2 + (K - 2) = K by omega]
  let pairs : Finset (Fin K × Fin K) := Finset.univ.filter fun q : Fin K × Fin K ↦ q.1 ≠ q.2
  have hpairs_le : (pairs.card : ℝ) ≤ (K : ℝ) ^ 2 := by
    have hnat : pairs.card ≤ K * K := by
      calc
        pairs.card ≤ (Finset.univ : Finset (Fin K × Fin K)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = K * K := by simp
    exact_mod_cast (by simpa [sq] using hnat)
  have hnonvis_sub :
      WK.filter (fun P ↦ ¬ ∀ m n : Fin K, m ≠ n → IsVisible (P m) (P n)) ⊆
        pairs.biUnion fun q ↦ WK.filter fun P ↦ ¬ IsVisible (P q.1) (P q.2) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    push Not at hP
    obtain ⟨m, n, hmn, hnvis⟩ := hP.2
    exact Finset.mem_biUnion.mpr ⟨(m, n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmn⟩,
      Finset.mem_filter.mpr ⟨hP.1, hnvis⟩⟩
  have hcompR :
      (((W ×ˢ W).filter fun p ↦ ¬ IsVisible p.1 p.2).card : ℝ) =
        (W.card : ℝ) ^ 2 - ((visiblePairs d N).card : ℝ) := by
    have hsum := Finset.card_filter_add_card_filter_not (s := W ×ˢ W)
      (p := fun p ↦ IsVisible p.1 p.2)
    rw [← visiblePairs_def, Finset.card_product, ← sq] at hsum
    have hR : ((visiblePairs d N).card : ℝ) +
        (((W ×ˢ W).filter fun p ↦ ¬ IsVisible p.1 p.2).card : ℝ) = (W.card : ℝ) ^ 2 := by
      exact_mod_cast hsum
    linarith
  have hnonvis_card :
      ((WK.filter fun P ↦ ¬ ∀ m n : Fin K, m ≠ n → IsVisible (P m) (P n)).card : ℝ) ≤
        (K : ℝ) ^ 2 * (((W.card : ℝ) ^ 2 - ((visiblePairs d N).card : ℝ)) *
          (W.card : ℝ) ^ (K - 2)) := by
    have h1 :
        ((WK.filter fun P ↦ ¬ ∀ m n : Fin K, m ≠ n → IsVisible (P m) (P n)).card : ℝ) ≤
          ∑ q ∈ pairs, ((WK.filter fun P ↦ ¬ IsVisible (P q.1) (P q.2)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hnonvis_sub).trans Finset.card_biUnion_le
    have hterm (q : Fin K × Fin K) (hq : q ∈ pairs) :
        ((WK.filter fun P ↦ ¬ IsVisible (P q.1) (P q.2)).card : ℝ) =
          ((W.card : ℝ) ^ 2 - ((visiblePairs d N).card : ℝ)) * (W.card : ℝ) ^ (K - 2) := by
      have hm := card_piFinset_filter_pair (d := d) (N := N) (K := K)
        (Finset.mem_filter.mp hq).2 (fun p ↦ ¬ IsVisible p.1 p.2)
      have hmR :
          ((WK.filter fun P ↦ ¬ IsVisible (P q.1) (P q.2)).card : ℝ) =
            (((W ×ˢ W).filter fun p ↦ ¬ IsVisible p.1 p.2).card : ℝ) * (W.card : ℝ) ^ (K - 2) := by
        exact_mod_cast hm
      rw [hmR, hcompR]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at h1
    have hdiff_nn : 0 ≤ (W.card : ℝ) ^ 2 - ((visiblePairs d N).card : ℝ) := by
      rw [← hcompR]; positivity
    exact h1.trans (mul_le_mul_of_nonneg_right hpairs_le (by positivity))
  have hsplit :
      ((selfVisiblePolytopes d N K).card : ℝ) +
        ((WK.filter fun P ↦ ¬ ∀ m n : Fin K, m ≠ n → IsVisible (P m) (P n)).card : ℝ) =
      (W.card : ℝ) ^ K := by
    rw [← hWK_card, selfVisiblePolytopes_def]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := WK)
      (p := fun P ↦ ∀ m n : Fin K, m ≠ n → IsVisible (P m) (P n))
  have hnonvis_ratio :
      ((WK.filter fun P ↦ ¬ ∀ m n : Fin K, m ≠ n → IsVisible (P m) (P n)).card : ℝ) /
        (W.card : ℝ) ^ K ≤ 1 / 2 := by
    calc
      _ ≤ ((K : ℝ) ^ 2 * (((W.card : ℝ) ^ 2 - ((visiblePairs d N).card : ℝ)) *
            (W.card : ℝ) ^ (K - 2))) / ((W.card : ℝ) ^ 2 * (W.card : ℝ) ^ (K - 2)) := by
            rw [← hpowK]; exact div_le_div_of_nonneg_right hnonvis_card (by positivity)
      _ = (K : ℝ) ^ 2 * (1 - ((visiblePairs d N).card : ℝ) / (W.card : ℝ) ^ 2) := by
            field_simp [hW_pos.ne']
      _ ≤ 1 / 2 := hdens
  have hnonvis_le :
      ((WK.filter fun P ↦ ¬ ∀ m n : Fin K, m ≠ n → IsVisible (P m) (P n)).card : ℝ) ≤
        (1 / 2 : ℝ) * (W.card : ℝ) ^ K := by
    rwa [div_le_iff₀ (by positivity)] at hnonvis_ratio
  linarith

private lemma theoremK11_of_le_two_pow :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ {d N K : ℕ}, 2 ≤ d → 3 * d ≤ N → 2 ≤ K → K ≤ 2 ^ d →
      ∀ {T : ℝ}, 0 < T →
        (((selfVisiblePolytopes d N K).filter fun P ↦
            ∃ m n : Fin K, m ≠ n ∧
              1 / T ≤ |normDist d N (P m) (P n) - 1 / Real.sqrt 6|).card : ℝ) /
          ((selfVisiblePolytopes d N K).card : ℝ) ≤
          C₄ * T ^ 2 * (K : ℝ) ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := by
  obtain ⟨C₀, hC₀_pos, hDens⟩ := one_sub_card_visiblePairs_div_le
  obtain ⟨C_ch, hC_ch_pos, hCheb⟩ := chebyshev_normDist
  let ε₀ : ℝ := 1 / (2 * (C₀ + 2))
  have hε₀_pos : 0 < ε₀ := by positivity
  let C₄ : ℝ := max (1 / ε₀) (2 * C_ch)
  have hC₄_pos : 0 < C₄ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₄, hC₄_pos, fun {d N K} hd hN hK hK2d {T} hT ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hOK_pos : (0 : ℝ) < (selfVisiblePolytopes d N K).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (selfVisiblePolytopes_nonempty hN1 hK2d))
  by_cases hT1 : T < 1
  · have hempty :
        (selfVisiblePolytopes d N K).filter (fun P ↦
            ∃ m n : Fin K, m ≠ n ∧ 1 / T ≤ |normDist d N (P m) (P n) - 1 / Real.sqrt 6|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro P hP
      rintro ⟨m, n, _, hge⟩
      have h0 := normDist_nonneg d N (P m) (P n)
      have h1 := normDist_le_one ((mem_selfVisiblePolytopes.mp hP).1 m)
        ((mem_selfVisiblePolytopes.mp hP).1 n)
      have hs6_gt1 : (1 : ℝ) < Real.sqrt 6 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have ha0 : (0 : ℝ) < 1 / Real.sqrt 6 := by positivity
      have ha1 : 1 / Real.sqrt 6 < 1 := (div_lt_one (by linarith)).mpr hs6_gt1
      have hlt1 : |normDist d N (P m) (P n) - 1 / Real.sqrt 6| < 1 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      have h1T : 1 < 1 / T := (one_lt_div hT).mpr hT1
      linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · push Not at hT1
    by_cases hlarge : ε₀ ≤ (K : ℝ) ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N)
    · have hlhs_le1 :
          (((selfVisiblePolytopes d N K).filter fun P ↦
              ∃ m n : Fin K, m ≠ n ∧
                1 / T ≤ |normDist d N (P m) (P n) - 1 / Real.sqrt 6|).card : ℝ) /
            ((selfVisiblePolytopes d N K).card : ℝ) ≤ 1 :=
        (div_le_one hOK_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
      have hT2 : (1 : ℝ) ≤ T ^ 2 := by nlinarith
      have hC4_ge : 1 / ε₀ ≤ C₄ := le_max_left _ _
      have hrhs_ge1 : (1 : ℝ) ≤ C₄ * T ^ 2 * (K : ℝ) ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := by
        calc
          (1 : ℝ) = (1 / ε₀) * 1 * ε₀ := by field_simp [hε₀_pos.ne']
          _ ≤ C₄ * T ^ 2 * ((K : ℝ) ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N)) := by gcongr
          _ = C₄ * T ^ 2 * (K : ℝ) ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := by ring
      exact hlhs_le1.trans hrhs_ge1
    · push Not at hlarge
      have hd3 : 3 ≤ d := by
        by_contra hlt
        have hd2 : d = 2 := by omega
        subst hd2
        have hK2 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ K := by exact_mod_cast hK
          nlinarith
        have h1 : (2 : ℝ) ≤ (K : ℝ) ^ 2 * (1 / (2 : ℝ) + (2 : ℝ) / N) := by
          have : (0 : ℝ) ≤ (2 : ℝ) / N := by positivity
          nlinarith
        have hε_le : ε₀ ≤ 1 / 4 := by
          dsimp only [ε₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      let W := hypercubeLattice d N
      let WK := Fintype.piFinset fun _ : Fin K ↦ W
      have hW_pos : (0 : ℝ) < W.card := by rw [card_hypercubeLattice]; positivity
      have hpowK : (W.card : ℝ) ^ K = (W.card : ℝ) ^ 2 * (W.card : ℝ) ^ (K - 2) := by
        rw [← pow_add, show 2 + (K - 2) = K by omega]
      have hOK_lb : (1 / 2 : ℝ) * (W.card : ℝ) ^ K ≤ ((selfVisiblePolytopes d N K).card : ℝ) := by
        refine card_selfVisiblePolytopes_ge_of_density hK ?_
        calc
          (K : ℝ) ^ 2 * (1 - ((visiblePairs d N).card : ℝ) / (W.card : ℝ) ^ 2)
            ≤ (K : ℝ) ^ 2 * ((C₀ + 2) * (1 / (d : ℝ) + (d : ℝ) / N)) := by
                gcongr; exact hDens hd3 hN
          _ = (C₀ + 2) * ((K : ℝ) ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N)) := by ring
          _ ≤ (C₀ + 2) * ε₀ := by gcongr
          _ = 1 / 2 := by dsimp only [ε₀]; field_simp [show C₀ + 2 ≠ 0 by linarith]
      let pairs : Finset (Fin K × Fin K) := Finset.univ.filter fun q : Fin K × Fin K ↦ q.1 ≠ q.2
      have hpairs_le : (pairs.card : ℝ) ≤ (K : ℝ) ^ 2 := by
        have hnat : pairs.card ≤ K * K := by
          calc
            pairs.card ≤ (Finset.univ : Finset (Fin K × Fin K)).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = K * K := by simp
        exact_mod_cast (by simpa [sq] using hnat)
      let Q : (Fin d → ℤ) × (Fin d → ℤ) → Prop :=
        fun p ↦ IsVisible p.1 p.2 ∧ 1 / T ≤ |normDist d N p.1 p.2 - 1 / Real.sqrt 6|
      let badPair := (visiblePairs d N).filter fun p ↦
        1 / T ≤ |normDist d N p.1 p.2 - 1 / Real.sqrt 6|
      have hbad_eq : (W ×ˢ W).filter Q = badPair := by
        ext p; simp only [Q, badPair, visiblePairs_def, Finset.mem_filter]; tauto
      have hbad_sub :
          (selfVisiblePolytopes d N K).filter (fun P ↦
              ∃ m n : Fin K, m ≠ n ∧ 1 / T ≤ |normDist d N (P m) (P n) - 1 / Real.sqrt 6|) ⊆
            pairs.biUnion fun q ↦ WK.filter fun P ↦ Q (P q.1, P q.2) := by
        intro P hP
        rw [Finset.mem_filter] at hP
        obtain ⟨hP_OK, m, n, hmn, hge⟩ := hP
        exact Finset.mem_biUnion.mpr ⟨(m, n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmn⟩,
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (mem_selfVisiblePolytopes.mp hP_OK).1,
            (mem_selfVisiblePolytopes.mp hP_OK).2 m n hmn, hge⟩⟩
      have hbad_card :
          (((selfVisiblePolytopes d N K).filter fun P ↦
              ∃ m n : Fin K, m ≠ n ∧
                1 / T ≤ |normDist d N (P m) (P n) - 1 / Real.sqrt 6|).card : ℝ) ≤
            (K : ℝ) ^ 2 * ((badPair.card : ℝ) * (W.card : ℝ) ^ (K - 2)) := by
        have h1 :
            (((selfVisiblePolytopes d N K).filter fun P ↦
                ∃ m n : Fin K, m ≠ n ∧
                  1 / T ≤ |normDist d N (P m) (P n) - 1 / Real.sqrt 6|).card : ℝ) ≤
              ∑ q ∈ pairs, ((WK.filter fun P ↦ Q (P q.1, P q.2)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
        have hterm (q : Fin K × Fin K) (hq : q ∈ pairs) :
            ((WK.filter fun P ↦ Q (P q.1, P q.2)).card : ℝ) =
              (badPair.card : ℝ) * (W.card : ℝ) ^ (K - 2) := by
          have hm := card_piFinset_filter_pair (d := d) (N := N) (K := K)
            (Finset.mem_filter.mp hq).2 Q
          rw [hbad_eq] at hm
          exact_mod_cast hm
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hpairs_le (by positivity))
      have hOm_le_W2 : ((visiblePairs d N).card : ℝ) ≤ (W.card : ℝ) ^ 2 := by
        have hsub : visiblePairs d N ⊆ W ×ˢ W := Finset.filter_subset _ _
        exact_mod_cast (by simpa [Finset.card_product, sq] using Finset.card_le_card hsub)
      have hOm_pos : (0 : ℝ) < (visiblePairs d N).card :=
        Nat.cast_pos.mpr (card_visiblePairs_pos (by omega) hN1)
      have hC4_ch : 2 * C_ch ≤ C₄ := le_max_right _ _
      calc
        (((selfVisiblePolytopes d N K).filter fun P ↦
            ∃ m n : Fin K, m ≠ n ∧
              1 / T ≤ |normDist d N (P m) (P n) - 1 / Real.sqrt 6|).card : ℝ) /
          ((selfVisiblePolytopes d N K).card : ℝ)
          ≤ ((K : ℝ) ^ 2 * ((badPair.card : ℝ) * (W.card : ℝ) ^ (K - 2))) /
              ((1 / 2 : ℝ) * (W.card : ℝ) ^ K) :=
              div_le_div₀ (by positivity) hbad_card (by positivity) hOK_lb
        _ = 2 * (K : ℝ) ^ 2 * ((badPair.card : ℝ) / (W.card : ℝ) ^ 2) := by
              rw [hpowK]; field_simp [hW_pos.ne']
        _ ≤ 2 * (K : ℝ) ^ 2 * ((badPair.card : ℝ) / ((visiblePairs d N).card : ℝ)) := by gcongr
        _ ≤ 2 * (K : ℝ) ^ 2 * (C_ch * T ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N)) := by
              gcongr; exact hCheb hd hN hT
        _ = (2 * C_ch) * T ^ 2 * (K : ℝ) ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := by ring
        _ ≤ C₄ * T ^ 2 * (K : ℝ) ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := by gcongr

/-- **Theorem K11** (`TheoremK11`, `main.tex` lines 1763–1777): effective uniform concentration of
normalized edge/diagonal lengths in self-visible $K$-polytopes $\Omega_K$. -/
theorem theoremK11 :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ {d N K : ℕ}, 2 ≤ d → 3 * d ≤ N → 2 ≤ K →
      ∀ {T : ℝ}, 0 < T →
        (((selfVisiblePolytopes d N K).filter fun P ↦
            ∃ m n : Fin K, m ≠ n ∧
              1 / T ≤ |normDist d N (P m) (P n) - 1 / Real.sqrt 6|).card : ℝ) /
          ((selfVisiblePolytopes d N K).card : ℝ) ≤
          C₄ * T ^ 2 * (K : ℝ) ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := by
  obtain ⟨C₄, hC₄_pos, hmain⟩ := theoremK11_of_le_two_pow
  refine ⟨C₄, hC₄_pos, fun {d N K} hd hN hK {T} hT ↦ ?_⟩
  by_cases hK2d : K ≤ 2 ^ d
  · exact hmain hd hN hK hK2d hT
  · rw [selfVisiblePolytopes_eq_empty_of_gt (by omega), Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, zero_div]
    positivity

/-- **Corollary K11** (`CorollaryK11`, `main.tex` lines 1779–1794): there exists an absolute
constant $C_5 > 0$ such that for any $\eta \in (0, 1/4)$, $d \ge 2$, $N \ge d^2$, and
$2 \le K \le d^{1/2 - 2\eta}$, at least a $1 - C_5 / d^{2\eta}$ proportion of self-visible
$K$-polytopes have all pairwise normalized distances within $d^{-\eta}$ of $1 / \sqrt{6}$. -/
theorem corollaryK11 :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ {η : ℝ}, 0 < η → η < 1 / 4 →
      ∀ {d N K : ℕ}, 2 ≤ d → d ^ 2 ≤ N → 2 ≤ K →
        (K : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 2 - 2 * η) →
        (((selfVisiblePolytopes d N K).filter fun P ↦
            ∀ m n : Fin K, m ≠ n →
              normDist d N (P m) (P n) ∈
                Set.Icc (1 / Real.sqrt 6 - 1 / (d : ℝ) ^ η)
                        (1 / Real.sqrt 6 + 1 / (d : ℝ) ^ η)).card : ℝ) /
          ((selfVisiblePolytopes d N K).card : ℝ) ≥ 1 - C₅ / (d : ℝ) ^ (2 * η) := by
  obtain ⟨C₄, hC₄_pos, hK11⟩ := theoremK11
  refine ⟨2 * C₄, by positivity, fun {η} hη0 hη {d N K} hd hN hK hK_le ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hK_lt_sqrt : (K : ℝ) < Real.sqrt d := by
    calc
      (K : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 2 - 2 * η) := hK_le
      _ < (d : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_lt_rpow_of_exponent_lt hd_gt1 (by linarith)
      _ = Real.sqrt d := (Real.sqrt_eq_rpow (d : ℝ)).symm
  have hd5 : 5 ≤ d := by
    have h2lt : (2 : ℝ) < Real.sqrt d := lt_of_le_of_lt (by exact_mod_cast hK) hK_lt_sqrt
    have h4lt : (4 : ℝ) < (d : ℝ) := by
      have hsq : (2 : ℝ) ^ 2 < (Real.sqrt d) ^ 2 := by nlinarith
      rw [Real.sq_sqrt hd_pos.le] at hsq
      linarith
    have : 4 < d := by exact_mod_cast h4lt
    omega
  have h3dN : 3 * d ≤ N := (by nlinarith : 3 * d ≤ d ^ 2).trans hN
  have hK2d : K ≤ 2 ^ d := by
    have hsqrt_le : Real.sqrt d ≤ d := by
      have hsq : (Real.sqrt d) ^ 2 ≤ (d : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hd_pos.le]; nlinarith
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    have hKd : K ≤ d := by exact_mod_cast (hK_lt_sqrt.le.trans hsqrt_le)
    exact hKd.trans Nat.lt_two_pow_self.le
  have hOK_pos : 0 < (selfVisiblePolytopes d N K).card :=
    Finset.card_pos.mpr (selfVisiblePolytopes_nonempty (by omega) hK2d)
  have hT_pos : (0 : ℝ) < (d : ℝ) ^ η := Real.rpow_pos_of_pos hd_pos η
  have hbad_sub :
      (selfVisiblePolytopes d N K).filter (fun P ↦
          ¬ ∀ m n : Fin K, m ≠ n →
              normDist d N (P m) (P n) ∈
                Set.Icc (1 / Real.sqrt 6 - 1 / (d : ℝ) ^ η)
                        (1 / Real.sqrt 6 + 1 / (d : ℝ) ^ η)) ⊆
        (selfVisiblePolytopes d N K).filter (fun P ↦
          ∃ m n : Fin K, m ≠ n ∧
            1 / (d : ℝ) ^ η ≤ |normDist d N (P m) (P n) - 1 / Real.sqrt 6|) := by
    intro P hP
    rw [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, ?_⟩
    push Not at hP
    obtain ⟨m, n, hmn, hnot⟩ := hP.2
    refine ⟨m, n, hmn, ?_⟩
    by_contra hlt
    push Not at hlt
    exact hnot (Set.mem_Icc.mpr ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩)
  have hrate : 1 / (d : ℝ) + (d : ℝ) / N ≤ 2 / (d : ℝ) := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
    have hdN_le : (d : ℝ) / N ≤ 1 / (d : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hd_pos, one_mul]
      exact_mod_cast (by simpa [sq] using hN : d * d ≤ N)
    have h2d : 1 / (d : ℝ) + 1 / (d : ℝ) = 2 / (d : ℝ) := by ring
    linarith
  have hrpow_calc :
      ((d : ℝ) ^ η) ^ 2 * ((d : ℝ) ^ ((1 : ℝ) / 2 - 2 * η)) ^ 2 * (2 / (d : ℝ)) =
        2 / (d : ℝ) ^ (2 * η) := by
    rw [← Real.rpow_natCast ((d : ℝ) ^ η) 2, ← Real.rpow_mul hd_pos.le,
      ← Real.rpow_natCast ((d : ℝ) ^ _) 2, ← Real.rpow_mul hd_pos.le,
      ← Real.rpow_add hd_pos]
    have hexp : η * (2 : ℕ) + ((1 : ℝ) / 2 - 2 * η) * (2 : ℕ) = 1 - 2 * η := by push_cast; ring
    rw [hexp, Real.rpow_sub hd_pos, Real.rpow_one]
    field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos (2 * η)).ne']
  have hbad_le :
      (((selfVisiblePolytopes d N K).filter fun P ↦
          ¬ ∀ m n : Fin K, m ≠ n →
              normDist d N (P m) (P n) ∈
                Set.Icc (1 / Real.sqrt 6 - 1 / (d : ℝ) ^ η)
                        (1 / Real.sqrt 6 + 1 / (d : ℝ) ^ η)).card : ℝ) /
        ((selfVisiblePolytopes d N K).card : ℝ) ≤ (2 * C₄) / (d : ℝ) ^ (2 * η) := by
    have h1 := (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hbad_sub))
      (Nat.cast_nonneg _)).trans (hK11 hd h3dN hK hT_pos)
    calc
      _ ≤ C₄ * ((d : ℝ) ^ η) ^ 2 * (K : ℝ) ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := h1
      _ ≤ C₄ * ((d : ℝ) ^ η) ^ 2 * ((d : ℝ) ^ ((1 : ℝ) / 2 - 2 * η)) ^ 2 * (2 / (d : ℝ)) := by
            gcongr
      _ = C₄ * (((d : ℝ) ^ η) ^ 2 * ((d : ℝ) ^ ((1 : ℝ) / 2 - 2 * η)) ^ 2 * (2 / (d : ℝ))) := by
            ring
      _ = C₄ * (2 / (d : ℝ) ^ (2 * η)) := by rw [hrpow_calc]
      _ = (2 * C₄) / (d : ℝ) ^ (2 * η) := by ring
  rw [ge_iff_le, card_filter_div_eq_one_sub (selfVisiblePolytopes d N K) _ hOK_pos]
  linarith

/-- **Corollary 1** (`Corollary1`, `main.tex` lines 406–421): for fixed $K \ge 2$ and any
$\varepsilon > 0$, there exists $C \ge 3$ such that for all $d \ge C$ and $N \ge C d$, strictly
more than a $1 - \varepsilon$ proportion of self-visible $K$-polytopes in $\Omega_K$ have all
pairwise normalized distances in $[1 / \sqrt{6} - \varepsilon, 1 / \sqrt{6} + \varepsilon]$. -/
theorem corollary1 {K : ℕ} (hK : 2 ≤ K) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, 3 ≤ C ∧ ∀ {d N : ℕ}, C ≤ d → C * d ≤ N →
      (((selfVisiblePolytopes d N K).filter fun P ↦
          ∀ m n : Fin K, m ≠ n →
            normDist d N (P m) (P n) ∈
              Set.Icc (1 / Real.sqrt 6 - ε) (1 / Real.sqrt 6 + ε)).card : ℝ) /
        ((selfVisiblePolytopes d N K).card : ℝ) > 1 - ε := by
  obtain ⟨C₄, hC₄_pos, hK11⟩ := theoremK11
  intro ε hε
  let C : ℕ := max 3 (max K (Nat.ceil (2 * C₄ * (K : ℝ) ^ 2 / ε ^ 3) + 1))
  have hC3 : 3 ≤ C := le_max_left 3 _
  refine ⟨C, hC3, fun {d N} hd hN ↦ ?_⟩
  have hC_gt : 2 * C₄ * (K : ℝ) ^ 2 / ε ^ 3 < (C : ℝ) := by
    have h1 : 2 * C₄ * (K : ℝ) ^ 2 / ε ^ 3 < (Nat.ceil (2 * C₄ * (K : ℝ) ^ 2 / ε ^ 3) : ℝ) + 1 :=
      lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    have hnat : Nat.ceil (2 * C₄ * (K : ℝ) ^ 2 / ε ^ 3) + 1 ≤ C :=
      (le_max_right K _).trans (le_max_right 3 _)
    have h2 : (Nat.ceil (2 * C₄ * (K : ℝ) ^ 2 / ε ^ 3) : ℝ) + 1 ≤ (C : ℝ) := by
      exact_mod_cast hnat
    exact lt_of_lt_of_le h1 h2
  have hd3 : 3 ≤ d := hC3.trans hd
  have h3dN : 3 * d ≤ N := (Nat.mul_le_mul_right d hC3).trans hN
  have hKd : K ≤ d := ((le_max_left K _).trans (le_max_right 3 _)).trans hd
  have hK2d : K ≤ 2 ^ d := hKd.trans Nat.lt_two_pow_self.le
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast (by omega : 1 ≤ C)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
  have hOK_pos : 0 < (selfVisiblePolytopes d N K).card :=
    Finset.card_pos.mpr (selfVisiblePolytopes_nonempty (by omega) hK2d)
  have hbad_sub :
      (selfVisiblePolytopes d N K).filter (fun P ↦
          ¬ ∀ m n : Fin K, m ≠ n →
              normDist d N (P m) (P n) ∈ Set.Icc (1 / Real.sqrt 6 - ε) (1 / Real.sqrt 6 + ε)) ⊆
        (selfVisiblePolytopes d N K).filter (fun P ↦
          ∃ m n : Fin K, m ≠ n ∧ 1 / (1 / ε) ≤ |normDist d N (P m) (P n) - 1 / Real.sqrt 6|) := by
    intro P hP
    rw [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, ?_⟩
    push Not at hP
    obtain ⟨m, n, hmn, hnot⟩ := hP.2
    refine ⟨m, n, hmn, ?_⟩
    rw [one_div_one_div]
    by_contra hlt
    push Not at hlt
    exact hnot (Set.mem_Icc.mpr ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩)
  have hrate : 1 / (d : ℝ) + (d : ℝ) / N ≤ 2 / (C : ℝ) := by
    have h1d : 1 / (d : ℝ) ≤ 1 / (C : ℝ) := one_div_le_one_div_of_le hC_pos (by exact_mod_cast hd)
    have hdN : (d : ℝ) / N ≤ 1 / (C : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hC_pos, one_mul]
      exact_mod_cast (by linarith : d * C ≤ N)
    have h2C : 1 / (C : ℝ) + 1 / (C : ℝ) = 2 / (C : ℝ) := by ring
    linarith
  have hbad_lt :
      (((selfVisiblePolytopes d N K).filter fun P ↦
          ¬ ∀ m n : Fin K, m ≠ n →
              normDist d N (P m) (P n) ∈
                Set.Icc (1 / Real.sqrt 6 - ε) (1 / Real.sqrt 6 + ε)).card : ℝ) /
        ((selfVisiblePolytopes d N K).card : ℝ) < ε := by
    have h1 := (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hbad_sub))
      (Nat.cast_nonneg _)).trans (hK11 (by omega) h3dN hK (one_div_pos.mpr hε))
    have h2 : C₄ * (1 / ε) ^ 2 * (K : ℝ) ^ 2 * (2 / (C : ℝ)) < ε := by
      have hmul : 2 * C₄ * (K : ℝ) ^ 2 < (C : ℝ) * ε ^ 3 :=
        (div_lt_iff₀ (by positivity)).mp hC_gt
      have hden : 0 < ε ^ 2 * (C : ℝ) := by positivity
      have hlhs : C₄ * (1 / ε) ^ 2 * (K : ℝ) ^ 2 * (2 / (C : ℝ)) =
          (2 * C₄ * (K : ℝ) ^ 2) / (ε ^ 2 * (C : ℝ)) := by ring
      rw [hlhs, div_lt_iff₀ hden]
      linarith
    calc
      _ ≤ C₄ * (1 / ε) ^ 2 * (K : ℝ) ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := h1
      _ ≤ C₄ * (1 / ε) ^ 2 * (K : ℝ) ^ 2 * (2 / (C : ℝ)) := by gcongr
      _ < ε := h2
  rw [gt_iff_lt, card_filter_div_eq_one_sub (selfVisiblePolytopes d N K) _ hOK_pos]
  linarith

end Papers.arxiv_2204_03147

end

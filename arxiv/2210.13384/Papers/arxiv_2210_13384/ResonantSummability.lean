module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sally Zhu, Zhenhao Li, "On the Smoothness
   and Regularity of the Chess Billiard Flow and the Poincar'e Problem", arXiv:2210.13384,
   https://arxiv.org/abs/2210.13384. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TorusSobolev.Fractional
public import Papers.arxiv_2210_13384.DiophantineBound

import Mathlib.Analysis.PSeries

/-!
# Sharp 1D-Resonant Diamond Summability for the Poincaré Symbol

Establishes the weighted lattice summability estimate for the inverse Poincaré symbol squared
used in the sharp regularity proof for the Poincaré problem on the square torus
(`arXiv:2210.13384v1`, supporting Section 3.3 of `paper.tex`):
when $0 < \lambda < 1$, $r(\lambda)$ is $\beta$-Diophantine, and $r < -\beta - 1 / 2$, the
sum $\sum_{k \in \mathbb{Z}^2} (1 + k_1^2 + k_2^2)^r |P(\lambda; k_1, k_2)|^{-2}$ converges.

## Main declarations

- `Papers.arxiv_2210_13384.summable_torusBracketSq_rpow_mul_inv_poincareSymbol_sq`: sharp
  1D-resonant diamond summability for $r < -\beta - 1/2$.

## Source correspondence

- `paper.tex` (`\label{lemma:biglemma}` and Section 3.3,
  lines 269–334, 377–380): sharp lattice refinement of
  `Papers.arxiv_2210_13384.inv_poincareSymbol_sharp_lt_of_isBetaDiophantineWith` yielding
  `Papers.arxiv_2210_13384.summable_torusBracketSq_rpow_mul_inv_poincareSymbol_sq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_13384

open UnitAddTorus

private def quadSignMap (b₁ b₂ : Bool) (p : ℕ × ℕ) : ℤ × ℤ :=
  (if b₁ then (p.1 : ℤ) else -(p.1 : ℤ), if b₂ then (p.2 : ℤ) else -(p.2 : ℤ))

private lemma quadSignMap_injective (b₁ b₂ : Bool) : Function.Injective (quadSignMap b₁ b₂) := by
  intro p q h
  dsimp only [quadSignMap] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  ext
  · cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_inj, Int.natCast_inj] at h1 <;>
      exact h1
  · cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_inj, Int.natCast_inj] at h2 <;>
      exact h2

private lemma summable_intProd_of_natProd {g : ℕ × ℕ → ℝ} (hg0 : ∀ p, 0 ≤ g p)
    (hg : Summable g) :
    Summable fun q : ℤ × ℤ ↦ g (q.1.natAbs, q.2.natAbs) := by
  let term : Bool → Bool → ℤ × ℤ → ℝ := fun b₁ b₂ q ↦
    if (if b₁ then 0 ≤ q.1 else q.1 < 0) ∧ (if b₂ then 0 ≤ q.2 else q.2 < 0) then
      g (q.1.natAbs, q.2.natAbs)
    else 0
  have hterm_nn (b₁ b₂ : Bool) (q : ℤ × ℤ) : 0 ≤ term b₁ b₂ q := by
    dsimp only [term]
    by_cases h : (if b₁ then 0 ≤ q.1 else q.1 < 0) ∧ (if b₂ then 0 ≤ q.2 else q.2 < 0)
    · simp [h, hg0]
    · simp [h]
  have hterm_sum (b₁ b₂ : Bool) : Summable (term b₁ b₂) := by
    refine (Function.Injective.summable_iff (quadSignMap_injective b₁ b₂) ?_).1 ?_
    · intro q hq
      dsimp only [term]
      by_cases hqcond : (if b₁ then 0 ≤ q.1 else q.1 < 0) ∧ (if b₂ then 0 ≤ q.2 else q.2 < 0)
      · exfalso
        apply hq
        refine ⟨(q.1.natAbs, q.2.natAbs), ?_⟩
        ext <;> dsimp only [quadSignMap]
        · cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hqcond ⊢
          · have hneg : q.1 ≤ 0 := hqcond.1.le
            omega
          · have hnn : 0 ≤ q.1 := hqcond.1
            omega
        · cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hqcond ⊢
          · have hneg : q.2 ≤ 0 := hqcond.2.le
            omega
          · have hnn : 0 ≤ q.2 := hqcond.2
            omega
      · simp [hqcond]
    · refine Summable.of_nonneg_of_le (fun p ↦ hterm_nn b₁ b₂ _) (fun p ↦ ?_) hg
      dsimp only [Function.comp_apply, term]
      have hnat : ((quadSignMap b₁ b₂ p).1.natAbs, (quadSignMap b₁ b₂ p).2.natAbs) = p := by
        ext <;> dsimp only [quadSignMap] <;> [cases b₁; cases b₂] <;> simp
      by_cases hp :
          (if b₁ then 0 ≤ (quadSignMap b₁ b₂ p).1 else (quadSignMap b₁ b₂ p).1 < 0) ∧
          (if b₂ then 0 ≤ (quadSignMap b₁ b₂ p).2 else (quadSignMap b₁ b₂ p).2 < 0)
      · simp [hp, hnat]
      · simp [hp, hg0]
  have hsum_all : Summable fun q : ℤ × ℤ ↦
      term true true q + term true false q + term false true q + term false false q :=
    (((hterm_sum true true).add (hterm_sum true false)).add (hterm_sum false true)).add
      (hterm_sum false false)
  refine Summable.of_nonneg_of_le (fun q ↦ hg0 _) (fun q ↦ ?_) hsum_all
  rcases le_or_gt 0 q.1 with h1 | h1 <;> rcases le_or_gt 0 q.2 with h2 | h2
  · have ht : g (q.1.natAbs, q.2.natAbs) = term true true q := by simp [term, h1, h2]
    linarith [hterm_nn true false q, hterm_nn false true q, hterm_nn false false q]
  · have ht : g (q.1.natAbs, q.2.natAbs) = term true false q := by simp [term, h1, h2]
    linarith [hterm_nn true true q, hterm_nn false true q, hterm_nn false false q]
  · have ht : g (q.1.natAbs, q.2.natAbs) = term false true q := by simp [term, h1, h2]
    linarith [hterm_nn true true q, hterm_nn true false q, hterm_nn false false q]
  · have ht : g (q.1.natAbs, q.2.natAbs) = term false false q := by simp [term, h1, h2]
    linarith [hterm_nn true true q, hterm_nn true false q, hterm_nn false true q]

private lemma summable_nat_diag_inv_sq_of_bound {lam C β r : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hD : IsBetaDiophantineWith C β (squareRotNumber lam)) (hr : r < -β - 1 / 2) :
    let g : ℕ × ℕ → ℝ := fun p ↦
      if 0 < p.1 ∧ 0 < p.2 then
        (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ r * |(poincareSymbol lam p.1 p.2)⁻¹| ^ 2
      else 0
    Summable g := by
  intro g
  have hβ : 0 ≤ β := hD.nonneg_beta
  have hr_neg : r < 0 := by linarith
  have hC : 0 < C := hD.pos
  set S : ℝ := Real.sqrt (1 - lam ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.2 (by nlinarith)
  have h1lt : 1 < S + lam := one_lt_sqrt_one_sub_sq_add h0 h1
  set m : ℝ := min lam S
  have hm_pos : 0 < m := lt_min h0 hS_pos
  set r₀ : ℝ := squareRotNumber lam
  have hr₀_pos : 0 < r₀ := squareRotNumber_pos h0 h1
  have hsum_inv_sq : Summable fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-2 : ℝ) := by
    have h := ((Real.summable_nat_rpow (p := (-2 : ℝ))).2 (by norm_num)).comp_injective
      Nat.succ_injective
    exact h.congr fun j ↦ by simp [Function.comp_apply, Nat.cast_succ]
  set T₂ : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ (-2 : ℝ)
  have hT₂_nonneg : 0 ≤ T₂ := tsum_nonneg fun _ ↦ by positivity
  set A₁ : ℝ := 2 ^ (-r) * m⁻¹ ^ 2 * (2 * C⁻¹ ^ 2)
  set A₂ : ℝ := 2 ^ (-r) * m⁻¹ ^ 2 * (2 * T₂)
  have hN_sum (N : ℕ) (hN : 2 ≤ N) :
      ∑ n₂ ∈ Finset.Ico 1 N,
          (1 + ((N - n₂ : ℕ) : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) ^ r *
            |(poincareSymbol lam (N - n₂ : ℕ) n₂)⁻¹| ^ 2 ≤
        A₁ * (N : ℝ) ^ (2 * r + 2 * β) + A₂ * (N : ℝ) ^ (2 * r - 2) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set x : ℝ := (N : ℝ) * r₀
    have hx_pos : 0 < x := mul_pos hN_pos hr₀_pos
    set k₀ : ℕ := Nat.floor x
    have hk₀_le : (k₀ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hx_lt : x < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hterm_le : ∀ n₂ ∈ Finset.Ico 1 N,
        (1 + ((N - n₂ : ℕ) : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) ^ r *
            |(poincareSymbol lam (N - n₂ : ℕ) n₂)⁻¹| ^ 2 ≤
          2 ^ (-r) * m⁻¹ ^ 2 * (N : ℝ) ^ (2 * r - 2) * |x - (n₂ : ℝ)|⁻¹ ^ 2 := by
      intro n₂ hn₂
      rw [Finset.mem_Ico] at hn₂
      set n₁ : ℕ := N - n₂
      have hn₁_pos : 0 < n₁ := by omega
      have hn₂_pos : 0 < n₂ := hn₂.1
      have hsumN : (n₁ : ℝ) + (n₂ : ℝ) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn₂.2.le
      have hbr_ge : (N : ℝ) ^ 2 / 2 ≤ 1 + (n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2 := by
        have hsq : (N : ℝ) ^ 2 ≤ 2 * ((n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) := by
          rw [← hsumN]
          nlinarith [sq_nonneg ((n₁ : ℝ) - (n₂ : ℝ))]
        linarith
      have hbr_rpow : (1 + (n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) ^ r ≤
          2 ^ (-r) * (N : ℝ) ^ (2 * r) := by
        refine (Real.rpow_le_rpow_of_nonpos (div_pos (sq_pos_of_pos hN_pos) zero_lt_two)
          hbr_ge hr_neg.le).trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg _) (by norm_num),
          ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN_pos.le,
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        have hnat2 : ((2 : ℕ) : ℝ) * r = 2 * r := by norm_num
        rw [hnat2]
        ring
      have hdiff_eq : |((n₁ : ℤ) : ℝ) * lam - ((n₂ : ℤ) : ℝ) * S| =
          (S + lam) * |x - (n₂ : ℝ)| := by
        have h1 : (n₁ : ℝ) * lam - (n₂ : ℝ) * S = (S + lam) * (x - (n₂ : ℝ)) := by
          dsimp only [x, r₀]
          rw [squareRotNumber_def]
          have hS_ne : S + lam ≠ 0 := by positivity
          have hn₁_eq : (n₁ : ℝ) = (N : ℝ) - (n₂ : ℝ) := by linarith
          rw [hn₁_eq]
          field_simp [hS_ne]
          ring
        simp only [Int.cast_natCast, h1, abs_mul, abs_of_pos (by positivity : 0 < S + lam)]
      have hdiff_ge : |x - (n₂ : ℝ)| ≤ |((n₁ : ℤ) : ℝ) * lam - ((n₂ : ℤ) : ℝ) * S| := by
        rw [hdiff_eq]
        exact le_mul_of_one_le_left (abs_nonneg _) h1lt.le
      have hplus_ge : m * (N : ℝ) ≤ |((n₁ : ℤ) : ℝ) * lam + ((n₂ : ℤ) : ℝ) * S| := by
        have h1 : m * (n₁ : ℝ) ≤ (n₁ : ℝ) * lam := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
        have h2 : m * (n₂ : ℝ) ≤ (n₂ : ℝ) * S := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
        have hsum_pos : 0 < (n₁ : ℝ) * lam + (n₂ : ℝ) * S := by positivity
        rw [Int.cast_natCast, Int.cast_natCast, abs_of_pos hsum_pos, ← hsumN]
        linarith
      have hx_ne : |x - (n₂ : ℝ)| ≠ 0 := by
        intro h
        let q₀ : ℚ := (n₂ : ℚ) / (N : ℚ)
        have hxq : r₀ = (q₀ : ℝ) := by
          have hq₀ : (q₀ : ℝ) = (n₂ : ℝ) / (N : ℝ) := by dsimp only [q₀]; push_cast; rfl
          have : x = (n₂ : ℝ) := sub_eq_zero.1 (abs_eq_zero.1 h)
          dsimp only [x] at this
          rw [hq₀]
          exact ((div_eq_iff hN_pos.ne').2 (by linarith)).symm
        exact hD.irrational.ne_rat q₀ hxq
      have hx_pos' : 0 < |x - (n₂ : ℝ)| := lt_of_le_of_ne (abs_nonneg _) hx_ne.symm
      have hsym_eq : |poincareSymbol lam (n₁ : ℤ) (n₂ : ℤ)| =
          |((n₁ : ℤ) : ℝ) * lam - ((n₂ : ℤ) : ℝ) * S| *
            |((n₁ : ℤ) : ℝ) * lam + ((n₂ : ℤ) : ℝ) * S| := by
        rw [poincareSymbol_factor h0.le h1.le, abs_mul]
        dsimp only [S]
        simp only [Int.cast_natCast, Nat.abs_cast]
      have hinv_le : |(poincareSymbol lam (n₁ : ℤ) (n₂ : ℤ))⁻¹| ≤
          m⁻¹ * (N : ℝ)⁻¹ * |x - (n₂ : ℝ)|⁻¹ := by
        rw [abs_inv, hsym_eq, mul_inv]
        have h1' : |((n₁ : ℤ) : ℝ) * lam - ((n₂ : ℤ) : ℝ) * S|⁻¹ ≤ |x - (n₂ : ℝ)|⁻¹ :=
          (inv_le_inv₀ (lt_of_lt_of_le hx_pos' hdiff_ge) hx_pos').2 hdiff_ge
        have h2' : |((n₁ : ℤ) : ℝ) * lam + ((n₂ : ℤ) : ℝ) * S|⁻¹ ≤ (m * (N : ℝ))⁻¹ :=
          (inv_le_inv₀ (lt_of_lt_of_le (mul_pos hm_pos hN_pos) hplus_ge)
            (mul_pos hm_pos hN_pos)).2 hplus_ge
        calc |((n₁ : ℤ) : ℝ) * lam - ((n₂ : ℤ) : ℝ) * S|⁻¹ *
              |((n₁ : ℤ) : ℝ) * lam + ((n₂ : ℤ) : ℝ) * S|⁻¹
            ≤ |x - (n₂ : ℝ)|⁻¹ * (m * (N : ℝ))⁻¹ :=
              mul_le_mul h1' h2' (by positivity) (by positivity)
          _ = m⁻¹ * (N : ℝ)⁻¹ * |x - (n₂ : ℝ)|⁻¹ := by rw [mul_inv]; ring
      have hinv_sq : |(poincareSymbol lam (n₁ : ℤ) (n₂ : ℤ))⁻¹| ^ 2 ≤
          m⁻¹ ^ 2 * (N : ℝ) ^ (-2 : ℝ) * |x - (n₂ : ℝ)|⁻¹ ^ 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hinv_le 2
        refine hsq.trans_eq ?_
        rw [mul_pow, mul_pow, show ((N : ℝ)⁻¹) ^ (2 : ℕ) = (N : ℝ) ^ (-2 : ℝ) by
          rw [Real.rpow_neg hN_pos.le, Real.rpow_two, inv_pow]]
      calc (1 + (n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) ^ r * |(poincareSymbol lam (n₁ : ℤ) (n₂ : ℤ))⁻¹| ^ 2
          ≤ (2 ^ (-r) * (N : ℝ) ^ (2 * r)) *
              (m⁻¹ ^ 2 * (N : ℝ) ^ (-2 : ℝ) * |x - (n₂ : ℝ)|⁻¹ ^ 2) :=
            mul_le_mul hbr_rpow hinv_sq (sq_nonneg _) (by positivity)
        _ = 2 ^ (-r) * m⁻¹ ^ 2 * ((N : ℝ) ^ (2 * r) * (N : ℝ) ^ (-2 : ℝ)) *
              |x - (n₂ : ℝ)|⁻¹ ^ 2 := by ring
        _ = 2 ^ (-r) * m⁻¹ ^ 2 * (N : ℝ) ^ (2 * r - 2) * |x - (n₂ : ℝ)|⁻¹ ^ 2 := by
            rw [← Real.rpow_add hN_pos, ← sub_eq_add_neg]
    have hnear_bound : ∀ p : ℤ, |x - (p : ℝ)|⁻¹ ^ 2 ≤ C⁻¹ ^ 2 * (N : ℝ) ^ (2 + 2 * β) := by
      intro p
      have hlow := hD.2.2 p N (by omega)
      have hmul : C / (N : ℝ) ^ (1 + β) ≤ |x - (p : ℝ)| := by
        have hx_eq : |r₀ - (p : ℝ) / (N : ℝ)| * (N : ℝ) = |x - (p : ℝ)| := by
          calc |r₀ - (p : ℝ) / (N : ℝ)| * (N : ℝ)
              = |r₀ - (p : ℝ) / (N : ℝ)| * |(N : ℝ)| := by rw [abs_of_pos hN_pos]
            _ = |(r₀ - (p : ℝ) / (N : ℝ)) * (N : ℝ)| := (abs_mul _ _).symm
            _ = |x - (p : ℝ)| := by
                dsimp only [x]
                congr 1
                field_simp [hN_pos.ne']
        rw [← hx_eq]
        have hpow : (N : ℝ) ^ (2 + β) = (N : ℝ) ^ (1 + β) * (N : ℝ) := by
          rw [show (2 + β : ℝ) = (1 + β) + 1 by ring, Real.rpow_add_one hN_pos.ne']
        calc C / (N : ℝ) ^ (1 + β)
            = C / (N : ℝ) ^ (2 + β) * (N : ℝ) := by rw [hpow]; field_simp [hN_pos.ne']
          _ ≤ |r₀ - (p : ℝ) / (N : ℝ)| * (N : ℝ) := mul_le_mul_of_nonneg_right hlow hN_pos.le
      have hpos_lhs : 0 < C / (N : ℝ) ^ (1 + β) := by positivity
      have hpow_pos : 0 < (N : ℝ) ^ (1 + β) := Real.rpow_pos_of_pos hN_pos _
      have hinv : |x - (p : ℝ)|⁻¹ ≤ (N : ℝ) ^ (1 + β) / C := by
        rw [inv_eq_one_div, div_le_div_iff₀ (lt_of_lt_of_le hpos_lhs hmul) hC]
        linarith [(div_le_iff₀ hpow_pos).1 hmul]
      have hsq := pow_le_pow_left₀ (by positivity) hinv 2
      refine hsq.trans_eq ?_
      rw [div_pow, ← Real.rpow_two ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le,
        show (1 + β) * (2 : ℝ) = 2 + 2 * β by ring, div_eq_mul_inv, inv_pow]
      ring
    have hsum_x :
        ∑ n₂ ∈ Finset.Ico 1 N, |x - (n₂ : ℝ)|⁻¹ ^ 2 ≤
          2 * C⁻¹ ^ 2 * (N : ℝ) ^ (2 + 2 * β) + 2 * T₂ := by
      let fNear : ℕ → ℝ := fun n₂ ↦
        if n₂ = k₀ ∨ n₂ = k₀ + 1 then C⁻¹ ^ 2 * (N : ℝ) ^ (2 + 2 * β) else 0
      let fLeft : ℕ → ℝ := fun n₂ ↦
        if n₂ < k₀ then (((k₀ - n₂ : ℕ) : ℝ)) ^ (-2 : ℝ) else 0
      let fRight : ℕ → ℝ := fun n₂ ↦
        if k₀ + 1 < n₂ then (((n₂ - (k₀ + 1) : ℕ) : ℝ)) ^ (-2 : ℝ) else 0
      have hpt : ∀ n₂ ∈ Finset.Ico 1 N,
          |x - (n₂ : ℝ)|⁻¹ ^ 2 ≤ fNear n₂ + fLeft n₂ + fRight n₂ := by
        intro n₂ _
        by_cases hkn : n₂ = k₀ ∨ n₂ = k₀ + 1
        · have hfN : fNear n₂ = C⁻¹ ^ 2 * (N : ℝ) ^ (2 + 2 * β) := by simp [fNear, hkn]
          have h1 : 0 ≤ fLeft n₂ := by dsimp only [fLeft]; split_ifs <;> positivity
          have h2 : 0 ≤ fRight n₂ := by dsimp only [fRight]; split_ifs <;> positivity
          have hnb := hnear_bound (n₂ : ℤ)
          rw [Int.cast_natCast] at hnb
          linarith
        · have hne0 : n₂ ≠ k₀ := fun h ↦ hkn (Or.inl h)
          have hne1 : n₂ ≠ k₀ + 1 := fun h ↦ hkn (Or.inr h)
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · have hfL : fLeft n₂ = (((k₀ - n₂ : ℕ) : ℝ)) ^ (-2 : ℝ) := by simp [fLeft, hlt]
            have hdist : ((k₀ - n₂ : ℕ) : ℝ) ≤ |x - (n₂ : ℝ)| := by
              have hk_sub : ((k₀ - n₂ : ℕ) : ℝ) = (k₀ : ℝ) - (n₂ : ℝ) := by
                exact_mod_cast Nat.cast_sub hlt.le
              rw [hk_sub]
              exact le_trans (by linarith) (le_abs_self _)
            have hpos_j : (0 : ℝ) < ((k₀ - n₂ : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < k₀ - n₂)
            have hinv : |x - (n₂ : ℝ)|⁻¹ ≤ (((k₀ - n₂ : ℕ) : ℝ))⁻¹ :=
              (inv_le_inv₀ (lt_of_lt_of_le hpos_j hdist) hpos_j).2 hdist
            have hsq : |x - (n₂ : ℝ)|⁻¹ ^ 2 ≤ fLeft n₂ := by
              rw [hfL, Real.rpow_neg hpos_j.le, Real.rpow_two, ← inv_pow]
              exact pow_le_pow_left₀ (by positivity) hinv 2
            have h1 : 0 ≤ fNear n₂ := by simp only [fNear, hkn, ↓reduceIte, le_refl]
            have h2 : 0 ≤ fRight n₂ := by dsimp only [fRight]; split_ifs <;> positivity
            linarith
          · have hgt1 : k₀ + 1 < n₂ := by omega
            have hfR : fRight n₂ = (((n₂ - (k₀ + 1) : ℕ) : ℝ)) ^ (-2 : ℝ) := by
              simp [fRight, hgt1]
            have hdist : ((n₂ - (k₀ + 1) : ℕ) : ℝ) ≤ |x - (n₂ : ℝ)| := by
              have hk_sub : ((n₂ - (k₀ + 1) : ℕ) : ℝ) = (n₂ : ℝ) - ((k₀ : ℝ) + 1) := by
                rw [Nat.cast_sub hgt1.le]; push_cast; ring
              rw [hk_sub]
              exact le_trans (by linarith) (neg_le_abs _)
            have hpos_j : (0 : ℝ) < ((n₂ - (k₀ + 1) : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < n₂ - (k₀ + 1))
            have hinv : |x - (n₂ : ℝ)|⁻¹ ≤ (((n₂ - (k₀ + 1) : ℕ) : ℝ))⁻¹ :=
              (inv_le_inv₀ (lt_of_lt_of_le hpos_j hdist) hpos_j).2 hdist
            have hsq : |x - (n₂ : ℝ)|⁻¹ ^ 2 ≤ fRight n₂ := by
              rw [hfR, Real.rpow_neg hpos_j.le, Real.rpow_two, ← inv_pow]
              exact pow_le_pow_left₀ (by positivity) hinv 2
            have h1 : 0 ≤ fNear n₂ := by simp only [fNear, hkn, ↓reduceIte, le_refl]
            have h2 : 0 ≤ fLeft n₂ := by dsimp only [fLeft]; split_ifs <;> positivity
            linarith
      have hsNear : ∑ n₂ ∈ Finset.Ico 1 N, fNear n₂ ≤ 2 * C⁻¹ ^ 2 * (N : ℝ) ^ (2 + 2 * β) := by
        have hsub : (Finset.Ico 1 N).filter (fun n₂ ↦ n₂ = k₀ ∨ n₂ = k₀ + 1) ⊆ {k₀, k₀ + 1} := by
          intro n₂ hn₂
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert,
            Finset.mem_singleton] at hn₂ ⊢
          exact hn₂.2
        have hcard : ((Finset.Ico 1 N).filter (fun n₂ ↦ n₂ = k₀ ∨ n₂ = k₀ + 1)).card ≤ 2 :=
          (Finset.card_le_card hsub).trans Finset.card_le_two
        calc ∑ n₂ ∈ Finset.Ico 1 N, fNear n₂
            = ∑ _n₂ ∈ (Finset.Ico 1 N).filter (fun n₂ ↦ n₂ = k₀ ∨ n₂ = k₀ + 1),
                C⁻¹ ^ 2 * (N : ℝ) ^ (2 + 2 * β) := by
                dsimp only [fNear]; rw [← Finset.sum_filter]
          _ = (((Finset.Ico 1 N).filter (fun n₂ ↦ n₂ = k₀ ∨ n₂ = k₀ + 1)).card : ℝ) *
                (C⁻¹ ^ 2 * (N : ℝ) ^ (2 + 2 * β)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (C⁻¹ ^ 2 * (N : ℝ) ^ (2 + 2 * β)) := by
                gcongr
                exact_mod_cast hcard
          _ = 2 * C⁻¹ ^ 2 * (N : ℝ) ^ (2 + 2 * β) := by ring
      have hsLeft : ∑ n₂ ∈ Finset.Ico 1 N, fLeft n₂ ≤ T₂ := by
        let sL : Finset ℕ := (Finset.Ico 1 N).filter (fun n₂ ↦ n₂ < k₀)
        have hsum_eq : ∑ n₂ ∈ Finset.Ico 1 N, fLeft n₂ =
            ∑ n₂ ∈ sL, ((k₀ - 1 - n₂ : ℕ) + 1 : ℝ) ^ (-2 : ℝ) := by
          dsimp only [fLeft]; rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun n₂ hn₂ ↦ ?_
          rw [Finset.mem_filter] at hn₂
          congr 1
          have hsub : k₀ - n₂ = k₀ - 1 - n₂ + 1 := by omega
          rw [hsub, Nat.cast_add, Nat.cast_one]
        rw [hsum_eq]
        have hinj : ∀ a ∈ sL, ∀ b ∈ sL, k₀ - 1 - a = k₀ - 1 - b → a = b := by
          intro a ha b hb h
          rw [Finset.mem_filter] at ha hb
          omega
        calc ∑ n₂ ∈ sL, ((k₀ - 1 - n₂ : ℕ) + 1 : ℝ) ^ (-2 : ℝ)
            = ∑ j ∈ sL.image (fun n₂ ↦ k₀ - 1 - n₂), ((j : ℝ) + 1) ^ (-2 : ℝ) := by
                rw [Finset.sum_image hinj]
          _ ≤ T₂ := hsum_inv_sq.sum_le_tsum _ (fun _ _ ↦ by positivity)
      have hsRight : ∑ n₂ ∈ Finset.Ico 1 N, fRight n₂ ≤ T₂ := by
        let sR : Finset ℕ := (Finset.Ico 1 N).filter (fun n₂ ↦ k₀ + 1 < n₂)
        have hsum_eq : ∑ n₂ ∈ Finset.Ico 1 N, fRight n₂ =
            ∑ n₂ ∈ sR, ((n₂ - (k₀ + 2) : ℕ) + 1 : ℝ) ^ (-2 : ℝ) := by
          dsimp only [fRight]; rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun n₂ hn₂ ↦ ?_
          rw [Finset.mem_filter] at hn₂
          congr 1
          have hsub : n₂ - (k₀ + 1) = n₂ - (k₀ + 2) + 1 := by omega
          rw [hsub, Nat.cast_add, Nat.cast_one]
        rw [hsum_eq]
        have hinj : ∀ a ∈ sR, ∀ b ∈ sR, a - (k₀ + 2) = b - (k₀ + 2) → a = b := by
          intro a ha b hb h
          rw [Finset.mem_filter] at ha hb
          omega
        calc ∑ n₂ ∈ sR, ((n₂ - (k₀ + 2) : ℕ) + 1 : ℝ) ^ (-2 : ℝ)
            = ∑ j ∈ sR.image (fun n₂ ↦ n₂ - (k₀ + 2)), ((j : ℝ) + 1) ^ (-2 : ℝ) := by
                rw [Finset.sum_image hinj]
          _ ≤ T₂ := hsum_inv_sq.sum_le_tsum _ (fun _ _ ↦ by positivity)
      calc ∑ n₂ ∈ Finset.Ico 1 N, |x - (n₂ : ℝ)|⁻¹ ^ 2
          ≤ ∑ n₂ ∈ Finset.Ico 1 N, (fNear n₂ + fLeft n₂ + fRight n₂) :=
            Finset.sum_le_sum hpt
        _ = (∑ n₂ ∈ Finset.Ico 1 N, fNear n₂) + (∑ n₂ ∈ Finset.Ico 1 N, fLeft n₂) +
              (∑ n₂ ∈ Finset.Ico 1 N, fRight n₂) := by
            simp only [Finset.sum_add_distrib]
        _ ≤ 2 * C⁻¹ ^ 2 * (N : ℝ) ^ (2 + 2 * β) + T₂ + T₂ := by linarith
        _ = 2 * C⁻¹ ^ 2 * (N : ℝ) ^ (2 + 2 * β) + 2 * T₂ := by ring
    calc ∑ n₂ ∈ Finset.Ico 1 N,
          (1 + ((N - n₂ : ℕ) : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) ^ r *
            |(poincareSymbol lam (N - n₂ : ℕ) n₂)⁻¹| ^ 2
        ≤ ∑ n₂ ∈ Finset.Ico 1 N,
            (2 ^ (-r) * m⁻¹ ^ 2 * (N : ℝ) ^ (2 * r - 2)) * |x - (n₂ : ℝ)|⁻¹ ^ 2 :=
          Finset.sum_le_sum hterm_le
      _ = (2 ^ (-r) * m⁻¹ ^ 2 * (N : ℝ) ^ (2 * r - 2)) *
            ∑ n₂ ∈ Finset.Ico 1 N, |x - (n₂ : ℝ)|⁻¹ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 ^ (-r) * m⁻¹ ^ 2 * (N : ℝ) ^ (2 * r - 2)) *
            (2 * C⁻¹ ^ 2 * (N : ℝ) ^ (2 + 2 * β) + 2 * T₂) :=
          mul_le_mul_of_nonneg_left hsum_x (by positivity)
      _ = A₁ * ((N : ℝ) ^ (2 * r - 2) * (N : ℝ) ^ (2 + 2 * β)) +
            A₂ * (N : ℝ) ^ (2 * r - 2) := by
          dsimp only [A₁, A₂]; ring
      _ = A₁ * (N : ℝ) ^ (2 * r + 2 * β) + A₂ * (N : ℝ) ^ (2 * r - 2) := by
          rw [← Real.rpow_add hN_pos, show (2 * r - 2) + (2 + 2 * β) = 2 * r + 2 * β by ring]
  have hsum_N1 : Summable fun N : ℕ ↦ A₁ * (N : ℝ) ^ (2 * r + 2 * β) :=
    ((Real.summable_nat_rpow (p := 2 * r + 2 * β)).2 (by linarith)).mul_left A₁
  have hsum_N2 : Summable fun N : ℕ ↦ A₂ * (N : ℝ) ^ (2 * r - 2) :=
    ((Real.summable_nat_rpow (p := 2 * r - 2)).2 (by linarith)).mul_left A₂
  have hsum_N : Summable fun N : ℕ ↦ A₁ * (N : ℝ) ^ (2 * r + 2 * β) + A₂ * (N : ℝ) ^ (2 * r - 2) :=
    hsum_N1.add hsum_N2
  refine summable_of_sum_le
    (c := ∑' N : ℕ, (A₁ * (N : ℝ) ^ (2 * r + 2 * β) + A₂ * (N : ℝ) ^ (2 * r - 2)))
    (fun p ↦ by dsimp only [g]; split_ifs <;> positivity) fun S ↦ ?_
  let M : ℕ := S.sup (fun p : ℕ × ℕ ↦ p.1 + p.2) + 1
  let box : Finset (Σ _ : ℕ, ℕ) := (Finset.Ico 2 (M + 1)).sigma (fun N ↦ Finset.Ico 1 N)
  let S' : Finset (ℕ × ℕ) := S.filter (fun p ↦ 0 < p.1 ∧ 0 < p.2)
  have hS_eq : ∑ p ∈ S, g p = ∑ p ∈ S', g p := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ 0 < p.1 ∧ 0 < p.2)]
    have hzero : ∑ p ∈ S.filter (fun p ↦ ¬ (0 < p.1 ∧ 0 < p.2)), g p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [Finset.mem_filter] at hp
        simp [g, hp.2]
    rw [hzero, add_zero]
  have hS'_sub : S' ⊆ box.image (fun q : Σ _ : ℕ, ℕ ↦ (q.1 - q.2, q.2)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_image]
    have hsup : p.1 + p.2 ≤ S.sup (fun p : ℕ × ℕ ↦ p.1 + p.2) :=
      Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 + p.2) hp.1
    have hleM : p.1 + p.2 ≤ M := Nat.le_succ_of_le hsup
    refine ⟨⟨p.1 + p.2, p.2⟩, ?_, ?_⟩
    · simp only [box, Finset.mem_sigma, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, ⟨hp.2.2, by omega⟩⟩
    · ext <;> [simp; rfl]
  have hinj : ∀ a ∈ box, ∀ b ∈ box,
      ((a.1 - a.2, a.2) : ℕ × ℕ) = (b.1 - b.2, b.2) → a = b := by
    intro a ha b hb h
    simp only [box, Finset.mem_sigma, Finset.mem_Ico] at ha hb
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    dsimp only at h1 h2 ha hb
    have ha2 : a2 < a1 := ha.2.2
    have hb2 : b2 < b1 := hb.2.2
    have heq1 : a1 = b1 := by omega
    subst heq1
    subst h2
    rfl
  calc ∑ p ∈ S, g p
      = ∑ p ∈ S', g p := hS_eq
    _ ≤ ∑ p ∈ box.image (fun q : Σ _ : ℕ, ℕ ↦ (q.1 - q.2, q.2)), g p :=
        Finset.sum_le_sum_of_subset_of_nonneg hS'_sub fun _ _ _ ↦ by
          dsimp only [g]; split_ifs <;> positivity
    _ = ∑ q ∈ box, g (q.1 - q.2, q.2) := Finset.sum_image hinj
    _ = ∑ N ∈ Finset.Ico 2 (M + 1), ∑ n₂ ∈ Finset.Ico 1 N, g (N - n₂, n₂) :=
        Finset.sum_sigma (Finset.Ico 2 (M + 1)) (fun N ↦ Finset.Ico 1 N)
          (fun q ↦ g (q.1 - q.2, q.2))
    _ ≤ ∑ N ∈ Finset.Ico 2 (M + 1),
          (A₁ * (N : ℝ) ^ (2 * r + 2 * β) + A₂ * (N : ℝ) ^ (2 * r - 2)) := by
        refine Finset.sum_le_sum fun N hN ↦ ?_
        rw [Finset.mem_Ico] at hN
        calc ∑ n₂ ∈ Finset.Ico 1 N, g (N - n₂, n₂)
            = ∑ n₂ ∈ Finset.Ico 1 N,
                (1 + ((N - n₂ : ℕ) : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) ^ r *
                  |(poincareSymbol lam (N - n₂ : ℕ) n₂)⁻¹| ^ 2 := by
              refine Finset.sum_congr rfl fun n₂ hn₂ ↦ ?_
              rw [Finset.mem_Ico] at hn₂
              have hpos : 0 < N - n₂ ∧ 0 < n₂ := ⟨by omega, hn₂.1⟩
              simp [g, hpos]
          _ ≤ A₁ * (N : ℝ) ^ (2 * r + 2 * β) + A₂ * (N : ℝ) ^ (2 * r - 2) := hN_sum N hN.1
    _ ≤ ∑' N : ℕ, (A₁ * (N : ℝ) ^ (2 * r + 2 * β) + A₂ * (N : ℝ) ^ (2 * r - 2)) :=
        hsum_N.sum_le_tsum _ (fun _ _ ↦ by positivity)

/-- **Sharp 1D-resonant diamond summability**: whenever `0 < lam < 1`, `squareRotNumber lam` is
$\beta$-Diophantine, and `r < -β - 1 / 2`, the weighted reciprocal Poincaré symbol squared
`torusBracketSq k ^ r * |(poincareSymbol lam (k 0) (k 1))⁻¹| ^ 2` is summable over all
`k : Fin 2 → ℤ`. -/
theorem summable_torusBracketSq_rpow_mul_inv_poincareSymbol_sq {lam β r : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    (hr : r < -β - 1 / 2) :
    Summable fun k : Fin 2 → ℤ ↦
      UnitAddTorus.torusBracketSq k ^ r * |(poincareSymbol lam (k 0) (k 1))⁻¹| ^ 2 := by
  obtain ⟨C, hDC⟩ := hD
  have hβ : 0 ≤ β := hDC.nonneg_beta
  have hr_neg : r < 0 := by linarith
  let gDiag : ℕ × ℕ → ℝ := fun p ↦
    if 0 < p.1 ∧ 0 < p.2 then
      (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ r * |(poincareSymbol lam p.1 p.2)⁻¹| ^ 2
    else 0
  let gAx1 : ℕ × ℕ → ℝ := fun p ↦
    if 0 < p.1 ∧ p.2 = 0 then
      (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ r * |(poincareSymbol lam p.1 p.2)⁻¹| ^ 2
    else 0
  let gAx2 : ℕ × ℕ → ℝ := fun p ↦
    if p.1 = 0 ∧ 0 < p.2 then
      (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ r * |(poincareSymbol lam p.1 p.2)⁻¹| ^ 2
    else 0
  have hsum_diag : Summable gDiag := summable_nat_diag_inv_sq_of_bound h0 h1 hDC hr
  have hsum_ax1 : Summable gAx1 := by
    have hinj : Function.Injective (fun n : ℕ ↦ (n, (0 : ℕ))) := fun _ _ h ↦ (Prod.ext_iff.1 h).1
    refine (Function.Injective.summable_iff hinj ?_).1 ?_
    · intro p hp
      dsimp only [gAx1]
      split_ifs with hcond
      · exfalso
        exact hp ⟨p.1, by ext <;> [rfl; exact hcond.2.symm]⟩
      · rfl
    · have h1d : Summable fun n : ℕ ↦ (lam ^ 2)⁻¹ ^ 2 * (n : ℝ) ^ (2 * r - 4) :=
        ((Real.summable_nat_rpow (p := 2 * r - 4)).2 (by linarith)).mul_left ((lam ^ 2)⁻¹ ^ 2)
      refine Summable.of_nonneg_of_le
        (fun n ↦ by dsimp only [Function.comp_apply, gAx1]; split_ifs <;> positivity)
        (fun n ↦ ?_) h1d
      dsimp only [Function.comp_apply, gAx1]
      split_ifs with hn
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn.1
        have hbr : (1 + (n : ℝ) ^ 2 + ((0 : ℕ) : ℝ) ^ 2) ^ r ≤ (n : ℝ) ^ (2 * r) := by
          have hge : (n : ℝ) ^ 2 ≤ 1 + (n : ℝ) ^ 2 + ((0 : ℕ) : ℝ) ^ 2 := by
            linarith [sq_nonneg ((0 : ℕ) : ℝ)]
          exact (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hn_pos) hge hr_neg.le).trans_eq <| by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]
        have hsym : |(poincareSymbol lam (n : ℤ) (0 : ℤ))⁻¹| ^ 2 =
            (lam ^ 2)⁻¹ ^ 2 * (n : ℝ) ^ (-4 : ℝ) := by
          have hn4 : ((n : ℝ) ^ 2)⁻¹ ^ 2 = (n : ℝ) ^ (-4 : ℝ) := by
            rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
              Real.rpow_natCast, ← inv_pow]
            ring
          rw [poincareSymbol_zero_right, abs_inv, abs_of_nonneg (by positivity), mul_inv,
            mul_pow, Int.cast_natCast, hn4]
        have hmul : (n : ℝ) ^ (2 * r) * (n : ℝ) ^ (-4 : ℝ) = (n : ℝ) ^ (2 * r - 4) := by
          rw [← Real.rpow_add hn_pos, ← sub_eq_add_neg]
        calc (1 + (n : ℝ) ^ 2 + ((0 : ℕ) : ℝ) ^ 2) ^ r *
              |(poincareSymbol lam (n : ℤ) ((0 : ℕ) : ℤ))⁻¹| ^ 2
            = (1 + (n : ℝ) ^ 2 + ((0 : ℕ) : ℝ) ^ 2) ^ r *
                |(poincareSymbol lam (n : ℤ) 0)⁻¹| ^ 2 := by simp
          _ ≤ (n : ℝ) ^ (2 * r) * ((lam ^ 2)⁻¹ ^ 2 * (n : ℝ) ^ (-4 : ℝ)) := by
              rw [hsym]
              exact mul_le_mul_of_nonneg_right hbr (by positivity)
          _ = (lam ^ 2)⁻¹ ^ 2 * (n : ℝ) ^ (2 * r - 4) := by rw [← hmul]; ring
      · positivity
  have hsum_ax2 : Summable gAx2 := by
    have hinj : Function.Injective (fun n : ℕ ↦ ((0 : ℕ), n)) := fun _ _ h ↦ (Prod.ext_iff.1 h).2
    refine (Function.Injective.summable_iff hinj ?_).1 ?_
    · intro p hp
      dsimp only [gAx2]
      split_ifs with hcond
      · exfalso
        exact hp ⟨p.2, by ext <;> [exact hcond.1.symm; rfl]⟩
      · rfl
    · have h1d : Summable fun n : ℕ ↦ (1 - lam ^ 2)⁻¹ ^ 2 * (n : ℝ) ^ (2 * r - 4) :=
        ((Real.summable_nat_rpow (p := 2 * r - 4)).2 (by linarith)).mul_left ((1 - lam ^ 2)⁻¹ ^ 2)
      refine Summable.of_nonneg_of_le
        (fun n ↦ by dsimp only [Function.comp_apply, gAx2]; split_ifs <;> positivity)
        (fun n ↦ ?_) h1d
      dsimp only [Function.comp_apply, gAx2]
      split_ifs with hn
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn.2
        have h1lam : 0 < 1 - lam ^ 2 := by nlinarith
        have hbr : (1 + ((0 : ℕ) : ℝ) ^ 2 + (n : ℝ) ^ 2) ^ r ≤ (n : ℝ) ^ (2 * r) := by
          have hge : (n : ℝ) ^ 2 ≤ 1 + ((0 : ℕ) : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
            linarith [sq_nonneg ((0 : ℕ) : ℝ)]
          exact (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hn_pos) hge hr_neg.le).trans_eq <| by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]
        have hsym : |(poincareSymbol lam (0 : ℤ) (n : ℤ))⁻¹| ^ 2 =
            (1 - lam ^ 2)⁻¹ ^ 2 * (n : ℝ) ^ (-4 : ℝ) := by
          have hn4 : ((n : ℝ) ^ 2)⁻¹ ^ 2 = (n : ℝ) ^ (-4 : ℝ) := by
            rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
              Real.rpow_natCast, ← inv_pow]
            ring
          rw [poincareSymbol_zero_left, inv_neg, abs_neg, abs_inv,
            abs_of_nonneg (mul_nonneg h1lam.le (sq_nonneg _)), mul_inv, mul_pow,
            Int.cast_natCast, hn4]
        have hmul : (n : ℝ) ^ (2 * r) * (n : ℝ) ^ (-4 : ℝ) = (n : ℝ) ^ (2 * r - 4) := by
          rw [← Real.rpow_add hn_pos, ← sub_eq_add_neg]
        calc (1 + ((0 : ℕ) : ℝ) ^ 2 + (n : ℝ) ^ 2) ^ r *
              |(poincareSymbol lam ((0 : ℕ) : ℤ) (n : ℤ))⁻¹| ^ 2
            = (1 + ((0 : ℕ) : ℝ) ^ 2 + (n : ℝ) ^ 2) ^ r *
                |(poincareSymbol lam 0 (n : ℤ))⁻¹| ^ 2 := by simp
          _ ≤ (n : ℝ) ^ (2 * r) * ((1 - lam ^ 2)⁻¹ ^ 2 * (n : ℝ) ^ (-4 : ℝ)) := by
              rw [hsym]
              exact mul_le_mul_of_nonneg_right hbr (by positivity)
          _ = (1 - lam ^ 2)⁻¹ ^ 2 * (n : ℝ) ^ (2 * r - 4) := by rw [← hmul]; ring
      · positivity
  let gAll : ℕ × ℕ → ℝ := fun p ↦
    (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ r * |(poincareSymbol lam p.1 p.2)⁻¹| ^ 2
  have hsum_nat : Summable gAll := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
      ((hsum_diag.add hsum_ax1).add hsum_ax2)
    rcases Nat.eq_zero_or_pos p.1 with h1' | h1' <;>
      rcases Nat.eq_zero_or_pos p.2 with h2' | h2'
    · have hp0 : (p.1 : ℤ) = 0 ∧ (p.2 : ℤ) = 0 := ⟨by simp [h1'], by simp [h2']⟩
      have hz : gAll p = 0 := by simp [gAll, hp0.1, hp0.2, poincareSymbol_zero_right]
      rw [hz]
      have hnn1 : 0 ≤ gDiag p := by dsimp [gDiag]; split_ifs <;> positivity
      have hnn2 : 0 ≤ gAx1 p := by dsimp [gAx1]; split_ifs <;> positivity
      have hnn3 : 0 ≤ gAx2 p := by dsimp [gAx2]; split_ifs <;> positivity
      linarith
    · have hax : gAll p = gAx2 p := by simp [gAll, gAx2, h1', h2']
      rw [hax]
      have hnn1 : 0 ≤ gDiag p := by dsimp [gDiag]; split_ifs <;> positivity
      have hnn2 : 0 ≤ gAx1 p := by dsimp [gAx1]; split_ifs <;> positivity
      linarith
    · have hax : gAll p = gAx1 p := by simp [gAll, gAx1, h1', h2']
      rw [hax]
      have hnn1 : 0 ≤ gDiag p := by dsimp [gDiag]; split_ifs <;> positivity
      have hnn3 : 0 ≤ gAx2 p := by dsimp [gAx2]; split_ifs <;> positivity
      linarith
    · have hd : gAll p = gDiag p := by simp [gAll, gDiag, h1', h2']
      rw [hd]
      have hnn2 : 0 ≤ gAx1 p := by dsimp [gAx1]; split_ifs <;> positivity
      have hnn3 : 0 ≤ gAx2 p := by dsimp [gAx2]; split_ifs <;> positivity
      linarith
  have hsum_int := summable_intProd_of_natProd (fun _ ↦ by positivity) hsum_nat
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun k ↦ (k 0, k 1)
      invFun := fun q ↦ ![q.1, q.2]
      left_inv := fun k ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun q ↦ by ext <;> rfl }
  refine (e.symm.summable_iff).1 ?_
  refine hsum_int.congr fun q ↦ ?_
  dsimp only [Function.comp_apply, gAll]
  have hq1_sq : (q.1.natAbs : ℝ) ^ 2 = (q.1 : ℝ) ^ 2 := by
    have hz : ((q.1.natAbs : ℤ) : ℝ) ^ 2 = (q.1 : ℝ) ^ 2 := by exact_mod_cast Int.natAbs_sq q.1
    simpa only [Int.cast_natCast] using hz
  have hq2_sq : (q.2.natAbs : ℝ) ^ 2 = (q.2 : ℝ) ^ 2 := by
    have hz : ((q.2.natAbs : ℤ) : ℝ) ^ 2 = (q.2 : ℝ) ^ 2 := by exact_mod_cast Int.natAbs_sq q.2
    simpa only [Int.cast_natCast] using hz
  have hsym_abs : poincareSymbol lam (q.1.natAbs : ℤ) (q.2.natAbs : ℤ) =
      poincareSymbol lam q.1 q.2 := by
    rw [poincareSymbol_def, poincareSymbol_def, Int.cast_natCast, Int.cast_natCast, hq1_sq, hq2_sq]
  have hbr_eq : UnitAddTorus.torusBracketSq (e.symm q) =
      1 + (q.1.natAbs : ℝ) ^ 2 + (q.2.natAbs : ℝ) ^ 2 := by
    rw [UnitAddTorus.torusBracketSq_apply, Fin.sum_univ_two]
    simp only [e, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hq1_sq, hq2_sq]
    ring
  rw [hsym_abs, ← hbr_eq]
  rfl

end Papers.arxiv_2210_13384

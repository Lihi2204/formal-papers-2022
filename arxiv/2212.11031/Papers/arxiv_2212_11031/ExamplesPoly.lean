module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Botond Szabo, Harry van
   Zanten, "Uncertainty quantification for sparse spectral variational approximations in
   Gaussian process regression", arXiv:2212.11031, https://arxiv.org/abs/2212.11031. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11031.Contraction
public import Papers.arxiv_2212_11031.Coverage
public import Papers.arxiv_2212_11031.Defs
public import Papers.arxiv_2212_11031.LowerBound

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomially Decaying Eigenvalues

This module formalizes Section 5.1 (Corollaries `c:polycontr` and `c:polyuq`) and Appendix
B.1--B.2 (`sec:proof:polycontr`, `sec:proof:polyuq`) of Nieman, Szabo, and van Zanten
(`arXiv:2212.11031`):

- **Polynomial tail sums & effective dimension** (`e:polyfd`, `eq:var:poly`, `e:fdpolyvar`):
  two-sided tail bounds for $\sum_{j \ge N} (j + 1)^{-s}$ (`poly_rpow_tail_asymp`), verification
  of $m_n^2 n^{-1} \log n \to 0$ (`poly_tendsto_sq_mul_log_div_of_rpow`), effective dimension
  asymptotics $J_n \asymp n^{d/(d+2\alpha)}$ (`poly_elbowIndex_asymp`), spread and variance
  asymptotics (`poly_spreadTerm_varTerm_asymp`), and Sobolev bias bounds (`poly_biasTerm_le`).
- **Polynomial posterior contraction (`c:polycontr`)**: upper posterior contraction rate
  $\epsilon_n = n^{-(\beta \wedge \alpha)/(d + 2\alpha)}$ when $d/(d+2\alpha) \le r < 1/2$
  (`corollary_polycontr_upper`), and suboptimal contraction lower bound when $\alpha = \beta$
  and $0 < r < d/(d+2\alpha)$ (`corollary_polycontr_lower`).
- **Polynomial uncertainty quantification (`c:polyuq`)**: asymptotic frequentist coverage $1$ with
  diverging inflation for $\alpha \le \beta$ (`corollary_polyuq_part1`), coverage $1$ without
  inflation for $\alpha < \beta$ and $r < d/(d+2\alpha)$ (`corollary_polyuq_part2`), coverage $0$
  for $\beta < \alpha$ (`corollary_polyuq_part3`), and optimal credible ball radius upper bound
  when $m_n \gtrsim n^{d/(d+2\alpha)}$ (`corollary_polyuq_radius`).

## Main declarations

- `Papers.arxiv_2212_11031.poly_rpow_tail_asymp`
- `Papers.arxiv_2212_11031.poly_tendsto_sq_mul_log_div_of_rpow`
- `Papers.arxiv_2212_11031.poly_elbowIndex_asymp`
- `Papers.arxiv_2212_11031.poly_spreadTerm_varTerm_asymp`
- `Papers.arxiv_2212_11031.poly_biasTerm_le`
- `Papers.arxiv_2212_11031.corollary_polycontr_upper`
- `Papers.arxiv_2212_11031.corollary_polycontr_lower`
- `Papers.arxiv_2212_11031.corollary_polyuq_part1`
- `Papers.arxiv_2212_11031.corollary_polyuq_part2`
- `Papers.arxiv_2212_11031.corollary_polyuq_part3`
- `Papers.arxiv_2212_11031.corollary_polyuq_radius`

## Source correspondence

- Section 5.1 (`sub:poly`, Corollaries `c:polycontr`, `c:polyuq`) and Appendix B.1--B.2
  (`sec:proof:polycontr`, `sec:proof:polyuq`, eqs. `e:polyfd`, `eq:var:poly`, `e:f0tail`,
  `e:fdpolyvar`, `eq:UB:R_n`) in `variationalUQ.tex` (`arXiv:2212.11031`).
-/

public section

namespace Papers.arxiv_2212_11031

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped InnerProductSpace BigOperators Topology

section PolynomialAsymptotics

private lemma poly_rpow_summable {s : ℝ} (hs : 1 < s) :
    Summable fun j : ℕ ↦ ((j + 1 : ℝ) ^ (-s)) := by
  have h1 : Summable fun j : ℕ ↦ ((j : ℝ) ^ (-s)) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hs
  exact ((summable_nat_add_iff (f := fun j : ℕ ↦ ((j : ℝ) ^ (-s))) 1).mpr h1).congr fun j ↦ by
    simp

private lemma poly_lam_pos {d : ℕ} {α : ℝ} {lam : ℕ → ℝ}
    (hlam_poly : ∃ c₁ > 0, ∃ c₂ > 0, ∀ j : ℕ,
      c₁ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))) ≤ lam j ∧
        lam j ≤ c₂ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ))))) (j : ℕ) :
    0 < lam j := by
  obtain ⟨c₁, hc₁, _, _, hbd⟩ := hlam_poly
  exact lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos (by positivity) _)) (hbd j).1

private lemma poly_lam_summable {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α) {lam : ℕ → ℝ}
    (hlam_poly : ∃ c₁ > 0, ∃ c₂ > 0, ∀ j : ℕ,
      c₁ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))) ≤ lam j ∧
        lam j ≤ c₂ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ))))) :
    Summable lam := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs : 1 < 1 + 2 * α / (d : ℝ) := by
    have : 0 < 2 * α / (d : ℝ) := by positivity
    linarith
  have hpos := poly_lam_pos hlam_poly
  obtain ⟨_, _, c₂, _, hbd⟩ := hlam_poly
  exact Summable.of_nonneg_of_le (fun j ↦ (hpos j).le) (fun j ↦ (hbd j).2)
    ((poly_rpow_summable hs).mul_left c₂)

private lemma poly_rpow_step_bounds {s a : ℝ} (hs : 1 < s) (ha : 0 < a) :
    (a + 1) ^ (-s) ≤ a ^ (1 - s) / (s - 1) - (a + 1) ^ (1 - s) / (s - 1) ∧
      a ^ (1 - s) / (s - 1) - (a + 1) ^ (1 - s) / (s - 1) ≤ a ^ (-s) := by
  let g : ℝ → ℝ := fun x ↦ x ^ (1 - s) / (s - 1)
  have hs1 : s - 1 ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Set.Ioo a (a + 1), HasDerivAt g (-(x ^ (-s))) x := fun x hx ↦ by
    have hx_pos : 0 < x := ha.trans hx.1
    have h1 := (Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl hx_pos.ne')).div_const (s - 1)
    convert h1 using 1
    have hexp : 1 - s - 1 = -s := by ring
    rw [hexp]
    field_simp [hs1]
    ring
  have hcont : ContinuousOn g (Set.Icc a (a + 1)) := fun x hx ↦
    ((Real.continuousAt_rpow_const x (1 - s) (Or.inl (ha.trans_le hx.1).ne')).div_const
      (s - 1)).continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ -(x ^ (-s)))
    (by linarith : a < a + 1) hcont hderiv
  have hdiff : g a - g (a + 1) = c ^ (-s) := by
    have hden : a + 1 - a = 1 := by ring
    rw [hden, div_one] at hslope
    linarith
  rw [show a ^ (1 - s) / (s - 1) - (a + 1) ^ (1 - s) / (s - 1) = g a - g (a + 1) from rfl, hdiff]
  exact ⟨Real.rpow_le_rpow_of_nonpos (ha.trans hc.1) hc.2.le (by linarith),
    Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith)⟩

/-- **Polynomial tail-sum equivalence**: for every exponent $s > 1$, there exist positive
constants $a_1, a_2$ such that for all $N \ge 1$,
$a_1 N^{1-s} \le \sum_{j \ge N} (j + 1)^{-s} \le a_2 N^{1-s}$. -/
theorem poly_rpow_tail_asymp {s : ℝ} (hs : 1 < s) :
    ∃ a₁ > 0, ∃ a₂ > 0, ∀ N : ℕ, 1 ≤ N →
      a₁ * (N : ℝ) ^ (1 - s) ≤ (∑' j : ℕ, if N ≤ j then ((j + 1 : ℝ) ^ (-s)) else 0) ∧
        (∑' j : ℕ, if N ≤ j then ((j + 1 : ℝ) ^ (-s)) else 0) ≤ a₂ * (N : ℝ) ^ (1 - s) := by
  have hs1 : 0 < s - 1 := by linarith
  refine ⟨(2 : ℝ) ^ (1 - s) / (s - 1), by positivity, 1 / (s - 1), by positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : ℕ → ℝ := fun k ↦ ((N + k : ℕ) + 1 : ℝ) ^ (-s)
  have hf_sum : Summable f := by
    have h := (summable_nat_add_iff (f := fun j : ℕ ↦ ((j + 1 : ℝ) ^ (-s))) N).mpr
      (poly_rpow_summable hs)
    exact h.congr fun k ↦ by dsimp only [f]; rw [add_comm k N]
  have htsum_eq : (∑' j : ℕ, if N ≤ j then ((j + 1 : ℝ) ^ (-s)) else 0) = ∑' k : ℕ, f k := by
    have hinj := (add_right_injective N).tsum_eq
      (f := fun j : ℕ ↦ if N ≤ j then ((j + 1 : ℝ) ^ (-s)) else 0) fun j hj ↦ by
        rw [Function.mem_support] at hj
        split_ifs at hj with hNj
        · exact ⟨j - N, Nat.add_sub_of_le hNj⟩
        · exact False.elim (hj rfl)
    exact hinj.symm.trans <| tsum_congr fun k ↦ by
      dsimp only [f]; split_ifs <;> [rfl; omega]
  rw [htsum_eq]
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 - s) / (s - 1)
  have hg_zero : Tendsto (fun M : ℕ ↦ g (N + M + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ ((N + M + 1 : ℕ) : ℝ) ^ (-(s - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hs1).comp
        (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun M : ℕ ↦ (by omega : M ≤ N + M + 1)) tendsto_id))
    simpa only [g, show -(s - 1) = 1 - s by ring, zero_div] using h1.div_const (s - 1)
  have hpartial_le : ∀ M : ℕ, ∑ k ∈ Finset.range M, f k ≤ g N := fun M ↦ by
    have hsum_tel : ∑ k ∈ Finset.range M, (g (N + k) - g (N + k + 1)) = g N - g (N + M) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        have : N + (M + 1) = N + M + 1 := by omega
        rw [this]; ring
    have htel : ∑ k ∈ Finset.range M, f k ≤ ∑ k ∈ Finset.range M, (g (N + k) - g (N + k + 1)) :=
      Finset.sum_le_sum fun k _ ↦ by
        have hk_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        simpa only [f, g, Nat.cast_add, Nat.cast_one, add_assoc] using
          (poly_rpow_step_bounds hs hk_pos).1
    have hnn : 0 ≤ g (N + M) := by
      dsimp only [g]
      exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hs1.le
    linarith
  have hpartial_ge : ∀ M : ℕ, g (N + 1) - g (N + M + 1) ≤ ∑ k ∈ Finset.range M, f k := fun M ↦ by
    have hsum_tel : ∑ k ∈ Finset.range M, (g (N + k + 1) - g (N + k + 2)) =
        g (N + 1) - g (N + M + 1) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        have : N + (M + 1) + 1 = N + M + 2 := by omega
        rw [this]; ring
    have htel : ∑ k ∈ Finset.range M, (g (N + k + 1) - g (N + k + 2)) ≤ ∑ k ∈ Finset.range M, f k :=
      Finset.sum_le_sum fun k _ ↦ by
        have hk_pos : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep := (poly_rpow_step_bounds hs hk_pos).2
        have hcast : ((N + k + 1 : ℕ) : ℝ) + 1 = ((N + k + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast] at hstep
        simpa only [f, g, Nat.cast_add, Nat.cast_one] using hstep
    linarith
  have hhi : ∑' k : ℕ, f k ≤ (1 / (s - 1)) * (N : ℝ) ^ (1 - s) := by
    have h := le_of_tendsto hf_sum.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial_le)
    simpa only [g, one_div, inv_mul_eq_div] using h
  have hlo : (2 : ℝ) ^ (1 - s) / (s - 1) * (N : ℝ) ^ (1 - s) ≤ ∑' k : ℕ, f k := by
    have hlim : Tendsto (fun M : ℕ ↦ g (N + 1) - g (N + M + 1)) atTop (𝓝 (g (N + 1))) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hg_zero
    have h1 : g (N + 1) ≤ ∑' k : ℕ, f k :=
      le_of_tendsto_of_tendsto hlim hf_sum.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial_ge)
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * N)
    have hrpow : (2 : ℝ) ^ (1 - s) * (N : ℝ) ^ (1 - s) ≤ ((N + 1 : ℕ) : ℝ) ^ (1 - s) := by
      rw [← Real.mul_rpow (by norm_num) hN_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hN1_le (by linarith)
    have h2 : (2 : ℝ) ^ (1 - s) / (s - 1) * (N : ℝ) ^ (1 - s) ≤ g (N + 1) := by
      dsimp only [g]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hrpow hs1.le
    exact h2.trans h1
  exact ⟨hlo, hhi⟩

/-- Under $m_n \asymp n^r$ with $r < 1/2$, the standing condition
$m_n^2 n^{-1} \log n \to 0$ holds. -/
theorem poly_tendsto_sq_mul_log_div_of_rpow {m : ℕ → ℕ} {r : ℝ} (hr1 : r < 1 / 2)
    (hm_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ r ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ c₂ * (n : ℝ) ^ r) :
    Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0) := by
  obtain ⟨_, _, c₂, hc₂, hm_ev⟩ := hm_asymp
  have hexp : 0 < 1 - 2 * r := by linarith
  have hlim : Tendsto (fun n : ℕ ↦ c₂ ^ 2 * (Real.log (n : ℝ) / (n : ℝ) ^ (1 - 2 * r)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (((isLittleO_log_rpow_atTop hexp).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop).const_mul (c₂ ^ 2)
  refine squeeze_zero' (Eventually.mono (eventually_ge_atTop 1) fun n hn ↦
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast hn)))
        (Nat.cast_nonneg n)) ?_ hlim
  filter_upwards [hm_ev, eventually_ge_atTop 1] with n hmn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : (m n : ℝ) ^ 2 ≤ c₂ ^ 2 * (n : ℝ) ^ (2 * r) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg (m n)) hmn.2 2
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ r) 2, ← Real.rpow_mul hn_pos.le,
      Nat.cast_ofNat, mul_comm r 2] at h1
    exact h1
  have hdiv : (m n : ℝ) ^ 2 * Real.log (n : ℝ) / (n : ℝ) ≤
      c₂ ^ 2 * (n : ℝ) ^ (2 * r) * Real.log (n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsq (Real.log_nonneg (by exact_mod_cast hn1))) hn_pos.le
  refine hdiv.trans_eq ?_
  have hrpow : (n : ℝ) ^ (2 * r) / (n : ℝ) = ((n : ℝ) ^ (1 - 2 * r))⁻¹ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos,
      ← Real.rpow_neg hn_pos.le]
    congr 1; ring
  calc c₂ ^ 2 * (n : ℝ) ^ (2 * r) * Real.log (n : ℝ) / (n : ℝ)
      = c₂ ^ 2 * (Real.log (n : ℝ) * ((n : ℝ) ^ (2 * r) / (n : ℝ))) := by ring
    _ = c₂ ^ 2 * (Real.log (n : ℝ) / (n : ℝ) ^ (1 - 2 * r)) := by
        rw [hrpow, div_eq_mul_inv]

/-- **Effective dimension asymptotics** (eq. `e:polyfd`): for antitone polynomially decaying
eigenvalues $\lambda_j \asymp (j + 1)^{-1 - 2\alpha/d}$, the elbow index satisfies
$J_n \asymp n^{d / (d + 2\alpha)}$. -/
theorem poly_elbowIndex_asymp {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α) {lam : ℕ → ℝ}
    (hlam_anti : Antitone lam)
    (hlam_poly : ∃ c₁ > 0, ∃ c₂ > 0, ∀ j : ℕ,
      c₁ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))) ≤ lam j ∧
        lam j ≤ c₂ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ))))) :
    ∃ b₁ > 0, ∃ b₂ > 0, ∀ᶠ n : ℕ in atTop,
      b₁ * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) ≤ (elbowIndex lam n : ℝ) ∧
        (elbowIndex lam n : ℝ) ≤ b₂ * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsum := poly_lam_summable hd hα hlam_poly
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := hlam_poly
  set s : ℝ := 1 + 2 * α / (d : ℝ)
  set θ : ℝ := (d : ℝ) / ((d : ℝ) + 2 * α)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hsθ : s * θ = 1 := by
    dsimp only [s, θ]; field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 2 * α ≠ 0)]
  have hθs : θ * s = 1 := by linarith
  refine ⟨(1 / 2 : ℝ) * c₁ ^ θ, by positivity, c₂ ^ θ, by positivity, ?_⟩
  have hev_big : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (c₁ * (n : ℝ)) ^ θ := by
    have hlim : Tendsto (fun n : ℕ ↦ (c₁ * (n : ℝ)) ^ θ) atTop atTop :=
      (tendsto_rpow_atTop hθ_pos).comp
        (Tendsto.const_mul_atTop hc₁ tendsto_natCast_atTop_atTop)
    exact hlim.eventually_ge_atTop 2
  filter_upwards [hev_big, eventually_ge_atTop 1] with n hbig hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · let k : ℕ := Nat.floor ((c₁ * (n : ℝ)) ^ θ)
    have hk_le : (k : ℝ) ≤ (c₁ * (n : ℝ)) ^ θ :=
      Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    have hk_ge : (1 / 2 : ℝ) * (c₁ * (n : ℝ)) ^ θ ≤ (k : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((c₁ * (n : ℝ)) ^ θ)
      dsimp only [k]; linarith
    have hk_pos : 1 ≤ k := by
      have : (1 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    have hge1 : 1 ≤ (n : ℝ) * lam (k - 1) := by
      have hk1 : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring
      have hpow : ((k : ℝ) ^ (-s)) ≥ (c₁ * (n : ℝ))⁻¹ := by
        have h1 := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) hk_le
          (by linarith : -s ≤ 0)
        rw [← Real.rpow_mul (by positivity), show θ * (-s) = -1 by linarith,
          Real.rpow_neg_one] at h1
        exact h1
      calc (1 : ℝ) = (n : ℝ) * (c₁ * (c₁ * (n : ℝ))⁻¹) := by field_simp [hc₁.ne', hn_pos.ne']
        _ ≤ (n : ℝ) * (c₁ * ((k : ℝ) ^ (-s))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hc₁.le) hn_pos.le
        _ ≤ (n : ℝ) * lam (k - 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
            simpa only [hk1] using (hbd (k - 1)).1
    have hlt_J : k - 1 < elbowIndex lam n := (lt_elbowIndex_iff hlam_anti hsum n (k - 1)).mpr hge1
    have hk_le_J : (k : ℝ) ≤ (elbowIndex lam n : ℝ) := by
      exact_mod_cast (by omega : k ≤ elbowIndex lam n)
    rw [Real.mul_rpow hc₁.le hn_pos.le, ← mul_assoc] at hk_ge
    exact hk_ge.trans hk_le_J
  · set J := elbowIndex lam n
    by_cases hJ : J = 0
    · rw [hJ, Nat.cast_zero]; positivity
    · have hJ_pos : 1 ≤ J := Nat.pos_of_ne_zero hJ
      have hge1 : 1 ≤ (n : ℝ) * lam (J - 1) :=
        (lt_elbowIndex_iff hlam_anti hsum n (J - 1)).mp (by omega)
      have hJ1 : (((J - 1 : ℕ) : ℝ) + 1) = (J : ℝ) := by
        rw [Nat.cast_sub hJ_pos, Nat.cast_one]; ring
      have hle_ub : 1 ≤ (n : ℝ) * (c₂ * (J : ℝ) ^ (-s)) := by
        refine hge1.trans (mul_le_mul_of_nonneg_left ?_ hn_pos.le)
        simpa only [hJ1] using (hbd (J - 1)).2
      have hJs : (J : ℝ) ^ s ≤ c₂ * (n : ℝ) := by
        have hJ_rpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
        have hmul := mul_le_mul_of_nonneg_right hle_ub (Real.rpow_nonneg hJ_rpos.le s)
        rw [one_mul, mul_assoc, mul_assoc, ← Real.rpow_add hJ_rpos, neg_add_cancel,
          Real.rpow_zero, mul_one, mul_comm (n : ℝ) c₂] at hmul
        exact hmul
      have hJ_le := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg J) _) hJs hθ_pos.le
      rw [← Real.rpow_mul (Nat.cast_nonneg J), hsθ, Real.rpow_one,
        Real.mul_rpow hc₂.le hn_pos.le] at hJ_le
      exact hJ_le

private lemma poly_rpow_elbow_ident {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α) {x : ℝ}
    (hx : 0 < x) :
    (x ^ ((d : ℝ) / ((d : ℝ) + 2 * α))) ^ (-2 * α / (d : ℝ)) =
        x ^ (-2 * α / ((d : ℝ) + 2 * α)) ∧
      x ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) / x = x ^ (-2 * α / ((d : ℝ) + 2 * α)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : (d : ℝ) + 2 * α ≠ 0 := by positivity
  constructor
  · rw [← Real.rpow_mul hx.le]; congr 1; field_simp [hd_pos.ne', hden]
  · rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1
    field_simp [hden]; ring

private lemma poly_min_div_add_rpow_bounds {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    max (x ^ (-2 * α / ((d : ℝ) + 2 * α))) (y ^ (-2 * α / (d : ℝ))) ≤
        min y (x ^ ((d : ℝ) / ((d : ℝ) + 2 * α))) / x + y ^ (-2 * α / (d : ℝ)) ∧
      min y (x ^ ((d : ℝ) / ((d : ℝ) + 2 * α))) / x + y ^ (-2 * α / (d : ℝ)) ≤
        x ^ (-2 * α / ((d : ℝ) + 2 * α)) + y ^ (-2 * α / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨hid1, hid2⟩ := poly_rpow_elbow_ident hd hα hx
  constructor
  · refine max_le ?_ (le_add_of_nonneg_left (div_nonneg
      (le_min hy.le (Real.rpow_nonneg hx.le _)) hx.le))
    by_cases hle : y ≤ x ^ ((d : ℝ) / ((d : ℝ) + 2 * α))
    · have h1 : x ^ (-2 * α / ((d : ℝ) + 2 * α)) ≤ y ^ (-2 * α / (d : ℝ)) := by
        rw [← hid1]
        exact Real.rpow_le_rpow_of_nonpos hy hle
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le)
      exact h1.trans (le_add_of_nonneg_left (div_nonneg
        (le_min hy.le (Real.rpow_nonneg hx.le _)) hx.le))
    · rw [min_eq_right (le_of_not_ge hle), hid2]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hy.le _)
  · exact add_le_add
      ((div_le_div_of_nonneg_right (min_le_right _ _) hx.le).trans_eq hid2) le_rfl

private lemma poly_varTerm_Ico_le {d : ℕ} (hd : 0 < d) {α c₂ a₂' b₁ : ℝ} (hα : 0 < α)
    (hc₂ : 0 < c₂) (ha₂' : 0 < a₂') (hb₁ : 0 < b₁) {lam : ℕ → ℝ}
    (hnn : ∀ j, 0 ≤ lam j)
    (hub : ∀ j : ℕ, lam j ≤ c₂ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))))
    (htail2 : ∀ N : ℕ, 1 ≤ N →
      (∑' j : ℕ, if N ≤ j then ((j + 1 : ℝ) ^ (-(2 * (1 + 2 * α / (d : ℝ))))) else 0) ≤
        a₂' * (N : ℝ) ^ (1 - 2 * (1 + 2 * α / (d : ℝ))))
    {n m : ℕ} (hn1 : 1 ≤ n) (hJ1 : 1 ≤ elbowIndex lam n)
    (hJ_lo : b₁ * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) ≤ (elbowIndex lam n : ℝ)) :
    (n : ℝ) * ∑ j ∈ Finset.Ico (elbowIndex lam n) m, (lam j) ^ 2 ≤
      c₂ ^ 2 * a₂' * b₁ ^ (1 - 2 * (1 + 2 * α / (d : ℝ))) / min 1 b₁ *
        (min (m : ℝ) ((n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))) / (n : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set s : ℝ := 1 + 2 * α / (d : ℝ); set θ : ℝ := (d : ℝ) / ((d : ℝ) + 2 * α)
  set R : ℝ := min (m : ℝ) ((n : ℝ) ^ θ) / (n : ℝ)
  have hs : 1 < s := by dsimp only [s]; linarith [show 0 < 2 * α / (d : ℝ) by positivity]
  have hs2 : 1 < 2 * s := by linarith
  by_cases hmJ : m ≤ elbowIndex lam n
  · rw [Finset.Ico_eq_empty (not_lt.mpr hmJ), Finset.sum_empty, mul_zero]
    have hR_nn : 0 ≤ R := div_nonneg (le_min (Nat.cast_nonneg m) (Real.rpow_nonneg hn_pos.le _))
      hn_pos.le
    positivity
  · have hJm : elbowIndex lam n < m := not_le.mp hmJ
    obtain ⟨_, hid2⟩ := poly_rpow_elbow_ident hd hα hn_pos
    have hR_ge : min 1 b₁ * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) ≤ R := by
      have hmin : min 1 b₁ * (n : ℝ) ^ θ ≤ min (m : ℝ) ((n : ℝ) ^ θ) :=
        le_min ((mul_le_mul_of_nonneg_right (min_le_right 1 b₁)
            (Real.rpow_nonneg hn_pos.le _)).trans (hJ_lo.trans (by exact_mod_cast hJm.le)))
          (mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) (min_le_left 1 b₁))
      rw [← hid2, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hmin hn_pos.le
    have hsum2 : Summable fun j : ℕ ↦
        if elbowIndex lam n ≤ j then ((j + 1 : ℝ) ^ (-(2 * s))) else 0 :=
      ((poly_rpow_summable hs2).indicator {j : ℕ | elbowIndex lam n ≤ j}).congr fun j ↦ by
        simp [Set.indicator]
    have hfin_le : ∑ j ∈ Finset.Ico (elbowIndex lam n) m, (lam j) ^ 2 ≤
        c₂ ^ 2 * ∑' j : ℕ, if elbowIndex lam n ≤ j then ((j + 1 : ℝ) ^ (-(2 * s))) else 0 := by
      have hpt : ∑ j ∈ Finset.Ico (elbowIndex lam n) m, (lam j) ^ 2 ≤
          ∑ j ∈ Finset.Ico (elbowIndex lam n) m,
            c₂ ^ 2 * (if elbowIndex lam n ≤ j then ((j + 1 : ℝ) ^ (-(2 * s))) else 0) :=
        Finset.sum_le_sum fun j hj ↦ by
          rw [ite_eq_left (Finset.mem_Ico.mp hj).1]
          have h1 := pow_le_pow_left₀ (hnn j) (hub j) 2
          rw [mul_pow, ← Real.rpow_natCast ((j + 1 : ℝ) ^ (-s)) 2,
            ← Real.rpow_mul (by positivity), Nat.cast_ofNat] at h1
          exact h1.trans_eq (by congr 2; ring)
      rw [← Finset.mul_sum] at hpt
      exact hpt.trans (mul_le_mul_of_nonneg_left
        (hsum2.sum_le_tsum (Finset.Ico (elbowIndex lam n) m) fun j _ ↦ by
          split_ifs <;> positivity) (sq_nonneg c₂))
    have hJ_rpow : (elbowIndex lam n : ℝ) ^ (1 - 2 * s) ≤
        b₁ ^ (1 - 2 * s) * (n : ℝ) ^ (θ * (1 - 2 * s)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos
        (mul_pos hb₁ (Real.rpow_pos_of_pos hn_pos _)) hJ_lo (by linarith : 1 - 2 * s ≤ 0)
      rwa [Real.mul_rpow hb₁.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le] at h1
    have hexp_eq : 1 + θ * (1 - 2 * s) = -2 * α / ((d : ℝ) + 2 * α) := by
      dsimp only [θ, s]; field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 2 * α ≠ 0)]; ring
    have hprod : (n : ℝ) * ∑ j ∈ Finset.Ico (elbowIndex lam n) m, (lam j) ^ 2 ≤
        c₂ ^ 2 * a₂' * b₁ ^ (1 - 2 * s) * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) := by
      calc (n : ℝ) * ∑ j ∈ Finset.Ico (elbowIndex lam n) m, (lam j) ^ 2
          ≤ (n : ℝ) * (c₂ ^ 2 * (a₂' * (b₁ ^ (1 - 2 * s) * (n : ℝ) ^ (θ * (1 - 2 * s))))) :=
            mul_le_mul_of_nonneg_left (hfin_le.trans (mul_le_mul_of_nonneg_left
              ((htail2 (elbowIndex lam n) hJ1).trans (mul_le_mul_of_nonneg_left hJ_rpow ha₂'.le))
              (sq_nonneg c₂))) hn_pos.le
        _ = c₂ ^ 2 * a₂' * b₁ ^ (1 - 2 * s) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (θ * (1 - 2 * s))) :=
            by rw [Real.rpow_one]; ring
        _ = c₂ ^ 2 * a₂' * b₁ ^ (1 - 2 * s) * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) := by
            rw [← Real.rpow_add hn_pos, hexp_eq]
    have hn_le_R : (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) ≤ R / min 1 b₁ :=
      (le_div_iff₀ (lt_min zero_lt_one hb₁)).mpr (by linarith)
    exact hprod.trans ((mul_le_mul_of_nonneg_left hn_le_R (by positivity)).trans_eq (by ring))

/-- **Spread and variance asymptotics** (eqs. `eq:var:poly`, `e:fdpolyvar`): for antitone
polynomially decaying eigenvalues $\lambda_j \asymp (j + 1)^{-1 - 2\alpha/d}$ and any sequence
$m_n$ with $m_n \ge 1$ eventually,
$V_n \asymp (m_n \wedge n^{d/(d+2\alpha)}) / n + m_n^{-2\alpha/d}$ and
$W_n \lesssim (m_n \wedge n^{d/(d+2\alpha)}) / n$. -/
theorem poly_spreadTerm_varTerm_asymp {d : ℕ} (hd : 0 < d) {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    {lam : ℕ → ℝ} (hlam_anti : Antitone lam)
    (hlam_poly : ∃ c₁ > 0, ∃ c₂ > 0, ∀ j : ℕ,
      c₁ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))) ≤ lam j ∧
        lam j ≤ c₂ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))))
    {m : ℕ → ℕ} (hm_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ m n) :
    ∃ K₁ > 0, ∃ K₂ > 0, ∃ K₃ > 0, ∀ᶠ n : ℕ in atTop,
      let R : ℝ := min (m n : ℝ) ((n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))) / (n : ℝ)
      K₁ * (R + (m n : ℝ) ^ (-2 * α / (d : ℝ))) ≤ spreadTerm lam σ n (m n) ∧
        spreadTerm lam σ n (m n) ≤ K₂ * (R + (m n : ℝ) ^ (-2 * α / (d : ℝ))) ∧
        varTerm lam σ n (m n) ≤ K₃ * R := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsum := poly_lam_summable hd hα hlam_poly
  have hnn : ∀ j, 0 ≤ lam j := fun j ↦ (poly_lam_pos hlam_poly j).le
  set s : ℝ := 1 + 2 * α / (d : ℝ); set θ : ℝ := (d : ℝ) / ((d : ℝ) + 2 * α)
  have hs : 1 < s := by dsimp only [s]; linarith [show 0 < 2 * α / (d : ℝ) by positivity]
  have hs2 : 1 < 2 * s := by linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := hlam_poly
  obtain ⟨a₁, ha₁, a₂, ha₂, htail⟩ := poly_rpow_tail_asymp hs
  obtain ⟨_, _, a₂', ha₂', htail2⟩ := poly_rpow_tail_asymp hs2
  obtain ⟨b₁, hb₁, b₂, hb₂, helb⟩ := poly_elbowIndex_asymp hd hα hlam_anti ⟨c₁, hc₁, c₂, hc₂, hbd⟩
  have hJ_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ elbowIndex lam n := by
    have hlim : Tendsto (fun n : ℕ ↦ b₁ * (n : ℝ) ^ θ) atTop atTop :=
      Tendsto.const_mul_atTop hb₁ ((tendsto_rpow_atTop hθ_pos).comp tendsto_natCast_atTop_atTop)
    filter_upwards [helb, hlim.eventually_ge_atTop 1] with n hJ h1
    exact_mod_cast h1.trans hJ.1
  let d₁ : ℝ := (σ ^ 2 + 1)⁻¹; let d₂ : ℝ := max 1 (σ⁻¹ ^ 2)
  have hd₁ : 0 < d₁ := by dsimp only [d₁]; positivity
  have hd₂ : 0 < d₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let L_lo : ℝ := c₁ * a₁ * (max 1 b₂) ^ (-2 * α / (d : ℝ))
  let L_hi : ℝ := max 1 b₂ + c₂ * a₂ * (1 + b₁ ^ (-2 * α / (d : ℝ)))
  let L_var : ℝ := max 1 b₂ + c₂ ^ 2 * a₂' * b₁ ^ (1 - 2 * s) / min 1 b₁
  refine ⟨d₁ * (L_lo / 2), by positivity, d₂ * L_hi, by positivity,
    d₂ ^ 2 * L_var, by positivity, ?_⟩
  filter_upwards [hm_ge1, hJ_ge1, helb, eventually_ge_atTop 1] with n hm1 hJ1 hJ_bds hn1
  intro R
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
  set k : ℕ := min (m n) (elbowIndex lam n)
  have hk1 : 1 ≤ k := le_min hm1 hJ1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hV_lo, hV_hi⟩ := spreadTerm_asymp hlam_anti hnn hsum hσ (n := n) (by omega) (m n)
  obtain ⟨_, hW_hi⟩ := varTerm_asymp hlam_anti hnn hsum hσ (n := n) (by omega) (m n)
  obtain ⟨hR_lo, hR_hi⟩ := poly_min_div_add_rpow_bounds hd hα hn_pos hm_pos
  obtain ⟨hid1, _⟩ := poly_rpow_elbow_ident hd hα hn_pos
  have hk_eq_min : (k : ℝ) = min (m n : ℝ) (elbowIndex lam n : ℝ) := by simp [k]
  have hk_div_hi : (k : ℝ) / (n : ℝ) ≤ max 1 b₂ * R := by
    have hmin_le : (k : ℝ) ≤ max 1 b₂ * min (m n : ℝ) ((n : ℝ) ^ θ) := by
      rw [hk_eq_min, mul_min_of_nonneg _ _ (by positivity)]
      exact min_le_min (le_mul_of_one_le_left hm_pos.le (le_max_left 1 b₂))
        (hJ_bds.2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 b₂)
          (Real.rpow_nonneg hn_pos.le _)))
    exact (div_le_div_of_nonneg_right hmin_le hn_pos.le).trans_eq (by dsimp only [R]; ring)
  have hsum_tl : Summable fun j : ℕ ↦ if k ≤ j then lam j else 0 :=
    (hsum.indicator {j : ℕ | k ≤ j}).congr fun j ↦ by simp [Set.indicator]
  have hsum_tp : Summable fun j : ℕ ↦ if k ≤ j then ((j + 1 : ℝ) ^ (-s)) else 0 :=
    ((poly_rpow_summable hs).indicator {j : ℕ | k ≤ j}).congr fun j ↦ by simp [Set.indicator]
  have htail_lam_lo : c₁ * a₁ * (k : ℝ) ^ (-2 * α / (d : ℝ)) ≤
      ∑' j : ℕ, if k ≤ j then lam j else 0 := by
    have h1 := (hsum_tp.mul_left c₁).tsum_le_tsum (fun j ↦ by split_ifs <;> [exact (hbd j).1; simp])
      hsum_tl
    rw [tsum_mul_left] at h1
    have h2 := (htail k hk1).1; rw [show 1 - s = -2 * α / (d : ℝ) by dsimp only [s]; ring] at h2
    exact ((mul_le_mul_of_nonneg_left h2 hc₁.le).trans h1).trans_eq' (by ring)
  have htail_lam_hi : (∑' j : ℕ, if k ≤ j then lam j else 0) ≤
      c₂ * a₂ * (k : ℝ) ^ (-2 * α / (d : ℝ)) := by
    have h1 := hsum_tl.tsum_le_tsum (fun j ↦ by split_ifs <;> [exact (hbd j).2; simp])
      (hsum_tp.mul_left c₂)
    rw [tsum_mul_left] at h1
    have h2 := (htail k hk1).2; rw [show 1 - s = -2 * α / (d : ℝ) by dsimp only [s]; ring] at h2
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hc₂.le).trans_eq (by ring))
  have hneg_α : -2 * α / (d : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le
  have hk_rpow_lo : (max 1 b₂) ^ (-2 * α / (d : ℝ)) *
      max ((n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α))) ((m n : ℝ) ^ (-2 * α / (d : ℝ))) ≤
      (k : ℝ) ^ (-2 * α / (d : ℝ)) := by
    have h1 : (max 1 b₂) ^ (-2 * α / (d : ℝ)) * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) ≤
        (k : ℝ) ^ (-2 * α / (d : ℝ)) := by
      have hk_le_J : (k : ℝ) ≤ max 1 b₂ * (n : ℝ) ^ θ :=
        (by exact_mod_cast min_le_right (m n) (elbowIndex lam n) :
          (k : ℝ) ≤ (elbowIndex lam n : ℝ)).trans (hJ_bds.2.trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 b₂) (Real.rpow_nonneg hn_pos.le _)))
      have hpow := Real.rpow_le_rpow_of_nonpos hk_pos hk_le_J hneg_α
      rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _), hid1] at hpow
    have h2 : (max 1 b₂) ^ (-2 * α / (d : ℝ)) * (m n : ℝ) ^ (-2 * α / (d : ℝ)) ≤
        (k : ℝ) ^ (-2 * α / (d : ℝ)) :=
      (mul_le_of_le_one_left (Real.rpow_nonneg hm_pos.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos (le_max_left 1 b₂) hneg_α)).trans
        (Real.rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast min_le_left (m n) (elbowIndex lam n))
          hneg_α)
    rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg (by positivity) _)]
    exact max_le h1 h2
  have hk_rpow_hi : (k : ℝ) ^ (-2 * α / (d : ℝ)) ≤
      (1 + b₁ ^ (-2 * α / (d : ℝ))) *
        max ((n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α))) ((m n : ℝ) ^ (-2 * α / (d : ℝ))) := by
    rcases le_total (m n) (elbowIndex lam n) with hmJ | hJm
    · rw [show (k : ℝ) = (m n : ℝ) by simp [k, min_eq_left hmJ]]
      exact (le_max_right _ _).trans (le_mul_of_one_le_left
        (le_max_of_le_right (Real.rpow_nonneg hm_pos.le _))
        (by linarith [Real.rpow_nonneg hb₁.le (-2 * α / (d : ℝ))]))
    · rw [show (k : ℝ) = (elbowIndex lam n : ℝ) by simp [k, min_eq_right hJm]]
      have hpow := Real.rpow_le_rpow_of_nonpos
        (mul_pos hb₁ (Real.rpow_pos_of_pos hn_pos _)) hJ_bds.1 hneg_α
      rw [Real.mul_rpow hb₁.le (Real.rpow_nonneg hn_pos.le _), hid1] at hpow
      exact hpow.trans (mul_le_mul (by linarith) (le_max_left _ _)
        (Real.rpow_nonneg hn_pos.le _) (by positivity))
  refine ⟨?_, ?_, ?_⟩
  · have hR_sum_le : R + (m n : ℝ) ^ (-2 * α / (d : ℝ)) ≤
        2 * max ((n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α))) ((m n : ℝ) ^ (-2 * α / (d : ℝ))) := by
      have h1 := le_max_left ((n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)))
        ((m n : ℝ) ^ (-2 * α / (d : ℝ)))
      have h2 := le_max_right ((n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)))
        ((m n : ℝ) ^ (-2 * α / (d : ℝ)))
      linarith [hR_hi]
    have hL_nn : 0 ≤ L_lo := by dsimp only [L_lo]; positivity
    have hstep : L_lo / 2 * (R + (m n : ℝ) ^ (-2 * α / (d : ℝ))) ≤
        (k : ℝ) / (n : ℝ) + ∑' j : ℕ, if k ≤ j then lam j else 0 := by
      have h1 : L_lo / 2 * (R + (m n : ℝ) ^ (-2 * α / (d : ℝ))) ≤
          L_lo * max ((n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α))) ((m n : ℝ) ^ (-2 * α / (d : ℝ))) :=
        (mul_le_mul_of_nonneg_left hR_sum_le (by linarith)).trans_eq (by ring)
      have h2 : L_lo * max ((n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)))
            ((m n : ℝ) ^ (-2 * α / (d : ℝ))) ≤ ∑' j : ℕ, if k ≤ j then lam j else 0 := by
        dsimp only [L_lo]
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hk_rpow_lo (by positivity)).trans htail_lam_lo
      exact (h1.trans h2).trans (le_add_of_nonneg_left (by positivity))
    exact ((mul_le_mul_of_nonneg_left hstep hd₁.le).trans hV_lo).trans_eq' (by ring)
  · have htail_le : (∑' j : ℕ, if k ≤ j then lam j else 0) ≤
        c₂ * a₂ * (1 + b₁ ^ (-2 * α / (d : ℝ))) * (R + (m n : ℝ) ^ (-2 * α / (d : ℝ))) :=
      htail_lam_hi.trans <|
        ((mul_le_mul_of_nonneg_left hk_rpow_hi (by positivity)).trans_eq (by ring)).trans <|
          mul_le_mul_of_nonneg_left hR_lo (by positivity)
    have h1 : (k : ℝ) / (n : ℝ) ≤ max 1 b₂ * (R + (m n : ℝ) ^ (-2 * α / (d : ℝ))) :=
      hk_div_hi.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg hm_pos.le _)) (by positivity))
    have hstep : (k : ℝ) / (n : ℝ) + (∑' j : ℕ, if k ≤ j then lam j else 0) ≤
        L_hi * (R + (m n : ℝ) ^ (-2 * α / (d : ℝ))) :=
      (add_le_add h1 htail_le).trans_eq (by dsimp only [L_hi]; ring)
    exact hV_hi.trans ((mul_le_mul_of_nonneg_left hstep hd₂.le).trans_eq (by ring))
  · have hIco_le := poly_varTerm_Ico_le hd hα hc₂ ha₂' hb₁ hnn (fun j ↦ (hbd j).2)
      (fun N hN ↦ (htail2 N hN).2) hn1 hJ1 hJ_bds.1 (m := m n)
    have hstep : (min (m n) (elbowIndex lam n) : ℝ) / (n : ℝ) +
        (n : ℝ) * ∑ j ∈ Finset.Ico (elbowIndex lam n) (m n), (lam j) ^ 2 ≤ L_var * R := by
      rw [← hk_eq_min]
      exact (add_le_add hk_div_hi hIco_le).trans_eq (by dsimp only [L_var]; ring)
    exact hW_hi.trans ((mul_le_mul_of_nonneg_left hstep (sq_nonneg d₂)).trans_eq (by ring))

/-- **Sobolev bias upper bound** (Appendix B.1--B.2, lines 941--956, 970--974): for antitone
polynomially decaying eigenvalues $\lambda_j \asymp (j + 1)^{-1 - 2\alpha/d}$, any sequence
$m_n \ge 1$ eventually, and any $f_0 \in \mathcal{S}^\beta$ ($\beta > 0$),
$B_n \lesssim \bigl((n^{-2} \vee n^{-2\beta/(d+2\alpha)}) + m_n^{-2\beta/d}\bigr) \|f_0\|_\beta^2$.
-/
theorem poly_biasTerm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {d : ℕ} (hd : 0 < d) {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) {lam : ℕ → ℝ} (hlam_anti : Antitone lam)
    (hlam_poly : ∃ c₁ > 0, ∃ c₂ > 0, ∀ j : ℕ,
      c₁ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))) ≤ lam j ∧
        lam j ≤ c₂ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))))
    {m : ℕ → ℕ} (hm_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ m n)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_sob : InSobolevSpace b d β f₀_L2) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      biasTerm b lam σ n (m n) f₀_L2 ≤
        C * (max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α))) +
            (m n : ℝ) ^ (-2 * β / (d : ℝ))) *
          sobolevNormSq b d β f₀_L2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsum := poly_lam_summable hd hα hlam_poly
  have hnn : ∀ j, 0 ≤ lam j := fun j ↦ (poly_lam_pos hlam_poly j).le
  set s : ℝ := 1 + 2 * α / (d : ℝ)
  set θ : ℝ := (d : ℝ) / ((d : ℝ) + 2 * α)
  set e : ℝ := 2 + 4 * α / (d : ℝ) - 2 * β / (d : ℝ)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := hlam_poly
  obtain ⟨b₁, hb₁, b₂, hb₂, helb⟩ := poly_elbowIndex_asymp hd hα hlam_anti ⟨c₁, hc₁, c₂, hc₂, hbd⟩
  have hJ_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ elbowIndex lam n := by
    have hlim : Tendsto (fun n : ℕ ↦ b₁ * (n : ℝ) ^ θ) atTop atTop :=
      Tendsto.const_mul_atTop hb₁ ((tendsto_rpow_atTop hθ_pos).comp tendsto_natCast_atTop_atTop)
    filter_upwards [helb, hlim.eventually_ge_atTop 1] with n hJ h1
    exact_mod_cast h1.trans hJ.1
  let d₂ : ℝ := (max 1 (σ ^ 2)) ^ 2
  have hd₂ : 0 < d₂ := by dsimp only [d₂]; positivity
  let C₁ : ℝ := c₁⁻¹ ^ 2 * max 1 (b₂ ^ e)
  let C₂ : ℝ := max 1 (b₁ ^ (-2 * β / (d : ℝ)))
  refine ⟨d₂ * (C₁ + C₂), by positivity, ?_⟩
  filter_upwards [hm_ge1, hJ_ge1, helb, eventually_ge_atTop 1] with n hm1 hJ1 hJ_bds hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
  set k : ℕ := min (m n) (elbowIndex lam n)
  have hk1 : 1 ≤ k := le_min hm1 hJ1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsob_sum : Summable fun j : ℕ ↦ ((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * ⟪f₀_L2, b j⟫_ℝ ^ 2 :=
    (inSobolevSpace_def b d β f₀_L2).mp hf₀_sob
  have hsob_nn : ∀ j : ℕ, 0 ≤ ((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * ⟪f₀_L2, b j⟫_ℝ ^ 2 :=
    fun j ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  have hB_hi := (biasTerm_asymp b hlam_anti hnn hsum hσ n (m n) f₀_L2).2
  set M_rate : ℝ := max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α)))
  have hS1 : ∑ j ∈ Finset.range k, ((n : ℝ) * lam j)⁻¹ ^ 2 * ⟪f₀_L2, b j⟫_ℝ ^ 2 ≤
      C₁ * M_rate * sobolevNormSq b d β f₀_L2 := by
    have hpt : ∀ j ∈ Finset.range k,
        ((n : ℝ) * lam j)⁻¹ ^ 2 * ⟪f₀_L2, b j⟫_ℝ ^ 2 ≤
          C₁ * M_rate * (((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * ⟪f₀_L2, b j⟫_ℝ ^ 2) := fun j hj ↦ by
      have hj_pos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
      have hj_ge1 : (1 : ℝ) ≤ (j + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hj_le_J : (j + 1 : ℝ) ≤ (elbowIndex lam n : ℝ) := by
        have : j < elbowIndex lam n := (Finset.mem_range.mp hj).trans_le (min_le_right _ _)
        exact_mod_cast this
      have hlam_inv : ((n : ℝ) * lam j)⁻¹ ^ 2 ≤
          c₁⁻¹ ^ 2 * (n : ℝ) ^ (-2 : ℝ) * (j + 1 : ℝ) ^ (2 * s) := by
        have hlb : 0 < (n : ℝ) * (c₁ * (j + 1 : ℝ) ^ (-s)) := by positivity
        have h1 : ((n : ℝ) * lam j)⁻¹ ≤ ((n : ℝ) * (c₁ * (j + 1 : ℝ) ^ (-s)))⁻¹ :=
          inv_anti₀ hlb (mul_le_mul_of_nonneg_left (hbd j).1 hn_pos.le)
        have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg hn_pos.le (hnn j))) h1 2
        refine h2.trans_eq ?_
        have hn_neg2 : (n : ℝ)⁻¹ ^ 2 = (n : ℝ) ^ (-2 : ℝ) := by
          rw [inv_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le]; norm_num
        rw [mul_inv, mul_inv, mul_pow, mul_pow, ← Real.rpow_neg hj_pos.le, neg_neg,
          ← Real.rpow_natCast ((j + 1 : ℝ) ^ s) 2, ← Real.rpow_mul hj_pos.le, Nat.cast_ofNat,
          mul_comm s 2, hn_neg2]
        ring
      have hfactor : (n : ℝ) ^ (-2 : ℝ) * (j + 1 : ℝ) ^ e ≤ max 1 (b₂ ^ e) * M_rate := by
        by_cases he : e ≤ 0
        · have hje : (j + 1 : ℝ) ^ e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hj_ge1 he
          calc (n : ℝ) ^ (-2 : ℝ) * (j + 1 : ℝ) ^ e
              ≤ (n : ℝ) ^ (-2 : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hje (Real.rpow_nonneg hn_pos.le _)
            _ = 1 * (n : ℝ) ^ (-2 : ℝ) := by ring
            _ ≤ max 1 (b₂ ^ e) * M_rate :=
                mul_le_mul (le_max_left 1 _) (le_max_left _ _)
                  (Real.rpow_nonneg hn_pos.le _) (by positivity)
        · have he_pos : 0 < e := not_le.mp he
          have hje : (j + 1 : ℝ) ^ e ≤ b₂ ^ e * (n : ℝ) ^ (θ * e) := by
            have h1 := Real.rpow_le_rpow hj_pos.le (hj_le_J.trans hJ_bds.2) he_pos.le
            rwa [Real.mul_rpow hb₂.le (Real.rpow_nonneg hn_pos.le _),
              ← Real.rpow_mul hn_pos.le] at h1
          have hexp : (-2 : ℝ) + θ * e = -2 * β / ((d : ℝ) + 2 * α) := by
            dsimp only [θ, e]
            field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 2 * α ≠ 0)]
            ring
          calc (n : ℝ) ^ (-2 : ℝ) * (j + 1 : ℝ) ^ e
              ≤ (n : ℝ) ^ (-2 : ℝ) * (b₂ ^ e * (n : ℝ) ^ (θ * e)) :=
                mul_le_mul_of_nonneg_left hje (Real.rpow_nonneg hn_pos.le _)
            _ = b₂ ^ e * ((n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (θ * e)) := by ring
            _ = b₂ ^ e * (n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α)) := by
                rw [← Real.rpow_add hn_pos, hexp]
            _ ≤ max 1 (b₂ ^ e) * M_rate :=
                mul_le_mul (le_max_right 1 _) (le_max_right _ _)
                  (Real.rpow_nonneg hn_pos.le _) (by positivity)
      have hsplit : (j + 1 : ℝ) ^ (2 * s) = (j + 1 : ℝ) ^ e * (j + 1 : ℝ) ^ (2 * β / (d : ℝ)) := by
        rw [← Real.rpow_add hj_pos]; congr 1; dsimp only [s, e]; ring
      calc ((n : ℝ) * lam j)⁻¹ ^ 2 * ⟪f₀_L2, b j⟫_ℝ ^ 2
          ≤ (c₁⁻¹ ^ 2 * (n : ℝ) ^ (-2 : ℝ) * (j + 1 : ℝ) ^ (2 * s)) * ⟪f₀_L2, b j⟫_ℝ ^ 2 :=
            mul_le_mul_of_nonneg_right hlam_inv (sq_nonneg _)
        _ = (c₁⁻¹ ^ 2 * ((n : ℝ) ^ (-2 : ℝ) * (j + 1 : ℝ) ^ e)) *
              (((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * ⟪f₀_L2, b j⟫_ℝ ^ 2) := by
            rw [hsplit]; ring
        _ ≤ (c₁⁻¹ ^ 2 * (max 1 (b₂ ^ e) * M_rate)) *
              (((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * ⟪f₀_L2, b j⟫_ℝ ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfactor (sq_nonneg _)) (hsob_nn j)
        _ = C₁ * M_rate * (((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * ⟪f₀_L2, b j⟫_ℝ ^ 2) := by
            dsimp only [C₁]; ring
    have hsum1 := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum1
    rw [sobolevNormSq_def]
    exact hsum1.trans (mul_le_mul_of_nonneg_left
      (hsob_sum.sum_le_tsum (Finset.range k) fun j _ ↦ hsob_nn j)
      (mul_nonneg (by dsimp only [C₁]; positivity)
        (le_max_of_le_left (Real.rpow_nonneg hn_pos.le _))))
  have hS2 : (∑' j : ℕ, if k ≤ j then ⟪f₀_L2, b j⟫_ℝ ^ 2 else 0) ≤
      C₂ * (M_rate + (m n : ℝ) ^ (-2 * β / (d : ℝ))) * sobolevNormSq b d β f₀_L2 := by
    have hpt2 : ∀ j : ℕ, (if k ≤ j then ⟪f₀_L2, b j⟫_ℝ ^ 2 else 0) ≤
        (k : ℝ) ^ (-2 * β / (d : ℝ)) *
          (((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * ⟪f₀_L2, b j⟫_ℝ ^ 2) := fun j ↦ by
      split_ifs with hkj
      · have hkj_r : (k : ℝ) ≤ (j + 1 : ℝ) := by exact_mod_cast (by omega : k ≤ j + 1)
        have hpow := Real.rpow_le_rpow hk_pos.le hkj_r (by positivity : 0 ≤ 2 * β / (d : ℝ))
        have hinv : 1 ≤ (k : ℝ) ^ (-2 * β / (d : ℝ)) * (j + 1 : ℝ) ^ (2 * β / (d : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hk_pos.le (-2 * β / (d : ℝ)))
          rw [← Real.rpow_add hk_pos, show -2 * β / (d : ℝ) + 2 * β / (d : ℝ) = 0 by ring,
            Real.rpow_zero] at h1
          exact h1
        calc ⟪f₀_L2, b j⟫_ℝ ^ 2 = 1 * ⟪f₀_L2, b j⟫_ℝ ^ 2 := (one_mul _).symm
          _ ≤ ((k : ℝ) ^ (-2 * β / (d : ℝ)) * (j + 1 : ℝ) ^ (2 * β / (d : ℝ))) *
                ⟪f₀_L2, b j⟫_ℝ ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
          _ = (k : ℝ) ^ (-2 * β / (d : ℝ)) *
                (((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * ⟪f₀_L2, b j⟫_ℝ ^ 2) := by ring
      · exact mul_nonneg (Real.rpow_nonneg hk_pos.le _) (hsob_nn j)
    have htail_sum : Summable fun j : ℕ ↦ if k ≤ j then ⟪f₀_L2, b j⟫_ℝ ^ 2 else 0 :=
      Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity) hpt2
        (hsob_sum.mul_left ((k : ℝ) ^ (-2 * β / (d : ℝ))))
    have h1 := htail_sum.tsum_le_tsum hpt2 (hsob_sum.mul_left ((k : ℝ) ^ (-2 * β / (d : ℝ))))
    rw [tsum_mul_left, ← sobolevNormSq_def] at h1
    have hk_le : (k : ℝ) ^ (-2 * β / (d : ℝ)) ≤
        C₂ * (M_rate + (m n : ℝ) ^ (-2 * β / (d : ℝ))) := by
      have hM_nn : 0 ≤ M_rate := le_max_of_le_left (Real.rpow_nonneg hn_pos.le _)
      rcases le_total (m n) (elbowIndex lam n) with hmJ | hJm
      · rw [show (k : ℝ) = (m n : ℝ) by simp [k, min_eq_left hmJ]]
        exact (le_add_of_nonneg_left hM_nn).trans
          (le_mul_of_one_le_left (add_nonneg hM_nn (Real.rpow_nonneg hm_pos.le _))
            (le_max_left 1 _))
      · rw [show (k : ℝ) = (elbowIndex lam n : ℝ) by simp [k, min_eq_right hJm]]
        have hneg : -2 * β / (d : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le
        have hpow := Real.rpow_le_rpow_of_nonpos
          (mul_pos hb₁ (Real.rpow_pos_of_pos hn_pos _)) hJ_bds.1 hneg
        rw [Real.mul_rpow hb₁.le (Real.rpow_nonneg hn_pos.le _),
          ← Real.rpow_mul hn_pos.le,
          show θ * (-2 * β / (d : ℝ)) = -2 * β / ((d : ℝ) + 2 * α) by
            dsimp only [θ]
            field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 2 * α ≠ 0)]] at hpow
        exact hpow.trans (mul_le_mul (le_max_right 1 _)
          ((le_max_right _ _).trans (le_add_of_nonneg_right (Real.rpow_nonneg hm_pos.le _)))
          (Real.rpow_nonneg hn_pos.le _) (by dsimp only [C₂]; positivity))
    exact h1.trans (mul_le_mul_of_nonneg_right hk_le
      (by rw [sobolevNormSq_def]; exact tsum_nonneg hsob_nn))
  have hM_le : M_rate ≤ M_rate + (m n : ℝ) ^ (-2 * β / (d : ℝ)) :=
    le_add_of_nonneg_right (Real.rpow_nonneg hm_pos.le _)
  have hS1' : ∑ j ∈ Finset.range k, ((n : ℝ) * lam j)⁻¹ ^ 2 * ⟪f₀_L2, b j⟫_ℝ ^ 2 ≤
      C₁ * (M_rate + (m n : ℝ) ^ (-2 * β / (d : ℝ))) * sobolevNormSq b d β f₀_L2 :=
    hS1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM_le (by dsimp only [C₁]; positivity))
      (by rw [sobolevNormSq_def]; exact tsum_nonneg hsob_nn))
  have hcomb : (∑ j ∈ Finset.range k, ((n : ℝ) * lam j)⁻¹ ^ 2 * ⟪f₀_L2, b j⟫_ℝ ^ 2) +
      (∑' j : ℕ, if k ≤ j then ⟪f₀_L2, b j⟫_ℝ ^ 2 else 0) ≤
      (C₁ + C₂) * (M_rate + (m n : ℝ) ^ (-2 * β / (d : ℝ))) * sobolevNormSq b d β f₀_L2 := by
    linarith
  exact hB_hi.trans ((mul_le_mul_of_nonneg_left hcomb hd₂.le).trans_eq (by ring))

private lemma poly_eventually_ge_one_of_rpow {m : ℕ → ℕ} {r : ℝ} (hr : 0 < r)
    (hm_lb : ∃ c₁ > 0, ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ^ r ≤ (m n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ m n := by
  obtain ⟨c₁, hc₁, hlb⟩ := hm_lb
  have hlim : Tendsto (fun n : ℕ ↦ c₁ * (n : ℝ) ^ r) atTop atTop :=
    Tendsto.const_mul_atTop hc₁ ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlb, hlim.eventually_ge_atTop 1] with n hmn h1
  exact_mod_cast h1.trans hmn

private lemma poly_neg_two_le_neg_two_mul_div {d : ℕ} (hd : 0 < d) {α γ : ℝ}
    (hα : 0 < α) (hγ_le : γ ≤ α) :
    (-2 : ℝ) ≤ -2 * γ / ((d : ℝ) + 2 * α) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) + 2 * α := by positivity
  rw [le_div_iff₀ hden]; linarith

private lemma poly_sobolevNormSq_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (d : ℕ) (β : ℝ) (f : Lp ℝ 2 μ) :
    0 ≤ sobolevNormSq b d β f := by
  rw [sobolevNormSq_def]
  exact tsum_nonneg fun j ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)

end PolynomialAsymptotics

section CorollaryPolyContr

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Polynomial posterior contraction (`c:polycontr`, upper contraction rate)**: for antitone
polynomially decaying eigenvalues $\lambda_j \asymp (j + 1)^{-1 - 2\alpha/d}$ and $m_n \asymp n^r$
with $d/(d+2\alpha) \le r < 1/2$, the population spectral features variational posterior contracts
around any bounded $f_0 \in \mathcal{S}^\beta$ ($\beta > 0$) at rate
$\epsilon_n = n^{-(\beta \wedge \alpha)/(d + 2\alpha)}$. -/
theorem corollary_polycontr_upper [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {d : ℕ} (hd : 0 < d) {α β r σ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hr_ge : (d : ℝ) / ((d : ℝ) + 2 * α) ≤ r) (hr_lt : r < 1 / 2) (hσ : 0 < σ)
    (hf₀_sob : InSobolevSpace b d β f₀_L2)
    {lam : ℕ → ℝ} (hlam_anti : Antitone lam)
    (hlam_poly : ∃ c₁ > 0, ∃ c₂ > 0, ∀ j : ℕ,
      c₁ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))) ≤ lam j ∧
        lam j ≤ c₂ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))))
    {m : ℕ → ℕ}
    (hm_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ r ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ c₂ * (n : ℝ) ^ r)
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, (varPostMeasure b lam σ φ (m n) ω.1 ω.2).real
        {f | M n * (n : ℝ) ^ (-(min β α) / ((d : ℝ) + 2 * α)) ≤ ‖f - f₀_L2‖}
        ∂(obsMeasure μ σ f₀ n))
      atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_pos : 0 < (d : ℝ) + 2 * α := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
  have hnn : ∀ j, 0 ≤ lam j := fun j ↦ (poly_lam_pos hlam_poly j).le
  have hsum := poly_lam_summable hd hα hlam_poly
  have hm_tendsto := poly_tendsto_sq_mul_log_div_of_rpow hr_lt hm_asymp
  obtain ⟨cm₁, hcm₁, _, _, hm_ev⟩ := hm_asymp
  have hm_ge1 := poly_eventually_ge_one_of_rpow hr0 ⟨cm₁, hcm₁, hm_ev.mono fun _ h ↦ h.1⟩
  obtain ⟨_, _, K₂, hK₂, _, _, hVW⟩ := poly_spreadTerm_varTerm_asymp hd hα hσ hlam_anti
    hlam_poly hm_ge1
  obtain ⟨CB, hCB, hB⟩ := poly_biasTerm_le b hd hα hβ hσ hlam_anti hlam_poly hm_ge1 f₀_L2 hf₀_sob
  have hsob_nn := poly_sobolevNormSq_nonneg b d β f₀_L2
  let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(min β α) / ((d : ℝ) + 2 * α))
  have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ε n :=
    (eventually_ge_atTop 1).mono fun n hn ↦
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  let C_ε : ℝ := CB * (1 + cm₁ ^ (-2 * β / (d : ℝ))) * sobolevNormSq b d β f₀_L2 +
      2 * K₂ * (1 + cm₁ ^ (-2 * α / (d : ℝ))) + 1
  have hε_dom : ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      contractionRateSq b lam σ n (m n) f₀_L2 ≤ C * (ε n) ^ 2 := by
    refine ⟨C_ε, by dsimp only [C_ε]; positivity, ?_⟩
    filter_upwards [hm_ev, hm_ge1, hVW, hB, eventually_ge_atTop 1] with n hmn hm1 hVWn hBn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hε_sq : (ε n) ^ 2 = (n : ℝ) ^ (-2 * min β α / ((d : ℝ) + 2 * α)) := by
      dsimp only [ε]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]
      congr 1; ring
    have hm_ge_elbow : cm₁ * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) ≤ (m n : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 hr_ge) hcm₁.le).trans
        hmn.1
    have hpow_m : ∀ γ : ℝ, 0 < γ → (m n : ℝ) ^ (-2 * γ / (d : ℝ)) ≤
        cm₁ ^ (-2 * γ / (d : ℝ)) * (n : ℝ) ^ (-2 * γ / ((d : ℝ) + 2 * α)) := fun γ hγ ↦ by
      have hneg : -2 * γ / (d : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le
      have h1 := Real.rpow_le_rpow_of_nonpos
        (mul_pos hcm₁ (Real.rpow_pos_of_pos hn_pos _)) hm_ge_elbow hneg
      rw [Real.mul_rpow hcm₁.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
        show (d : ℝ) / ((d : ℝ) + 2 * α) * (-2 * γ / (d : ℝ)) =
          -2 * γ / ((d : ℝ) + 2 * α) by field_simp [hd_pos.ne', hden_pos.ne']] at h1
      exact h1
    have hpow_min : ∀ γ : ℝ, min β α ≤ γ →
        (n : ℝ) ^ (-2 * γ / ((d : ℝ) + 2 * α)) ≤ (ε n) ^ 2 := fun γ hγ ↦ by
      rw [hε_sq]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1
        (div_le_div_of_nonneg_right (by linarith) hden_pos.le)
    have hn_neg2_le : (n : ℝ) ^ (-2 : ℝ) ≤ (ε n) ^ 2 := by
      rw [hε_sq]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1
        (poly_neg_two_le_neg_two_mul_div hd hα (min_le_right β α))
    have hB_le : biasTerm b lam σ n (m n) f₀_L2 ≤
        CB * (1 + cm₁ ^ (-2 * β / (d : ℝ))) * sobolevNormSq b d β f₀_L2 * (ε n) ^ 2 := by
      have h1 : max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α))) ≤ (ε n) ^ 2 :=
        max_le hn_neg2_le (hpow_min β (min_le_left β α))
      have h2 : (m n : ℝ) ^ (-2 * β / (d : ℝ)) ≤ cm₁ ^ (-2 * β / (d : ℝ)) * (ε n) ^ 2 :=
        (hpow_m β hβ).trans (mul_le_mul_of_nonneg_left (hpow_min β (min_le_left β α))
          (Real.rpow_nonneg hcm₁.le _))
      have hsum_le : max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α))) +
          (m n : ℝ) ^ (-2 * β / (d : ℝ)) ≤ (1 + cm₁ ^ (-2 * β / (d : ℝ))) * (ε n) ^ 2 := by
        linarith
      calc biasTerm b lam σ n (m n) f₀_L2
          ≤ CB * (max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α))) +
              (m n : ℝ) ^ (-2 * β / (d : ℝ))) * sobolevNormSq b d β f₀_L2 := hBn
        _ ≤ CB * ((1 + cm₁ ^ (-2 * β / (d : ℝ))) * (ε n) ^ 2) * sobolevNormSq b d β f₀_L2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hCB.le) hsob_nn
        _ = CB * (1 + cm₁ ^ (-2 * β / (d : ℝ))) * sobolevNormSq b d β f₀_L2 * (ε n) ^ 2 := by ring
    have hV_le : spreadTerm lam σ n (m n) ≤ K₂ * (1 + cm₁ ^ (-2 * α / (d : ℝ))) * (ε n) ^ 2 := by
      obtain ⟨_, hR_hi⟩ := poly_min_div_add_rpow_bounds hd hα hn_pos hm_pos
      have h1 : (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) ≤ (ε n) ^ 2 :=
        hpow_min α (min_le_right β α)
      have h2 : (m n : ℝ) ^ (-2 * α / (d : ℝ)) ≤ cm₁ ^ (-2 * α / (d : ℝ)) * (ε n) ^ 2 :=
        (hpow_m α hα).trans (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hcm₁.le _))
      have h3 : min (m n : ℝ) ((n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))) / (n : ℝ) +
          (m n : ℝ) ^ (-2 * α / (d : ℝ)) ≤ (1 + cm₁ ^ (-2 * α / (d : ℝ))) * (ε n) ^ 2 := by
        linarith
      exact hVWn.2.1.trans ((mul_le_mul_of_nonneg_left h3 hK₂.le).trans_eq (by ring))
    have hW_le := varTerm_le_spreadTerm hnn σ n (m n)
    rw [contractionRateSq_def]
    have hε_sq_nn : 0 ≤ (ε n) ^ 2 := sq_nonneg _
    dsimp only [C_ε]; linarith
  exact theorem_contraction_of_le b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd f₀_L2 hf₀_ae
    hlam_anti hnn hsum hσ hm_tendsto hε_pos hε_dom hM

/-- **Polynomial posterior contraction (`c:polycontr`, suboptimal lower bound)**: when
$\alpha = \beta$ and $m_n \asymp n^r$ with $0 < r < d/(d+2\alpha)$, there exist a bounded
measurable $f_0 \in \mathcal{S}^\alpha$ and an exponent $0 < p < \alpha/(d+2\alpha)$ such that the
variational posterior mean squared error stays $\gtrsim n^{-2p}$ and, along a strictly increasing
subsequence $n_k$, the variational posterior assigns vanishing mass to every ball of radius
$M n_k^{-p}$ around $f_0$. -/
theorem corollary_polycontr_lower [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hφ_meas : ∀ j, Measurable (φ j)) (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j)
    (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) (σ : ℝ)
    {d : ℕ} (hd : 0 < d) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hr_lt : r < (d : ℝ) / ((d : ℝ) + 2 * α))
    {lam : ℕ → ℝ}
    (hlam_poly : ∃ c₁ > 0, ∃ c₂ > 0, ∀ j : ℕ,
      c₁ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))) ≤ lam j ∧
        lam j ≤ c₂ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))))
    {m : ℕ → ℕ}
    (hm_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ r ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ c₂ * (n : ℝ) ^ r) :
    ∃ (f₀_fun : X → ℝ) (f₀_L2 : Lp ℝ 2 μ) (p_rate : ℝ),
      Measurable f₀_fun ∧ (∃ M₀, ∀ x, |f₀_fun x| ≤ M₀) ∧ (f₀_L2 : X → ℝ) =ᵐ[μ] f₀_fun ∧
      InSobolevSpace b d α f₀_L2 ∧
      0 < p_rate ∧ p_rate < α / ((d : ℝ) + 2 * α) ∧
      (∃ c > 0, ∀ᶠ n : ℕ in atTop,
        c * (n : ℝ) ^ (-2 * p_rate) ≤
          ∫ ω, ‖varPostMean b lam σ φ (m n) ω.1 ω.2 - f₀_L2‖ ^ 2 ∂(obsMeasure μ σ f₀_fun n)) ∧
      (∃ φ_sub : ℕ → ℕ, StrictMono φ_sub ∧ ∀ M > 0,
        Tendsto
          (fun k ↦ ∫ ω,
            (varPostMeasure b lam σ φ (m (φ_sub k)) ω.1 ω.2).real
              {f | ‖f - f₀_L2‖ ≤ M * ((φ_sub k : ℝ) ^ (-p_rate))}
            ∂(obsMeasure μ σ f₀_fun (φ_sub k)))
          atTop (𝓝 0)) := by
  have hnn : ∀ j, 0 ≤ lam j := fun j ↦ (poly_lam_pos hlam_poly j).le
  have hsum := poly_lam_summable hd hα hlam_poly
  obtain ⟨f₀_fun, f₀_L2, p, hf₀_meas, hf₀_bdd, hf₀_ae, hf₀_sob, hp_pos, hp_lt,
    ⟨c, hc, hmean⟩, hball⟩ :=
    theorem_badcontr b hφ_meas hφ_ae hφ_bdd σ hd hα hr hr_lt hm_asymp
  refine ⟨f₀_fun, f₀_L2, p / 2, hf₀_meas, hf₀_bdd, hf₀_ae, hf₀_sob,
    by linarith, by rw [mul_div_assoc] at hp_lt; linarith, ?_, ?_⟩
  · refine ⟨c, hc, ?_⟩
    filter_upwards [hmean (fun _ ↦ lam) (fun _ ↦ hnn)] with n hn
    simpa only [show -2 * (p / 2) = -p by ring] using hn.2
  · obtain ⟨φ_sub, hφ_mono, hφ_lim⟩ := hball (fun _ ↦ lam) (fun _ ↦ hnn) (fun _ ↦ hsum)
    refine ⟨φ_sub, hφ_mono, fun M hM ↦ ?_⟩
    refine (hφ_lim (M ^ 2) (sq_pos_of_pos hM)).2.congr' ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (φ_sub k : ℝ) := Nat.cast_pos.mpr (by omega)
    congr 1; ext ω; congr 2; ext f
    have hrhs_nn : 0 ≤ M * (φ_sub k : ℝ) ^ (-(p / 2)) :=
      mul_nonneg hM.le (Real.rpow_nonneg hk_pos.le _)
    have hsq_eq : (M * (φ_sub k : ℝ) ^ (-(p / 2))) ^ 2 = M ^ 2 * (φ_sub k : ℝ) ^ (-p) := by
      rw [mul_pow, ← Real.rpow_natCast ((φ_sub k : ℝ) ^ _) 2,
        ← Real.rpow_mul hk_pos.le, Nat.cast_ofNat]
      congr 2; ring
    change ‖f - f₀_L2‖ ^ 2 ≤ M ^ 2 * (φ_sub k : ℝ) ^ (-p) ↔
      ‖f - f₀_L2‖ ≤ M * (φ_sub k : ℝ) ^ (-(p / 2))
    rw [← hsq_eq]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (f - f₀_L2)],
      fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2⟩

end CorollaryPolyContr

section CorollaryPolyUQ

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Polynomial UQ (`c:polyuq`, Part 1)**: for antitone polynomially decaying eigenvalues
$\lambda_j \asymp (j + 1)^{-1 - 2\alpha/d}$, $m_n \asymp n^r$ with $0 < r < 1/2$, and
$0 < \alpha \le \beta$, the $M_n$-inflated $(1-\gamma)$-credible ball achieves asymptotic
frequentist coverage $1$ for every bounded $f_0 \in \mathcal{S}^\beta$ and every sequence
$M_n \to \infty$. -/
theorem corollary_polyuq_part1 [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {d : ℕ} (hd : 0 < d) {α β r σ γ : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hr0 : 0 < r) (hr1 : r < 1 / 2) (hσ : 0 < σ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hf₀_sob : InSobolevSpace b d β f₀_L2)
    {lam : ℕ → ℝ} (hlam_anti : Antitone lam)
    (hlam_poly : ∃ c₁ > 0, ∃ c₂ > 0, ∀ j : ℕ,
      c₁ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))) ≤ lam j ∧
        lam j ≤ c₂ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))))
    {m : ℕ → ℕ}
    (hm_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ r ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ c₂ * (n : ℝ) ^ r)
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
        {ω | ‖varPostMean b lam σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
          M n * credibleRadius b lam σ φ (m n) ω.1 ω.2 γ})
      atTop (𝓝 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_pos : 0 < (d : ℝ) + 2 * α := by positivity
  have hβ : 0 < β := hα.trans_le hαβ
  have hnn : ∀ j, 0 ≤ lam j := fun j ↦ (poly_lam_pos hlam_poly j).le
  have hsum := poly_lam_summable hd hα hlam_poly
  have hpos : ∃ j, 0 < lam j := ⟨0, poly_lam_pos hlam_poly 0⟩
  have hm_tendsto := poly_tendsto_sq_mul_log_div_of_rpow hr1 hm_asymp
  obtain ⟨cm₁, hcm₁, _, _, hm_ev⟩ := hm_asymp
  have hm_ge1 := poly_eventually_ge_one_of_rpow hr0 ⟨cm₁, hcm₁, hm_ev.mono fun _ h ↦ h.1⟩
  obtain ⟨K₁, hK₁, _, _, _, _, hVW⟩ := poly_spreadTerm_varTerm_asymp hd hα hσ hlam_anti
    hlam_poly hm_ge1
  obtain ⟨CB, hCB, hB⟩ := poly_biasTerm_le b hd hα hβ hσ hlam_anti hlam_poly hm_ge1 f₀_L2 hf₀_sob
  have hsob_nn := poly_sobolevNormSq_nonneg b d β f₀_L2
  have hR_bdd : ∃ C₀, ∀ᶠ n : ℕ in atTop, coverageRatio b lam σ n (m n) f₀_L2 ≤ C₀ := by
    refine ⟨2 * CB * sobolevNormSq b d β f₀_L2 / K₁ + 1, ?_⟩
    filter_upwards [hm_ge1, hVW, hB, eventually_ge_atTop 1] with n hm1 hVWn hBn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge1_r : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hm1
    have hV_pos : 0 < spreadTerm lam σ n (m n) :=
      spreadTerm_pos hnn hsum (poly_lam_pos hlam_poly 0) hσ (by omega) (m n)
    obtain ⟨hR_lo, _⟩ := poly_min_div_add_rpow_bounds hd hα hn_pos hm_pos
    have h1 : (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (poly_neg_two_le_neg_two_mul_div hd hα le_rfl)
    have h2 : (n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α)) ≤ (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1
        (div_le_div_of_nonneg_right (by linarith) hden_pos.le)
    have h3 : (m n : ℝ) ^ (-2 * β / (d : ℝ)) ≤ (m n : ℝ) ^ (-2 * α / (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1_r
        (div_le_div_of_nonneg_right (by linarith) hd_pos.le)
    set S : ℝ := min (m n : ℝ) ((n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))) / (n : ℝ) +
      (m n : ℝ) ^ (-2 * α / (d : ℝ))
    have hmax_le : max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α))) +
        (m n : ℝ) ^ (-2 * β / (d : ℝ)) ≤ 2 * S := by
      have ha : (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) ≤ S := (le_max_left _ _).trans hR_lo
      have hb : (m n : ℝ) ^ (-2 * α / (d : ℝ)) ≤ S := (le_max_right _ _).trans hR_lo
      linarith [max_le h1 h2]
    have hB_div_V : biasTerm b lam σ n (m n) f₀_L2 / spreadTerm lam σ n (m n) ≤
        2 * CB * sobolevNormSq b d β f₀_L2 / K₁ := by
      rw [div_le_div_iff₀ hV_pos hK₁]
      calc biasTerm b lam σ n (m n) f₀_L2 * K₁
          ≤ (CB * (2 * S) * sobolevNormSq b d β f₀_L2) * K₁ :=
            mul_le_mul_of_nonneg_right (hBn.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax_le hCB.le) hsob_nn)) hK₁.le
        _ = (2 * CB * sobolevNormSq b d β f₀_L2) * (K₁ * S) := by ring
        _ ≤ (2 * CB * sobolevNormSq b d β f₀_L2) * spreadTerm lam σ n (m n) :=
            mul_le_mul_of_nonneg_left hVWn.1 (by positivity)
    linarith [coverageRatio_le_bias_div_spread_add_one b hnn σ n (m n) f₀_L2 hV_pos]
  exact (theorem_coverage b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd f₀_L2 hf₀_ae
    hlam_anti hnn hsum hpos hσ hγ0 hγ1 hm_tendsto).2.1 hR_bdd M hM

/-- **Polynomial UQ (`c:polyuq`, Part 2)**: for antitone polynomially decaying eigenvalues
$\lambda_j \asymp (j + 1)^{-1 - 2\alpha/d}$, $m_n \asymp n^r$ with
$0 < r < \min(1/2, d/(d+2\alpha))$, and $0 < \alpha < \beta$, the uninflated
$(1-\gamma)$-credible ball achieves asymptotic frequentist coverage $1$ for every bounded
$f_0 \in \mathcal{S}^\beta$. -/
theorem corollary_polyuq_part2 [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {d : ℕ} (hd : 0 < d) {α β r σ γ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hr0 : 0 < r) (hr_lt : r < (d : ℝ) / ((d : ℝ) + 2 * α)) (hr1 : r < 1 / 2)
    (hσ : 0 < σ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hf₀_sob : InSobolevSpace b d β f₀_L2)
    {lam : ℕ → ℝ} (hlam_anti : Antitone lam)
    (hlam_poly : ∃ c₁ > 0, ∃ c₂ > 0, ∀ j : ℕ,
      c₁ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))) ≤ lam j ∧
        lam j ≤ c₂ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))))
    {m : ℕ → ℕ}
    (hm_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ r ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ c₂ * (n : ℝ) ^ r) :
    Tendsto
      (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
        {ω | ‖varPostMean b lam σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
          credibleRadius b lam σ φ (m n) ω.1 ω.2 γ})
      atTop (𝓝 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_pos : 0 < (d : ℝ) + 2 * α := by positivity
  have hβ : 0 < β := hα.trans hαβ
  have hnn : ∀ j, 0 ≤ lam j := fun j ↦ (poly_lam_pos hlam_poly j).le
  have hsum := poly_lam_summable hd hα hlam_poly
  have hpos : ∃ j, 0 < lam j := ⟨0, poly_lam_pos hlam_poly 0⟩
  have hm_tendsto := poly_tendsto_sq_mul_log_div_of_rpow hr1 hm_asymp
  obtain ⟨cm₁, hcm₁, cm₂, hcm₂, hm_ev⟩ := hm_asymp
  have hm_ge1 := poly_eventually_ge_one_of_rpow hr0 ⟨cm₁, hcm₁, hm_ev.mono fun _ h ↦ h.1⟩
  obtain ⟨K₁, hK₁, _, _, K₃, hK₃, hVW⟩ := poly_spreadTerm_varTerm_asymp hd hα hσ hlam_anti
    hlam_poly hm_ge1
  obtain ⟨CB, hCB, hB⟩ := poly_biasTerm_le b hd hα hβ hσ hlam_anti hlam_poly hm_ge1 f₀_L2 hf₀_sob
  have hsob_nn := poly_sobolevNormSq_nonneg b d β f₀_L2
  have h2αr : 2 * α * r / (d : ℝ) < 2 * α / ((d : ℝ) + 2 * α) := by
    have hr' := mul_lt_mul_of_pos_left hr_lt (by positivity : 0 < 2 * α / (d : ℝ))
    rwa [show 2 * α / (d : ℝ) * r = 2 * α * r / (d : ℝ) by ring,
      show 2 * α / (d : ℝ) * ((d : ℝ) / ((d : ℝ) + 2 * α)) =
        2 * α / ((d : ℝ) + 2 * α) by field_simp [hd_pos.ne', hden_pos.ne']] at hr'
  have he1_pos : 0 < 2 - 2 * α * r / (d : ℝ) := by
    linarith [(div_lt_one hden_pos).mpr (by linarith : 2 * α < (d : ℝ) + 2 * α)]
  have he2_pos : 0 < 2 * β / ((d : ℝ) + 2 * α) - 2 * α * r / (d : ℝ) := by
    linarith [div_lt_div_of_pos_right (by linarith : 2 * α < 2 * β) hden_pos]
  have he3_pos : 0 < 2 * (β - α) * r / (d : ℝ) := by
    have : 0 < β - α := sub_pos.mpr hαβ; positivity
  have he4_pos : 0 < 1 - r - 2 * α * r / (d : ℝ) := by
    have h1 : r * ((d : ℝ) + 2 * α) < (d : ℝ) := (lt_div_iff₀ hden_pos).mp hr_lt
    have h2 : r + 2 * α * r / (d : ℝ) < 1 := by
      rw [show r + 2 * α * r / (d : ℝ) = r * ((d : ℝ) + 2 * α) / (d : ℝ) by
        field_simp [hd_pos.ne']]
      exact (div_lt_one hd_pos).mpr h1
    linarith
  let e_min : ℝ := min (min (2 - 2 * α * r / (d : ℝ))
      (2 * β / ((d : ℝ) + 2 * α) - 2 * α * r / (d : ℝ)))
    (min (2 * (β - α) * r / (d : ℝ)) (1 - r - 2 * α * r / (d : ℝ)))
  have he_min_pos : 0 < e_min := lt_min (lt_min he1_pos he2_pos) (lt_min he3_pos he4_pos)
  let A_const : ℝ :=
    (CB * sobolevNormSq b d β f₀_L2 * (cm₂ ^ (2 * α / (d : ℝ)) + cm₁ ^ (-2 * (β - α) / (d : ℝ))) +
      K₃ * cm₂ * cm₂ ^ (2 * α / (d : ℝ))) / K₁
  have hR_zero : Tendsto (fun n : ℕ ↦ coverageRatio b lam σ n (m n) f₀_L2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by
        rw [coverageRatio_def]
        exact div_nonneg (add_nonneg (biasTerm_nonneg b lam σ n (m n) f₀_L2)
          (varTerm_nonneg lam σ n (m n))) (spreadTerm_nonneg hnn σ n (m n)))
      ?_ (by simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop he_min_pos).comp tendsto_natCast_atTop_atTop).const_mul A_const)
    filter_upwards [hm_ev, hm_ge1, hVW, hB, eventually_ge_atTop 1] with n hmn hm1 hVWn hBn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hV_ge_m : K₁ * (m n : ℝ) ^ (-2 * α / (d : ℝ)) ≤ spreadTerm lam σ n (m n) :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (div_nonneg
        (le_min hm_pos.le (Real.rpow_nonneg hn_pos.le _)) hn_pos.le)) hK₁.le).trans hVWn.1
    have hV_pos : 0 < spreadTerm lam σ n (m n) :=
      lt_of_lt_of_le (mul_pos hK₁ (Real.rpow_pos_of_pos hm_pos _)) hV_ge_m
    have hm_inv_rpow : ((m n : ℝ) ^ (-2 * α / (d : ℝ)))⁻¹ ≤
        cm₂ ^ (2 * α / (d : ℝ)) * (n : ℝ) ^ (2 * α * r / (d : ℝ)) := by
      rw [← Real.rpow_neg hm_pos.le, show -(-2 * α / (d : ℝ)) = 2 * α / (d : ℝ) by ring]
      have h1 := Real.rpow_le_rpow hm_pos.le hmn.2 (by positivity : 0 ≤ 2 * α / (d : ℝ))
      rwa [Real.mul_rpow hcm₂.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
        show r * (2 * α / (d : ℝ)) = 2 * α * r / (d : ℝ) by ring] at h1
    have hterm_max :
        max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α))) *
          ((m n : ℝ) ^ (-2 * α / (d : ℝ)))⁻¹ ≤
          cm₂ ^ (2 * α / (d : ℝ)) * (n : ℝ) ^ (-e_min) := by
      have h1 : (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 * α * r / (d : ℝ)) ≤ (n : ℝ) ^ (-e_min) := by
        rw [← Real.rpow_add hn_pos]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by
          have : e_min ≤ 2 - 2 * α * r / (d : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
          linarith)
      have h2 : (n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α)) * (n : ℝ) ^ (2 * α * r / (d : ℝ)) ≤
          (n : ℝ) ^ (-e_min) := by
        rw [← Real.rpow_add hn_pos]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by
          have : e_min ≤ 2 * β / ((d : ℝ) + 2 * α) - 2 * α * r / (d : ℝ) :=
            (min_le_left _ _).trans (min_le_right _ _)
          rw [show -2 * β / ((d : ℝ) + 2 * α) = -(2 * β / ((d : ℝ) + 2 * α)) by ring]; linarith)
      calc max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α))) *
            ((m n : ℝ) ^ (-2 * α / (d : ℝ)))⁻¹
          ≤ max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α))) *
              (cm₂ ^ (2 * α / (d : ℝ)) * (n : ℝ) ^ (2 * α * r / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hm_inv_rpow
              (le_max_of_le_left (Real.rpow_nonneg hn_pos.le _))
        _ = cm₂ ^ (2 * α / (d : ℝ)) *
              max ((n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 * α * r / (d : ℝ)))
                ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α)) * (n : ℝ) ^ (2 * α * r / (d : ℝ))) := by
            rw [← max_mul_of_nonneg _ _ (Real.rpow_nonneg hn_pos.le _)]; ring
        _ ≤ cm₂ ^ (2 * α / (d : ℝ)) * (n : ℝ) ^ (-e_min) :=
            mul_le_mul_of_nonneg_left (max_le h1 h2) (Real.rpow_nonneg hcm₂.le _)
    have hterm_m : (m n : ℝ) ^ (-2 * β / (d : ℝ)) * ((m n : ℝ) ^ (-2 * α / (d : ℝ)))⁻¹ ≤
        cm₁ ^ (-2 * (β - α) / (d : ℝ)) * (n : ℝ) ^ (-e_min) := by
      rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos,
        show -2 * β / (d : ℝ) + -(-2 * α / (d : ℝ)) = -2 * (β - α) / (d : ℝ) by ring]
      have h1 := Real.rpow_le_rpow_of_nonpos
        (mul_pos hcm₁ (Real.rpow_pos_of_pos hn_pos _)) hmn.1
        (show (-2 * (β - α) / (d : ℝ)) ≤ 0 from
          div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le)
      rw [Real.mul_rpow hcm₁.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
        show r * (-2 * (β - α) / (d : ℝ)) = -(2 * (β - α) * r / (d : ℝ)) by ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by
        have : e_min ≤ 2 * (β - α) * r / (d : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
        linarith)) (Real.rpow_nonneg hcm₁.le _))
    have hterm_W : varTerm lam σ n (m n) * ((m n : ℝ) ^ (-2 * α / (d : ℝ)))⁻¹ ≤
        K₃ * cm₂ * cm₂ ^ (2 * α / (d : ℝ)) * (n : ℝ) ^ (-e_min) := by
      have hW_le : varTerm lam σ n (m n) ≤ K₃ * cm₂ * (n : ℝ) ^ (r - 1) := by
        have h1 : min (m n : ℝ) ((n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))) / (n : ℝ) ≤
            cm₂ * (n : ℝ) ^ (r - 1) :=
          ((div_le_div_of_nonneg_right ((min_le_left _ _).trans hmn.2) hn_pos.le).trans_eq
            (by rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos,
              sub_eq_add_neg]))
        exact hVWn.2.2.trans ((mul_le_mul_of_nonneg_left h1 hK₃.le).trans_eq (by ring))
      calc varTerm lam σ n (m n) * ((m n : ℝ) ^ (-2 * α / (d : ℝ)))⁻¹
          ≤ (K₃ * cm₂ * (n : ℝ) ^ (r - 1)) *
              (cm₂ ^ (2 * α / (d : ℝ)) * (n : ℝ) ^ (2 * α * r / (d : ℝ))) :=
            mul_le_mul hW_le hm_inv_rpow (inv_nonneg.mpr (Real.rpow_nonneg hm_pos.le _))
              (by positivity)
        _ = K₃ * cm₂ * cm₂ ^ (2 * α / (d : ℝ)) * (n : ℝ) ^ (r - 1 + 2 * α * r / (d : ℝ)) := by
            rw [mul_mul_mul_comm, ← Real.rpow_add hn_pos]
        _ ≤ K₃ * cm₂ * cm₂ ^ (2 * α / (d : ℝ)) * (n : ℝ) ^ (-e_min) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by
              have : e_min ≤ 1 - r - 2 * α * r / (d : ℝ) :=
                (min_le_right _ _).trans (min_le_right _ _)
              linarith)) (by positivity)
    have hB_mul : biasTerm b lam σ n (m n) f₀_L2 * ((m n : ℝ) ^ (-2 * α / (d : ℝ)))⁻¹ ≤
        CB * sobolevNormSq b d β f₀_L2 *
          (cm₂ ^ (2 * α / (d : ℝ)) + cm₁ ^ (-2 * (β - α) / (d : ℝ))) * (n : ℝ) ^ (-e_min) := by
      calc biasTerm b lam σ n (m n) f₀_L2 * ((m n : ℝ) ^ (-2 * α / (d : ℝ)))⁻¹
          ≤ CB * sobolevNormSq b d β f₀_L2 *
              (max ((n : ℝ) ^ (-2 : ℝ)) ((n : ℝ) ^ (-2 * β / ((d : ℝ) + 2 * α))) *
                ((m n : ℝ) ^ (-2 * α / (d : ℝ)))⁻¹ +
              (m n : ℝ) ^ (-2 * β / (d : ℝ)) * ((m n : ℝ) ^ (-2 * α / (d : ℝ)))⁻¹) :=
            (mul_le_mul_of_nonneg_right hBn
              (inv_nonneg.mpr (Real.rpow_nonneg hm_pos.le _))).trans_eq (by ring)
        _ ≤ CB * sobolevNormSq b d β f₀_L2 *
              (cm₂ ^ (2 * α / (d : ℝ)) * (n : ℝ) ^ (-e_min) +
                cm₁ ^ (-2 * (β - α) / (d : ℝ)) * (n : ℝ) ^ (-e_min)) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm_max hterm_m) (by positivity)
        _ = CB * sobolevNormSq b d β f₀_L2 *
              (cm₂ ^ (2 * α / (d : ℝ)) + cm₁ ^ (-2 * (β - α) / (d : ℝ))) * (n : ℝ) ^ (-e_min) := by
            ring
    rw [coverageRatio_def]
    have hnum_le : (biasTerm b lam σ n (m n) f₀_L2 + varTerm lam σ n (m n)) *
        ((m n : ℝ) ^ (-2 * α / (d : ℝ)))⁻¹ ≤ K₁ * A_const * (n : ℝ) ^ (-e_min) := by
      rw [add_mul, show K₁ * A_const =
        CB * sobolevNormSq b d β f₀_L2 *
          (cm₂ ^ (2 * α / (d : ℝ)) + cm₁ ^ (-2 * (β - α) / (d : ℝ))) +
          K₃ * cm₂ * cm₂ ^ (2 * α / (d : ℝ)) by dsimp only [A_const]; field_simp [hK₁.ne']]
      linarith
    rw [div_le_iff₀ hV_pos]
    have hne : (m n : ℝ) ^ (-2 * α / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    calc biasTerm b lam σ n (m n) f₀_L2 + varTerm lam σ n (m n)
        = ((biasTerm b lam σ n (m n) f₀_L2 + varTerm lam σ n (m n)) *
            ((m n : ℝ) ^ (-2 * α / (d : ℝ)))⁻¹) * (m n : ℝ) ^ (-2 * α / (d : ℝ)) := by
          field_simp [hne]
      _ ≤ (K₁ * A_const * (n : ℝ) ^ (-e_min)) * (m n : ℝ) ^ (-2 * α / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hnum_le (Real.rpow_nonneg hm_pos.le _)
      _ = A_const * (n : ℝ) ^ (-e_min) * (K₁ * (m n : ℝ) ^ (-2 * α / (d : ℝ))) := by ring
      _ ≤ A_const * (n : ℝ) ^ (-e_min) * spreadTerm lam σ n (m n) :=
          mul_le_mul_of_nonneg_left hV_ge_m (by dsimp only [A_const]; positivity)
  exact (theorem_coverage b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd f₀_L2 hf₀_ae
    hlam_anti hnn hsum hpos hσ hγ0 hγ1 hm_tendsto).1 hR_zero

/-- **Polynomial UQ (`c:polyuq`, Part 3)**: for antitone polynomially decaying eigenvalues
$\lambda_j \asymp (j + 1)^{-1 - 2\alpha/d}$, $m_n \asymp n^r$ with $0 < r < 1/2$, and
$0 < \beta < \alpha$, there exists a bounded measurable $f_0 \in \mathcal{S}^\beta$
(constructed via `lacunaryLp`) such that the $M$-inflated $(1-\gamma)$-credible ball has
asymptotic frequentist coverage $0$ for every constant $M > 0$. -/
theorem corollary_polyuq_part3 [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {d : ℕ} (hd : 0 < d) {α β r σ γ : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hr0 : 0 < r) (hr1 : r < 1 / 2) (hσ : 0 < σ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {lam : ℕ → ℝ} (hlam_anti : Antitone lam)
    (hlam_poly : ∃ c₁ > 0, ∃ c₂ > 0, ∀ j : ℕ,
      c₁ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))) ≤ lam j ∧
        lam j ≤ c₂ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))))
    {m : ℕ → ℕ}
    (hm_asymp : ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ r ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ c₂ * (n : ℝ) ^ r) :
    ∃ (f₀_fun : X → ℝ) (f₀_L2 : Lp ℝ 2 μ),
      Measurable f₀_fun ∧ (∃ M₀, ∀ x, |f₀_fun x| ≤ M₀) ∧ (f₀_L2 : X → ℝ) =ᵐ[μ] f₀_fun ∧
      InSobolevSpace b d β f₀_L2 ∧
      ∀ M > 0, Tendsto
        (fun n : ℕ ↦ (obsMeasure μ σ f₀_fun n).real
          {ω | ‖varPostMean b lam σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
            M * credibleRadius b lam σ φ (m n) ω.1 ω.2 γ})
        atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα : 0 < α := hβ.trans hβα
  have hlam0 : 0 < lam 0 := poly_lam_pos hlam_poly 0
  have hnn : ∀ j, 0 ≤ lam j := fun j ↦ (poly_lam_pos hlam_poly j).le
  have hsum := poly_lam_summable hd hα hlam_poly
  have hm_tendsto := poly_tendsto_sq_mul_log_div_of_rpow hr1 hm_asymp
  let q : ℝ := (β / (d : ℝ) + α / (d : ℝ)) / 2
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hβd_lt_q : β / (d : ℝ) < q := by
    have : β / (d : ℝ) < α / (d : ℝ) := div_lt_div_of_pos_right hβα hd_pos
    dsimp only [q]; linarith
  have hq_lt_αd : q < α / (d : ℝ) := by
    have : β / (d : ℝ) < α / (d : ℝ) := div_lt_div_of_pos_right hβα hd_pos
    dsimp only [q]; linarith
  let f₀_fun : X → ℝ := lacunaryFun φ q; let f₀_L2 : Lp ℝ 2 μ := lacunaryLp b q
  have hf₀_meas : Measurable f₀_fun := measurable_lacunaryFun hq_pos hφ_meas hφ_bdd
  obtain ⟨M₀, hM₀⟩ := abs_lacunaryFun_le hq_pos hφ_bdd
  have hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀_fun :=
    lacunaryLp_ae_eq_lacunaryFun b hq_pos hφ_ae hφ_bdd
  refine ⟨f₀_fun, f₀_L2, hf₀_meas, ⟨M₀, hM₀⟩, hf₀_ae, inSobolevSpace_lacunaryLp b hq_pos hβd_lt_q,
    ?_⟩
  obtain ⟨cm₁, hcm₁, _, _, hm_ev⟩ := hm_asymp
  obtain ⟨b₁, hb₁, b₂, hb₂, helb⟩ := poly_elbowIndex_asymp hd hα hlam_anti hlam_poly
  obtain ⟨_, _, c₂, hc₂, hbd⟩ := hlam_poly
  set s : ℝ := 1 + 2 * α / (d : ℝ); set θ : ℝ := (d : ℝ) / ((d : ℝ) + 2 * α)
  have hs : 1 < s := by dsimp only [s]; linarith [show 0 < 2 * α / (d : ℝ) by positivity]
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  obtain ⟨_, _, a₂, ha₂, htail⟩ := poly_rpow_tail_asymp hs
  let k_seq : ℕ → ℕ := fun n ↦ min (m n) (elbowIndex lam n)
  have hk_atTop : Tendsto (fun n : ℕ ↦ (k_seq n : ℝ)) atTop atTop := by
    have hm_top : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop :=
      tendsto_atTop_mono' atTop (hm_ev.mono fun _ h ↦ h.1)
        (Tendsto.const_mul_atTop hcm₁
          ((tendsto_rpow_atTop hr0).comp tendsto_natCast_atTop_atTop))
    have hJ_top : Tendsto (fun n : ℕ ↦ (elbowIndex lam n : ℝ)) atTop atTop :=
      tendsto_atTop_mono' atTop (helb.mono fun _ h ↦ h.1)
        (Tendsto.const_mul_atTop hb₁
          ((tendsto_rpow_atTop hθ_pos).comp tendsto_natCast_atTop_atTop))
    refine tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [hm_top.eventually_ge_atTop B, hJ_top.eventually_ge_atTop B] with n h1 h2
    simp only [k_seq, Nat.cast_min, le_min_iff]; exact ⟨h1, h2⟩
  let c_num : ℝ := (σ ^ 2 / (σ ^ 2 + 1)) ^ 2 * (2 : ℝ) ^ (-2 * q)
  let c_den : ℝ := max 1 (σ⁻¹ ^ 2) * (b₂ * b₂ ^ (2 * α / (d : ℝ)) + c₂ * a₂)
  have hc_num : 0 < c_num := by dsimp only [c_num]; positivity
  have hc_den : 0 < c_den := by
    have : 0 < max 1 (σ⁻¹ ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp only [c_den]; positivity
  have hexp_pos : 0 < 2 * α / (d : ℝ) - 2 * q := by
    linarith [show 2 * (α / (d : ℝ)) = 2 * α / (d : ℝ) by ring]
  have hR_top : Tendsto (fun n : ℕ ↦ coverageRatio b lam σ n (m n) f₀_L2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop (div_pos hc_num hc_den)
        ((tendsto_rpow_atTop hexp_pos).comp hk_atTop))
    filter_upwards [hk_atTop.eventually_ge_atTop 1, helb, eventually_ge_atTop 1]
      with n hk1_r hJ_bds hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1 : 1 ≤ k_seq n := by exact_mod_cast hk1_r
    have hk_pos : (0 : ℝ) < (k_seq n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hV_pos : 0 < spreadTerm lam σ n (m n) :=
      spreadTerm_pos hnn hsum hlam0 hσ (by omega) (m n)
    have hB_lo : c_num * (k_seq n : ℝ) ^ (-2 * q) ≤ biasTerm b lam σ n (m n) f₀_L2 := by
      have h1 := (biasTerm_asymp b hlam_anti hnn hsum hσ n (m n) f₀_L2).1
      have h2 := tail_sq_lacunaryLp_ge b hq_pos hk1
      rw [Real.mul_rpow (by norm_num) hk_pos.le] at h2
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k_seq n),
          ((n : ℝ) * lam j)⁻¹ ^ 2 * ⟪f₀_L2, b j⟫_ℝ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      exact ((mul_le_mul_of_nonneg_left (h2.trans (le_add_of_nonneg_left hsum_nn))
        (sq_nonneg _)).trans h1).trans_eq' (by dsimp only [c_num]; ring)
    have hV_hi : spreadTerm lam σ n (m n) ≤ c_den * (k_seq n : ℝ) ^ (-2 * α / (d : ℝ)) := by
      have h1 := (spreadTerm_asymp hlam_anti hnn hsum hσ (n := n) (by omega) (m n)).2
      obtain ⟨hid1, hid2⟩ := poly_rpow_elbow_ident hd hα hn_pos
      have hk_le_J : (k_seq n : ℝ) ≤ b₂ * (n : ℝ) ^ θ :=
        (by exact_mod_cast min_le_right (m n) (elbowIndex lam n) :
          (k_seq n : ℝ) ≤ (elbowIndex lam n : ℝ)).trans hJ_bds.2
      have hk_div_le : (k_seq n : ℝ) / (n : ℝ) ≤
          b₂ * b₂ ^ (2 * α / (d : ℝ)) * (k_seq n : ℝ) ^ (-2 * α / (d : ℝ)) := by
        have hpow := Real.rpow_le_rpow_of_nonpos hk_pos hk_le_J
          (show (-2 * α / (d : ℝ)) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le)
        rw [Real.mul_rpow hb₂.le (Real.rpow_nonneg hn_pos.le _), hid1] at hpow
        have hn_le_k : (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) ≤
            b₂ ^ (2 * α / (d : ℝ)) * (k_seq n : ℝ) ^ (-2 * α / (d : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hb₂.le (2 * α / (d : ℝ)))
          rwa [← mul_assoc, ← Real.rpow_add hb₂,
            show 2 * α / (d : ℝ) + -2 * α / (d : ℝ) = 0 by ring, Real.rpow_zero, one_mul] at hmul
        calc (k_seq n : ℝ) / (n : ℝ) ≤ (b₂ * (n : ℝ) ^ θ) / (n : ℝ) :=
              div_le_div_of_nonneg_right hk_le_J hn_pos.le
          _ = b₂ * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) := by rw [mul_div_assoc, hid2]
          _ ≤ b₂ * b₂ ^ (2 * α / (d : ℝ)) * (k_seq n : ℝ) ^ (-2 * α / (d : ℝ)) :=
              (mul_le_mul_of_nonneg_left hn_le_k hb₂.le).trans_eq (by ring)
      have hsum_tl : Summable fun j : ℕ ↦ if k_seq n ≤ j then lam j else 0 :=
        (hsum.indicator {j : ℕ | k_seq n ≤ j}).congr fun j ↦ by simp [Set.indicator]
      have hsum_tp : Summable fun j : ℕ ↦ if k_seq n ≤ j then ((j + 1 : ℝ) ^ (-s)) else 0 :=
        ((poly_rpow_summable hs).indicator {j : ℕ | k_seq n ≤ j}).congr fun j ↦ by
          simp [Set.indicator]
      have htail_le : (∑' j : ℕ, if k_seq n ≤ j then lam j else 0) ≤
          c₂ * a₂ * (k_seq n : ℝ) ^ (-2 * α / (d : ℝ)) := by
        have ht1 := hsum_tl.tsum_le_tsum (fun j ↦ by split_ifs <;> [exact (hbd j).2; simp])
          (hsum_tp.mul_left c₂)
        rw [tsum_mul_left] at ht1
        have ht2 := (htail (k_seq n) hk1).2
        rw [show 1 - s = -2 * α / (d : ℝ) by dsimp only [s]; ring] at ht2
        exact ht1.trans ((mul_le_mul_of_nonneg_left ht2 hc₂.le).trans_eq (by ring))
      exact h1.trans ((mul_le_mul_of_nonneg_left (add_le_add hk_div_le htail_le)
        (le_trans zero_le_one (le_max_left _ _))).trans_eq (by dsimp only [c_den]; ring))
    have hBV_ge : c_num / c_den * (k_seq n : ℝ) ^ (2 * α / (d : ℝ) - 2 * q) ≤
        biasTerm b lam σ n (m n) f₀_L2 / spreadTerm lam σ n (m n) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hc_den hV_pos]
      calc c_num * (k_seq n : ℝ) ^ (2 * α / (d : ℝ) - 2 * q) * spreadTerm lam σ n (m n)
          ≤ c_num * (k_seq n : ℝ) ^ (2 * α / (d : ℝ) - 2 * q) *
              (c_den * (k_seq n : ℝ) ^ (-2 * α / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hV_hi (by positivity)
        _ = (c_num * (k_seq n : ℝ) ^ (-2 * q)) * c_den := by
            rw [show c_num * (k_seq n : ℝ) ^ (2 * α / (d : ℝ) - 2 * q) *
                (c_den * (k_seq n : ℝ) ^ (-2 * α / (d : ℝ))) =
              c_num * ((k_seq n : ℝ) ^ (2 * α / (d : ℝ) - 2 * q) *
                (k_seq n : ℝ) ^ (-2 * α / (d : ℝ))) * c_den by ring,
              ← Real.rpow_add hk_pos,
              show 2 * α / (d : ℝ) - 2 * q + -2 * α / (d : ℝ) = -2 * q by ring]
        _ ≤ biasTerm b lam σ n (m n) f₀_L2 * c_den := mul_le_mul_of_nonneg_right hB_lo hc_den.le
    exact hBV_ge.trans (bias_div_spread_le_coverageRatio b hnn σ n (m n) f₀_L2)
  exact (theorem_coverage b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hM₀ f₀_L2 hf₀_ae
    hlam_anti hnn hsum ⟨0, hlam0⟩ hσ hγ0 hγ1 hm_tendsto).2.2 hR_top

/-- **Polynomial UQ (`c:polyuq`, credible ball radius upper bound)**: for antitone polynomially
decaying eigenvalues $\lambda_j \asymp (j + 1)^{-1 - 2\alpha/d}$ and any $m_n$ satisfying
$m_n \gtrsim n^{d/(d+2\alpha)}$ and $m_n^2 n^{-1} \log n \to 0$, there exists $C > 0$
(independent of $f_0$) such that for every measurable $f_0 : \mathcal{X} \to \mathbb{R}$,
$\mathrm{P}_0(\rho_n \le C n^{-\alpha/(d + 2\alpha)}) \to 1$. -/
theorem corollary_polyuq_radius [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {d : ℕ} (hd : 0 < d) {α σ γ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hγ0 : 0 < γ)
    {lam : ℕ → ℝ} (hlam_anti : Antitone lam)
    (hlam_poly : ∃ c₁ > 0, ∃ c₂ > 0, ∀ j : ℕ,
      c₁ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))) ≤ lam j ∧
        lam j ≤ c₂ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / (d : ℝ)))))
    {m : ℕ → ℕ}
    (hm_lb : ∃ c₁ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α)) ≤ (m n : ℝ))
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0)) :
    ∃ C > 0, ∀ (f₀ : X → ℝ), Measurable f₀ →
      Tendsto
        (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
          {ω | credibleRadius b lam σ φ (m n) ω.1 ω.2 γ ≤
            C * (n : ℝ) ^ (-α / ((d : ℝ) + 2 * α))})
        atTop (𝓝 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_pos : 0 < (d : ℝ) + 2 * α := by positivity
  have hnn : ∀ j, 0 ≤ lam j := fun j ↦ (poly_lam_pos hlam_poly j).le
  have hsum := poly_lam_summable hd hα hlam_poly
  obtain ⟨cm₁, hcm₁, hlb⟩ := hm_lb
  have hm_ge1 := poly_eventually_ge_one_of_rpow (by positivity : 0 < (d : ℝ) / ((d : ℝ) + 2 * α))
    ⟨cm₁, hcm₁, hlb⟩
  obtain ⟨_, _, K₂, hK₂, _, _, hVW⟩ := poly_spreadTerm_varTerm_asymp hd hα hσ hlam_anti
    hlam_poly hm_ge1
  let K : ℝ := K₂ * (1 + cm₁ ^ (-2 * α / (d : ℝ)))
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let C : ℝ := Real.sqrt (credibleRadiusUpperConst σ γ * K)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (mul_pos (credibleRadiusUpperConst_pos σ hγ0) hK_pos)
  refine ⟨C, hC_pos, fun f₀ hf₀ ↦ ?_⟩
  have hup := theorem_radius_upper_event_tendsto b hCφ hφ_meas hφ_ae hφ_bdd
    (lam := fun _ ↦ lam) (fun _ ↦ hnn) (fun _ ↦ hsum) hσ hγ0 hm_tendsto hf₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hup tendsto_const_nhds ?_ ?_
  · filter_upwards [hlb, hm_ge1, hVW, eventually_ge_atTop 1] with n hmn hm1 hVWn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) :=
      isProbabilityMeasure_obsMeasure μ σ hf₀ n
    obtain ⟨_, hR_hi⟩ := poly_min_div_add_rpow_bounds hd hα hn_pos hm_pos
    have hm_rpow : (m n : ℝ) ^ (-2 * α / (d : ℝ)) ≤
        cm₁ ^ (-2 * α / (d : ℝ)) * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos
        (mul_pos hcm₁ (Real.rpow_pos_of_pos hn_pos _)) hmn
        (show (-2 * α / (d : ℝ)) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le)
      rwa [Real.mul_rpow hcm₁.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
        show (d : ℝ) / ((d : ℝ) + 2 * α) * (-2 * α / (d : ℝ)) =
          -2 * α / ((d : ℝ) + 2 * α) by field_simp [hd_pos.ne', hden_pos.ne']] at h1
    have hsum_le : min (m n : ℝ) ((n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 2 * α))) / (n : ℝ) +
        (m n : ℝ) ^ (-2 * α / (d : ℝ)) ≤
        (1 + cm₁ ^ (-2 * α / (d : ℝ))) * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) := by
      linarith
    have hV_le : spreadTerm lam σ n (m n) ≤ K * (n : ℝ) ^ (-2 * α / ((d : ℝ) + 2 * α)) :=
      hVWn.2.1.trans ((mul_le_mul_of_nonneg_left hsum_le hK₂.le).trans_eq
        (by dsimp only [K]; ring))
    refine measureReal_mono fun ω hω ↦ ?_
    have hsq : credibleRadius b lam σ φ (m n) ω.1 ω.2 γ ^ 2 ≤
        (C * (n : ℝ) ^ (-α / ((d : ℝ) + 2 * α))) ^ 2 := by
      have h1 := hω.trans (mul_le_mul_of_nonneg_left hV_le (credibleRadiusUpperConst_pos σ hγ0).le)
      refine h1.trans_eq ?_
      rw [mul_pow, show C ^ 2 = credibleRadiusUpperConst σ γ * K from
          Real.sq_sqrt (mul_nonneg (credibleRadiusUpperConst_pos σ hγ0).le hK_pos.le),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat,
        show -α / ((d : ℝ) + 2 * α) * 2 = -2 * α / ((d : ℝ) + 2 * α) by ring]
      ring
    have hrhs_nn : 0 ≤ C * (n : ℝ) ^ (-α / ((d : ℝ) + 2 * α)) :=
      mul_nonneg hC_pos.le (Real.rpow_nonneg hn_pos.le _)
    have hrad_nn : 0 ≤ credibleRadius b lam σ φ (m n) ω.1 ω.2 γ :=
      credibleRadius_nonneg b lam σ φ (m n) ω.1 ω.2 γ
    change credibleRadius b lam σ φ (m n) ω.1 ω.2 γ ≤ C * (n : ℝ) ^ (-α / ((d : ℝ) + 2 * α))
    nlinarith
  · filter_upwards with n
    have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) :=
      isProbabilityMeasure_obsMeasure μ σ hf₀ n
    simp

end CorollaryPolyUQ

end Papers.arxiv_2212_11031

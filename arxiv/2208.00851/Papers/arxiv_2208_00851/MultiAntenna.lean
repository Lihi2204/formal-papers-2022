module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chouaib Bencheikh Lehocine, Erik G. Ström,
   Fredrik Brännström, "Antenna Combiner for Periodic Broadcast V2V Communication Under Relaxed
   Worst-Case Propagation", arXiv:2208.00851 (v1), https://arxiv.org/abs/2208.00851. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00851.PhaseSets

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases

/-!
# Multi-Antenna Sum-SNR and Worst-Case Optimality (Section II)

This module formalizes Section II of Lehocine–Ström–Brännström (`arXiv:2208.00851v1`), under
standard Lean axioms:

1. **Packet SNR and normalized sum-SNR**: `packetSNR`, `crossTermJ`, `normSumSNR`, and the
   trigonometric sum identity `sumPacketSNR_eq_normSumSNR` (`eq:SNRk`, `eq:S:GplusJ`, `eq:J`).
2. **Orthogonal phase-slope cancellation**: `sum_cos_eq_zero_of_mem_optimalPhaseSet`,
   `crossTermJ_eq_zero_of_optimalSlope` (`eq:optimality:condition`), and
   `exists_optimal_phaseSlopes` for $L \le K$.
3. **Minimax worst-case sum-SNR**: `sup_inf_normSumSNR_eq` (`eq:optim`) and its two-antenna
   specialization `optimal_two_antenna_slopes`.

## Main declarations

* `Papers.arxiv_2208_00851.packetSNR`, `Papers.arxiv_2208_00851.crossTermJ`,
  `Papers.arxiv_2208_00851.normSumSNR`
* `Papers.arxiv_2208_00851.sumPacketSNR_eq_normSumSNR`
* `Papers.arxiv_2208_00851.sum_cos_eq_zero_of_mem_optimalPhaseSet`
* `Papers.arxiv_2208_00851.crossTermJ_eq_zero_of_optimalSlope`
* `Papers.arxiv_2208_00851.exists_optimal_phaseSlopes`
* `Papers.arxiv_2208_00851.sup_inf_normSumSNR_eq`
* `Papers.arxiv_2208_00851.optimal_two_antenna_slopes`

## Source correspondence

* `eq:SNRk`, `eq:S:GplusJ`, `eq:J`: `packetSNR`, `normSumSNR`, `crossTermJ`,
  `sumPacketSNR_eq_normSumSNR`
* `eq:optim`, `eq:optimality:condition`: `crossTermJ_eq_zero_of_optimalSlope`,
  `exists_optimal_phaseSlopes`, `sup_inf_normSumSNR_eq`, `optimal_two_antenna_slopes`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_00851

open Real Complex Finset Set

section WorstCaseMultiAntenna

/-- Packet-$k$ SNR under constant single-dominant-path propagation (`eq:SNRk`):
$\gamma_k = \frac{P_r}{L \sigma_n^2}
  \left|\sum_{l=0}^{L-1} |g_l(\phi)| \mathrm{e}^{-\jmath(\psi_l - \alpha_l k T)}\right|^2$. -/
noncomputable def packetSNR (L : ℕ) (Pr σn T : ℝ) (g : Fin L → ℂ)
    (α ψ : Fin L → ℝ) (k : ℕ) : ℝ :=
  Pr / ((L : ℝ) * σn ^ 2) *
    ‖∑ l : Fin L, (‖g l‖ : ℂ) *
      Complex.exp (-Complex.I * (((ψ l - α l * (k : ℝ) * T : ℝ) : ℂ)))‖ ^ 2

lemma packetSNR_def (L : ℕ) (Pr σn T : ℝ) (g : Fin L → ℂ)
    (α ψ : Fin L → ℝ) (k : ℕ) :
    packetSNR L Pr σn T g α ψ k =
      Pr / ((L : ℝ) * σn ^ 2) *
        ‖∑ l : Fin L, (‖g l‖ : ℂ) *
          Complex.exp (-Complex.I * (((ψ l - α l * (k : ℝ) * T : ℝ) : ℂ)))‖ ^ 2 := rfl

/-- Cross-correlation term $J(\phi, \boldsymbol{\alpha}, \boldsymbol{\psi})$ (`eq:J`). -/
noncomputable def crossTermJ (L K : ℕ) (T : ℝ) (g : Fin L → ℂ) (α ψ : Fin L → ℝ) : ℝ :=
  (2 / (L : ℝ)) *
    ∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m),
      ‖g l‖ * ‖g m‖ *
        ∑ k ∈ Finset.range K,
          Real.cos (ψ m - ψ l - (α m - α l) * (k : ℝ) * T)

lemma crossTermJ_def (L K : ℕ) (T : ℝ) (g : Fin L → ℂ) (α ψ : Fin L → ℝ) :
    crossTermJ L K T g α ψ =
      (2 / (L : ℝ)) *
        ∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m),
          ‖g l‖ * ‖g m‖ *
            ∑ k ∈ Finset.range K,
              Real.cos (ψ m - ψ l - (α m - α l) * (k : ℝ) * T) := rfl

/-- Normalized sum-SNR $S(\phi, \boldsymbol{\alpha}, \boldsymbol{\psi})$ (`eq:S:GplusJ`). -/
noncomputable def normSumSNR (L K : ℕ) (T : ℝ) (g : Fin L → ℂ) (α ψ : Fin L → ℝ) : ℝ :=
  (K : ℝ) * (∑ l : Fin L, ‖g l‖ ^ 2 / (L : ℝ)) + crossTermJ L K T g α ψ

lemma normSumSNR_def (L K : ℕ) (T : ℝ) (g : Fin L → ℂ) (α ψ : Fin L → ℝ) :
    normSumSNR L K T g α ψ =
      (K : ℝ) * (∑ l : Fin L, ‖g l‖ ^ 2 / (L : ℝ)) + crossTermJ L K T g α ψ := rfl

private lemma normSq_sum_ofReal_mul_exp {L : ℕ} (r : Fin L → ℝ) (θ : Fin L → ℝ) :
    ‖∑ l : Fin L, (r l : ℂ) * Complex.exp (-Complex.I * (θ l : ℂ))‖ ^ 2 =
      ∑ l : Fin L, r l ^ 2 +
        2 * ∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m),
          r l * r m * Real.cos (θ m - θ l) := by
  let z : ℂ := ∑ l : Fin L, (r l : ℂ) * Complex.exp (-Complex.I * (θ l : ℂ))
  have hz : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']
    norm_cast
  have hre : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
    rw [hz, Complex.ofReal_re]
  rw [hre]
  have hprod : z * starRingEnd ℂ z =
      ∑ l : Fin L, ∑ m : Fin L,
        ((r l * r m : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ m - θ l : ℝ) : ℂ)) := by
    dsimp [z]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg]
    have hexp : Complex.exp (-Complex.I * (θ l : ℂ)) * Complex.exp (Complex.I * (θ m : ℂ)) =
        Complex.exp (Complex.I * ((θ m - θ l : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((r l : ℂ) * Complex.exp (-Complex.I * (θ l : ℂ))) *
          ((r m : ℂ) * Complex.exp (Complex.I * (θ m : ℂ)))
        = ((r l * r m : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (θ l : ℂ)) * Complex.exp (Complex.I * (θ m : ℂ))) := by
          push_cast; ring
      _ = ((r l * r m : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ m - θ l : ℝ) : ℂ)) := by
          rw [hexp]
  rw [hprod]
  simp only [Complex.re_sum, Complex.re_ofReal_mul]
  have hcos : ∀ l m : Fin L,
      (Complex.exp (Complex.I * ((θ m - θ l : ℝ) : ℂ))).re = Real.cos (θ m - θ l) := fun l m ↦ by
    rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]
  simp_rw [hcos]
  have hsplit : ∀ l : Fin L, ∑ m : Fin L, r l * r m * Real.cos (θ m - θ l) =
      r l ^ 2 + ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m),
          r l * r m * Real.cos (θ m - θ l) +
        ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m < l),
          r l * r m * Real.cos (θ m - θ l) := by
    intro l
    have hdiag : r l ^ 2 = r l * r l * Real.cos (θ l - θ l) := by simp [sq]
    rw [hdiag, ← Finset.sum_filter_add_sum_filter_not (Finset.univ) (fun m : Fin L ↦ m = l)]
    have heq : Finset.univ.filter (fun m : Fin L ↦ m = l) = {l} := by ext m; simp
    rw [heq, Finset.sum_singleton]
    have hne : Finset.univ.filter (fun m : Fin L ↦ ¬ m = l) =
        Finset.univ.filter (fun m : Fin L ↦ l < m) ∪
          Finset.univ.filter (fun m : Fin L ↦ m < l) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt.trans or_comm
    have hdisj : Disjoint (Finset.univ.filter (fun m : Fin L ↦ l < m))
        (Finset.univ.filter (fun m : Fin L ↦ m < l)) := by
      rw [Finset.disjoint_filter]
      intro m _ h1 h2
      exact lt_asymm h1 h2
    rw [hne, Finset.sum_union hdisj]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m < l),
        r l * r m * Real.cos (θ m - θ l)) =
      ∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m),
        r l * r m * Real.cos (θ m - θ l) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with h
    · rw [Real.cos_sub, Real.cos_sub]
      ring
    · rfl
  rw [hswap]
  ring

/-- Normalization of packet SNRs yields `normSumSNR` (`eq:S:GplusJ`). -/
theorem sumPacketSNR_eq_normSumSNR {L K : ℕ} {Pr σn T : ℝ} (hPr : 0 < Pr) (hσ : 0 < σn)
    (g : Fin L → ℂ) (α ψ : Fin L → ℝ) :
    (σn ^ 2 / Pr) * ∑ k ∈ Finset.range K, packetSNR L Pr σn T g α ψ k =
      normSumSNR L K T g α ψ := by
  have hcancel : (σn ^ 2 / Pr) * (Pr / ((L : ℝ) * σn ^ 2)) = 1 / (L : ℝ) := by
    rcases eq_or_ne L 0 with rfl | hL
    · simp
    · have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
      field_simp [hPr.ne', hσ.ne', hL']
  simp_rw [packetSNR, ← Finset.mul_sum, ← mul_assoc, hcancel, normSq_sum_ofReal_mul_exp,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, mul_add]
  have hleft : (1 / (L : ℝ)) * ((K : ℝ) * ∑ l : Fin L, ‖g l‖ ^ 2) =
      (K : ℝ) * ∑ l : Fin L, ‖g l‖ ^ 2 / (L : ℝ) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    ring
  rw [hleft, normSumSNR, crossTermJ]
  congr 1
  have hcomm :
      (∑ k ∈ Finset.range K, ∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m),
          ‖g l‖ * ‖g m‖ * Real.cos ((ψ m - α m * k * T) - (ψ l - α l * k * T))) =
      ∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m),
        ‖g l‖ * ‖g m‖ * ∑ k ∈ Finset.range K,
          Real.cos (ψ m - ψ l - (α m - α l) * (k : ℝ) * T) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    ring
  rw [← mul_assoc]
  have hmul : (1 / (L : ℝ) * 2) = (2 / (L : ℝ)) := by ring
  rw [hmul, hcomm]

/-- Vanishing of $\sum_{k=0}^{K-1} \cos(y - 2 x k)$ whenever $x \in \mathcal{X}^\star$. -/
theorem sum_cos_eq_zero_of_mem_optimalPhaseSet {K : ℕ} (hK : 0 < K) {x : ℝ}
    (hx : x ∈ optimalPhaseSet K) (y : ℝ) :
    ∑ k ∈ Finset.range K, Real.cos (y - 2 * x * (k : ℝ)) = 0 := by
  rw [mem_optimalPhaseSet_iff_sin_eq_zero hK] at hx
  rcases hx with ⟨hsinK, hsin1⟩
  have hz_ne : Complex.exp (-2 * Complex.I * (x : ℂ)) ≠ 1 := by
    intro h1
    have hexp : -2 * Complex.I * (x : ℂ) = (((-(2 * x) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hexp] at h1
    have him : Real.sin (-(2 * x)) = 0 := by
      have h := congrArg Complex.im h1
      rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at h
      exact h
    rw [Real.sin_neg, Real.sin_two_mul, neg_eq_zero] at him
    have hre : Real.cos (-(2 * x)) = 1 := by
      have h := congrArg Complex.re h1
      rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at h
      exact h
    rw [Real.cos_neg, Real.cos_two_mul'] at hre
    have hsin_sq : Real.sin x ^ 2 = 0 := by linarith [Real.sin_sq_add_cos_sq x]
    exact hsin1 (sq_eq_zero_iff.mp hsin_sq)
  have hz_pow : (Complex.exp (-2 * Complex.I * (x : ℂ))) ^ K = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (K : ℂ) * (-2 * Complex.I * (x : ℂ)) =
        (((-(2 * ((K : ℝ) * x)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I]
    have hcos_sq : Real.cos ((K : ℝ) * x) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq ((K : ℝ) * x)
      rw [hsinK, zero_pow two_ne_zero, zero_add] at this
      exact this
    have hcos2 : Real.cos (-(2 * ((K : ℝ) * x))) = 1 := by
      rw [Real.cos_neg, Real.cos_two_mul, hcos_sq]
      norm_num
    have hsin2 : Real.sin (-(2 * ((K : ℝ) * x))) = 0 := by
      rw [Real.sin_neg, Real.sin_two_mul, hsinK]
      norm_num
    apply Complex.ext <;> simp [hcos2, hsin2]
  have hgeom : ∑ k ∈ Finset.range K, (Complex.exp (-2 * Complex.I * (x : ℂ))) ^ k = 0 := by
    rw [geom_sum_eq hz_ne, hz_pow, sub_self, zero_div]
  have hsum_re :
      (Complex.exp (Complex.I * (y : ℂ)) *
        ∑ k ∈ Finset.range K, (Complex.exp (-2 * Complex.I * (x : ℂ))) ^ k).re = 0 := by
    rw [hgeom, mul_zero, Complex.zero_re]
  rw [Finset.mul_sum] at hsum_re
  have hterm : ∀ k ∈ Finset.range K,
      (Complex.exp (Complex.I * (y : ℂ)) *
        (Complex.exp (-2 * Complex.I * (x : ℂ))) ^ k).re =
      Real.cos (y - 2 * x * (k : ℝ)) := by
    intro k _
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : Complex.I * (y : ℂ) + (k : ℂ) * (-2 * Complex.I * (x : ℂ)) =
        (((y - 2 * x * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  rw [Complex.re_sum, Finset.sum_congr rfl hterm] at hsum_re
  exact hsum_re

/-- When every pair satisfies $(\alpha_m - \alpha_l) T / 2 \in \mathcal{X}^\star$, the
cross term $J(\phi, \boldsymbol{\alpha}, \boldsymbol{\psi})$ vanishes identically
(`eq:optimality:condition`). -/
theorem crossTermJ_eq_zero_of_optimalSlope {L K : ℕ} (hK : 0 < K) {T : ℝ}
    (g : Fin L → ℂ) {α : Fin L → ℝ}
    (hα : ∀ l m : Fin L, l < m → (α m - α l) * T / 2 ∈ optimalPhaseSet K)
    (ψ : Fin L → ℝ) :
    crossTermJ L K T g α ψ = 0 := by
  rw [crossTermJ]
  have hzero : ∀ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m),
      ‖g l‖ * ‖g m‖ * ∑ k ∈ Finset.range K,
        Real.cos (ψ m - ψ l - (α m - α l) * (k : ℝ) * T) = 0 := by
    intro l
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm
    have hopt := hα l m hm.2
    have hcos := sum_cos_eq_zero_of_mem_optimalPhaseSet hK hopt (ψ m - ψ l)
    have hcos' : ∑ k ∈ Finset.range K, Real.cos (ψ m - ψ l - (α m - α l) * (k : ℝ) * T) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hcos
      congr 1
      ring
    rw [hcos', mul_zero]
  simp [hzero]

/-- When $L \le K$ and $0 < T$, there exist phase slopes $\boldsymbol{\alpha} \in \mathbb{R}^L$
satisfying the optimality condition $(\alpha_m - \alpha_l) T / 2 \in \mathcal{X}^\star$ for all
$l < m$. -/
theorem exists_optimal_phaseSlopes {L K : ℕ} (hLK : L ≤ K) {T : ℝ} (hT : 0 < T) :
    ∃ α : Fin L → ℝ, ∀ l m : Fin L, l < m → (α m - α l) * T / 2 ∈ optimalPhaseSet K := by
  refine ⟨fun l ↦ (l.1 : ℝ) * (2 * π / ((K : ℝ) * T)), fun l m hlm ↦ ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact absurd m.isLt (by omega)
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hval : ((m.1 : ℝ) * (2 * π / ((K : ℝ) * T)) - (l.1 : ℝ) * (2 * π / ((K : ℝ) * T))) * T / 2 =
      ((m.1 - l.1 : ℕ) : ℝ) * π / K := by
    have hml : (l.1 : ℕ) ≤ m.1 := hlm.le
    rw [Nat.cast_sub hml]
    field_simp [hKne, hT.ne']
  rw [hval, mem_optimalPhaseSet_iff]
  refine ⟨⟨((m.1 - l.1 : ℕ) : ℤ), by simp [mul_comm]⟩, ?_⟩
  have hdiff_pos : 0 < m.1 - l.1 := Nat.sub_pos_of_lt hlm
  have hdiff_lt : m.1 - l.1 < K := lt_of_le_of_lt (Nat.sub_le m.1 l.1) (lt_of_lt_of_le m.isLt hLK)
  have h0 : 0 < ((m.1 - l.1 : ℕ) : ℝ) * π / K :=
    div_pos (mul_pos (Nat.cast_pos.mpr hdiff_pos) Real.pi_pos) hKpos
  have hpi : ((m.1 - l.1 : ℕ) : ℝ) * π / K < π := by
    rw [div_lt_iff₀ hKpos, mul_comm π (K : ℝ)]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hdiff_lt) Real.pi_pos
  rintro ⟨q, hq⟩
  have hq0 : (0 : ℝ) < (q : ℝ) * π := hq ▸ h0
  have hq1 : (q : ℝ) * π < 1 * π := by rw [one_mul]; exact hq ▸ hpi
  have hpos : (0 : ℝ) < q := (mul_pos_iff_of_pos_right Real.pi_pos).mp hq0
  have hlt : (q : ℝ) < 1 := (mul_lt_mul_iff_left₀ Real.pi_pos).mp hq1
  have : (0 : ℤ) < q ∧ q < 1 := by exact_mod_cast And.intro hpos hlt
  omega

private lemma exists_pair_nonpos_cosine_sum {L K : ℕ} (T : ℝ) (g : Fin L → ℂ) (α : Fin L → ℝ) :
    ∃ ψ : Fin L → ℝ, (∀ l, ψ l ∈ Set.Icc (0 : ℝ) (2 * π)) ∧
      crossTermJ L K T g α ψ ≤ 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * π) := ⟨le_rfl, (Real.two_pi_pos).le⟩
  have hpi_mem : π ∈ Set.Icc (0 : ℝ) (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hind : ∀ n ≤ L, ∃ ψ : Fin L → ℝ, (∀ l, ψ l ∈ Set.Icc (0 : ℝ) (2 * π)) ∧
      ∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m.1 < n),
        ‖g l‖ * ‖g m‖ * ∑ k ∈ Finset.range K,
          Real.cos (ψ m - ψ l - (α m - α l) * (k : ℝ) * T) ≤ 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ ↦ 0, fun _ ↦ h0_mem, ?_⟩
      simp
    | succ n ih =>
      intro hn
      obtain ⟨ψ, hψ_mem, hψ_le⟩ := ih (Nat.le_of_succ_le hn)
      let m₀ : Fin L := ⟨n, hn⟩
      let Δ (y : ℝ) : ℝ :=
        ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ l < m₀),
          ‖g l‖ * ‖g m₀‖ * ∑ k ∈ Finset.range K, Real.cos (y - ψ l - (α m₀ - α l) * (k : ℝ) * T)
      have hΔ_sum : Δ 0 + Δ π = 0 := by
        dsimp [Δ]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        have hpair : ∀ k ∈ Finset.range K,
            Real.cos (0 - ψ l - (α m₀ - α l) * (k : ℝ) * T) +
              Real.cos (π - ψ l - (α m₀ - α l) * (k : ℝ) * T) = 0 := by
          intro k _
          have h1 : π - ψ l - (α m₀ - α l) * (k : ℝ) * T =
              (0 - ψ l - (α m₀ - α l) * (k : ℝ) * T) + π := by ring
          rw [h1, Real.cos_add_pi]
          ring
        rw [Finset.sum_congr rfl hpair, Finset.sum_const_zero, mul_zero]
      have hchoice : ∃ y ∈ Set.Icc (0 : ℝ) (2 * π), Δ y ≤ 0 := by
        by_cases h0 : Δ 0 ≤ 0
        · exact ⟨0, h0_mem, h0⟩
        · exact ⟨π, hpi_mem, by linarith⟩
      rcases hchoice with ⟨y, hy_mem, hy_le⟩
      let ψ' : Fin L → ℝ := fun i ↦ if i = m₀ then y else ψ i
      refine ⟨ψ', fun i ↦ ?_, ?_⟩
      · dsimp [ψ']
        split_ifs
        · exact hy_mem
        · exact hψ_mem i
      · have hsplit :
            (∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m.1 < n + 1),
              ‖g l‖ * ‖g m‖ *
                ∑ k ∈ Finset.range K, Real.cos (ψ' m - ψ' l - (α m - α l) * (k : ℝ) * T)) =
            (∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m.1 < n),
              ‖g l‖ * ‖g m‖ *
                ∑ k ∈ Finset.range K, Real.cos (ψ m - ψ l - (α m - α l) * (k : ℝ) * T)) + Δ y := by
          have hfilter : ∀ l : Fin L,
              Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m.1 < n + 1) =
                Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m.1 < n) ∪
                  Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m = m₀) := by
            intro l; ext m
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Fin.ext_iff, m₀]
            omega
          have hdisj : ∀ l : Fin L,
              Disjoint (Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m.1 < n))
                (Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m = m₀)) := by
            intro l; rw [Finset.disjoint_filter]
            rintro m _ ⟨_, hm⟩ ⟨_, rfl⟩
            exact lt_irrefl n hm
          simp_rw [hfilter]
          have hunion : ∀ l : Fin L,
              (∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m.1 < n) ∪
                  Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m = m₀),
                ‖g l‖ * ‖g m‖ *
                  ∑ k ∈ Finset.range K, Real.cos (ψ' m - ψ' l - (α m - α l) * (k : ℝ) * T)) =
              (∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m.1 < n),
                ‖g l‖ * ‖g m‖ *
                  ∑ k ∈ Finset.range K, Real.cos (ψ m - ψ l - (α m - α l) * (k : ℝ) * T)) +
              (if l < m₀ then
                ‖g l‖ * ‖g m₀‖ *
                  ∑ k ∈ Finset.range K, Real.cos (y - ψ l - (α m₀ - α l) * (k : ℝ) * T)
              else 0) := by
            intro l
            rw [Finset.sum_union (hdisj l)]
            congr 1
            · refine Finset.sum_congr rfl fun m hm ↦ ?_
              rw [Finset.mem_filter] at hm
              have hm_ne : m ≠ m₀ := fun h ↦ by simp [h, m₀] at hm
              have hl_ne : l ≠ m₀ := fun h ↦ by
                have : l.1 < m.1 := hm.2.1
                simp [h, m₀] at this
                omega
              simp [ψ', hm_ne, hl_ne]
            · by_cases hl : l < m₀
              · have hset : Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m = m₀) = {m₀} := by
                  ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_singleton]
                  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hl, h⟩⟩
                rw [hset, Finset.sum_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd hl h)]
                have hl_ne : l ≠ m₀ := hl.ne
                simp [ψ', hl_ne]
              · have hset : Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m = m₀) = ∅ := by
                  ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.notMem_empty, iff_false]
                  rintro ⟨h1, rfl⟩; exact hl h1
                rw [hset, Finset.sum_empty, ite_eq_right_iff.mpr (fun h ↦ absurd h hl)]
          simp_rw [hunion, Finset.sum_add_distrib]
          congr 1
          simp [Δ, Finset.sum_filter]
        rw [hsplit]
        linarith
  obtain ⟨ψ, hψ_mem, hψ_le⟩ := hind L le_rfl
  refine ⟨ψ, hψ_mem, ?_⟩
  rw [crossTermJ]
  have heq :
      (∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m),
        ‖g l‖ * ‖g m‖ * ∑ k ∈ Finset.range K, Real.cos (ψ m - ψ l - (α m - α l) * (k : ℝ) * T)) =
      ∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m ∧ m.1 < L),
        ‖g l‖ * ‖g m‖ * ∑ k ∈ Finset.range K, Real.cos (ψ m - ψ l - (α m - α l) * (k : ℝ) * T) := by
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; simp
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hψ_le

/-- Worst-case minimax theorem (`eq:optim`): for $1 \le L \le K$ and $0 < T$,
$\sup_{\boldsymbol{\alpha} \in \mathbb{R}^L} \inf_{\boldsymbol{\psi} \in [0, 2\pi]^L}
  S(\phi, \boldsymbol{\alpha}, \boldsymbol{\psi}) = K \sum_{l=0}^{L-1} \frac{|g_l(\phi)|^2}{L}$. -/
theorem sup_inf_normSumSNR_eq {L K : ℕ} (hL : 0 < L) (hLK : L ≤ K) {T : ℝ} (hT : 0 < T)
    (g : Fin L → ℂ) :
    sSup ((fun α : Fin L → ℝ ↦
      sInf ((fun ψ : Fin L → ℝ ↦ normSumSNR L K T g α ψ) ''
        Set.pi Set.univ (fun _ : Fin L ↦ Set.Icc (0 : ℝ) (2 * π)))) '' Set.univ) =
      (K : ℝ) * (∑ l : Fin L, ‖g l‖ ^ 2 / (L : ℝ)) := by
  have hK : 0 < K := lt_of_lt_of_le hL hLK
  let box : Set (Fin L → ℝ) := Set.pi Set.univ (fun _ : Fin L ↦ Set.Icc (0 : ℝ) (2 * π))
  have hbox_ne : box.Nonempty := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, (Real.two_pi_pos).le⟩⟩
  have hbdd_below : ∀ α : Fin L → ℝ, BddBelow ((fun ψ ↦ normSumSNR L K T g α ψ) '' box) := by
    intro α
    refine ⟨(K : ℝ) * (∑ l : Fin L, ‖g l‖ ^ 2 / (L : ℝ)) -
        (2 / (L : ℝ)) * ∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m),
          ‖g l‖ * ‖g m‖ * (K : ℝ), ?_⟩
    rintro _ ⟨ψ, _, rfl⟩
    dsimp only
    rw [normSumSNR_def, crossTermJ]
    have hJ : -(2 / (L : ℝ) * ∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m),
        ‖g l‖ * ‖g m‖ * (K : ℝ)) ≤
        (2 / (L : ℝ)) * ∑ l : Fin L, ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ l < m),
          ‖g l‖ * ‖g m‖ * ∑ k ∈ Finset.range K,
            Real.cos (ψ m - ψ l - (α m - α l) * (k : ℝ) * T) := by
      rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hneg : -(K : ℝ) = ∑ _ ∈ Finset.range K, (-1 : ℝ) := by simp
      rw [hneg]
      exact Finset.sum_le_sum fun k _ ↦ Real.neg_one_le_cos _
    linarith
  have hle : ∀ α : Fin L → ℝ,
      sInf ((fun ψ ↦ normSumSNR L K T g α ψ) '' box) ≤
        (K : ℝ) * (∑ l : Fin L, ‖g l‖ ^ 2 / (L : ℝ)) := by
    intro α
    obtain ⟨ψ, hψ_mem, hψ_le⟩ := exists_pair_nonpos_cosine_sum (K := K) T g α
    have hsle : sInf ((fun ψ ↦ normSumSNR L K T g α ψ) '' box) ≤ normSumSNR L K T g α ψ :=
      csInf_le (hbdd_below α) ⟨ψ, fun l _ ↦ hψ_mem l, rfl⟩
    have hnorm_le : normSumSNR L K T g α ψ ≤ (K : ℝ) * (∑ l : Fin L, ‖g l‖ ^ 2 / (L : ℝ)) := by
      rw [normSumSNR_def]
      linarith
    exact hsle.trans hnorm_le
  obtain ⟨α₀, hα₀⟩ := exists_optimal_phaseSlopes hLK hT
  have hα₀_val : sInf ((fun ψ ↦ normSumSNR L K T g α₀ ψ) '' box) =
      (K : ℝ) * (∑ l : Fin L, ‖g l‖ ^ 2 / (L : ℝ)) := by
    refine le_antisymm (hle α₀) ?_
    refine le_csInf (hbox_ne.image _) ?_
    rintro _ ⟨ψ, _, rfl⟩
    dsimp only
    rw [normSumSNR_def, crossTermJ_eq_zero_of_optimalSlope hK g hα₀ ψ, add_zero]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ Set.univ_nonempty) ?_
    rintro _ ⟨α, _, rfl⟩
    exact hle α
  · refine le_csSup ?_ ⟨α₀, Set.mem_univ _, hα₀_val⟩
    refine ⟨(K : ℝ) * (∑ l : Fin L, ‖g l‖ ^ 2 / (L : ℝ)), ?_⟩
    rintro _ ⟨α, _, rfl⟩
    exact hle α

/-- Two-antenna specialization ($L = 2$): choosing $\alpha_0 = \beta_0 = 0$ and
$\alpha_1 T / 2 \in \mathcal{X}^\star$ satisfies the optimality condition
`eq:optimality:condition`. -/
theorem optimal_two_antenna_slopes {K : ℕ} {T α₁ : ℝ}
    (hα₁ : α₁ * T / 2 ∈ optimalPhaseSet K) :
    let α : Fin 2 → ℝ := ![0, α₁]
    ∀ l m : Fin 2, l < m → (α m - α l) * T / 2 ∈ optimalPhaseSet K := by
  intro α l m hlm
  fin_cases l <;> fin_cases m
  · exact absurd hlm (lt_irrefl 0)
  · simpa [α] using hα₁
  · exact absurd hlm (by decide)
  · exact absurd hlm (lt_irrefl 1)

end WorstCaseMultiAntenna

end Papers.arxiv_2208_00851

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Winter, "Poset Ramsey number
   $R(P,Q_n)$. I. Complete multipartite posets", arXiv:2204.03010,
   https://arxiv.org/abs/2204.03010. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03010.AltMultipartite
public import Papers.arxiv_2204_03010.Spindle

import Papers.arxiv_2204_03010.Duality
import Papers.arxiv_2204_03010.Preliminaries

/-!
# Off-Diagonal Poset Ramsey Bounds for Complete Multipartite Posets

Quantitative poset-gluing induction on alternating $(2\ell + 1)$-partite posets
$K_{1, T, 1, T, \dots, 1, T, 1}$ and general complete $\ell$-partite posets
$K_{t_1, \dots, t_\ell}$, chained asymptotic upper bounds against the $n$-dimensional Boolean
lattice $Q_n$, fixed-poset and small-poset specializations ($Q_2$, $K_{1, 3}$, $K_{3, 1}$ via
`Order.CoFanPoset`, and $K_{3, 4, 2}$), and growing-parameter non-vacuity witnesses for Christian
Winter, *Poset Ramsey number $R(P, Q_n)$. I. Complete multipartite posets*
(`arXiv:2204.03010v1`, Section 1 Theorem 1 / Figure 1, Section 3, and Section 4).

## Main declarations

- `Papers.arxiv_2204_03010.posetRamsey₂_altMultipartitePoset_le_pow`,
  `Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_le_pow`,
  `Papers.arxiv_2204_03010.posetRamsey₂_altMultipartitePoset_le`: inductive poset-gluing
  bounds on alternating and complete multipartite posets.
- `Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_le_of_rpow`,
  `Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_le`,
  `Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_eventually_le`: main chained
  upper bounds $R(K_{t_1, \dots, t_\ell}, Q_n) \le n(1 + \frac{2 + o(1)}{\log_2 n})^\ell \le
  n + \frac{(2 + o(1)) \ell n}{\log_2 n}$.
- `Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_sub_isLittleO`,
  `Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_const_le`,
  `Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_const_sub_isBigO`,
  `Papers.arxiv_2204_03010.posetRamsey₂_finset_fin_two_le`,
  `Papers.arxiv_2204_03010.posetRamsey₂_one_three_and_three_one_le`: $n + o(n)$ corollary,
  fixed-poset bounds, recovery of the Grósz–Methuku–Tompkins $Q_2$ upper bound, and
  $K_{1, 3}$ / $K_{3, 1}$ bounds via `Order.CoFanPoset`.
- `Papers.arxiv_2204_03010.completeMultipartitePoset_three_four_two_bounds`,
  `Papers.arxiv_2204_03010.completeMultipartitePoset_growing_family_nonvacuous`: concrete fixed
  and growing non-vacuity witnesses.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_03010

open Order

/-! ### 1. Quantitative Gluing Induction on Alternating and Complete Multipartite Posets -/

section QuantitativeGluing

private lemma logb_two_nonneg_of_one_le {n : ℕ} (hn : 1 ≤ n) : 0 ≤ Real.logb 2 (n : ℝ) :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
private lemma logb_two_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Real.logb 2 (n : ℝ) :=
  Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
private lemma tendsto_zero_add {f g : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop (nhds 0))
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ f n + g n) Filter.atTop (nhds 0) := by simpa using hf.add hg

private lemma diamond_step_of_ge {T n m : ℕ} (hT : 1 ≤ T) (hn : 64 ≤ n)
    (hlog : Real.logb 2 (T : ℝ) / Real.logb 2 (n : ℝ) ≤ 1 / 2)
    (hδ : diamondRamseyDelta n ≤ 3) (hm : n ≤ m) :
    (posetRamsey₂ (DiamondPoset T) (Finset (Fin m)) : ℝ) ≤ diamondRamseyMul T m * (m : ℝ) ∧
      0 ≤ diamondRamseyMul T m := by
  have hm64 : 64 ≤ m := hn.trans hm
  have hLn_pos : 0 < Real.logb 2 (n : ℝ) := logb_two_pos_of_two_le (by omega)
  have hLn_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hm)
  have hlog_m : Real.logb 2 (T : ℝ) / Real.logb 2 (m : ℝ) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_left (logb_two_nonneg_of_one_le hT) hLn_pos hLn_le).trans hlog
  have hδ_m : diamondRamseyDelta m ≤ 3 := (diamondRamseyDelta_antitone (by omega) hm).trans hδ
  have hb := posetRamsey₂_diamondPoset_le_diamondRamseyMul hT hm64 hlog_m hδ_m
  exact ⟨hb, nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hb) (by positivity)⟩

/-- Quantitative gluing power bound on the alternating $(2\ell + 1)$-partite poset
$K_{1, T, 1, T, \dots, 1, T, 1}$: for $1 \le \ell$, $1 \le T$, $64 \le n$,
$\log_2 T / \log_2 n \le 1 / 2$, and $\delta_{\mathrm{diam}}(n) \le 3$, one has
$R(K_{1, T, \dots, 1, T, 1}, Q_n) \le n \cdot \mathrm{diamondRamseyMul}(T, n)^\ell$. -/
theorem posetRamsey₂_altMultipartitePoset_le_pow {ℓ T n : ℕ}
    (hℓ : 1 ≤ ℓ) (hT : 1 ≤ T) (hn : 64 ≤ n)
    (hlog : Real.logb 2 (T : ℝ) / Real.logb 2 (n : ℝ) ≤ 1 / 2)
    (hδ : diamondRamseyDelta n ≤ 3) :
    (posetRamsey₂ (AltMultipartitePoset ℓ T) (Finset (Fin n)) : ℝ) ≤
      (n : ℝ) * diamondRamseyMul T n ^ ℓ := by
  suffices ∀ m ≥ n,
      (posetRamsey₂ (AltMultipartitePoset ℓ T) (Finset (Fin m)) : ℝ) ≤
        (m : ℝ) * diamondRamseyMul T m ^ ℓ from this n le_rfl
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    intro m hm
    rw [posetRamsey₂_congr (AltMultipartitePoset.orderIsoDiamondPoset T) (OrderIso.refl _),
      pow_one, mul_comm]
    exact (diamond_step_of_ge hT hn hlog hδ hm).1
  | succ k _ ih =>
    intro m hm
    rw [posetRamsey₂_congr (AltMultipartitePoset.ordinalSumOrderIso k T).symm (OrderIso.refl _)]
    set m' := posetRamsey₂ (AltMultipartitePoset k T) (Finset (Fin m))
    have hne : Nonempty (AltMultipartitePoset k T) := ⟨⊥⟩
    have hm_m' : m ≤ m' := le_posetRamsey₂_finset_fin m
    calc
      (posetRamsey₂ (OrdinalSum (DiamondPoset T) (AltMultipartitePoset k T))
          (Finset (Fin m)) : ℝ)
          ≤ (posetRamsey₂ (DiamondPoset T) (Finset (Fin m')) : ℝ) :=
        Nat.cast_le.mpr (posetRamsey₂_ordinalSum_le m)
      _ ≤ diamondRamseyMul T m' * (m' : ℝ) :=
        (diamond_step_of_ge hT hn hlog hδ (hm.trans hm_m')).1
      _ ≤ diamondRamseyMul T m * (m' : ℝ) :=
        mul_le_mul_of_nonneg_right (diamondRamseyMul_antitone hT hn hlog hm hm_m')
          (Nat.cast_nonneg m')
      _ ≤ diamondRamseyMul T m * ((m : ℝ) * diamondRamseyMul T m ^ k) :=
        mul_le_mul_of_nonneg_left (ih m hm) (diamond_step_of_ge hT hn hlog hδ hm).2
      _ = (m : ℝ) * diamondRamseyMul T m ^ (k + 1) := by rw [pow_succ]; ring

/-- Quantitative gluing power bound on a general complete $\ell$-partite poset
$K_{t_1, \dots, t_\ell}$ for any $\ell \in \mathbb{N}$: if $t_i \le T$ for all $i$, $1 \le T$,
$64 \le n$, $\log_2 T / \log_2 n \le 1 / 2$, and $\delta_{\mathrm{diam}}(n) \le 3$, then
$R(K_{t_1, \dots, t_\ell}, Q_n) \le n \cdot \mathrm{diamondRamseyMul}(T, n)^\ell$. -/
theorem posetRamsey₂_completeMultipartitePoset_le_pow {ℓ T n : ℕ} {t : Fin ℓ → ℕ}
    (ht : ∀ i, t i ≤ T) (hT : 1 ≤ T) (hn : 64 ≤ n)
    (hlog : Real.logb 2 (T : ℝ) / Real.logb 2 (n : ℝ) ≤ 1 / 2)
    (hδ : diamondRamseyDelta n ≤ 3) :
    (posetRamsey₂ (CompleteMultipartitePoset t) (Finset (Fin n)) : ℝ) ≤
      (n : ℝ) * diamondRamseyMul T n ^ ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have hemp : IsEmpty (CompleteMultipartitePoset t) := ⟨fun x ↦ x.layer.elim0⟩
    rw [posetRamsey₂_of_isEmpty_left, Nat.cast_zero, pow_zero, mul_one]; exact Nat.cast_nonneg n
  · exact (Nat.cast_le.mpr (posetRamsey₂_le_of_orderEmbedding
      (CompleteMultipartitePoset.toAltMultipartitePoset ht) (OrderIso.refl _).toOrderEmbedding)
      ).trans (posetRamsey₂_altMultipartitePoset_le_pow hℓ hT hn hlog hδ)

private lemma prefix_pow_bound {R n ℓ : ℕ} (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) :
    let ε : ℝ := (R : ℝ) * Real.logb 2 (n : ℝ) / (n : ℝ) - 2
    (R : ℝ) ≤ (n : ℝ) * (1 + (2 + ε) / Real.logb 2 (n : ℝ)) ^ ℓ := by
  intro ε
  have hL_pos : 0 < Real.logb 2 (n : ℝ) := logb_two_pos_of_two_le hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hbase : 1 + (2 + ε) / Real.logb 2 (n : ℝ) = 1 + (R : ℝ) / (n : ℝ) := by
    dsimp only [ε]; field_simp [hL_pos.ne', hn_pos.ne']; ring
  rw [hbase]
  have hpow : 1 + (R : ℝ) / (n : ℝ) ≤ (1 + (R : ℝ) / (n : ℝ)) ^ ℓ := by
    have h1 : (1 : ℝ) ≤ 1 + (R : ℝ) / (n : ℝ) := by
      have : (0 : ℝ) ≤ (R : ℝ) / (n : ℝ) := by positivity
      linarith
    simpa only [pow_one] using pow_le_pow_right₀ h1 hℓ
  have hmul := mul_le_mul_of_nonneg_left hpow hn_pos.le
  have hexp : (n : ℝ) * (1 + (R : ℝ) / (n : ℝ)) = (n : ℝ) + (R : ℝ) := by field_simp [hn_pos.ne']
  linarith

/-- Asymptotic gluing upper bound on the alternating $(2\ell_n + 1)$-partite poset
$K_{1, T_n, 1, T_n, \dots, 1, T_n, 1}$: if $1 \le \ell_n$, $1 \le T_n$, and
$\log_2 T_n = o(\log_2 n)$, then there exists $\varepsilon_n \to 0$ such that
$R(K_{1, T_n, \dots, 1, T_n, 1}, Q_n) \le
n \left(1 + \frac{2 + \varepsilon_n}{\log_2 n}\right)^{\ell_n}$ for all $n \ge 2$. -/
theorem posetRamsey₂_altMultipartitePoset_le {ℓ T : ℕ → ℕ}
    (hℓ_pos : ∀ n, 1 ≤ ℓ n) (hT_pos : ∀ n, 1 ≤ T n)
    (hT : (fun n : ℕ ↦ Real.logb 2 (T n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2,
        (posetRamsey₂ (AltMultipartitePoset (ℓ n) (T n)) (Finset (Fin n)) : ℝ) ≤
          (n : ℝ) * (1 + (2 + ε n) / Real.logb 2 (n : ℝ)) ^ (ℓ n) := by
  have hev : ∀ᶠ n in Filter.atTop,
      64 ≤ n ∧ Real.logb 2 (T n : ℝ) / Real.logb 2 (n : ℝ) ≤ 1 / 2 ∧
        diamondRamseyDelta n ≤ 3 := by
    filter_upwards [Filter.eventually_ge_atTop 64,
      hT.tendsto_div_nhds_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      tendsto_diamondRamseyDelta_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 3))] with
      n hn64 hlog hδ
    exact ⟨hn64, hlog, hδ⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let ε_raw (n : ℕ) : ℝ := (diamondRamseyMul (T n) n - 1) * Real.logb 2 (n : ℝ) - 2
  let ε_pre (n : ℕ) : ℝ :=
    (posetRamsey₂ (AltMultipartitePoset (ℓ n) (T n)) (Finset (Fin n)) : ℝ) *
      Real.logb 2 (n : ℝ) / (n : ℝ) - 2
  let ε (n : ℕ) : ℝ := if n < N₀ then ε_pre n else ε_raw n
  refine ⟨ε, (tendsto_diamondRamseyMul_excess hT).congr' ?_, fun n hn ↦ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop N₀] with n hnN
    simp [ε, ε_raw, not_lt.mpr hnN]
  · by_cases hlt : n < N₀
    · simp only [ε, hlt, ↓reduceIte]; exact prefix_pow_bound hn (hℓ_pos n)
    · simp only [ε, hlt, ↓reduceIte]
      obtain ⟨hn64, hlog_n, hδ_n⟩ := hN₀ n (not_lt.mp hlt)
      have hL_pos : 0 < Real.logb 2 (n : ℝ) := logb_two_pos_of_two_le hn
      have hbase : 1 + (2 + ε_raw n) / Real.logb 2 (n : ℝ) = diamondRamseyMul (T n) n := by
        dsimp only [ε_raw]; field_simp [hL_pos.ne']; ring
      rw [hbase]
      exact posetRamsey₂_altMultipartitePoset_le_pow (hℓ_pos n) (hT_pos n) hn64 hlog_n hδ_n

end QuantitativeGluing

/-! ### 2. Main Chained Upper Bounds for Complete Multipartite Posets -/

section MainMultipartiteBounds

private lemma one_add_pow_le_one_add_div {x : ℝ} (ℓ : ℕ) (hx : 0 ≤ x)
    (hu : (ℓ : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ ℓ ≤ 1 + ((ℓ : ℝ) * x) / (1 - (ℓ : ℝ) * x) := by
  let u : ℝ := (ℓ : ℝ) * x
  have h1u_pos : 0 < 1 - u := by dsimp only [u]; linarith
  have h1x_exp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpow_exp : (1 + x) ^ ℓ ≤ Real.exp u :=
    (pow_le_pow_left₀ (by positivity) h1x_exp ℓ).trans_eq (Real.exp_nat_mul x ℓ).symm
  have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  rw [Real.exp_neg] at hneg
  have hmul : Real.exp u * (1 - u) ≤ 1 :=
    (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_right hneg (Real.exp_pos u).le).trans_eq
      (inv_mul_cancel₀ (Real.exp_pos u).ne'))
  have hexp_div : Real.exp u ≤ 1 + u / (1 - u) :=
    ((le_div_iff₀ h1u_pos).mpr hmul).trans_eq (by field_simp [h1u_pos.ne']; ring)
  exact hpow_exp.trans hexp_div

private lemma logb_two_max_one_isLittleO_of_rpow {S : ℕ → ℕ} {η : ℕ → ℝ}
    (hη_zero : Filter.Tendsto η Filter.atTop (nhds 0))
    (hη_ev : ∀ᶠ n in Filter.atTop, (S n : ℝ) ≤ (n : ℝ) ^ (η n)) :
    (fun n : ℕ ↦ Real.logb 2 ((max 1 (S n) : ℕ) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) := by
  have hmax_zero : Filter.Tendsto (fun n ↦ max 0 (η n)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hη_zero
  refine Asymptotics.isLittleO_of_tendsto' ?_
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax_zero ?_ ?_)
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn hzero
    exact ((logb_two_pos_of_two_le hn).ne' hzero).elim
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact div_nonneg (logb_two_nonneg_of_one_le (le_max_left 1 (S n)))
      (logb_two_pos_of_two_le hn).le
  · filter_upwards [Filter.eventually_ge_atTop 2, hη_ev] with n hn hSn
    have hL_pos : 0 < Real.logb 2 (n : ℝ) := logb_two_pos_of_two_le hn
    have hn_pos : (0 : ℝ) < n := by positivity
    by_cases hS1 : S n ≤ 1
    · rw [max_eq_left hS1, Nat.cast_one, Real.logb_one, zero_div]; exact le_max_left 0 (η n)
    · have hS_gt1 : 1 < S n := not_le.mp hS1
      rw [max_eq_right hS_gt1.le]
      have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hSn
      rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog_le
      exact ((div_le_iff₀ hL_pos).mpr hlog_le).trans (le_max_right 0 (η n))

/-- Unrestricted chained upper bound for complete multipartite posets against $Q_n$: if
$\ell_n = o(\log_2 n)$ and $\sup_i t_{n, i} \le n^{\eta_n}$ eventually for some $\eta_n \to 0$
(with no positivity assumption on $\ell_n$ or $t_{n, i}$), then there exist
$\varepsilon_1, \varepsilon_2 : \mathbb{N} \to \mathbb{R}$ tending to $0$ such that for every
$n \ge 2$,
$$R(K_{t_{n, 1}, \dots, t_{n, \ell_n}}, Q_n)
  \le n \left(1 + \frac{2 + \varepsilon_1(n)}{\log_2 n}\right)^{\ell_n}
  \le n + \frac{(2 + \varepsilon_2(n)) \ell_n n}{\log_2 n}.$$ -/
theorem posetRamsey₂_completeMultipartitePoset_le_of_rpow
    {ℓ : ℕ → ℕ} {t : ∀ n, Fin (ℓ n) → ℕ}
    (hℓ : (fun n : ℕ ↦ (ℓ n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ)))
    (ht : ∃ η : ℕ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop, ((Finset.univ.sup (t n) : ℕ) : ℝ) ≤ (n : ℝ) ^ (η n)) :
    ∃ ε₁ ε₂ : ℕ → ℝ,
      Filter.Tendsto ε₁ Filter.atTop (nhds 0) ∧
      Filter.Tendsto ε₂ Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2,
        (posetRamsey₂ (CompleteMultipartitePoset (t n)) (Finset (Fin n)) : ℝ) ≤
          (n : ℝ) * (1 + (2 + ε₁ n) / Real.logb 2 (n : ℝ)) ^ (ℓ n) ∧
        (n : ℝ) * (1 + (2 + ε₁ n) / Real.logb 2 (n : ℝ)) ^ (ℓ n) ≤
          (n : ℝ) + (2 + ε₂ n) * (ℓ n : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  obtain ⟨η, hη_zero, hη_ev⟩ := ht
  let T (n : ℕ) : ℕ := max 1 (Finset.univ.sup (t n))
  have hT_pos : ∀ n, 1 ≤ T n := fun n ↦ le_max_left 1 _
  have ht_le_T : ∀ n i, t n i ≤ T n :=
    fun n i ↦ (Finset.le_sup (f := t n) (Finset.mem_univ i)).trans (le_max_right 1 _)
  have hT_log : (fun n : ℕ ↦ Real.logb 2 (T n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) :=
    logb_two_max_one_isLittleO_of_rpow hη_zero hη_ev
  let ε₁_raw (n : ℕ) : ℝ := (diamondRamseyMul (T n) n - 1) * Real.logb 2 (n : ℝ) - 2
  have hε₁_raw : Filter.Tendsto ε₁_raw Filter.atTop (nhds 0) :=
    tendsto_diamondRamseyMul_excess hT_log
  let u (n : ℕ) : ℝ := (ℓ n : ℝ) * (2 + ε₁_raw n) / Real.logb 2 (n : ℝ)
  have hu_zero : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have htwo : Filter.Tendsto (fun n ↦ 2 + ε₁_raw n) Filter.atTop (nhds 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hε₁_raw
    have hprod : Filter.Tendsto (fun n ↦ ((ℓ n : ℝ) / Real.logb 2 (n : ℝ)) * (2 + ε₁_raw n))
        Filter.atTop (nhds 0) := by
      simpa using hℓ.tendsto_div_nhds_zero.mul htwo
    exact hprod.congr fun n ↦ by dsimp only [u]; ring
  let ε₂_raw (n : ℕ) : ℝ := (2 + ε₁_raw n) / (1 - u n) - 2
  have hε₂_raw : Filter.Tendsto ε₂_raw Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto (fun n ↦ 2 + ε₁_raw n) Filter.atTop (nhds 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hε₁_raw
    have hden : Filter.Tendsto (fun n ↦ 1 - u n) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu_zero
    have hfrac : Filter.Tendsto (fun n ↦ (2 + ε₁_raw n) / (1 - u n)) Filter.atTop (nhds 2) :=
      (div_one (2 : ℝ) ▸ hnum.div hden one_ne_zero).congr fun _ ↦ rfl
    simpa [ε₂_raw] using hfrac.sub (tendsto_const_nhds (x := (2 : ℝ)))
  have hev : ∀ᶠ n in Filter.atTop,
      64 ≤ n ∧ Real.logb 2 (T n : ℝ) / Real.logb 2 (n : ℝ) ≤ 1 / 2 ∧
        diamondRamseyDelta n ≤ 3 ∧ -1 ≤ ε₁_raw n ∧ u n ≤ 1 / 2 := by
    filter_upwards [Filter.eventually_ge_atTop 64,
      hT_log.tendsto_div_nhds_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      tendsto_diamondRamseyDelta_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 3)),
      hε₁_raw.eventually (le_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
      hu_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      n hn64 hlog hδ hε₁_ge hu_le
    exact ⟨hn64, hlog, hδ, hε₁_ge, hu_le⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let R (n : ℕ) : ℕ := posetRamsey₂ (CompleteMultipartitePoset (t n)) (Finset (Fin n))
  let ε₁_pre (n : ℕ) : ℝ := (R n : ℝ) * Real.logb 2 (n : ℝ) / (n : ℝ) - 2
  let M_pre (n : ℕ) : ℝ := (n : ℝ) * (1 + (2 + ε₁_pre n) / Real.logb 2 (n : ℝ)) ^ (ℓ n)
  let ε₂_pre (n : ℕ) : ℝ :=
    if ℓ n = 0 then 0 else (M_pre n - (n : ℝ)) * Real.logb 2 (n : ℝ) / ((ℓ n : ℝ) * (n : ℝ)) - 2
  let ε₁ (n : ℕ) : ℝ := if n < N₀ then ε₁_pre n else ε₁_raw n
  let ε₂ (n : ℕ) : ℝ := if n < N₀ then ε₂_pre n else ε₂_raw n
  refine ⟨ε₁, ε₂, ?_, ?_, fun n hn ↦ ?_⟩
  · refine hε₁_raw.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hnN; simp [ε₁, not_lt.mpr hnN]
  · refine hε₂_raw.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hnN; simp [ε₂, not_lt.mpr hnN]
  · have hL_pos : 0 < Real.logb 2 (n : ℝ) := logb_two_pos_of_two_le hn
    have hn_pos : (0 : ℝ) < n := by positivity
    by_cases hlt : n < N₀
    · simp only [ε₁, ε₂, hlt, ↓reduceIte]
      rcases Nat.eq_zero_or_pos (ℓ n) with hℓ0 | hℓ1
      · have hemp : IsEmpty (CompleteMultipartitePoset (t n)) :=
          ⟨fun x ↦ Fin.elim0 (hℓ0 ▸ x.layer)⟩
        have hR0 : R n = 0 := posetRamsey₂_of_isEmpty_left
        have hR0' : (posetRamsey₂ (CompleteMultipartitePoset (t n)) (Finset (Fin n)) : ℝ) = 0 := by
          exact_mod_cast hR0
        rw [hR0', hℓ0]
        simp only [ε₂_pre, pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_mul, zero_div,
          add_zero]
        exact ⟨hn_pos.le, le_rfl⟩
      · have hfirst : (R n : ℝ) ≤ M_pre n := prefix_pow_bound hn hℓ1
        have hℓ_ne : ¬ ℓ n = 0 := by omega
        have hℓ_pos_r : (0 : ℝ) < (ℓ n : ℝ) := Nat.cast_pos.mpr hℓ1
        refine ⟨hfirst, le_of_eq ?_⟩
        simp only [ε₂_pre, hℓ_ne, ↓reduceIte]
        change M_pre n = _
        field_simp [hL_pos.ne', hn_pos.ne', hℓ_pos_r.ne']; ring
    · simp only [ε₁, ε₂, hlt, ↓reduceIte]
      obtain ⟨hn64, hlog_n, hδ_n, hε₁_ge, hu_le⟩ := hN₀ n (not_lt.mp hlt)
      have hbase : 1 + (2 + ε₁_raw n) / Real.logb 2 (n : ℝ) = diamondRamseyMul (T n) n := by
        dsimp only [ε₁_raw]; field_simp [hL_pos.ne']; ring
      have hfirst : (R n : ℝ) ≤
          (n : ℝ) * (1 + (2 + ε₁_raw n) / Real.logb 2 (n : ℝ)) ^ (ℓ n) := by
        rw [hbase]
        exact posetRamsey₂_completeMultipartitePoset_le_pow (ht_le_T n) (hT_pos n) hn64 hlog_n hδ_n
      refine ⟨hfirst, ?_⟩
      let x : ℝ := (2 + ε₁_raw n) / Real.logb 2 (n : ℝ)
      have hx_nn : 0 ≤ x := div_nonneg (by linarith) hL_pos.le
      have hℓx_eq : (ℓ n : ℝ) * x = u n := by dsimp only [x, u]; ring
      have hu_nn : 0 ≤ u n := hℓx_eq ▸ mul_nonneg (Nat.cast_nonneg _) hx_nn
      have h1u_pos : 0 < 1 - u n := by linarith
      have hpow := one_add_pow_le_one_add_div (ℓ n) hx_nn (hℓx_eq.trans_le hu_le)
      rw [hℓx_eq] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow hn_pos.le
      refine hmul.trans_eq ?_
      dsimp only [ε₂_raw]
      have hu_def : u n = (ℓ n : ℝ) * (2 + ε₁_raw n) / Real.logb 2 (n : ℝ) := rfl
      rw [hu_def]
      field_simp [hL_pos.ne', h1u_pos.ne']; ring

/-- Chained asymptotic upper bound for complete multipartite posets with positive layer count and
positive layer sizes: if $1 \le \ell_n$, $1 \le t_{n, i}$ for all $i$, $\ell_n = o(\log_2 n)$, and
$\log_2(\sup_i t_{n, i}) = o(\log_2 n)$, then there exist $\varepsilon_1, \varepsilon_2 :
\mathbb{N} \to \mathbb{R}$ tending to $0$ such that for every $n \ge 2$,
$$R(K_{t_{n, 1}, \dots, t_{n, \ell_n}}, Q_n)
  \le n \left(1 + \frac{2 + \varepsilon_1(n)}{\log_2 n}\right)^{\ell_n}
  \le n + \frac{(2 + \varepsilon_2(n)) \ell_n n}{\log_2 n}.$$ -/
theorem posetRamsey₂_completeMultipartitePoset_le
    {ℓ : ℕ → ℕ} {t : ∀ n, Fin (ℓ n) → ℕ}
    (hℓ_pos : ∀ n, 1 ≤ ℓ n) (ht_pos : ∀ n i, 1 ≤ t n i)
    (hℓ : (fun n : ℕ ↦ (ℓ n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ)))
    (ht : (fun n : ℕ ↦ Real.logb 2 ((Finset.univ.sup (t n) : ℕ) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) :
    ∃ ε₁ ε₂ : ℕ → ℝ,
      Filter.Tendsto ε₁ Filter.atTop (nhds 0) ∧
      Filter.Tendsto ε₂ Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2,
        (posetRamsey₂ (CompleteMultipartitePoset (t n)) (Finset (Fin n)) : ℝ) ≤
          (n : ℝ) * (1 + (2 + ε₁ n) / Real.logb 2 (n : ℝ)) ^ (ℓ n) ∧
        (n : ℝ) * (1 + (2 + ε₁ n) / Real.logb 2 (n : ℝ)) ^ (ℓ n) ≤
          (n : ℝ) + (2 + ε₂ n) * (ℓ n : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  refine posetRamsey₂_completeMultipartitePoset_le_of_rpow hℓ
    ⟨fun n ↦ Real.logb 2 ((Finset.univ.sup (t n) : ℕ) : ℝ) / Real.logb 2 (n : ℝ),
      ht.tendsto_div_nhds_zero, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hS_pos : 1 ≤ Finset.univ.sup (t n) :=
    (ht_pos n ⟨0, hℓ_pos n⟩).trans (Finset.le_sup (f := t n) (Finset.mem_univ _))
  have hlog_eq : Real.logb 2 ((Finset.univ.sup (t n) : ℕ) : ℝ) / Real.logb 2 (n : ℝ) =
      Real.logb (n : ℝ) ((Finset.univ.sup (t n) : ℕ) : ℝ) := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [Real.logb, Real.logb, Real.logb, div_div_div_cancel_right₀ hlog2_ne]
  rw [hlog_eq, Real.rpow_logb (by positivity) (by exact_mod_cast (by omega : n ≠ 1))
    (by exact_mod_cast (Nat.zero_lt_of_lt hS_pos))]

/-- Eventual fixed-$\varepsilon$ upper bounds for complete multipartite posets against $Q_n$: if
$1 \le \ell_n$, $1 \le t_{n, i}$ for all $i$, $\ell_n = o(\log_2 n)$, and
$\log_2(\sup_i t_{n, i}) = o(\log_2 n)$, then for every $\varepsilon > 0$ and all sufficiently
large $n$, both
$R(K_{t_{n, 1}, \dots, t_{n, \ell_n}}, Q_n) \le n (1 + \frac{2 + \varepsilon}{\log_2 n})^{\ell_n}$
and $R(K_{t_{n, 1}, \dots, t_{n, \ell_n}}, Q_n) \le n + \frac{(2 + \varepsilon) \ell_n n}{\log_2 n}$
hold. -/
theorem posetRamsey₂_completeMultipartitePoset_eventually_le
    {ℓ : ℕ → ℕ} {t : ∀ n, Fin (ℓ n) → ℕ}
    (hℓ_pos : ∀ n, 1 ≤ ℓ n) (ht_pos : ∀ n i, 1 ≤ t n i)
    (hℓ : (fun n : ℕ ↦ (ℓ n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ)))
    (ht : (fun n : ℕ ↦ Real.logb 2 ((Finset.univ.sup (t n) : ℕ) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      (posetRamsey₂ (CompleteMultipartitePoset (t n)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) * (1 + (2 + ε) / Real.logb 2 (n : ℝ)) ^ (ℓ n) ∧
      (posetRamsey₂ (CompleteMultipartitePoset (t n)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (2 + ε) * (ℓ n : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  obtain ⟨ε₁, ε₂, hε₁, hε₂, hbound⟩ :=
    posetRamsey₂_completeMultipartitePoset_le hℓ_pos ht_pos hℓ ht
  filter_upwards [Filter.eventually_ge_atTop 2,
    hε₁.eventually (le_mem_nhds (by norm_num : (-2 : ℝ) < 0)),
    hε₁.eventually (ge_mem_nhds hε),
    hε₂.eventually (ge_mem_nhds hε)] with n hn2 hε₁_ge hε₁_le hε₂_le
  obtain ⟨hb₁, hb₂⟩ := hbound n hn2
  have hL_pos : 0 < Real.logb 2 (n : ℝ) := logb_two_pos_of_two_le hn2
  have hbase_nn : 0 ≤ 1 + (2 + ε₁ n) / Real.logb 2 (n : ℝ) :=
    add_nonneg zero_le_one (div_nonneg (by linarith) hL_pos.le)
  have hbase_le : 1 + (2 + ε₁ n) / Real.logb 2 (n : ℝ) ≤ 1 + (2 + ε) / Real.logb 2 (n : ℝ) :=
    add_le_add_right (div_le_div_of_nonneg_right (by linarith) hL_pos.le) 1
  refine ⟨hb₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hbase_le (ℓ n))
    (Nat.cast_nonneg n)), (hb₁.trans hb₂).trans ?_⟩
  have hL_nn : 0 ≤ Real.logb 2 (n : ℝ) := hL_pos.le
  gcongr

end MainMultipartiteBounds

/-! ### 3. Asymptotic Corollaries, Fixed-Poset Bounds, and Small-Poset Specializations -/

section CorollariesAndSpecializations

/-- First-order asymptotics $R(K_{t_{n, 1}, \dots, t_{n, \ell_n}}, Q_n) - n = o(n)$ when
$1 \le \ell_n$, $1 \le t_{n, i}$ for all $i$, $\ell_n = o(\log_2 n)$, and
$\log_2(\sup_i t_{n, i}) = o(\log_2 n)$. -/
theorem posetRamsey₂_completeMultipartitePoset_sub_isLittleO
    {ℓ : ℕ → ℕ} {t : ∀ n, Fin (ℓ n) → ℕ}
    (hℓ_pos : ∀ n, 1 ≤ ℓ n) (ht_pos : ∀ n i, 1 ≤ t n i)
    (hℓ : (fun n : ℕ ↦ (ℓ n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ)))
    (ht : (fun n : ℕ ↦ Real.logb 2 ((Finset.univ.sup (t n) : ℕ) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) :
    (fun n : ℕ ↦ (posetRamsey₂ (CompleteMultipartitePoset (t n)) (Finset (Fin n)) : ℝ) - (n : ℝ))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  obtain ⟨ε₁, ε₂, -, hε₂, hbound⟩ := posetRamsey₂_completeMultipartitePoset_le hℓ_pos ht_pos hℓ ht
  have hupper_zero : Filter.Tendsto
      (fun n : ℕ ↦ (2 + ε₂ n) * ((ℓ n : ℝ) / Real.logb 2 (n : ℝ))) Filter.atTop (nhds 0) := by
    have htwo : Filter.Tendsto (fun n ↦ 2 + ε₂ n) Filter.atTop (nhds 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hε₂
    simpa using htwo.mul hℓ.tendsto_div_nhds_zero
  refine Asymptotics.isLittleO_of_tendsto' ?_
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero ?_ ?_)
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn hzero
    exact ((by positivity : (0 : ℝ) < n).ne' hzero).elim
  · filter_upwards [Filter.eventually_ge_atTop 2] with n _
    have hne : Nonempty (CompleteMultipartitePoset (t n)) :=
      ⟨⟨⟨0, hℓ_pos n⟩, ⟨0, ht_pos n _⟩⟩⟩
    have hle : (n : ℝ) ≤ posetRamsey₂ (CompleteMultipartitePoset (t n)) (Finset (Fin n)) := by
      exact_mod_cast @le_posetRamsey₂_finset_fin _ _ _ hne n
    exact div_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg n)
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hL_pos : 0 < Real.logb 2 (n : ℝ) := logb_two_pos_of_two_le hn2
    have hsub : (posetRamsey₂ (CompleteMultipartitePoset (t n)) (Finset (Fin n)) : ℝ) - (n : ℝ) ≤
        (2 + ε₂ n) * (ℓ n : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
      linarith [(hbound n hn2).1.trans (hbound n hn2).2]
    exact ((div_le_div_of_nonneg_right hsub hn_pos.le).trans_eq
      (by field_simp [hn_pos.ne', hL_pos.ne']))

/-- Asymptotic upper bound $R(K_{t_1, \dots, t_\ell}, Q_n) \le
n + \frac{(2 + \varepsilon_n) \ell n}{\log_2 n}$ for any fixed complete $\ell$-partite poset
$K_{t_1, \dots, t_\ell}$ (`t : Fin ℓ → ℕ`). -/
theorem posetRamsey₂_completeMultipartitePoset_const_le {ℓ : ℕ} (t : Fin ℓ → ℕ) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2,
        (posetRamsey₂ (CompleteMultipartitePoset t) (Finset (Fin n)) : ℝ) ≤
          (n : ℝ) + (2 + ε n) * (ℓ : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  let T₀ : ℕ := max 1 (Finset.univ.sup t)
  let η (n : ℕ) : ℝ := Real.logb 2 (T₀ : ℝ) / Real.logb 2 (n : ℝ)
  have hη_zero : Filter.Tendsto η Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := Real.logb 2 (T₀ : ℝ))).div_atTop tendsto_logb_two_nat_atTop
  have hη_ev : ∀ᶠ n : ℕ in Filter.atTop, ((Finset.univ.sup t : ℕ) : ℝ) ≤ (n : ℝ) ^ (η n) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hT₀_pos : 1 ≤ T₀ := le_max_left 1 _
    have hlog_eq : η n = Real.logb (n : ℝ) (T₀ : ℝ) := by
      have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      dsimp only [η]; rw [Real.logb, Real.logb, Real.logb, div_div_div_cancel_right₀ hlog2_ne]
    rw [hlog_eq, Real.rpow_logb (by positivity) (by exact_mod_cast (by omega : n ≠ 1))
      (by exact_mod_cast (Nat.zero_lt_of_lt hT₀_pos))]
    exact_mod_cast (show Finset.univ.sup t ≤ T₀ from le_max_right 1 _)
  obtain ⟨ε₁, ε₂, -, hε₂, hbound⟩ :=
    posetRamsey₂_completeMultipartitePoset_le_of_rpow (ℓ := fun _ ↦ ℓ) (t := fun _ ↦ t)
      (isLittleO_const_logb_two (ℓ : ℝ)) ⟨η, hη_zero, hη_ev⟩
  exact ⟨ε₂, hε₂, fun n hn ↦ (hbound n hn).1.trans (hbound n hn).2⟩

/-- For any fixed nonempty complete $\ell$-partite poset $K_{t_1, \dots, t_\ell}$,
$R(K_{t_1, \dots, t_\ell}, Q_n) - n = O(n / \log_2 n)$ as $n \to \infty$. -/
theorem posetRamsey₂_completeMultipartitePoset_const_sub_isBigO
    {ℓ : ℕ} (t : Fin ℓ → ℕ) (hne : Nonempty (CompleteMultipartitePoset t)) :
    (fun n : ℕ ↦ (posetRamsey₂ (CompleteMultipartitePoset t) (Finset (Fin n)) : ℝ) - (n : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ)) := by
  obtain ⟨ε, hε, hbound⟩ := posetRamsey₂_completeMultipartitePoset_const_le t
  refine Asymptotics.IsBigO.of_bound (3 * (ℓ : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop 2,
    hε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn2 hεn
  have hlow : (n : ℝ) ≤ posetRamsey₂ (CompleteMultipartitePoset t) (Finset (Fin n)) := by
    exact_mod_cast @le_posetRamsey₂_finset_fin _ _ _ hne n
  have hL_pos : 0 < Real.logb 2 (n : ℝ) := logb_two_pos_of_two_le hn2
  have hquot_nn : 0 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hlow), Real.norm_of_nonneg hquot_nn]
  have hb := hbound n hn2
  have hstep : (2 + ε n) * (ℓ : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ) ≤
      (3 * (ℓ : ℝ)) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg ℓ)) (Nat.cast_nonneg n))
      hL_pos.le
  linarith

/-- Recovery of the Grósz–Methuku–Tompkins upper bound
$R(Q_2, Q_n) \le n + \frac{(2 + \varepsilon_n) n}{\log_2 n}$ via $Q_2 \simeq_o D_2 \simeq_o
K_{1, 2, 1}$. -/
theorem posetRamsey₂_finset_fin_two_le :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2,
        (posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) : ℝ) ≤
          (n : ℝ) + (2 + ε n) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  obtain ⟨ε, hε, hbound⟩ :=
    posetRamsey₂_diamondPoset_le (s := fun _ ↦ 2) (fun _ ↦ by decide) (isLittleO_const_logb_two _)
  refine ⟨ε, hε, fun n hn ↦ ?_⟩
  rw [posetRamsey₂_congr DiamondPoset.orderIsoFinsetFinTwo.symm (OrderIso.refl _)]
  exact hbound n hn

/-- Reversal equality $R(K_{1, 3}, Q_n) = R(K_{3, 1}, Q_n)$ and sharp two-summand upper bound
$R(K_{1, 3}, Q_n) \le n + \frac{(1 + \varepsilon_n) n}{\log_2 n}$ for the $Q_3$ half-cubes
$K_{1, 3}$ and $K_{3, 1}$ (modeled via `Order.CoFanPoset`). -/
theorem posetRamsey₂_one_three_and_three_one_le :
    (∀ n : ℕ,
      posetRamsey₂ (CompleteMultipartitePoset ![1, 3]) (Finset (Fin n)) =
        posetRamsey₂ (CompleteMultipartitePoset ![3, 1]) (Finset (Fin n))) ∧
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2,
        (posetRamsey₂ (CompleteMultipartitePoset ![1, 3]) (Finset (Fin n)) : ℝ) ≤
          (n : ℝ) + (1 + ε n) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  refine ⟨fun n ↦ (posetRamsey₂_completeMultipartitePoset_pair_comm 3 n).symm, ?_⟩
  obtain ⟨ε, hε, hbound⟩ :=
    posetRamsey₂_coFanPoset_le (s := fun _ ↦ 3) (fun _ ↦ by decide) (isLittleO_const_logb_two _)
  refine ⟨ε, hε, fun n hn ↦ ?_⟩
  rw [posetRamsey₂_congr (CompleteMultipartitePoset.orderIsoCoFanPoset 3) (OrderIso.refl _)]
  exact hbound n hn

/-- Exact second-order asymptotics $R(K_{t_1, \dots, t_\ell}, Q_n) - n = \Theta(n / \log_2 n)$
for every fixed non-trivial complete $\ell$-partite poset $K_{t_1, \dots, t_\ell}$ with
non-empty layers (`∀ i, 1 ≤ t i`). -/
theorem posetRamsey₂_completeMultipartitePoset_const_sub_isTheta
    {ℓ : ℕ} {t : Fin ℓ → ℕ}
    (ht : CompleteMultipartitePoset.IsNontrivial t) (hpos : ∀ i, 1 ≤ t i) :
    (fun n : ℕ ↦ (posetRamsey₂ (CompleteMultipartitePoset t) (Finset (Fin n)) : ℝ) - (n : ℝ))
      =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ)) := by
  have hℓ : 1 ≤ ℓ := by have := (CompleteMultipartitePoset.isNontrivial_iff.mp ht).1; omega
  have hne : Nonempty (CompleteMultipartitePoset t) := ⟨⟨⟨0, hℓ⟩, ⟨0, hpos _⟩⟩⟩
  refine ⟨posetRamsey₂_completeMultipartitePoset_const_sub_isBigO t hne,
    Asymptotics.IsBigO.of_bound 15 ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  have hL_pos : 0 < Real.logb 2 (n : ℝ) := logb_two_pos_of_two_le hn2
  have hlow := add_div_logb_le_posetRamsey₂_of_isNontrivial ht hpos hn2
  have hsub_nn : 0 ≤ (posetRamsey₂ (CompleteMultipartitePoset t) (Finset (Fin n)) : ℝ) - (n : ℝ) :=
    by linarith [show (0 : ℝ) ≤ (n : ℝ) / (15 * Real.logb 2 (n : ℝ)) by positivity]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hsub_nn]
  have hmul : (n : ℝ) / Real.logb 2 (n : ℝ) =
      15 * ((n : ℝ) / (15 * Real.logb 2 (n : ℝ))) := by field_simp [hL_pos.ne']
  linarith

/-- Reversal symmetry $R(K_{1, 3}, Q_n) = R(K_{3, 1}, Q_n)$ and exact second-order asymptotics
$R(K_{1, 3}, Q_n) - n = \Theta(n / \log_2 n)$ for the $Q_3$ half-cubes $K_{1, 3}$ and
$K_{3, 1}$. -/
theorem posetRamsey₂_one_three_and_three_one_sub_isTheta :
    (∀ n : ℕ,
      posetRamsey₂ (CompleteMultipartitePoset ![1, 3]) (Finset (Fin n)) =
        posetRamsey₂ (CompleteMultipartitePoset ![3, 1]) (Finset (Fin n))) ∧
    (fun n : ℕ ↦
      (posetRamsey₂ (CompleteMultipartitePoset ![1, 3]) (Finset (Fin n)) : ℝ) - (n : ℝ))
      =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ)) := by
  have hnt : CompleteMultipartitePoset.IsNontrivial ![1, 3] :=
    CompleteMultipartitePoset.isNontrivial_iff.mpr ⟨by decide, 1, by decide⟩
  exact ⟨fun n ↦ (posetRamsey₂_completeMultipartitePoset_pair_comm 3 n).symm,
    posetRamsey₂_completeMultipartitePoset_const_sub_isTheta hnt (by decide)⟩

end CorollariesAndSpecializations

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-triviality, $K_{1, 2}$ lower-bound reduction, and asymptotic upper bound
$R(K_{3, 4, 2}, Q_n) \le n + \frac{3(2 + \varepsilon_n) n}{\log_2 n}$ for the concrete complete
$3$-partite poset $K_{3, 4, 2}$. -/
theorem completeMultipartitePoset_three_four_two_bounds :
    CompleteMultipartitePoset.IsNontrivial ![3, 4, 2] ∧
    (∀ n : ℕ,
      posetRamsey₂ (CompleteMultipartitePoset ![1, 2]) (Finset (Fin n)) ≤
        posetRamsey₂ (CompleteMultipartitePoset ![3, 4, 2]) (Finset (Fin n))) ∧
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2,
        (posetRamsey₂ (CompleteMultipartitePoset ![3, 4, 2]) (Finset (Fin n)) : ℝ) ≤
          (n : ℝ) + (2 + ε n) * 3 * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  have hnt : CompleteMultipartitePoset.IsNontrivial ![3, 4, 2] :=
    CompleteMultipartitePoset.isNontrivial_iff.mpr ⟨by decide, 0, by decide⟩
  have hpos : ∀ i : Fin 3, 1 ≤ ![3, 4, 2] i := by decide
  refine ⟨hnt, fun n ↦ le_posetRamsey₂_of_isNontrivial hnt hpos n, ?_⟩
  simpa using posetRamsey₂_completeMultipartitePoset_const_le ![3, 4, 2]

/-- Joint intended-domain non-vacuity witness on the growing multipartite family with
$\ell_n = \lfloor \sqrt{\lfloor \log_2 n \rfloor} \rfloor + 1$ layers of size
$t_{n, i} = \lfloor \log_2 n \rfloor + 2$: both $\ell_n$ and $\sup_i t_{n, i}$ tend to $\infty$,
$K_{t_n}$ is eventually non-trivial, all hypotheses of
`posetRamsey₂_completeMultipartitePoset_le` hold, and the chained Ramsey upper bound holds. -/
theorem completeMultipartitePoset_growing_family_nonvacuous :
    let ℓ : ℕ → ℕ := fun n ↦ Nat.sqrt (Nat.log 2 n) + 1
    let t : ∀ n, Fin (ℓ n) → ℕ := fun n _ ↦ Nat.log 2 n + 2
    Filter.Tendsto ℓ Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ Finset.univ.sup (t n)) Filter.atTop Filter.atTop ∧
      (∀ᶠ n in Filter.atTop, CompleteMultipartitePoset.IsNontrivial (t n)) ∧
      (∀ n, 1 ≤ ℓ n) ∧
      (∀ n i, 1 ≤ t n i) ∧
      ((fun n : ℕ ↦ (ℓ n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) ∧
      ((fun n : ℕ ↦ Real.logb 2 ((Finset.univ.sup (t n) : ℕ) : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) ∧
      ∃ ε₁ ε₂ : ℕ → ℝ,
        Filter.Tendsto ε₁ Filter.atTop (nhds 0) ∧
        Filter.Tendsto ε₂ Filter.atTop (nhds 0) ∧
        ∀ n ≥ 2,
          (posetRamsey₂ (CompleteMultipartitePoset (t n)) (Finset (Fin n)) : ℝ) ≤
            (n : ℝ) * (1 + (2 + ε₁ n) / Real.logb 2 (n : ℝ)) ^ (ℓ n) ∧
          (n : ℝ) * (1 + (2 + ε₁ n) / Real.logb 2 (n : ℝ)) ^ (ℓ n) ≤
            (n : ℝ) + (2 + ε₂ n) * (ℓ n : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  intro ℓ t
  have hℓ_pos : ∀ n, 1 ≤ ℓ n := fun _ ↦ by dsimp only [ℓ]; omega
  have ht_pos : ∀ n i, 1 ≤ t n i := fun _ _ ↦ by dsimp only [t]; omega
  have hsup_eq : ∀ n, Finset.univ.sup (t n) = Nat.log 2 n + 2 := fun n ↦
    le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
      (Finset.le_sup (f := t n) (Finset.mem_univ ⟨0, hℓ_pos n⟩))
  have hℓ_atTop : Filter.Tendsto ℓ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨2 ^ (b ^ 2), fun n hn ↦ by
        have hlog : b ^ 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
        have hsq : b ≤ Nat.sqrt (Nat.log 2 n) := by simpa [Nat.sqrt_eq] using Nat.sqrt_le_sqrt hlog
        dsimp only [ℓ]; omega⟩
  have hsup_atTop : Filter.Tendsto (fun n ↦ Finset.univ.sup (t n)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨2 ^ b, fun n hn ↦ by rw [hsup_eq]; have := Nat.le_log_of_pow_le (by decide) hn; omega⟩
  have hnt_ev : ∀ᶠ n in Filter.atTop, CompleteMultipartitePoset.IsNontrivial (t n) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    have hlog1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ n)
    have hsqrt1 : 1 ≤ Nat.sqrt (Nat.log 2 n) := Nat.sqrt_le_sqrt hlog1
    exact CompleteMultipartitePoset.isNontrivial_iff.mpr
      ⟨by dsimp only [ℓ]; omega, ⟨0, hℓ_pos n⟩, by dsimp only [t]; omega⟩
  have hℓ_littleO :
      (fun n : ℕ ↦ (ℓ n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_logb_two_nat_atTop
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_logb_two_nat_atTop
    refine Asymptotics.isLittleO_of_tendsto' ?_
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_zero_add h1 h2) ?_ ?_)
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn hzero
      exact ((logb_two_pos_of_two_le hn).ne' hzero).elim
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      exact div_nonneg (Nat.cast_nonneg _) (logb_two_pos_of_two_le hn).le
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hL_pos : 0 < Real.logb 2 (n : ℝ) := logb_two_pos_of_two_le hn
      have hsq_le : ((Nat.sqrt (Nat.log 2 n) : ℕ) : ℝ) ^ 2 ≤ Real.logb 2 (n : ℝ) := by
        have hcast : ((Nat.sqrt (Nat.log 2 n) : ℕ) : ℝ) ^ 2 ≤ (Nat.log 2 n : ℝ) := by
          exact_mod_cast Nat.sqrt_le' (Nat.log 2 n)
        exact hcast.trans (by simpa using Real.natLog_le_logb n 2)
      have hsqrt_le : ((Nat.sqrt (Nat.log 2 n) : ℕ) : ℝ) ≤ Real.sqrt (Real.logb 2 (n : ℝ)) :=
        Real.le_sqrt_of_sq_le hsq_le
      have hℓ_le : (ℓ n : ℝ) ≤ Real.sqrt (Real.logb 2 (n : ℝ)) + 1 := by
        dsimp only [ℓ]; push_cast; linarith
      refine (div_le_div_of_nonneg_right hℓ_le hL_pos.le).trans_eq ?_
      have hmul_sqrt : Real.sqrt (Real.logb 2 (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ)) =
          Real.logb 2 (n : ℝ) := Real.mul_self_sqrt hL_pos.le
      have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 (n : ℝ)) := Real.sqrt_pos.mpr hL_pos
      rw [add_div]
      refine congrArg (· + 1 / Real.logb 2 (n : ℝ)) ?_
      calc
        Real.sqrt (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)
            = Real.sqrt (Real.logb 2 (n : ℝ)) /
                (Real.sqrt (Real.logb 2 (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ))) := by
              rw [hmul_sqrt]
        _ = 1 / Real.sqrt (Real.logb 2 (n : ℝ)) := by field_simp [hsqrt_pos.ne']
  have ht_littleO :
      (fun n : ℕ ↦ Real.logb 2 ((Finset.univ.sup (t n) : ℕ) : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_logb_two_nat_atTop
    refine Asymptotics.isLittleO_of_tendsto' ?_ (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_zero_add h1 tendsto_logb_logb_div_logb_zero) ?_ ?_)
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn hzero
      exact ((logb_two_pos_of_two_le hn).ne' hzero).elim
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      rw [hsup_eq]
      exact div_nonneg (logb_two_nonneg_of_one_le (by omega)) (logb_two_pos_of_two_le hn).le
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
      rw [hsup_eq]
      have hL2 : 2 ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn4
      have hL_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
      have hnat : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by simpa using Real.natLog_le_logb n 2
      have hstep := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
        (by push_cast; linarith : ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ))
      rw [Real.logb_mul (by norm_num) hL_pos.ne', Real.logb_self_eq_one (by norm_num)] at hstep
      exact (div_le_div_of_nonneg_right hstep hL_pos.le).trans_eq (add_div _ _ _)
  exact ⟨hℓ_atTop, hsup_atTop, hnt_ev, hℓ_pos, ht_pos, hℓ_littleO, ht_littleO,
    posetRamsey₂_completeMultipartitePoset_le hℓ_pos ht_pos hℓ_littleO ht_littleO⟩

end NonVacuityWitnesses

end Papers.arxiv_2204_03010

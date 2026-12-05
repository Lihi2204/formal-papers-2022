module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Fedor Petrov, "A
   combinatorial proof of the Burdzy-Pitman conjecture", arXiv:2204.07219,
   https://arxiv.org/abs/2204.07219. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07219.CoherentWitnesses
public import Papers.arxiv_2204_07219.RandomBipartiteSampling

import Papers.arxiv_2204_07219.BipartiteDegreeSpread

/-!
# Combinatorial Proof of the Burdzy–Pitman Conjecture (`arXiv:2204.07219`)

This module completes the core proof of Stanisław Cichomski and Fedor Petrov, *"A combinatorial
proof of the Burdzy–Pitman conjecture"* (`BiPv2.tex`), assembling the
bipartite degree-spread bound, inhomogeneous random bipartite graph concentration, and coherent
random pair discretization to establish the sharp maximal spread $2\delta(1 - \delta)$ of coherent
independent random pairs for every $\delta \in (1 / 2, 1]$.

## Mathematical overview

1. **Asymptotic empirical tail limit**: Given label sequences $\alpha_n : \mathrm{Fin}\, n \to
   \mathrm{Fin}\, N$ and $\beta_n : \mathrm{Fin}\, n \to \mathrm{Fin}\, M$ whose multiplicities
   concentrate within $C n^{3/4}$ of $n p_s$ and $n q_t$, the normalized empirical tail sum
   $n^{-2} \sum_{s, t} \mathbf{1}_{\{\lvert x_s - y_t \rvert \ge \delta\}}
   \mathrm{labelCount}(\alpha_n, s)\, \mathrm{labelCount}(\beta_n, t)$ converges to
   $\sum_{s, t} \mathbf{1}_{\{\lvert x_s - y_t \rvert \ge \delta\}} p_s q_t$.
2. **Combinatorial sampling proof on $\mathcal{C}_{\mathcal{I}}(n)$**: Decomposing any finite-valued
   coherent independent pair $(X, Y) \in \mathcal{C}_{\mathcal{I}}(n)$ into positive-probability
   atoms, sampling concentrated bipartite graphs $G_m$ on
   $\mathrm{Fin}\, m \oplus \mathrm{Fin}\, m$, applying the $2 k_m (m - k_m)$ degree-difference
   bound at integer threshold $k_m = \lceil m \delta - 2 C m^{3/4} \rceil_+$, and passing to the
   $m \to \infty$ limit proves $\mathbb{P}(\lvert X - Y \rvert \ge \delta) \le 2\delta(1 - \delta)$
   for $\delta \in (1 / 2, 1]$.
3. **Universal bounds and literal supremum confirmations**: Lifting from
   $\bigcup_{n \ge 1} \mathcal{C}_{\mathcal{I}}(n)$ to $\mathcal{C}_{\mathcal{I}}$ yields the upper
   bound in real-measure, `ℝ≥0∞`-measure, conditional-expectation, `IsGreatest`, and `sSup`
   formulations.

## Main declarations

- `Papers.«arxiv-2204.07219».tendsto_labelCount_tail_sum`: $n^{-2}$-normalized empirical tail-sum
  limit under $O(n^{3/4})$ label-multiplicity concentration.
- `Papers.«arxiv-2204.07219».IsFiniteCoherentIndepPair.measureReal_abs_sub_ge_le`: combinatorial
  proof of $\mathbb{P}(\lvert X - Y \rvert \ge \delta) \le 2\delta(1 - \delta)$ for
  $(X, Y) \in \mathcal{C}_{\mathcal{I}}(n)$ and $\delta \in (1 / 2, 1]$.
- `Papers.«arxiv-2204.07219».IsCoherentIndepPair.measureReal_abs_sub_ge_le`,
  `Papers.«arxiv-2204.07219».IsCoherentIndepPair.measure_abs_sub_ge_le`,
  `Papers.«arxiv-2204.07219».measureReal_abs_sub_condExp_indicator_ge_le`: universal
  $2\delta(1 - \delta)$ upper bounds across all coherent independent pairs and independent
  conditional expectations.
- `Papers.«arxiv-2204.07219».sSup_coherentIndepSpreadSet_eq_of_sSup_finiteCoherentIndepSpreadSet`:
  `sSup`-level reduction of the conjecture from $\mathcal{C}_{\mathcal{I}}$ to
  $\bigcup_{n \ge 1} \mathcal{C}_{\mathcal{I}}(n)$.
- `Papers.«arxiv-2204.07219».isGreatest_finiteCoherentIndepSpreadSet`,
  `Papers.«arxiv-2204.07219».sSup_finiteCoherentIndepSpreadSet`,
  `Papers.«arxiv-2204.07219».isGreatest_coherentIndepSpreadSet`,
  `Papers.«arxiv-2204.07219».sSup_coherentIndepSpreadSet`,
  `Papers.«arxiv-2204.07219».isGreatest_condExpIndepSpreadSet`,
  `Papers.«arxiv-2204.07219».sSup_condExpIndepSpreadSet`,
  `Papers.«arxiv-2204.07219».sSup_measureReal_abs_sub_ge_isCoherentIndepPair`,
  `Papers.«arxiv-2204.07219».sSup_measureReal_abs_sub_condExp_indicator_ge`: confirmation that
  $2\delta(1 - \delta)$ is the greatest element and supremum for $\delta \in (1 / 2, 1]$.

## Source correspondence

Anchored to `BiPv2.tex`:

- `\label{conj}`, `\label{BPC}` (Conjecture 1.1, Section 1, lines 73–79, and proof in Section 3,
  lines 169–231): `IsFiniteCoherentIndepPair.measureReal_abs_sub_ge_le`,
  `IsCoherentIndepPair.measureReal_abs_sub_ge_le`,
  `IsCoherentIndepPair.measure_abs_sub_ge_le`,
  `measureReal_abs_sub_condExp_indicator_ge_le`,
  `isGreatest_coherentIndepSpreadSet`,
  `sSup_coherentIndepSpreadSet`,
  `isGreatest_condExpIndepSpreadSet`,
  `sSup_condExpIndepSpreadSet`,
  `sSup_measureReal_abs_sub_ge_isCoherentIndepPair`,
  `sSup_measureReal_abs_sub_condExp_indicator_ge`.
- `\label{finite}` (Proposition 3.2, Section 3, lines 161–166):
  `sSup_coherentIndepSpreadSet_eq_of_sSup_finiteCoherentIndepSpreadSet`.
- `\label{limit1}` (Section 3, lines 223–224): `tendsto_labelCount_tail_sum`.
-/

public section

namespace Papers.arxiv_2204_07219

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

/-! ### Asymptotic Empirical Tail Limit -/

private lemma tendsto_rpow_three_quarters_div_natCast :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hneg : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  refine hneg.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ ((3 / 4 : ℝ) - 1) := by norm_num
    _ = (n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ (1 : ℝ) := Real.rpow_sub hn_pos (3 / 4) 1
    _ = (n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) := by rw [Real.rpow_one]

private lemma tendsto_labelCount_div {K : ℕ} {p : Fin K → ℝ} {C : ℝ}
    {α : ∀ n : ℕ, Fin n → Fin K}
    (hα : ∀ n : ℕ, 1 ≤ n →
      ∀ s : Fin K, |(labelCount (α n) s : ℝ) - (n : ℝ) * p s| ≤ C * (n : ℝ) ^ (3 / 4 : ℝ))
    (s : Fin K) :
    Filter.Tendsto (fun n : ℕ ↦ (labelCount (α n) s : ℝ) / (n : ℝ)) Filter.atTop (nhds (p s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ |C| * ((n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul tendsto_rpow_three_quarters_div_natCast
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : (labelCount (α n) s : ℝ) / (n : ℝ) - p s =
      ((labelCount (α n) s : ℝ) - (n : ℝ) * p s) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [Real.norm_eq_abs, hsub, abs_div, abs_of_pos hn_pos]
  calc
    |(labelCount (α n) s : ℝ) - (n : ℝ) * p s| / (n : ℝ)
      ≤ (C * (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (hα n hn s) hn_pos.le
    _ ≤ (|C| * (n : ℝ) ^ (3 / 4 : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hn_pos.le _)) hn_pos.le
    _ = |C| * ((n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ)) := mul_div_assoc _ _ _

/-- If the multiplicities `labelCount (α n) s` and `labelCount (β n) t` deviate from `n * p s` and
`n * q t` by at most `C * n ^ (3 / 4)` for all `n ≥ 1`, then for every threshold `δ : ℝ`, the
`n⁻²`-normalized empirical tail sum over pairs `(s, t)` with `δ ≤ |x s - y t|` converges to the
product-weight tail sum `∑ s, ∑ t, if δ ≤ |x s - y t| then p s * q t else 0`. -/
theorem tendsto_labelCount_tail_sum {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ)
    (p : Fin N → ℝ) (q : Fin M → ℝ) {C : ℝ}
    {α : ∀ n : ℕ, Fin n → Fin N} {β : ∀ n : ℕ, Fin n → Fin M}
    (hαβ : ∀ n : ℕ, 1 ≤ n →
      (∀ s, |(labelCount (α n) s : ℝ) - (n : ℝ) * p s| ≤ C * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
      (∀ t, |(labelCount (β n) t : ℝ) - (n : ℝ) * q t| ≤ C * (n : ℝ) ^ (3 / 4 : ℝ)))
    (δ : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
        ∑ s : Fin N, ∑ t : Fin M,
          if δ ≤ |x s - y t|
          then (labelCount (α n) s : ℝ) * (labelCount (β n) t : ℝ)
          else 0)
      Filter.atTop
      (nhds (∑ s : Fin N, ∑ t : Fin M, if δ ≤ |x s - y t| then p s * q t else 0)) := by
  have hsum : Filter.Tendsto
      (fun n : ℕ ↦ ∑ s : Fin N, ∑ t : Fin M,
        if δ ≤ |x s - y t|
        then ((labelCount (α n) s : ℝ) / (n : ℝ)) * ((labelCount (β n) t : ℝ) / (n : ℝ))
        else 0)
      Filter.atTop
      (nhds (∑ s : Fin N, ∑ t : Fin M, if δ ≤ |x s - y t| then p s * q t else 0)) := by
    refine tendsto_finsetSum Finset.univ fun s _ ↦ tendsto_finsetSum Finset.univ fun t _ ↦ ?_
    by_cases hst : δ ≤ |x s - y t|
    · simp only [hst, ↓reduceIte]
      exact (tendsto_labelCount_div (fun n hn ↦ (hαβ n hn).1) s).mul
        (tendsto_labelCount_div (fun n hn ↦ (hαβ n hn).2) t)
    · simp [hst]
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hst : δ ≤ |x s - y t|
  · simp only [hst, ↓reduceIte]
    field_simp [hn_ne]
  · simp [hst]

/-! ### Bipartite Graph Sampling Proof for Finite-Valued Coherent Independent Pairs -/

private lemma sum_labelCount_mul_ite_eq_card {N M m : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ)
    (α : Fin m → Fin N) (β : Fin m → Fin M) (δ : ℝ) :
    (∑ s : Fin N, ∑ t : Fin M,
        if δ ≤ |x s - y t| then (labelCount α s : ℝ) * (labelCount β t : ℝ) else 0) =
      (#{p : Fin m × Fin m | δ ≤ |x (α p.1) - y (β p.2)|} : ℝ) := by
  have hrhs : (#{p : Fin m × Fin m | δ ≤ |x (α p.1) - y (β p.2)|} : ℝ) =
      ∑ i : Fin m, ∑ j : Fin m, if δ ≤ |x (α i) - y (β j)| then (1 : ℝ) else 0 := by
    rw [← Finset.sum_boole, Fintype.sum_prod_type]
  rw [hrhs]
  have hterm : ∀ (s : Fin N) (t : Fin M),
      (if δ ≤ |x s - y t| then (labelCount α s : ℝ) * (labelCount β t : ℝ) else 0) =
        ∑ i : Fin m, ∑ j : Fin m,
          if α i = s ∧ β j = t ∧ δ ≤ |x s - y t| then (1 : ℝ) else 0 := by
    intro s t
    rw [cast_labelCount_eq_sum_ite, cast_labelCount_eq_sum_ite]
    by_cases hst : δ ≤ |x s - y t|
    · simp only [hst, ↓reduceIte, and_true, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hi : α i = s <;> by_cases hj : β j = t <;> simp [hi, hj]
    · simp [hst]
  simp_rw [hterm]
  trans ∑ i : Fin m, ∑ s : Fin N, ∑ t : Fin M, ∑ j : Fin m,
      if α i = s ∧ β j = t ∧ δ ≤ |x s - y t| then (1 : ℝ) else 0
  · have h_inner : ∀ s : Fin N,
        (∑ t : Fin M, ∑ i : Fin m, ∑ j : Fin m,
          if α i = s ∧ β j = t ∧ δ ≤ |x s - y t| then (1 : ℝ) else 0) =
        ∑ i : Fin m, ∑ t : Fin M, ∑ j : Fin m,
          if α i = s ∧ β j = t ∧ δ ≤ |x s - y t| then (1 : ℝ) else 0 :=
      fun s ↦ Finset.sum_comm
    simp_rw [h_inner]
    exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_inner : ∀ s : Fin N,
        (∑ t : Fin M, ∑ j : Fin m,
          if α i = s ∧ β j = t ∧ δ ≤ |x s - y t| then (1 : ℝ) else 0) =
        ∑ j : Fin m, ∑ t : Fin M,
          if α i = s ∧ β j = t ∧ δ ≤ |x s - y t| then (1 : ℝ) else 0 :=
      fun s ↦ Finset.sum_comm
    trans ∑ s : Fin N, ∑ j : Fin m, ∑ t : Fin M,
        if α i = s ∧ β j = t ∧ δ ≤ |x s - y t| then (1 : ℝ) else 0
    · exact Finset.sum_congr rfl fun s _ ↦ h_inner s
    trans ∑ j : Fin m, ∑ s : Fin N, ∑ t : Fin M,
        if α i = s ∧ β j = t ∧ δ ≤ |x s - y t| then (1 : ℝ) else 0
    · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcollapse : ∀ s : Fin N,
          (∑ t : Fin M, if α i = s ∧ β j = t ∧ δ ≤ |x s - y t| then (1 : ℝ) else 0) =
            if α i = s then (if δ ≤ |x s - y (β j)| then (1 : ℝ) else 0) else 0 := by
        intro s
        by_cases hi : α i = s
        · simp only [hi, true_and]
          have hite : ∀ t : Fin M,
              (if β j = t ∧ δ ≤ |x s - y t| then (1 : ℝ) else 0) =
                if t = β j then (if δ ≤ |x s - y (β j)| then (1 : ℝ) else 0) else 0 := by
            intro t
            by_cases ht : t = β j <;> simp [ht, eq_comm]
          simp_rw [hite]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp [hi]
      simp_rw [hcollapse]
      have hite' : ∀ s : Fin N,
          (if α i = s then (if δ ≤ |x s - y (β j)| then (1 : ℝ) else 0) else 0) =
            if s = α i then (if δ ≤ |x (α i) - y (β j)| then (1 : ℝ) else 0) else 0 := by
        intro s
        by_cases hi : s = α i <;> simp [hi, eq_comm]
      simp_rw [hite']
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma ceil_le_abs_natCast_sub {m d₁ d₂ : ℕ} {δ C x y : ℝ}
    (hxy : δ ≤ |x - y|)
    (hd₁ : |(d₁ : ℝ) - (m : ℝ) * x| ≤ C * (m : ℝ) ^ (3 / 4 : ℝ))
    (hd₂ : |(d₂ : ℝ) - (m : ℝ) * y| ≤ C * (m : ℝ) ^ (3 / 4 : ℝ)) :
    (⌈(m : ℝ) * δ - 2 * C * (m : ℝ) ^ (3 / 4 : ℝ)⌉₊ : ℝ) ≤ |(d₁ : ℝ) - (d₂ : ℝ)| := by
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmδ : (m : ℝ) * δ ≤ |(m : ℝ) * x - (m : ℝ) * y| := by
    calc
      (m : ℝ) * δ ≤ (m : ℝ) * |x - y| := mul_le_mul_of_nonneg_left hxy hm_nn
      _ = |(m : ℝ)| * |x - y| := by rw [abs_of_nonneg hm_nn]
      _ = |(m : ℝ) * x - (m : ℝ) * y| := by rw [← abs_mul, mul_sub]
  have htri : |(m : ℝ) * x - (m : ℝ) * y| ≤
      |(d₁ : ℝ) - (d₂ : ℝ)| + 2 * C * (m : ℝ) ^ (3 / 4 : ℝ) := by
    have hsplit : (m : ℝ) * x - (m : ℝ) * y =
        ((m : ℝ) * x - (d₁ : ℝ)) + ((d₁ : ℝ) - (d₂ : ℝ)) + ((d₂ : ℝ) - (m : ℝ) * y) := by ring
    have h₁ := abs_add_le (((m : ℝ) * x - (d₁ : ℝ)) + ((d₁ : ℝ) - (d₂ : ℝ)))
      ((d₂ : ℝ) - (m : ℝ) * y)
    have h₂ := abs_add_le ((m : ℝ) * x - (d₁ : ℝ)) ((d₁ : ℝ) - (d₂ : ℝ))
    rw [← hsplit] at h₁
    rw [abs_sub_comm (m * x) d₁] at h₂
    linarith
  have hreal_le : (m : ℝ) * δ - 2 * C * (m : ℝ) ^ (3 / 4 : ℝ) ≤ |(d₁ : ℝ) - (d₂ : ℝ)| := by
    linarith
  rcases le_total d₁ d₂ with hle | hle
  · have hcast : ((d₂ - d₁ : ℕ) : ℝ) = |(d₁ : ℝ) - (d₂ : ℝ)| := by
      rw [Nat.cast_sub hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
    rw [← hcast] at hreal_le ⊢
    exact Nat.cast_le.mpr (Nat.ceil_le.mpr hreal_le)
  · have hcast : ((d₁ - d₂ : ℕ) : ℝ) = |(d₁ : ℝ) - (d₂ : ℝ)| := by
      rw [Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
    rw [← hcast] at hreal_le ⊢
    exact Nat.cast_le.mpr (Nat.ceil_le.mpr hreal_le)

private lemma ceil_scaled_threshold_props {δ C : ℝ} (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (hC : 0 < C) :
    let k : ℕ → ℕ := fun m ↦ ⌈(m : ℝ) * δ - 2 * C * (m : ℝ) ^ (3 / 4 : ℝ)⌉₊
    (∀ m : ℕ, k m ≤ m) ∧
    (∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) / 2 < (k m : ℝ)) ∧
    Filter.Tendsto (fun m : ℕ ↦ (k m : ℝ) / (m : ℝ)) Filter.atTop (nhds δ) := by
  intro k
  rcases hδ with ⟨hδ_gt, hδ_le⟩
  have hk_le : ∀ m : ℕ, k m ≤ m := by
    intro m
    refine Nat.ceil_le.mpr ?_
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hrpow_nn : 0 ≤ (m : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hm_nn _
    have hmδ_le : (m : ℝ) * δ ≤ (m : ℝ) := mul_le_of_le_one_right hm_nn hδ_le
    nlinarith
  let r : ℕ → ℝ := fun m ↦ (m : ℝ) * δ - 2 * C * (m : ℝ) ^ (3 / 4 : ℝ)
  have hr_div : Filter.Tendsto (fun m : ℕ ↦ r m / (m : ℝ)) Filter.atTop (nhds δ) := by
    have hlim : Filter.Tendsto
        (fun m : ℕ ↦ δ - 2 * C * ((m : ℝ) ^ (3 / 4 : ℝ) / (m : ℝ)))
        Filter.atTop (nhds δ) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.mul tendsto_rpow_three_quarters_div_natCast)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    dsimp only [r]
    field_simp [hm_ne]
  have hr_gt_half : ∀ᶠ m : ℕ in Filter.atTop, 1 / 2 < r m / (m : ℝ) :=
    hr_div.eventually (lt_mem_nhds hδ_gt)
  have hk_gt : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) / 2 < (k m : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hr_gt_half] with m hm hrm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hrm_gt : (m : ℝ) / 2 < r m := by
      have := mul_lt_mul_of_pos_right hrm hm_pos
      rwa [div_mul_cancel₀ _ hm_pos.ne', one_div_mul_eq_div] at this
    exact hrm_gt.trans_le (Nat.le_ceil _)
  have hk_tendsto : Filter.Tendsto (fun m : ℕ ↦ (k m : ℝ) / (m : ℝ)) Filter.atTop (nhds δ) := by
    have hupper : Filter.Tendsto (fun m : ℕ ↦ r m / (m : ℝ) + (1 : ℝ) / (m : ℝ))
        Filter.atTop (nhds δ) := by
      simpa using hr_div.add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr_div hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      exact div_le_div_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg m)
    · filter_upwards [Filter.eventually_ge_atTop 1, hr_gt_half] with m hm hrm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hr_nn : 0 ≤ r m := by
        have := mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hm_pos
        have := mul_lt_mul_of_pos_right hrm hm_pos
        rw [div_mul_cancel₀ _ hm_pos.ne'] at this
        linarith
      have hceil_lt : (k m : ℝ) ≤ r m + 1 := (Nat.ceil_lt_add_one hr_nn).le
      rw [← add_div]
      exact div_le_div_of_nonneg_right hceil_lt hm_pos.le
  exact ⟨hk_le, hk_gt, hk_tendsto⟩

/-- For any finite-valued coherent independent pair `(X, Y)` of range cardinality at most `n` on a
measurable space `(Ω, mΩ)` with measure `P`, and any threshold `δ ∈ (1 / 2, 1]`, the tail
probability `P.real {ω | δ ≤ |X ω - Y ω|}` is at most `2 * δ * (1 - δ)`. -/
theorem IsFiniteCoherentIndepPair.measureReal_abs_sub_ge_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X Y : Ω → ℝ}
    (hXY : IsFiniteCoherentIndepPair P n X Y) {δ : ℝ} (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    P.real {ω | δ ≤ |X ω - Y ω|} ≤ 2 * δ * (1 - δ) := by
  classical
  obtain ⟨N, M, hN, hM, _, _, x, y, p, q, ρ, hp_pos, hp_sum, hq_pos, hq_sum, hρ, hx, hy, htail⟩ :=
    hXY.exists_positive_partition
  obtain ⟨C, hC, α, β, z, hseq⟩ := exists_sampled_bipartiteGraph_seq hN hM
    (fun s ↦ (hp_pos s).le) hp_sum (fun t ↦ (hq_pos t).le) hq_sum hρ hx hy
  let k : ℕ → ℕ := fun m ↦ ⌈(m : ℝ) * δ - 2 * C * (m : ℝ) ^ (3 / 4 : ℝ)⌉₊
  obtain ⟨hk_le, hk_gt_ev, hk_tendsto⟩ := ceil_scaled_threshold_props hδ hC
  have hlhs_tendsto := tendsto_labelCount_tail_sum x y p q
    (fun m hm ↦ ⟨(hseq m hm).1, (hseq m hm).2.1⟩) δ
  rw [← htail δ] at hlhs_tendsto
  have hrhs_tendsto : Filter.Tendsto
      (fun m : ℕ ↦ 2 * ((k m : ℝ) / (m : ℝ)) * (1 - (k m : ℝ) / (m : ℝ)))
      Filter.atTop (nhds (2 * δ * (1 - δ))) :=
    (tendsto_const_nhds.mul hk_tendsto).mul (tendsto_const_nhds.sub hk_tendsto)
  refine le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hk_gt_ev] with m hm hk_gt
  obtain ⟨_, _, hzL, hzR⟩ := hseq m hm
  rw [sum_labelCount_mul_ite_eq_card]
  let G := sampledBipartiteGraph (z m)
  have hsub : ({p : Fin m × Fin m | δ ≤ |x (α m p.1) - y (β m p.2)|} : Finset (Fin m × Fin m)) ⊆
      ({p : Fin m × Fin m |
        (k m : ℝ) ≤ |(G.degree (Sum.inl p.1) : ℝ) - (G.degree (Sum.inr p.2) : ℝ)|} :
        Finset (Fin m × Fin m)) := by
    intro ij hij
    rw [Finset.mem_filter] at hij ⊢
    exact ⟨Finset.mem_univ _, ceil_le_abs_natCast_sub hij.2 (hzL ij.1) (hzR ij.2)⟩
  have hcard_le_graph :
      #{p : Fin m × Fin m | δ ≤ |x (α m p.1) - y (β m p.2)|} ≤ 2 * k m * (m - k m) :=
    (Finset.card_le_card hsub).trans
      (bipartite_card_filter_real_degree_sub_ge_le_sum
        (isBipartiteWith_sampledBipartiteGraph (z m)) hk_gt (hk_le m))
  have hcast_le : (#{p : Fin m × Fin m | δ ≤ |x (α m p.1) - y (β m p.2)|} : ℝ) ≤
      2 * (k m : ℝ) * ((m : ℝ) - (k m : ℝ)) := by
    have hnat : ((2 * k m * (m - k m) : ℕ) : ℝ) = 2 * (k m : ℝ) * ((m : ℝ) - (k m : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (hk_le m)]
    exact (Nat.cast_le.mpr hcard_le_graph).trans_eq hnat
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  calc
    (1 / (m : ℝ) ^ 2) * (#{p : Fin m × Fin m | δ ≤ |x (α m p.1) - y (β m p.2)|} : ℝ)
      ≤ (1 / (m : ℝ) ^ 2) * (2 * (k m : ℝ) * ((m : ℝ) - (k m : ℝ))) :=
        mul_le_mul_of_nonneg_left hcast_le (by positivity)
    _ = 2 * ((k m : ℝ) / (m : ℝ)) * (1 - (k m : ℝ) / (m : ℝ)) := by
        field_simp [hm_ne]

/-! ### Universal Burdzy–Pitman Spread Upper Bounds -/

/-- For any coherent independent pair `(X, Y)` on a measurable space `(Ω, mΩ)` with measure `P` and
any threshold `δ ∈ (1 / 2, 1]`, the real-valued tail probability `P.real {ω | δ ≤ |X ω - Y ω|}` is
at most `2 * δ * (1 - δ)`. -/
theorem IsCoherentIndepPair.measureReal_abs_sub_ge_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    (hXY : IsCoherentIndepPair P X Y) {δ : ℝ} (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    P.real {ω | δ ≤ |X ω - Y ω|} ≤ 2 * δ * (1 - δ) := by
  have := hXY.isProbabilityMeasure
  exact measureReal_abs_sub_ge_le_of_forall_isFiniteCoherentIndepPair P
    (fun _ hδ' _ _ _ _ hfin ↦ hfin.measureReal_abs_sub_ge_le hδ') hδ hXY

/-- `ℝ≥0∞`-valued tail bound for any coherent independent pair `(X, Y)` on `(Ω, mΩ)` with measure
`P` and any threshold `δ ∈ (1 / 2, 1]`. -/
theorem IsCoherentIndepPair.measure_abs_sub_ge_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    (hXY : IsCoherentIndepPair P X Y) {δ : ℝ} (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    P {ω | δ ≤ |X ω - Y ω|} ≤ ENNReal.ofReal (2 * δ * (1 - δ)) := by
  have := hXY.isProbabilityMeasure
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal (hXY.measureReal_abs_sub_ge_le hδ)

/-- On any probability space `(Ω, mΩ, P)`, for any independent sub-σ-algebras `𝒢, ℋ ≤ mΩ`, any
measurable event `A`, and any `δ ∈ (1 / 2, 1]`, the probability that the conditional probabilities
`P[A.indicator 1 | 𝒢]` and `P[A.indicator 1 | ℋ]` differ by at least `δ` is at most
`2 * δ * (1 - δ)`. -/
theorem measureReal_abs_sub_condExp_indicator_ge_le
    {Ω : Type*} {𝒢 ℋ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (h𝒢 : 𝒢 ≤ mΩ) (hℋ : ℋ ≤ mΩ) (hIndep : Indep 𝒢 ℋ P)
    {A : Set Ω} (hA : MeasurableSet[mΩ] A) {δ : ℝ} (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    P.real {ω | δ ≤ |(P[A.indicator (1 : Ω → ℝ) | 𝒢]) ω -
      (P[A.indicator (1 : Ω → ℝ) | ℋ]) ω|} ≤ 2 * δ * (1 - δ) := by
  have hCI : IsCoherentIndepPair P
      (P[A.indicator (1 : Ω → ℝ) | 𝒢]) (P[A.indicator (1 : Ω → ℝ) | ℋ]) :=
    (isCoherentIndepPair_iff_exists_indep P _ _).mpr
      ⟨𝒢, ℋ, h𝒢, hℋ, A, hA, hIndep, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
  exact hCI.measureReal_abs_sub_ge_le hδ

/-! ### Spread Sets and Literal Supremum Confirmations of the Burdzy–Pitman Conjecture -/

/-- Every tail probability realized by a finite-valued coherent independent pair belongs to
`coherentIndepSpreadSet δ`. -/
theorem finiteCoherentIndepSpreadSet_subset_coherentIndepSpreadSet.{u} (δ : ℝ) :
    finiteCoherentIndepSpreadSet.{u} δ ⊆ coherentIndepSpreadSet.{u} δ := by
  rintro r ⟨n, _, Ω, mΩ, P, X, Y, hXY, rfl⟩
  exact ⟨Ω, mΩ, P, X, Y, hXY.isCoherentIndepPair, rfl⟩

/-- The set of tail probabilities over all independent conditional expectations of event indicators
coincides with `coherentIndepSpreadSet δ`. -/
theorem condExpIndepSpreadSet_eq_coherentIndepSpreadSet.{u} (δ : ℝ) :
    condExpIndepSpreadSet.{u} δ = coherentIndepSpreadSet.{u} δ := by
  ext r
  constructor
  · rintro ⟨Ω, mΩ, P, hP, 𝒢, ℋ, h𝒢, hℋ, A, hA, hIndep, rfl⟩
    refine ⟨Ω, mΩ, P, P[A.indicator (1 : Ω → ℝ) | 𝒢], P[A.indicator (1 : Ω → ℝ) | ℋ], ?_, rfl⟩
    exact (@isCoherentIndepPair_iff_exists_indep Ω mΩ P hP _ _).mpr
      ⟨𝒢, ℋ, h𝒢, hℋ, A, hA, hIndep, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
  · rintro ⟨Ω, mΩ, P, X, Y, hXY, rfl⟩
    have hP := hXY.isProbabilityMeasure
    obtain ⟨𝒢, ℋ, h𝒢, hℋ, A, hA, hIndep, hX, hY⟩ :=
      (@isCoherentIndepPair_iff_exists_indep Ω mΩ P hP X Y).mp hXY
    refine ⟨Ω, mΩ, P, hP, 𝒢, ℋ, h𝒢, hℋ, A, hA, hIndep, ?_⟩
    have hae : ({ω : Ω | δ ≤ |(P[A.indicator (1 : Ω → ℝ) | 𝒢]) ω -
        (P[A.indicator (1 : Ω → ℝ) | ℋ]) ω|} : Set Ω) =ᵐ[P] {ω | δ ≤ |X ω - Y ω|} := by
      filter_upwards [hX, hY] with ω hXω hYω
      simp [← hXω, ← hYω]
    rw [measureReal_def, measure_congr hae, ← measureReal_def]

/-- `finiteCoherentIndepSpreadSet.{u} δ` is nonempty for every threshold `δ : ℝ`. -/
theorem finiteCoherentIndepSpreadSet_nonempty.{u} (δ : ℝ) :
    (finiteCoherentIndepSpreadSet.{u} δ).Nonempty := by
  obtain ⟨Ω, mΩ, P, _, _, _, _, _, _, X, Y, _, _, hFCI, _, _, _, _⟩ :=
    exists_isFiniteCoherentIndepPair_measureReal_eq.{u} (δ := 1) ⟨zero_lt_one, le_rfl⟩
  exact ⟨P.real {ω | δ ≤ |X ω - Y ω|}, 2, Nat.zero_lt_two, Ω, mΩ, P, X, Y, hFCI, rfl⟩

/-- `coherentIndepSpreadSet.{u} δ` is nonempty for every threshold `δ : ℝ`. -/
theorem coherentIndepSpreadSet_nonempty.{u} (δ : ℝ) :
    (coherentIndepSpreadSet.{u} δ).Nonempty :=
  (finiteCoherentIndepSpreadSet_nonempty.{u} δ).mono
    (finiteCoherentIndepSpreadSet_subset_coherentIndepSpreadSet.{u} δ)

/-- `condExpIndepSpreadSet.{u} δ` is nonempty for every threshold `δ : ℝ`. -/
theorem condExpIndepSpreadSet_nonempty.{u} (δ : ℝ) :
    (condExpIndepSpreadSet.{u} δ).Nonempty := by
  rw [condExpIndepSpreadSet_eq_coherentIndepSpreadSet]
  exact coherentIndepSpreadSet_nonempty.{u} δ

/-- `coherentIndepSpreadSet.{u} δ` is bounded above (by `1`) for every threshold `δ : ℝ`. -/
theorem bddAbove_coherentIndepSpreadSet.{u} (δ : ℝ) :
    BddAbove (coherentIndepSpreadSet.{u} δ) := by
  refine ⟨1, ?_⟩
  rintro r ⟨Ω, mΩ, P, X, Y, hXY, rfl⟩
  have := hXY.isProbabilityMeasure
  exact measureReal_le_one

/-- `finiteCoherentIndepSpreadSet.{u} δ` is bounded above for every threshold `δ : ℝ`. -/
theorem bddAbove_finiteCoherentIndepSpreadSet.{u} (δ : ℝ) :
    BddAbove (finiteCoherentIndepSpreadSet.{u} δ) :=
  (bddAbove_coherentIndepSpreadSet.{u} δ).mono
    (finiteCoherentIndepSpreadSet_subset_coherentIndepSpreadSet.{u} δ)

/-- `condExpIndepSpreadSet.{u} δ` is bounded above for every threshold `δ : ℝ`. -/
theorem bddAbove_condExpIndepSpreadSet.{u} (δ : ℝ) :
    BddAbove (condExpIndepSpreadSet.{u} δ) := by
  rw [condExpIndepSpreadSet_eq_coherentIndepSpreadSet]
  exact bddAbove_coherentIndepSpreadSet.{u} δ

/-- Supremum reduction from general coherent independent pairs to finite-valued coherent independent
pairs: if `sSup (finiteCoherentIndepSpreadSet.{u} δ') = 2 * δ' * (1 - δ')` holds for all
`δ' ∈ (1 / 2, 1]`, then `sSup (coherentIndepSpreadSet.{u} δ) = 2 * δ * (1 - δ)` holds for every
`δ ∈ (1 / 2, 1]`. -/
theorem sSup_coherentIndepSpreadSet_eq_of_sSup_finiteCoherentIndepSpreadSet.{u}
    (hfin : ∀ δ' ∈ Set.Ioc (1 / 2 : ℝ) 1,
      sSup (finiteCoherentIndepSpreadSet.{u} δ') = 2 * δ' * (1 - δ'))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    sSup (coherentIndepSpreadSet.{u} δ) = 2 * δ * (1 - δ) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (coherentIndepSpreadSet_nonempty.{u} δ) ?_
    rintro r ⟨Ω, mΩ, P, X, Y, hXY, rfl⟩
    have := hXY.isProbabilityMeasure
    refine measureReal_abs_sub_ge_le_of_forall_isFiniteCoherentIndepPair P
      (fun δ' hδ' n hn Xn Yn hXYn ↦ ?_) hδ hXY
    rw [← hfin δ' hδ']
    exact le_csSup (bddAbove_finiteCoherentIndepSpreadSet.{u} δ')
      ⟨n, hn, Ω, mΩ, P, Xn, Yn, hXYn, rfl⟩
  · rw [← hfin δ hδ]
    exact csSup_le_csSup (bddAbove_coherentIndepSpreadSet.{u} δ)
      (finiteCoherentIndepSpreadSet_nonempty.{u} δ)
      (finiteCoherentIndepSpreadSet_subset_coherentIndepSpreadSet.{u} δ)

/-- For every `δ ∈ (1 / 2, 1]`, `2 * δ * (1 - δ)` is the greatest element of
`finiteCoherentIndepSpreadSet.{u} δ`. -/
theorem isGreatest_finiteCoherentIndepSpreadSet.{u} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    IsGreatest (finiteCoherentIndepSpreadSet.{u} δ) (2 * δ * (1 - δ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Ω, mΩ, P, _, _, _, _, _, _, X, Y, _, _, hFCI, _, _, htail, _⟩ :=
      exists_isFiniteCoherentIndepPair_measureReal_eq.{u}
        ⟨lt_trans (by norm_num) hδ.1, hδ.2⟩
    exact ⟨2, Nat.zero_lt_two, Ω, mΩ, P, X, Y, hFCI, htail⟩
  · rintro r ⟨n, _, Ω, mΩ, P, X, Y, hXY, rfl⟩
    exact hXY.measureReal_abs_sub_ge_le hδ

/-- For every `δ ∈ (1 / 2, 1]`, the supremum of `finiteCoherentIndepSpreadSet.{u} δ` equals
`2 * δ * (1 - δ)`. -/
theorem sSup_finiteCoherentIndepSpreadSet.{u} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    sSup (finiteCoherentIndepSpreadSet.{u} δ) = 2 * δ * (1 - δ) :=
  (isGreatest_finiteCoherentIndepSpreadSet.{u} hδ).csSup_eq

/-- For every `δ ∈ (1 / 2, 1]`, `2 * δ * (1 - δ)` is the greatest element of
`coherentIndepSpreadSet.{u} δ`. -/
theorem isGreatest_coherentIndepSpreadSet.{u} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    IsGreatest (coherentIndepSpreadSet.{u} δ) (2 * δ * (1 - δ)) := by
  refine ⟨finiteCoherentIndepSpreadSet_subset_coherentIndepSpreadSet.{u} δ
    (isGreatest_finiteCoherentIndepSpreadSet.{u} hδ).1, ?_⟩
  rintro r ⟨Ω, mΩ, P, X, Y, hXY, rfl⟩
  exact hXY.measureReal_abs_sub_ge_le hδ

/-- For every `δ ∈ (1 / 2, 1]`, the supremum of `coherentIndepSpreadSet.{u} δ` equals
`2 * δ * (1 - δ)`. -/
theorem sSup_coherentIndepSpreadSet.{u} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    sSup (coherentIndepSpreadSet.{u} δ) = 2 * δ * (1 - δ) :=
  (isGreatest_coherentIndepSpreadSet.{u} hδ).csSup_eq

/-- For every `δ ∈ (1 / 2, 1]`, `2 * δ * (1 - δ)` is the greatest element of
`condExpIndepSpreadSet.{u} δ`. -/
theorem isGreatest_condExpIndepSpreadSet.{u} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    IsGreatest (condExpIndepSpreadSet.{u} δ) (2 * δ * (1 - δ)) := by
  rw [condExpIndepSpreadSet_eq_coherentIndepSpreadSet]
  exact isGreatest_coherentIndepSpreadSet.{u} hδ

/-- For every `δ ∈ (1 / 2, 1]`, the supremum of `condExpIndepSpreadSet.{u} δ` equals
`2 * δ * (1 - δ)`. -/
theorem sSup_condExpIndepSpreadSet.{u} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    sSup (condExpIndepSpreadSet.{u} δ) = 2 * δ * (1 - δ) :=
  (isGreatest_condExpIndepSpreadSet.{u} hδ).csSup_eq

/-- Self-contained supremum formulation over all coherent independent random pairs `(X, Y)` in
`Type u`: for every `δ ∈ (1 / 2, 1]`, the supremum of `P.real {ω | δ ≤ |X ω - Y ω|}` equals
`2 * δ * (1 - δ)`. -/
theorem sSup_measureReal_abs_sub_ge_isCoherentIndepPair.{u} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    sSup {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
      IsCoherentIndepPair P X Y ∧ P.real {ω | δ ≤ |X ω - Y ω|} = r} =
      2 * δ * (1 - δ) :=
  sSup_coherentIndepSpreadSet.{u} hδ

/-- Self-contained supremum formulation over all probability spaces `(Ω, mΩ, P)` in `Type u`,
all measurable events `A`, and all pairs of independent sub-σ-algebras `𝒢, ℋ ≤ mΩ`: for every
`δ ∈ (1 / 2, 1]`, the supremum of
`P.real {ω | δ ≤ |P[A.indicator 1 | 𝒢] ω - P[A.indicator 1 | ℋ] ω|}` equals `2 * δ * (1 - δ)`. -/
theorem sSup_measureReal_abs_sub_condExp_indicator_ge.{u} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    sSup {r : ℝ | ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (𝒢 ℋ : MeasurableSpace Ω) (_ : 𝒢 ≤ mΩ) (_ : ℋ ≤ mΩ)
      (A : Set Ω),
      MeasurableSet[mΩ] A ∧ Indep 𝒢 ℋ P ∧
      P.real {ω | δ ≤ |(P[A.indicator (1 : Ω → ℝ) | 𝒢]) ω -
        (P[A.indicator (1 : Ω → ℝ) | ℋ]) ω|} = r} =
      2 * δ * (1 - δ) :=
  sSup_condExpIndepSpreadSet.{u} hδ

end Papers.arxiv_2204_07219

end

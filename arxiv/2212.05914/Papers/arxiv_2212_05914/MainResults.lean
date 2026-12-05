/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Cheng, Nan Liu, Wei Kang, "On the
   Asymptotic Capacity of Information Theoretical Privacy-preserving Epidemiological Data
   Collection", arXiv:2212.05914, https://arxiv.org/abs/2212.05914, DOI:
   https://doi.org/10.3390/e25040625. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05914.Achievability
public import Papers.arxiv_2212_05914.Converse
public import Papers.arxiv_2212_05914.MultiRound


/-!
# Section III Main Result (Theorem 1, Remark 1), Non-Vacuity Witness, and Lemma 4 Witness

This module formalizes Section III (*Main Result*, lines 236–257) of Jiale Cheng, Nan Liu, and Wei
Kang, *"On the Asymptotic Capacity of Information Theoretical Privacy-preserving Epidemiological
Data Collection"* (`arXiv:2212.05914v1`), synthesizing the Section IV & VI operational converse
bounds with the multi-round Section V Cross Subspace Alignment (CSA) achievability theorem on the
operational $\epsilon$-error capacity `capacity F K N E`, proving Remark 1 on the strict finite-$K$
gap between converse and achievability, instantiating a concrete non-vacuous CSA scheme over
$\mathbb{F}_p$ ($p \ge 5, K = 2, N = 3, E = 1, L = 1$), and providing a genuine 4-server
`EpidemiologicalScheme` counterexample demonstrating that Lemma 4 (Eq. (29)) requires
Han-inequality subset averaging or existential subset selection rather than holding pointwise for
every fixed server subset $\mathcal{E}$ of cardinality $E$.

## Main declarations

* `Papers.«arxiv-2212.05914».theorem1_capacity_sandwich_of_lt`,
  `Papers.«arxiv-2212.05914».theorem1_asymptotic_capacity_of_lt`,
  `Papers.«arxiv-2212.05914».theorem1_asymptotic_capacity_of_ge`,
  `Papers.«arxiv-2212.05914».theorem1_asymptotic_capacity`:
  operational **Theorem 1** (Eq. (16)) proving
  $\lim_{K \to \infty} C_F(K, N, E) = \frac{N - E - 1}{N}$ when $E < N - 1$ (with $E \ge 1$ and
  $|F| \ge 2 N - E - 1$) and $\lim_{K \to \infty} C_F(K, N, E) = 0$ when $E \ge N - 1$.
* `Papers.«arxiv-2212.05914».EpidemiologicalScheme.theorem1_converse_upper_bound_zero_error`,
  `Papers.«arxiv-2212.05914».theorem1_achievable_csaScheme`,
  `Papers.«arxiv-2212.05914».theorem1_csaScheme_commRate_sandwich`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.theorem1_infeasible_of_le`:
  finite-$K$ scheme-level converse, single-block CSA achievability, and infeasibility bounds.
* `Papers.«arxiv-2212.05914».remark1_converseFiniteBound_sub_achievable`,
  `Papers.«arxiv-2212.05914».remark1_finite_K_strict_gap`,
  `Papers.«arxiv-2212.05914».remark1_converseFiniteBound_strictAnti`:
  Remark 1 (lines 254–256) proving the exact positive finite-$K$ gap between the $K$-dependent
  converse upper bound and the $K$-independent CSA achievable rate.
* `Papers.«arxiv-2212.05914».csaSchemeZMod`,
  `Papers.«arxiv-2212.05914».csaSchemeZMod_nonvacuity_witness`:
  concrete non-degenerate $\mathbb{F}_p$ ($p \ge 5$) witness for $K = 2, N = 3, E = 1, L = 1$
  achieving zero error probability and sandwiching both the scheme rate and
  `capacity (ZMod p) 2 3 1` in $[1/3, 4/9]$.
* `Papers.«arxiv-2212.05914».padFn`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.padIdleServer`,
  `Papers.«arxiv-2212.05914».lemma4_pointwise_counterexample_zmod`:
  genuine 4-server `EpidemiologicalScheme` over $\mathbb{F}_p$ ($p \ge 5, K = 2, N = 4, E = 1,
  L = 1$) showing that the pointwise un-averaged inequality (Eq. (29)) in Lemma 4 fails
  at the idle server subset $\mathcal{E} = \{3\}$ while holding in subset-averaged and existential
  form.

## Source correspondence

* Section III (*Main Result*, `main.tex`, lines 236–257):
  - Theorem 1 (Eq. (16), lines 237–244) -> `theorem1_capacity_sandwich_of_lt`,
    `theorem1_asymptotic_capacity_of_lt`, `theorem1_asymptotic_capacity_of_ge`,
    `theorem1_asymptotic_capacity`, `theorem1_achievable_csaScheme`,
    `theorem1_csaScheme_commRate_sandwich`, `EpidemiologicalScheme.theorem1_infeasible_of_le`
  - Remark 1 (lines 254–256) -> `remark1_converseFiniteBound_sub_achievable`,
    `remark1_finite_K_strict_gap`, `remark1_converseFiniteBound_strictAnti`
* Section IV Lemma 4 counterexample (Eq. (29), lines 315–337):
  - `padFn`, `EpidemiologicalScheme.padIdleServer`, `lemma4_pointwise_counterexample_zmod`
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05914

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory Finset Filter Topology

/-! ### 1. Section III Theorem 1 (Eq. (16)): Operational Asymptotic Capacity -/

section Theorem1

/-- **Theorem 1 Finite-$K$ Operational Capacity Sandwich when $E < N - 1$** (Eq. (16),
Sections IV–V): for $K \ge 1$, $E \ge 1$, $E + 1 < N$, and $|F| \ge N + (N - E - 1)$,
$$\frac{N - E - 1}{N} \le C_F(K, N, E) \le \overline{R}(N, E, K).$$ -/
theorem theorem1_capacity_sandwich_of_lt.{u} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {K N E : ℕ}
    (hK : 1 ≤ K) (hE : 1 ≤ E) (hEN : E + 1 < N) (hq : N + (N - E - 1) ≤ Fintype.card F) :
    ((N - E - 1 : ℕ) : ℝ) / (N : ℝ) ≤ capacity.{u} F K N E ∧
      capacity.{u} F K N E ≤ converseFiniteBound N E K :=
  ⟨le_capacity_of_lt hK hE hEN hq, capacity_le_converseFiniteBound hK (by omega)⟩

/-- **Theorem 1 Operational Asymptotic Capacity when $E < N - 1$** (Eq. (16)):
whenever $1 \le E$, $E + 1 < N$, and $|F| \ge N + (N - E - 1)$,
$$\lim_{K \to \infty} C_F(K, N, E) = \frac{N - E - 1}{N}.$$ -/
theorem theorem1_asymptotic_capacity_of_lt.{u} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {N E : ℕ}
    (hE : 1 ≤ E) (hEN : E + 1 < N) (hq : N + (N - E - 1) ≤ Fintype.card F) :
    Tendsto (fun K ↦ capacity.{u} F K N E) atTop (nhds (((N - E - 1 : ℕ) : ℝ) / (N : ℝ))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (EpidemiologicalScheme.tendsto_converse_upper_bound hEN) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with K hK
    exact le_capacity_of_lt hK hE hEN hq
  · filter_upwards [eventually_ge_atTop 1] with K hK
    exact capacity_le_converseFiniteBound hK (by omega)

/-- **Theorem 1 Operational Asymptotic Capacity when $E \ge N - 1$** (Eq. (16), Section VI):
whenever $N \le E + 1$,
$$\lim_{K \to \infty} C_F(K, N, E) = 0.$$ -/
theorem theorem1_asymptotic_capacity_of_ge.{u} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {N E : ℕ} (hEN : N ≤ E + 1) :
    Tendsto (fun K ↦ capacity.{u} F K N E) atTop (nhds 0) := by
  rcases Nat.lt_or_eq_of_le hEN with hlt | hEq
  · have hNE : N ≤ E := Nat.lt_succ_iff.mp hlt
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    exact (capacity_eq_zero_of_le hK hNE).symm
  · have hconv : Tendsto (converseFiniteBound N E) atTop (nhds 0) := by
      have hsub : N - E = 1 := by omega
      have heq : converseFiniteBound N E = fun K : ℕ ↦ (1 - (E : ℝ) / (N : ℝ)) / (K : ℝ) := by
        funext K
        rw [converseFiniteBound_def]
        rw [hsub]
        simp
      rw [heq]
      exact EpidemiologicalScheme.tendsto_converse_upper_bound_eq_succ N E
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv ?_ ?_
    · exact Eventually.of_forall fun K ↦ capacity_nonneg F K N E
    · filter_upwards [eventually_ge_atTop 1] with K hK
      exact capacity_le_converseFiniteBound hK (by omega)

/-- **Theorem 1** (Section III, lines 237–244, Eq. (16)): complete operational
characterization of the asymptotic $\epsilon$-error capacity as $K \to \infty$,
$$\lim_{K \to \infty} C_F(K, N, E) = \begin{cases}
  \frac{N - E - 1}{N}, & \text{if } E < N - 1, \\
  0, & \text{otherwise,}
\end{cases}$$
valid over any finite field $F$ satisfying the CSA field-size condition $|F| \ge 2 N - E - 1$ (and
$E \ge 1$) in the feasible regime $E < N - 1$, and unconditionally in the infeasible regime
$E \ge N - 1$. -/
theorem theorem1_asymptotic_capacity.{u} (F : Type u) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (N E : ℕ)
    (hfeas : E + 1 < N → 1 ≤ E ∧ N + (N - E - 1) ≤ Fintype.card F) :
    Tendsto (fun K ↦ capacity.{u} F K N E) atTop
      (nhds (if E + 1 < N then ((N - E - 1 : ℕ) : ℝ) / (N : ℝ) else 0)) := by
  by_cases hlt : E + 1 < N
  · simp only [hlt, ↓reduceIte]
    obtain ⟨hE, hq⟩ := hfeas hlt
    exact theorem1_asymptotic_capacity_of_lt hE hlt hq
  · simp only [hlt, ↓reduceIte]
    exact theorem1_asymptotic_capacity_of_ge (not_lt.mp hlt)

/-- For any zero-error ($P_e = 0$) `EpidemiologicalScheme` with $E < N$, $L \ge 1$, and $m$
linearly independent query vectors $\mathbf{f}_1, \dots, \mathbf{f}_m \in F^K$, the communication
rate is bounded above by `converseFiniteBound N E m`. -/
theorem EpidemiologicalScheme.theorem1_converse_upper_bound_zero_error
    {F : Type*} [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {Ω : Type*} [MeasurableSpace Ω] {instD : DiscreteMeasurableSpace Ω}
    {P : Measure Ω} {instP : IsProbabilityMeasure P} {K N E L : ℕ}
    {Noise : Type*} {instFN : Fintype Noise} {instMN : MeasurableSpace Noise}
    {instMSN : MeasurableSingletonClass Noise}
    {Share : Type*} {instFS : Fintype Share} {instMS : MeasurableSpace Share}
    {instMSS : MeasurableSingletonClass Share}
    {CollRand : Type*} {instFC : Fintype CollRand} {instMC : MeasurableSpace CollRand}
    {instMSC : MeasurableSingletonClass CollRand}
    {Query : Type*} {instFQ : Fintype Query} {instMQ : MeasurableSpace Query}
    {instMSQ : MeasurableSingletonClass Query}
    {Answer : Type*} {instFA : Fintype Answer} {instMA : MeasurableSpace Answer}
    {instMSA : MeasurableSingletonClass Answer}
    (S : EpidemiologicalScheme F Ω P K N E L Noise Share CollRand Query Answer)
    (hEN : E < N) (hL : 1 ≤ L) (hPe : S.maxDecodingErrorProb = 0) {m : ℕ} (hm : 0 < m)
    {f : Fin m → Fin K → F} (hf : LinearIndependent F f) :
    S.commRate (f ⟨0, hm⟩) ≤ converseFiniteBound N E m := by
  have hslack : S.fanoSlack = 0 := S.fanoSlack_eq_zero_of_maxDecodingErrorProb_eq_zero hPe
  have hεL : S.fanoSlack < (L : ℝ) := by
    rw [hslack]
    exact_mod_cast hL
  have hbound := S.converse_commRate_upper_bound hEN hm hf hεL
  rw [hslack, zero_div, sub_zero, mul_one] at hbound
  exact hbound

/-- **Theorem 1 Single-Block CSA Achievability when $E < N - 1$** (Eq. (16), Section V,
lines 356–585): for $N = L + (E + 1)$ servers with $L \ge 1$ and $E \ge 1$, the Section V CSA
scheme achieves zero worst-case decoding error probability and communication rate at least
$\frac{L}{L + E + 1} = \frac{N - E - 1}{N}$. -/
theorem theorem1_achievable_csaScheme {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {K L E : ℕ} (hL : 1 ≤ L) (hE : 1 ≤ E)
    {α : Fin (L + (E + 1)) → F} {ι : Fin L → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι) {f : Fin K → F} (hf : f ≠ 0) :
    (L : ℝ) / ((L + (E + 1) : ℕ) : ℝ) ≤ (csaScheme F hE α ι hαι hα).commRate f ∧
      (csaScheme F (K := K) hE α ι hαι hα).maxDecodingErrorProb = 0 :=
  ⟨(le_csaScheme_commRate hL hE hαι hα hι hf).1,
    csaScheme_maxDecodingErrorProb_eq_zero hE hαι hα hι⟩

/-- **Theorem 1 Two-Sided Rate Sandwich for the Single-Block CSA Scheme** (Eq. (16),
Sections IV–V): for any $K \ge 1$ and linearly independent tuple $f : \mathrm{Fin}\;K \to
\mathrm{Fin}\;K \to F$, the communication rate of the CSA scheme is sandwiched between
$\frac{L}{L + E + 1}$ and the finite-$K$ converse bound $\overline{R}(L + E + 1, E, K)$. -/
theorem theorem1_csaScheme_commRate_sandwich {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {K L E : ℕ}
    (hK : 0 < K) (hL : 1 ≤ L) (hE : 1 ≤ E)
    {α : Fin (L + (E + 1)) → F} {ι : Fin L → F} (hαι : ∀ n l, α n + ι l ≠ 0)
    (hα : Function.Injective α) (hι : Function.Injective ι)
    {f : Fin K → Fin K → F} (hf : LinearIndependent F f) :
    (L : ℝ) / ((L + (E + 1) : ℕ) : ℝ) ≤
        (csaScheme F hE α ι hαι hα).commRate (f ⟨0, hK⟩) ∧
      (csaScheme F hE α ι hαι hα).commRate (f ⟨0, hK⟩) ≤
        converseFiniteBound (L + (E + 1)) E K := by
  have hf0 : f ⟨0, hK⟩ ≠ 0 := hf.ne_zero ⟨0, hK⟩
  have hlow : (L : ℝ) / ((L + (E + 1) : ℕ) : ℝ) ≤
      (csaScheme F hE α ι hαι hα).commRate (f ⟨0, hK⟩) :=
    (theorem1_achievable_csaScheme hL hE hαι hα hι hf0).1
  have hhigh : (csaScheme F hE α ι hαι hα).commRate (f ⟨0, hK⟩) ≤
      converseFiniteBound (L + (E + 1)) E K :=
    EpidemiologicalScheme.theorem1_converse_upper_bound_zero_error
      (S := csaScheme F hE α ι hαι hα) (by omega) hL
      (csaScheme_maxDecodingErrorProb_eq_zero hE hαι hα hι) hK hf
  exact ⟨hlow, hhigh⟩

/-- **Theorem 1 Scheme-Level Infeasibility when $N \le E$** (Eq. (16), Section VI, line 588):
when $N \le E$, no `EpidemiologicalScheme` with a nonzero query vector $\mathbf{f} \ne 0$ can
achieve Fano conditional-entropy slack `< L`. -/
theorem EpidemiologicalScheme.theorem1_infeasible_of_le
    {F : Type*} [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K N E L : ℕ}
    {Noise : Type*} [Fintype Noise] [MeasurableSpace Noise] [MeasurableSingletonClass Noise]
    {Share : Type*} [Fintype Share] [MeasurableSpace Share] [MeasurableSingletonClass Share]
    {CollRand : Type*} [Fintype CollRand] [MeasurableSpace CollRand]
    [MeasurableSingletonClass CollRand]
    {Query : Type*} [Fintype Query] [MeasurableSpace Query] [MeasurableSingletonClass Query]
    {Answer : Type*} [Fintype Answer] [MeasurableSpace Answer] [MeasurableSingletonClass Answer]
    (S : EpidemiologicalScheme F Ω P K N E L Noise Share CollRand Query Answer)
    (hNE : N ≤ E) {f : Fin K → F} (hf : f ≠ 0) (hεL : S.fanoSlack < (L : ℝ)) : False :=
  not_le_of_gt hεL (S.converse_infeasible_of_le hNE hf)

end Theorem1

/-! ### 2. Section III Remark 1 (lines 254–256): Finite-$K$ Gap -/

section Remark1

/-- **Remark 1 Exact Algebraic Gap Identity** (Section III, lines 254–256):
for any $E + 1 < N$ and finite user count $K \ge 1$, the difference between the finite-$K$
converse upper bound $\overline{R}(N, E, K)$ and the $K$-independent CSA achievable rate
$\frac{N - E - 1}{N}$ equals
$$\overline{R}(N, E, K) - \frac{N - E - 1}{N}
  = \left(1 - \frac{E}{N}\right) \cdot \frac{(N - E)^{-K}}{\sum_{k=0}^{K-1} (N - E)^{-k}}.$$ -/
theorem remark1_converseFiniteBound_sub_achievable {N E : ℕ} (hEN : E + 1 < N)
    {K : ℕ} (hK : 1 ≤ K) :
    converseFiniteBound N E K - ((N - E - 1 : ℕ) : ℝ) / (N : ℝ) =
      (1 - (E : ℝ) / (N : ℝ)) *
        ((1 / ((N - E : ℕ) : ℝ)) ^ K /
          (∑ k ∈ Finset.range K, (1 / ((N - E : ℕ) : ℝ)) ^ k)) := by
  rw [converseFiniteBound_def]
  set r : ℝ := 1 / ((N - E : ℕ) : ℝ)
  set S_K : ℝ := ∑ k ∈ Finset.range K, r ^ k
  have hNE_pos : (0 : ℝ) < ((N - E : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - E)
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hr_nonneg : 0 ≤ r := by positivity
  have hSK_pos : 0 < S_K := by
    have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK).symm
    dsimp [S_K]
    rw [hK_eq, Finset.sum_range_succ', pow_zero]
    have hrest : 0 ≤ ∑ k ∈ Finset.range (K - 1), r ^ (k + 1) :=
      Finset.sum_nonneg fun k _ ↦ pow_nonneg hr_nonneg _
    linarith
  have hgeom : S_K * (1 - r) = 1 - r ^ K := by
    have h1 := geom_sum_mul r K
    linarith
  have h1mr : 1 - r = ((N - E - 1 : ℕ) : ℝ) / ((N - E : ℕ) : ℝ) := by
    dsimp [r]
    rw [one_sub_div hNE_pos.ne']
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ N - E), Nat.cast_one]
  have h1mEN : 1 - (E : ℝ) / (N : ℝ) = ((N - E : ℕ) : ℝ) / (N : ℝ) := by
    rw [one_sub_div hN_ne, Nat.cast_sub (by omega : E ≤ N)]
  have hprod : ((N - E - 1 : ℕ) : ℝ) / (N : ℝ) * S_K =
      (1 - (E : ℝ) / (N : ℝ)) * (1 - r ^ K) := by
    calc
      ((N - E - 1 : ℕ) : ℝ) / (N : ℝ) * S_K
        = (((N - E : ℕ) : ℝ) / (N : ℝ)) *
            ((((N - E - 1 : ℕ) : ℝ) / ((N - E : ℕ) : ℝ)) * S_K) := by
          field_simp [hNE_pos.ne', hN_ne]
      _ = (1 - (E : ℝ) / (N : ℝ)) * (S_K * (1 - r)) := by
          rw [← h1mEN, ← h1mr, mul_comm S_K]
      _ = (1 - (E : ℝ) / (N : ℝ)) * (1 - r ^ K) := by rw [hgeom]
  have hSK_ne : S_K ≠ 0 := hSK_pos.ne'
  rw [div_sub' hSK_ne, mul_comm S_K, hprod]
  have hnum : (1 - (E : ℝ) / (N : ℝ)) - (1 - (E : ℝ) / (N : ℝ)) * (1 - r ^ K) =
      (1 - (E : ℝ) / (N : ℝ)) * r ^ K := by ring
  rw [hnum]
  ring

/-- **Remark 1 Strict Finite-$K$ Gap** (Section III, lines 254–256): for every feasible regime
$E + 1 < N$ and every finite number of users $K \ge 1$, the finite-$K$ converse upper bound
$\overline{R}(N, E, K)$ is strictly larger than the $K$-independent CSA achievable rate
$\frac{N - E - 1}{N}$. -/
theorem remark1_finite_K_strict_gap {N E : ℕ} (hEN : E + 1 < N) {K : ℕ} (hK : 1 ≤ K) :
    ((N - E - 1 : ℕ) : ℝ) / (N : ℝ) < converseFiniteBound N E K := by
  have hdiff := remark1_converseFiniteBound_sub_achievable hEN hK
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1mE_pos : 0 < 1 - (E : ℝ) / (N : ℝ) := by
    rw [sub_pos, div_lt_one hN_pos]; exact_mod_cast (by omega : E < N)
  have hNE_pos : (0 : ℝ) < ((N - E : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - E)
  have hr_pos : 0 < 1 / ((N - E : ℕ) : ℝ) := div_pos zero_lt_one hNE_pos
  have hSK_pos : 0 < ∑ k ∈ Finset.range K, (1 / ((N - E : ℕ) : ℝ)) ^ k := by
    have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK).symm
    rw [hK_eq, Finset.sum_range_succ', pow_zero]
    have hrest : 0 ≤ ∑ k ∈ Finset.range (K - 1), (1 / ((N - E : ℕ) : ℝ)) ^ (k + 1) :=
      Finset.sum_nonneg fun k _ ↦ pow_nonneg hr_pos.le _
    linarith
  have hgap_pos : 0 < (1 - (E : ℝ) / (N : ℝ)) *
      ((1 / ((N - E : ℕ) : ℝ)) ^ K /
        (∑ k ∈ Finset.range K, (1 / ((N - E : ℕ) : ℝ)) ^ k)) :=
    mul_pos h1mE_pos (div_pos (pow_pos hr_pos K) hSK_pos)
  linarith

/-- **Remark 1 Monotonicity of Finite-$K$ Converse Bound**: for $E + 1 < N$ and $1 \le K_1 < K_2$,
$\overline{R}(N, E, K_2) < \overline{R}(N, E, K_1)$. -/
theorem remark1_converseFiniteBound_strictAnti {N E K₁ K₂ : ℕ} (hEN : E + 1 < N)
    (hK₁ : 1 ≤ K₁) (hK : K₁ < K₂) :
    converseFiniteBound N E K₂ < converseFiniteBound N E K₁ := by
  rw [converseFiniteBound_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1mE_pos : 0 < 1 - (E : ℝ) / (N : ℝ) := by
    rw [sub_pos, div_lt_one hN_pos]; exact_mod_cast (by omega : E < N)
  have hNE_pos : (0 : ℝ) < ((N - E : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - E)
  have hr_pos : 0 < 1 / ((N - E : ℕ) : ℝ) := div_pos zero_lt_one hNE_pos
  have hS₁_pos : 0 < ∑ k ∈ Finset.range K₁, (1 / ((N - E : ℕ) : ℝ)) ^ k := by
    have hK_eq : K₁ = (K₁ - 1) + 1 := (Nat.sub_add_cancel hK₁).symm
    rw [hK_eq, Finset.sum_range_succ', pow_zero]
    have hrest : 0 ≤ ∑ k ∈ Finset.range (K₁ - 1), (1 / ((N - E : ℕ) : ℝ)) ^ (k + 1) :=
      Finset.sum_nonneg fun k _ ↦ pow_nonneg hr_pos.le _
    linarith
  have hS_lt : (∑ k ∈ Finset.range K₁, (1 / ((N - E : ℕ) : ℝ)) ^ k) <
      ∑ k ∈ Finset.range K₂, (1 / ((N - E : ℕ) : ℝ)) ^ k := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun k ↦ (1 / ((N - E : ℕ) : ℝ)) ^ k) hK.le
    rw [← hsplit]
    have htail_pos : 0 < ∑ k ∈ Finset.Ico K₁ K₂, (1 / ((N - E : ℕ) : ℝ)) ^ k := by
      refine Finset.sum_pos (fun k _ ↦ pow_pos hr_pos k) ?_
      exact Finset.nonempty_Ico.mpr hK
    linarith
  exact div_lt_div_of_pos_left h1mE_pos hS₁_pos hS_lt

end Remark1

/-! ### 3. Concrete Non-Vacuous CSA Witness over $\mathbb{F}_p$ ($p \ge 5, K = 2, N = 3$) -/

section NonVacuityWitness

private lemma zmod_natCast_inj_of_lt {p a b : ℕ} (ha : a < p) (hb : b < p)
    (hab : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hval := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

lemma zmod_three_nodes_add_ne_zero (p : ℕ) (hp : 5 ≤ p) (n : Fin 3) (l : Fin 1) :
    (![(0 : ZMod p), 1, 2] n) + (![(1 : ZMod p)] l) ≠ 0 := by
  fin_cases l
  fin_cases n
  · intro h
    have h1 : ((1 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by simpa using h
    exact absurd (zmod_natCast_inj_of_lt (by omega) (by omega) h1) (by omega)
  · intro h
    have h2 : ((2 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
      rw [Nat.cast_ofNat]; simpa [one_add_one_eq_two] using h
    exact absurd (zmod_natCast_inj_of_lt (by omega) (by omega) h2) (by omega)
  · intro h
    have h3 : ((3 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
      have : (2 : ZMod p) + 1 = ((3 : ℕ) : ZMod p) := by norm_num
      rw [← this]; simpa using h
    exact absurd (zmod_natCast_inj_of_lt (by omega) (by omega) h3) (by omega)

lemma zmod_three_nodes_injective (p : ℕ) (hp : 5 ≤ p) :
    Function.Injective ![(0 : ZMod p), 1, 2] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have h01 : ((0 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hij
    exact absurd (zmod_natCast_inj_of_lt (by omega) (by omega) h01) (by omega)
  · exfalso
    have h02 : ((0 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := by simpa using hij
    exact absurd (zmod_natCast_inj_of_lt (by omega) (by omega) h02) (by omega)
  · exfalso
    have h10 : ((1 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by simpa using hij
    exact absurd (zmod_natCast_inj_of_lt (by omega) (by omega) h10) (by omega)
  · rfl
  · exfalso
    have h12 : ((1 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := by simpa using hij
    exact absurd (zmod_natCast_inj_of_lt (by omega) (by omega) h12) (by omega)
  · exfalso
    have h20 : ((2 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by simpa using hij
    exact absurd (zmod_natCast_inj_of_lt (by omega) (by omega) h20) (by omega)
  · exfalso
    have h21 : ((2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hij
    exact absurd (zmod_natCast_inj_of_lt (by omega) (by omega) h21) (by omega)
  · rfl

lemma zmod_one_pole_injective (p : ℕ) : Function.Injective ![(1 : ZMod p)] := by
  intro i j _; fin_cases i; fin_cases j; rfl

local instance instDiscreteMeasurableSpaceCsaZMod (p : ℕ) [Fact p.Prime] :
    DiscreteMeasurableSpace (csaSampleSpace (ZMod p) 2 1 1) :=
  ⟨fun s ↦ s.toFinite.measurableSet⟩

/-- Concrete 3-server, 2-user, 1-colluding-server CSA scheme over $\mathbb{F}_p$ ($p \ge 5, L = 1$)
with server nodes $\alpha = (0, 1, 2)$ and pole $\iota = (1)$. -/
def csaSchemeZMod (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    EpidemiologicalScheme (ZMod p) (csaSampleSpace (ZMod p) 2 1 1)
      (csaMeasure (ZMod p) 2 1 1) 2 (1 + (1 + 1)) 1 1
      (Fin 1 → Fin 1 → ZMod p) (Fin 1 → ZMod p) (Fin 1 → Fin 2 → ZMod p)
      (Fin 1 → Fin 2 → ZMod p) (ZMod p) :=
  csaScheme (ZMod p) (K := 2) (L := 1) (E := 1) le_rfl
    ![(0 : ZMod p), 1, 2] ![(1 : ZMod p)]
    (zmod_three_nodes_add_ne_zero p hp)
    (zmod_three_nodes_injective p hp)

/-- **Joint Non-Vacuity Witness**: over $\mathbb{F}_p$ for any prime $p \ge 5$ with $K = 2$ users,
$N = 3$ servers, $E = 1$ colluding server, and $L = 1$ symbol per user, `csaSchemeZMod p hp`
satisfies every system-model constraint with zero worst-case decoding error probability ($P_e = 0$)
and zero Fano slack, and sandwiches both its communication rate and the operational capacity
`capacity (ZMod p) 2 3 1` in $[\frac{1}{3}, \frac{4}{9}]$. -/
theorem csaSchemeZMod_nonvacuity_witness (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    let fBasis : Fin 2 → Fin 2 → ZMod p := ![![1, 0], ![0, 1]]
    (csaSchemeZMod p hp).maxDecodingErrorProb = 0 ∧
      (csaSchemeZMod p hp).fanoSlack = 0 ∧
      (1 : ℝ) / 3 ≤ (csaSchemeZMod p hp).commRate (fBasis 0) ∧
      (csaSchemeZMod p hp).commRate (fBasis 0) ≤ (4 : ℝ) / 9 ∧
      (1 : ℝ) / 3 ≤ capacity (ZMod p) 2 3 1 ∧
      capacity (ZMod p) 2 3 1 ≤ (4 : ℝ) / 9 := by
  dsimp only
  let fBasis : Fin 2 → Fin 2 → ZMod p := ![![1, 0], ![0, 1]]
  have hli : LinearIndependent (ZMod p) fBasis := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fBasis,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1
    fin_cases i <;> assumption
  have hsand := theorem1_csaScheme_commRate_sandwich (by decide : 0 < 2) le_rfl le_rfl
    (zmod_three_nodes_add_ne_zero p hp) (zmod_three_nodes_injective p hp)
    (zmod_one_pole_injective p) hli
  have hconv : converseFiniteBound (1 + (1 + 1)) 1 2 = (4 : ℝ) / 9 := by
    rw [converseFiniteBound_def]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hpe : (csaSchemeZMod p hp).maxDecodingErrorProb = 0 :=
    csaScheme_maxDecodingErrorProb_eq_zero le_rfl (zmod_three_nodes_add_ne_zero p hp)
      (zmod_three_nodes_injective p hp) (zmod_one_pole_injective p)
  have hslack : (csaSchemeZMod p hp).fanoSlack = 0 :=
    csaScheme_fanoSlack_eq_zero le_rfl (zmod_three_nodes_add_ne_zero p hp)
      (zmod_three_nodes_injective p hp) (zmod_one_pole_injective p)
  have hq : 3 + (3 - 1 - 1) ≤ Fintype.card (ZMod p) := by
    rw [ZMod.card p]; omega
  have hcap_sand := theorem1_capacity_sandwich_of_lt (F := ZMod p) (K := 2) (N := 3) (E := 1)
    (by decide) le_rfl (by decide) hq
  have hcap_low : ((3 - 1 - 1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = (1 : ℝ) / 3 := by norm_num
  have hcap_high : converseFiniteBound 3 1 2 = (4 : ℝ) / 9 := hconv
  rw [hcap_low, hcap_high] at hcap_sand
  rw [hconv] at hsand
  have h13 : ((1 : ℕ) : ℝ) / ((1 + (1 + 1) : ℕ) : ℝ) = (1 : ℝ) / 3 := by norm_num
  rw [h13] at hsand
  exact ⟨hpe, hslack, hsand.1, hsand.2, hcap_sand.1, hcap_sand.2⟩

end NonVacuityWitness

/-! ### 4. Section IV Lemma 4 (Eq. (29)) Subset-Averaging Counterexample -/

section Lemma4Counterexample

local instance instDiscreteMeasurableSpaceCsaZModCounterexample (p : ℕ) [Fact p.Prime] :
    DiscreteMeasurableSpace (csaSampleSpace (ZMod p) 2 1 1) :=
  ⟨fun s ↦ s.toFinite.measurableSet⟩

/-- Extend a length-$N$ tuple to length $N + 1$ by placing `x₀` at the last index `Fin.last N`. -/
def padFn {N : ℕ} {α : Type*} (x₀ : α) (g : Fin N → α) : Fin (N + 1) → α :=
  Fin.lastCases x₀ g

@[simp]
lemma padFn_last {N : ℕ} {α : Type*} (x₀ : α) (g : Fin N → α) :
    padFn x₀ g (Fin.last N) = x₀ := by
  simp [padFn]

@[simp]
lemma padFn_castSucc {N : ℕ} {α : Type*} (x₀ : α) (g : Fin N → α) (i : Fin N) :
    padFn x₀ g i.castSucc = g i := by
  simp [padFn]

/-- Adjoin a dummy idle server at index `Fin.last N` receiving constant upload `d₀`, constant query
`q₀`, and returning constant answer `a₀` to an existing $N$-server `EpidemiologicalScheme`,
yielding a valid $(N + 1)$-server `EpidemiologicalScheme` with the same $K, E, L$ and identical
reconstruction and decoding error probability. -/
def EpidemiologicalScheme.padIdleServer
    {F : Type*} [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K N E L : ℕ}
    {Noise : Type*} [Fintype Noise] [MeasurableSpace Noise] [MeasurableSingletonClass Noise]
    {Share : Type*} [Fintype Share] [MeasurableSpace Share] [MeasurableSingletonClass Share]
    {CollRand : Type*} [Fintype CollRand] [MeasurableSpace CollRand]
    [MeasurableSingletonClass CollRand]
    {Query : Type*} [Fintype Query] [MeasurableSpace Query] [MeasurableSingletonClass Query]
    {Answer : Type*} [Fintype Answer] [MeasurableSpace Answer] [MeasurableSingletonClass Answer]
    (S : EpidemiologicalScheme F Ω P K N E L Noise Share CollRand Query Answer)
    (d₀ : Share) (q₀ : Query) (a₀ : Answer) :
    EpidemiologicalScheme F Ω P K (N + 1) E L Noise Share CollRand Query Answer where
  W := S.W
  Z := S.Z
  D := fun k n ω ↦ padFn d₀ (fun i ↦ S.D k i ω) n
  Z' := S.Z'
  Q := fun f n ω ↦ padFn q₀ (fun i ↦ S.Q f i ω) n
  answerFn := fun n q d ↦ Fin.lastCases a₀ (fun m ↦ S.answerFn m q d) n
  A := fun f n ω ↦ padFn a₀ (fun i ↦ S.A f i ω) n
  answer_eq := fun f n ω ↦ by
    refine Fin.lastCases ?_ ?_ n
    · simp
    · intro m; simp [S.answer_eq f m ω]
  reconstruct := fun ans qry f z' ↦
    S.reconstruct (fun n ↦ ans n.castSucc) (fun n ↦ qry n.castSucc) f z'
  msg_uniform := S.msg_uniform
  user_privacy_servers := by
    intro T hT
    let T₀ : Finset (Fin N) := Finset.univ.filter fun n : Fin N ↦ n.castSucc ∈ T
    have hT₀_card : T₀.card ≤ E := by
      refine (Finset.card_le_card_of_injOn Fin.castSucc
        (fun n hn ↦ (Finset.mem_filter.mp hn).2)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective N h)).trans hT
    let proj : (Fin K × ↥T₀ → Share) → (Fin K × ↥T → Share) := fun u p ↦
      padFn d₀ (fun n ↦ if hn : n.castSucc ∈ T then
        u (p.1, ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩⟩) else d₀) p.2.1
    let Old := fun ω (p : Fin K × ↥T₀) ↦ S.D p.1 p.2.1 ω
    let New := fun ω (p : Fin K × ↥T) ↦ padFn d₀ (fun i ↦ S.D p.1 i ω) p.2.1
    have hcomp : New = proj ∘ Old := by
      funext ω ⟨k, m, hm⟩
      dsimp [New, Old, proj]
      refine Fin.lastCases ?_ ?_ m hm
      · intro _; simp
      · intro i hi; simp [hi]
    have hle1 : qaryCondEntropy F S.W Old P ≤ qaryCondEntropy F S.W New P := by
      rw [hcomp]
      exact qaryCondEntropy_le_comp_right F S.W Old proj P
    have hmi0 := S.user_privacy_servers T₀ hT₀_card
    have hmi_eq0 := qaryMutualInfo_eq_sub_qaryCondEntropy F Old S.W P
    have hprod0a := qaryEntropy_prod_eq_left F Old S.W P
    have hprod0b := qaryEntropy_prod_eq_right F Old S.W P
    have hmi_eq2 := qaryMutualInfo_eq_sub_qaryCondEntropy F New S.W P
    have hprod2a := qaryEntropy_prod_eq_left F New S.W P
    have hprod2b := qaryEntropy_prod_eq_right F New S.W P
    have hnn := qaryMutualInfo_nonneg F New S.W P
    linarith
  upload_det := by
    intro k
    let g : (Fin N → Share) → (Fin (N + 1) → Share) := fun d ↦ padFn d₀ d
    have hcomp : (fun ω (n : Fin (N + 1)) ↦ padFn d₀ (fun i ↦ S.D k i ω) n) =
        g ∘ (fun ω (n : Fin N) ↦ S.D k n ω) := rfl
    have hle := qaryCondEntropy_comp_left_le F g (fun ω (n : Fin N) ↦ S.D k n ω)
      (fun ω ↦ (S.W ω k, S.Z ω k)) P
    rw [← hcomp] at hle
    linarith [S.upload_det k, qaryCondEntropy_nonneg F
      (fun ω (n : Fin (N + 1)) ↦ padFn d₀ (fun i ↦ S.D k i ω) n)
      (fun ω ↦ (S.W ω k, S.Z ω k)) P]
  query_det := by
    intro f n
    refine Fin.lastCases ?_ ?_ n
    · have hcomp : (fun ω : Ω ↦ padFn q₀ (fun i ↦ S.Q f i ω) (Fin.last N)) =
          (fun _ : CollRand ↦ q₀) ∘ S.Z' := by
        funext ω; simp
      rw [hcomp, qaryCondEntropy_comp_self]
    · intro m
      have hcomp : (fun ω : Ω ↦ padFn q₀ (fun i ↦ S.Q f i ω) m.castSucc) = S.Q f m := by
        funext ω; simp
      rw [hcomp]
      exact S.query_det f m
  msg_noise_query_indep := by
    intro f
    let g : (Fin N → Query) × CollRand → (Fin (N + 1) → Query) × CollRand :=
      fun p ↦ (padFn q₀ p.1, p.2)
    have hcomp : (fun ω ↦ (fun n : Fin (N + 1) ↦ padFn q₀ (fun i ↦ S.Q f i ω) n, S.Z' ω)) =
        g ∘ (fun ω ↦ (fun n : Fin N ↦ S.Q f n ω, S.Z' ω)) := rfl
    have hle := qaryCondEntropy_le_comp_right F (fun ω ↦ (S.W ω, S.Z ω))
      (fun ω ↦ (fun n : Fin N ↦ S.Q f n ω, S.Z' ω)) g P
    rw [← hcomp] at hle
    have hle2 := qaryCondEntropy_le_qaryEntropy F (fun ω ↦ (S.W ω, S.Z ω))
      (fun ω ↦ (fun n : Fin (N + 1) ↦ padFn q₀ (fun i ↦ S.Q f i ω) n, S.Z' ω)) P
    have hmi0 := S.msg_noise_query_indep f
    have hmi1 := qaryMutualInfo_eq_sub_qaryCondEntropy F (fun ω ↦ (S.W ω, S.Z ω))
      (fun ω ↦ (fun n : Fin N ↦ S.Q f n ω, S.Z' ω)) P
    have hmi2 := qaryMutualInfo_eq_sub_qaryCondEntropy F (fun ω ↦ (S.W ω, S.Z ω))
      (fun ω ↦ (fun n : Fin (N + 1) ↦ padFn q₀ (fun i ↦ S.Q f i ω) n, S.Z' ω)) P
    have hnn := qaryMutualInfo_nonneg F (fun ω ↦ (S.W ω, S.Z ω))
      (fun ω ↦ (fun n : Fin (N + 1) ↦ padFn q₀ (fun i ↦ S.Q f i ω) n, S.Z' ω)) P
    linarith
  user_privacy_collector := by
    intro f hf
    let lift : (Fin N → Answer) × (Fin N → Query) × CollRand →
        (Fin (N + 1) → Answer) × (Fin (N + 1) → Query) × CollRand :=
      fun p ↦ (padFn a₀ p.1, padFn q₀ p.2.1, p.2.2)
    let Old := fun ω ↦ (fun n : Fin N ↦ S.A f n ω, fun n : Fin N ↦ S.Q f n ω, S.Z' ω)
    let New := fun ω ↦ (fun n : Fin (N + 1) ↦ padFn a₀ (fun i ↦ S.A f i ω) n,
      fun n : Fin (N + 1) ↦ padFn q₀ (fun i ↦ S.Q f i ω) n, S.Z' ω)
    let WF := linearCombMsgRV f S.W
    have hcomp : (fun ω ↦ (New ω, WF ω)) =
        (Prod.map lift id) ∘ (fun ω ↦ (Old ω, WF ω)) := rfl
    have hle := qaryCondEntropy_le_comp_right F S.W
      (fun ω ↦ (Old ω, WF ω)) (Prod.map lift id) P
    rw [← hcomp] at hle
    have hmi0 := S.user_privacy_collector f hf
    have hmi1 := qaryCondMutualInfo_eq_cond_sub F S.W Old WF P
    have hmi2 := qaryCondMutualInfo_eq_cond_sub F S.W New WF P
    have hnn := qaryCondMutualInfo_nonneg F S.W New WF P
    linarith
  collector_privacy_server := by
    intro n f f' hff'
    refine Fin.lastCases ?_ ?_ n
    · let lift : (Fin K → Fin L → F) → Answer × Query × (Fin K → Fin L → F) :=
        fun w ↦ (a₀, q₀, w)
      have hcomp : ∀ g : Fin K → F,
          (fun ω ↦ (padFn a₀ (fun i ↦ S.A g i ω) (Fin.last N),
            padFn q₀ (fun i ↦ S.Q g i ω) (Fin.last N), S.W ω)) = lift ∘ S.W := fun g ↦ by
        funext ω; dsimp [lift]; simp
      rw [hcomp f, hcomp f']
    · intro m
      have hcomp : ∀ g : Fin K → F,
          (fun ω ↦ (padFn a₀ (fun i ↦ S.A g i ω) m.castSucc,
            padFn q₀ (fun i ↦ S.Q g i ω) m.castSucc, S.W ω)) =
          (fun ω ↦ (S.A g m ω, S.Q g m ω, S.W ω)) := fun g ↦ by
        funext ω; simp
      rw [hcomp f, hcomp f', S.collector_privacy_server m f f' hff']

theorem EpidemiologicalScheme.padIdleServer_fanoSlack
    {F : Type*} [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K N E L : ℕ}
    {Noise : Type*} [Fintype Noise] [MeasurableSpace Noise] [MeasurableSingletonClass Noise]
    {Share : Type*} [Fintype Share] [MeasurableSpace Share] [MeasurableSingletonClass Share]
    {CollRand : Type*} [Fintype CollRand] [MeasurableSpace CollRand]
    [MeasurableSingletonClass CollRand]
    {Query : Type*} [Fintype Query] [MeasurableSpace Query] [MeasurableSingletonClass Query]
    {Answer : Type*} [Fintype Answer] [MeasurableSpace Answer] [MeasurableSingletonClass Answer]
    (S : EpidemiologicalScheme F Ω P K N E L Noise Share CollRand Query Answer)
    (d₀ : Share) (q₀ : Query) (a₀ : Answer) :
    (S.padIdleServer d₀ q₀ a₀).fanoSlack = S.fanoSlack := by
  have hrec : ∀ f ω, (S.padIdleServer d₀ q₀ a₀).reconstructedMsg f ω = S.reconstructedMsg f ω := by
    intro f ω
    dsimp [reconstructedMsg, padIdleServer]
    simp only [padFn_castSucc]
  have hpe : ∀ f, (S.padIdleServer d₀ q₀ a₀).decodingErrorProb f = S.decodingErrorProb f := by
    intro f
    dsimp [decodingErrorProb]
    simp_rw [hrec f]
    rfl
  dsimp [fanoSlack, maxDecodingErrorProb]
  simp_rw [hpe]

private lemma EpidemiologicalScheme.le_remAnswerEntropy_of_uploadSub_const
    {F : Type*} [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K N E L : ℕ}
    {Noise : Type*} [Fintype Noise] [MeasurableSpace Noise] [MeasurableSingletonClass Noise]
    {Share : Type*} [Fintype Share] [MeasurableSpace Share] [MeasurableSingletonClass Share]
    {CollRand : Type*} [Fintype CollRand] [MeasurableSpace CollRand]
    [MeasurableSingletonClass CollRand]
    {Query : Type*} [Fintype Query] [MeasurableSpace Query] [MeasurableSingletonClass Query]
    {Answer : Type*} [Fintype Answer] [MeasurableSpace Answer] [MeasurableSingletonClass Answer]
    (S : EpidemiologicalScheme F Ω P K N E L Noise Share CollRand Query Answer)
    (f : Fin K → F) (T : Finset (Fin N)) (d₀ : Fin K × ↥T → Share)
    (hD : S.uploadSub T = fun _ ↦ d₀) :
    qaryCondEntropy F (subTuple (S.A f) Tᶜ)
      (fun ω ↦ (linearCombMsgRV f S.W ω, (fun n ↦ S.Q f n ω, S.Z' ω))) P ≤
      S.remAnswerEntropy (fun _ : Fin 1 ↦ f) f T := by
  change qaryCondEntropy F (subTuple (S.A f) Tᶜ)
      (fun ω ↦ (linearCombMsgRV f S.W ω, (fun n ↦ S.Q f n ω, S.Z' ω))) P ≤
    qaryCondEntropy F (subTuple (S.A f) Tᶜ)
      (fun ω ↦ (linearCombTupleRV (fun _ : Fin 1 ↦ f) S.W ω, S.uploadSub T ω,
        fun n ↦ S.Q f n ω, S.Z' ω)) P
  let liftD : (Fin L → F) × ((Fin N → Query) × CollRand) →
      (Fin 1 → Fin L → F) × (Fin K × ↥T → Share) × ((Fin N → Query) × CollRand) :=
    fun q ↦ (fun _ ↦ q.1, d₀, q.2)
  have hcomp : (fun ω ↦ (linearCombTupleRV (fun _ : Fin 1 ↦ f) S.W ω,
      S.uploadSub T ω, fun n ↦ S.Q f n ω, S.Z' ω)) =
      liftD ∘ (fun ω ↦ (linearCombMsgRV f S.W ω, (fun n ↦ S.Q f n ω, S.Z' ω))) := by
    funext ω
    dsimp [liftD]
    rw [hD]
    refine Prod.ext (funext fun i ↦ by fin_cases i; rfl) rfl
  rw [hcomp]
  exact qaryCondEntropy_le_comp_right F (subTuple (S.A f) Tᶜ)
    (fun ω ↦ (linearCombMsgRV f S.W ω, (fun n ↦ S.Q f n ω, S.Z' ω))) liftD P

/-- **Compiled-Source Counterexample for Lemma 4 (Eq. (29))**:
adjoining a 4th idle server (`n = 3`) to `csaSchemeZMod p hp` yields a valid 4-server
`EpidemiologicalScheme` over $\mathbb{F}_p$ ($p \ge 5, K = 2, N = 4, E = 1, L = 1, P_e = 0$)
in which the un-averaged pointwise inequality (Eq. (29)) fails at the size-$1$
subset $\mathcal{E} = \{3\}$ while holding after Han-inequality subset averaging. -/
theorem lemma4_pointwise_counterexample_zmod (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    let f : Fin 2 → ZMod p := ![1, 0]
    let T : Finset (Fin 4) := {3}
    f ≠ 0 ∧ T.card = 1 ∧
      ¬ ((1 - (1 : ℝ) / (4 : ℝ)) *
          qaryCondEntropy (ZMod p)
            (fun ω n ↦
              ((csaSchemeZMod p hp).padIdleServer (fun _ ↦ 0) (fun _ _ ↦ 0) 0).A f n ω)
            (fun ω ↦
              (fun n ↦
                ((csaSchemeZMod p hp).padIdleServer (fun _ ↦ 0) (fun _ _ ↦ 0) 0).Q f n ω,
               ((csaSchemeZMod p hp).padIdleServer (fun _ ↦ 0) (fun _ _ ↦ 0) 0).Z' ω))
            (csaMeasure (ZMod p) 2 1 1) ≥
        ((1 : ℝ) -
          ((csaSchemeZMod p hp).padIdleServer (fun _ ↦ 0) (fun _ _ ↦ 0) 0).fanoSlack) +
          ((csaSchemeZMod p hp).padIdleServer (fun _ ↦ 0) (fun _ _ ↦ 0) 0).remAnswerEntropy
            (fun _ : Fin 1 ↦ f) f T) := by
  dsimp only
  set S' := (csaSchemeZMod p hp).padIdleServer (fun _ ↦ 0) (fun _ _ ↦ 0) 0
  let f : Fin 2 → ZMod p := ![1, 0]
  let T : Finset (Fin 4) := {3}
  have hf : f ≠ 0 := fun h ↦ (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [f] using congrFun h 0)
  have hT_card : T.card = 1 := Finset.card_singleton 3
  refine ⟨hf, hT_card, fun hcontra ↦ ?_⟩
  have hslack : S'.fanoSlack = 0 := by
    rw [EpidemiologicalScheme.padIdleServer_fanoSlack]
    exact csaScheme_fanoSlack_eq_zero le_rfl (zmod_three_nodes_add_ne_zero p hp)
      (zmod_three_nodes_injective p hp) (zmod_one_pole_injective p)
  have hH_pos : 1 ≤ qaryCondEntropy (ZMod p) (fun ω n ↦ S'.A f n ω)
      (fun ω ↦ (fun n ↦ S'.Q f n ω, S'.Z' ω)) (csaMeasure (ZMod p) 2 1 1) := by
    have hsplit_empty := S'.lemma4_pointwise_split hf ∅ (by simp)
    have hemp : qaryCondEntropy (ZMod p) (subTuple (S'.A f) ∅)
        (fun ω ↦ (subTuple (S'.Q f) ∅ ω, S'.Z' ω)) (csaMeasure (ZMod p) 2 1 1) = 0 :=
      qaryCondEntropy_subTuple_empty _ _ _ _
    have hrem_nn := S'.remAnswerEntropy_nonneg (fun _ : Fin 1 ↦ f) f ∅
    rw [hemp, hslack] at hsplit_empty
    norm_num at hsplit_empty
    linarith
  let QZ := fun ω ↦ (fun n ↦ S'.Q f n ω, S'.Z' ω)
  have hchain1 := qaryCondEntropy_prod_left (ZMod p) (linearCombMsgRV f S'.W)
    (fun ω n ↦ S'.A f n ω) QZ (csaMeasure (ZMod p) 2 1 1)
  have hchain2 := qaryCondEntropy_prod_left_swap (ZMod p) (linearCombMsgRV f S'.W)
    (fun ω n ↦ S'.A f n ω) QZ (csaMeasure (ZMod p) 2 1 1)
  have hdec0 : qaryCondEntropy (ZMod p) (linearCombMsgRV f S'.W)
      (fun ω ↦ (fun n ↦ S'.A f n ω, QZ ω)) (csaMeasure (ZMod p) 2 1 1) = 0 := by
    have hle := S'.decodability f
    have hnn := qaryCondEntropy_nonneg (ZMod p) (linearCombMsgRV f S'.W)
      (fun ω ↦ (fun n ↦ S'.A f n ω, QZ ω)) (csaMeasure (ZMod p) 2 1 1)
    rw [hslack] at hle
    linarith
  have hW_QZ : qaryCondEntropy (ZMod p) (linearCombMsgRV f S'.W) QZ
      (csaMeasure (ZMod p) 2 1 1) = 1 := by
    have hW_det : qaryCondEntropy (ZMod p) (linearCombMsgRV f S'.W)
        (fun ω ↦ (S'.W ω, S'.Z ω)) (csaMeasure (ZMod p) 2 1 1) = 0 :=
      qaryCondEntropy_comp_self (ZMod p)
        (fun p : (Fin 2 → Fin 1 → ZMod p) × (Fin 2 → (Fin 1 → Fin 1 → ZMod p)) ↦
          linearCombMsg f p.1)
        (fun ω ↦ (S'.W ω, S'.Z ω)) (csaMeasure (ZMod p) 2 1 1)
    have heq : qaryCondEntropy (ZMod p) (linearCombMsgRV f S'.W) QZ
        (csaMeasure (ZMod p) 2 1 1) =
        qaryEntropy (ZMod p) (linearCombMsgRV f S'.W) (csaMeasure (ZMod p) 2 1 1) :=
      qaryCondEntropy_eq_of_indep_det (ZMod p) (S'.msg_noise_query_indep f) hW_det
        (qaryCondEntropy_comp_self (ZMod p) id QZ (csaMeasure (ZMod p) 2 1 1))
    rw [heq, qaryEntropy_linearCombMsgRV hf S'.msg_uniform]
    norm_num
  have hD_const : S'.uploadSub T = fun _ _ _ ↦ 0 := by
    funext ω ⟨k, i⟩
    have hi : i.1 = Fin.last 3 := Finset.mem_singleton.mp i.2
    change S'.D k i.1 ω = 0
    rw [hi]
    exact padFn_last _ _
  have hA_le_rem : qaryCondEntropy (ZMod p) (fun ω n ↦ S'.A f n ω)
      (fun ω ↦ (linearCombMsgRV f S'.W ω, QZ ω)) (csaMeasure (ZMod p) 2 1 1) ≤
      S'.remAnswerEntropy (fun _ : Fin 1 ↦ f) f T := by
    let gATc : (↥Tᶜ → ZMod p) → (Fin 4 → ZMod p) := fun u ↦
      padFn 0 (fun m : Fin 3 ↦
        u ⟨m.castSucc, by simp only [Finset.mem_compl]; fin_cases m <;> decide⟩)
    have hcomp : (fun ω n ↦ S'.A f n ω) = gATc ∘ subTuple (S'.A f) Tᶜ := by
      funext ω n
      fin_cases n <;> rfl
    have hle1 := qaryCondEntropy_comp_left_le (ZMod p) gATc (subTuple (S'.A f) Tᶜ)
      (fun ω ↦ (linearCombMsgRV f S'.W ω, QZ ω)) (csaMeasure (ZMod p) 2 1 1)
    rw [← hcomp] at hle1
    exact hle1.trans (S'.le_remAnswerEntropy_of_uploadSub_const f T (fun _ ↦ 0) hD_const)
  have hH_le : qaryCondEntropy (ZMod p) (fun ω n ↦ S'.A ![1, 0] n ω)
      (fun ω ↦ (fun n ↦ S'.Q ![1, 0] n ω, S'.Z' ω)) (csaMeasure (ZMod p) 2 1 1) ≤
      1 + S'.remAnswerEntropy (fun _ : Fin 1 ↦ ![1, 0]) ![1, 0] {3} := by
    have h0 : qaryCondEntropy (ZMod p) (fun ω n ↦ S'.A f n ω) QZ (csaMeasure (ZMod p) 2 1 1) ≤
        1 + S'.remAnswerEntropy (fun _ : Fin 1 ↦ f) f T := by
      linarith
    simpa only [f, T] using h0
  rw [hslack] at hcontra
  dsimp only [f] at hH_pos
  linarith

end Lemma4Counterexample

end Papers.arxiv_2212_05914

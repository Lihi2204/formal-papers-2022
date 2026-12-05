module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyoung Park, Huy Tuan Pham, "On a
   conjecture of Talagrand on selector processes and a consequence on positive empirical
   processes", arXiv:2204.10309, https://arxiv.org/abs/2204.10309. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10309.EmpiricalDiscretization
public import Papers.arxiv_2204_10309.MultisetProcess

/-!
# Positive Empirical Processes, Half-Space Covering, and Symmetric Subtuple Witnesses

This module proves the positive empirical process half-space covering theorem (Theorem 1.3), its
extension to infinite uniformly totally bounded $L^\infty$ families
(`main.tex:287`), and the symmetric subtuple witness theorem (Remark 3.2) for
Jinyoung Park and Huy Tuan Pham, *On a conjecture of Talagrand on selector processes and a
consequence on positive empirical processes* (`main.tex`), inside
`namespace Papers.arxiv_2204_10309` without `[DecidableEq]` binders over arbitrary measurable
spaces $(\mathbb{T}, \nu)$ equipped with a probability measure $\nu$:

1. **Positive empirical process half-space covering**: combining
   `exists_measurable_grid_discretization` at $\varepsilon = E / 4$ with
   `hasMultisetCoverOfCostLe_multinomial_excursion` on `multisetSphere`, pruned Chernoff half-spaces
   `exists_empirical_halfspace_of_pruned_multiset`, and a zero-cost indicator half-space on $B_0$
   yields `exists_empirical_halfSpace_cover` ($L \ge 17 \cdot 10^{27}$, finite $\mathcal{C}$, exact
   pointwise inclusion on $\Omega_0$) and `exists_const_empirical_halfSpace_cover`.
2. **Uniformly totally bounded $L^\infty$ families (`main.tex:287`)**: countable $1/(n+1)$ uniform
   net approximation establishes `Integrable` of the empirical supremum and transfers Theorem 1.3
   from a finite $(E / 4)$-net in `exists_empirical_halfSpace_cover_of_totallyBounded`
   ($L \ge 18 \cdot 10^{27}$) and `exists_const_empirical_halfSpace_cover_of_totallyBounded`, and
   for countable families totally bounded in $eLpNorm \cdot \top \nu$ via a $\nu$-null excision
   set in `exists_empirical_halfSpace_cover_of_countable_eLpNorm_totallyBounded` and
   `exists_const_empirical_halfSpace_cover_of_countable_eLpNorm_totallyBounded`.
3. **Symmetric subtuple witnesses**: instantiating
   `hasMultisetCoverOfCostLe_multinomial_excursion_const_mul` at $\alpha = c^{-1}$ and assembling
   `multisetTupleSet` across $1 \le k \le N$ yields
   `exists_symmetric_tuple_cover_of_empirical_excursion`
   ($L \ge 4 (\lceil c^{-1} \rceil + 1) \cdot 10^{27} + 1$) and
   `exists_const_symmetric_tuple_cover_of_empirical_excursion`.
4. **Sharpness and `[Nontrivial]` witnesses on `Fin 2`**: necessity of $0 < E$ via
   `not_exists_empirical_halfSpace_cover_zero_singleton`, plus active `[Nontrivial]` witnesses
   `exists_empirical_halfSpace_cover_pair_indicators_fin_two` and
   `exists_symmetric_tuple_cover_pair_indicators_fin_two`.

## Main results

- `Papers.arxiv_2204_10309.exists_empirical_halfSpace_cover`,
  `Papers.arxiv_2204_10309.exists_const_empirical_halfSpace_cover`.
- `Papers.arxiv_2204_10309.exists_empirical_halfSpace_cover_of_totallyBounded`,
  `Papers.arxiv_2204_10309.exists_const_empirical_halfSpace_cover_of_totallyBounded`,
  `Papers.arxiv_2204_10309.exists_empirical_halfSpace_cover_of_countable_eLpNorm_totallyBounded`,
  and the universal-constant theorem in `Papers.arxiv_2204_10309`:
  `exists_const_empirical_halfSpace_cover_of_countable_eLpNorm_totallyBounded`.
- `Papers.arxiv_2204_10309.exists_symmetric_tuple_cover_of_empirical_excursion`,
  `Papers.arxiv_2204_10309.exists_const_symmetric_tuple_cover_of_empirical_excursion`.
- `Papers.arxiv_2204_10309.not_exists_empirical_halfSpace_cover_zero_singleton`,
  `Papers.arxiv_2204_10309.exists_empirical_halfSpace_cover_pair_indicators_fin_two`,
  `Papers.arxiv_2204_10309.exists_symmetric_tuple_cover_pair_indicators_fin_two`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 & Section 3.2 (`lines 273–285, 645–722`):
  `exists_empirical_halfSpace_cover`, `exists_const_empirical_halfSpace_cover`,
  `not_exists_empirical_halfSpace_cover_zero_singleton`,
  `exists_empirical_halfSpace_cover_pair_indicators_fin_two`.
- Section 1 (`line 287`): `exists_empirical_halfSpace_cover_of_totallyBounded`,
  `exists_const_empirical_halfSpace_cover_of_totallyBounded`,
  `exists_empirical_halfSpace_cover_of_countable_eLpNorm_totallyBounded`,
  `exists_const_empirical_halfSpace_cover_of_countable_eLpNorm_totallyBounded`.
- Section 3.2 (`lines 723–729`):
  `exists_symmetric_tuple_cover_of_empirical_excursion`,
  `exists_const_symmetric_tuple_cover_of_empirical_excursion`,
  `exists_symmetric_tuple_cover_pair_indicators_fin_two`.

## Formalization notes

- **Note 5 (`main.tex:723–729`)**: The literal remark quantifies universally
  over all $k \ge 1$, which is impossible when $k > N$ (refuted at $N = 1$, $k = 2$ by
  `Papers.arxiv_2204_10309.not_exists_const_forall_k_symmetric_subtuple_witness` in
  `Papers.arxiv_2204_10309.Counterexamples`), and inherits $0 < E < \infty$ from Theorem 1.3.
  Following `main.tex:726` ($V_k = \bigcup_{G \in \mathcal{G},\, |G| = k} V_k(G)$), we construct
  the symmetric measurable sequence $(V_k)_{k \in \mathbb{N}}$ first with
  $\nu^{\otimes k}(V_k) \le \frac{1}{2}(ck/N)^k$ for all $k \ge 1$, and produce an existential
  subtuple witness $1 \le k \le N$ on the excursion event.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_10309

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Finset NNReal

/-! ### 1. Discretized Excursion Reduction and Positive Empirical Process Half-Space Covering -/

section FiniteEmpiricalProcess

private lemma nonempty_of_empirical_integral_pos {Ω₀ 𝕋 : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {N : ℕ} {Y : Fin N → Ω₀ → 𝕋} {ℱ : Set (𝕋 → ℝ)}
    (hE_pos : 0 < ∫ ω : Ω₀,
      sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) ∂P) :
    ℱ.Nonempty := by
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty.mp hne] at hE_pos; simp at hE_pos

private lemma exists_discretized_multiset_excursion_reduction {Ω₀ 𝕋 : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace 𝕋] {P : Measure Ω₀}
    {ν : Measure 𝕋} [IsProbabilityMeasure ν] {N : ℕ} (hN : 1 ≤ N)
    {Y : Fin N → Ω₀ → 𝕋} (hind : iIndepFun Y P) (hY : ∀ i : Fin N, HasLaw (Y i) ν P)
    {ℱ : Set (𝕋 → ℝ)} (hℱ_fin : ℱ.Finite) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hnn : ∀ f ∈ ℱ, ∀ y : 𝕋, 0 ≤ f y) (hLinf : ∀ f ∈ ℱ, MemLp f ⊤ ν)
    {L₀ L : ℝ} (hL₀_nn : 0 ≤ L₀) (hL : (5 / 4) * L₀ + 1 / 4 ≤ L)
    (hE_pos : 0 < ∫ ω : Ω₀,
      sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) ∂P) :
    ∃ (X : Type) (_ : Fintype X) (B₀ : Set 𝕋) (π : 𝕋 → X)
      (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a})) (Λ : Set (X → ℝ)),
      MeasurableSet B₀ ∧ ν B₀ = 0 ∧ P {ω : Ω₀ | ∃ i : Fin N, Y i ω ∈ B₀} = 0 ∧
      Λ.Finite ∧ Λ.Nonempty ∧ (∀ lam ∈ Λ, ∀ a : X, 0 ≤ lam a) ∧
      0 < (∫ W, sSup ((fun lam ↦ ∑ a, (W a : ℝ) * lam a) '' Λ)
        ∂multinomialMeasure N (pushforwardSimplex ν π hπ)) ∧
      ∀ ω : Ω₀,
        L * (∫ ω' : Ω₀,
          sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω')) '' ℱ) ∂P) ≤
          sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) →
        (∀ i : Fin N, Y i ω ∉ B₀) →
        empiricalCount (fun i : Fin N ↦ π (Y i ω)) ∈
          {S : X → ℕ | L₀ * (∫ W, sSup ((fun lam ↦ ∑ a, (W a : ℝ) * lam a) '' Λ)
              ∂multinomialMeasure N (pushforwardSimplex ν π hπ)) ≤
              sSup ((fun lam ↦ ∑ a, (S a : ℝ) * lam a) '' Λ)} ∩
            (multisetSphere X N : Set (X → ℕ)) := by
  have hℱ_ne : ℱ.Nonempty := nonempty_of_empirical_integral_pos hE_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let E : ℝ := ∫ ω : Ω₀,
    sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) ∂P
  have hE_gt : 0 < E := hE_pos
  obtain ⟨B₀, B, _, π, hπ, Λ, hΛ_fin, hΛ_ne, hΛ_nn, hB₀_meas, hB₀_null, hdet, hlaw_approx⟩ :=
    exists_measurable_grid_discretization ν hℱ_fin hℱ_ne hmeas hnn hLinf (by linarith : 0 < E / 4)
  obtain ⟨hP_B₀, -, hE_approx⟩ := hlaw_approx hN hind hY
  let E_mult : ℝ := ∫ W, sSup ((fun lam ↦ ∑ a, (W a : ℝ) * lam a) '' Λ)
    ∂multinomialMeasure N (pushforwardSimplex ν π hπ)
  obtain ⟨hE_diff_le, hE_mult_diff_le⟩ := abs_sub_le_iff.mp hE_approx
  have hE_mult_div_lb : (3 / 4) * E ≤ (1 / (N : ℝ)) * E_mult := by
    change E - (1 / (N : ℝ)) * E_mult ≤ E / 4 at hE_diff_le; linarith
  have hE_mult_div_ub : (1 / (N : ℝ)) * E_mult ≤ (5 / 4) * E := by
    change (1 / (N : ℝ)) * E_mult - E ≤ E / 4 at hE_mult_diff_le; linarith
  have hE_mult_pos : 0 < E_mult :=
    pos_of_mul_pos_right (by linarith : 0 < (1 / (N : ℝ)) * E_mult) (by positivity)
  refine ⟨Fin hℱ_fin.toFinset.card → Fin B, inferInstance, B₀, π, hπ, Λ,
    hB₀_meas, hB₀_null, hP_B₀, hΛ_fin, hΛ_ne, hΛ_nn, hE_mult_pos, fun ω hω_exc hω_not_B₀ ↦ ?_⟩
  refine ⟨?_, by rw [coe_multisetSphere]; exact sum_empiricalCount (fun i : Fin N ↦ π (Y i ω))⟩
  have hdet_ub := (abs_sub_le_iff.mp (hdet hN (fun i ↦ Y i ω) hω_not_B₀)).1
  dsimp only [Function.comp_def] at hdet_ub
  refine le_of_mul_le_mul_left ?_ (one_div_pos.mpr hN_pos)
  calc (1 / (N : ℝ)) * (L₀ * E_mult)
      = L₀ * ((1 / (N : ℝ)) * E_mult) := by ring
    _ ≤ L₀ * ((5 / 4) * E) := mul_le_mul_of_nonneg_left hE_mult_div_ub hL₀_nn
    _ = ((5 / 4) * L₀) * E := by ring
    _ ≤ (L - 1 / 4) * E := mul_le_mul_of_nonneg_right (by linarith) hE_gt.le
    _ ≤ sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) - E / 4 := by
        linarith [show L * E ≤ _ from hω_exc]
    _ ≤ (1 / (N : ℝ)) * sSup ((fun lam ↦
          ∑ a, (empiricalCount (fun i : Fin N ↦ π (Y i ω)) a : ℝ) * lam a) '' Λ) := by linarith

private lemma exists_null_indicator_halfSpace {Ω₀ 𝕋 : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace 𝕋] {P : Measure Ω₀} {N : ℕ} (hN : 1 ≤ N) {Y : Fin N → Ω₀ → 𝕋}
    {B₀ : Set 𝕋} (hB₀_meas : MeasurableSet B₀)
    (hP_B₀ : P {ω : Ω₀ | ∃ i : Fin N, Y i ω ∈ B₀} = 0) :
    ∃ p₀ : (𝕋 → ℝ) × ℝ, Measurable p₀.1 ∧ (∀ y : 𝕋, 0 ≤ p₀.1 y) ∧ 0 < p₀.2 ∧
      {ω : Ω₀ | ∃ i : Fin N, Y i ω ∈ B₀} ⊆
        {ω : Ω₀ | p₀.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p₀.1 (Y i ω)} ∧
      P {ω : Ω₀ | p₀.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p₀.1 (Y i ω)} = 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let g₀ : 𝕋 → ℝ := B₀.indicator fun _ ↦ (N : ℝ)
  refine ⟨(g₀, 1), measurable_const.indicator hB₀_meas,
    fun y ↦ Set.indicator_nonneg (fun _ _ ↦ hN_pos.le) y, zero_lt_one, ?_, ?_⟩
  · intro ω ⟨i₀, hi₀⟩
    have hsum_ge : (N : ℝ) ≤ ∑ i : Fin N, g₀ (Y i ω) :=
      (Set.indicator_of_mem hi₀ (fun _ ↦ (N : ℝ))) ▸ Finset.single_le_sum
        (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ hN_pos.le) (Y i ω)) (Finset.mem_univ i₀)
    change (1 : ℝ) ≤ (1 / (N : ℝ)) * ∑ i : Fin N, g₀ (Y i ω)
    exact (by field_simp : (1 : ℝ) = (1 / (N : ℝ)) * (N : ℝ)).trans_le
      (mul_le_mul_of_nonneg_left hsum_ge (by positivity))
  · refine measure_mono_null (fun ω hω ↦ ?_) hP_B₀
    by_contra hnot; simp only [Set.mem_ofPred_eq, not_exists] at hnot
    have hsum0 : ∑ i : Fin N, g₀ (Y i ω) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hnot i) _
    change (1 : ℝ) ≤ (1 / (N : ℝ)) * ∑ i : Fin N, g₀ (Y i ω) at hω
    rw [hsum0, mul_zero] at hω; linarith

/-- Explicit-constant ($L \ge 17 \cdot 10^{27}$) half-space covering theorem for positive empirical
processes: for $N \ge 1$, i.i.d. random variables $Y_0, \dots, Y_{N-1} : \Omega_0 \to \mathbb{T}$
with law $\nu$, and any finite collection $\mathcal{F}$ of measurable nonnegative $L^\infty(\nu)$
functions with strictly positive expected empirical supremum $E > 0$, there exists a finite
collection $\mathcal{C}$ of pairs $(g, t)$ ($g \ge 0$ measurable, $t > 0$) whose empirical
half-spaces pointwise cover $\{L E \le \sup_{f \in \mathcal{F}} Z_f\}$ on all of $\Omega_0$ with
total `Measure` and `Measure.real` probability at most $1 / 2$. -/
theorem exists_empirical_halfSpace_cover {Ω₀ 𝕋 : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace 𝕋] {P : Measure Ω₀}
    {ν : Measure 𝕋} [IsProbabilityMeasure ν] {N : ℕ} (hN : 1 ≤ N)
    {Y : Fin N → Ω₀ → 𝕋} (hind : iIndepFun Y P) (hY : ∀ i : Fin N, HasLaw (Y i) ν P)
    {ℱ : Set (𝕋 → ℝ)} (hℱ_fin : ℱ.Finite) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hnn : ∀ f ∈ ℱ, ∀ y : 𝕋, 0 ≤ f y) (hLinf : ∀ f ∈ ℱ, MemLp f ⊤ ν)
    {L : ℝ} (hL : 17 * (10 : ℝ) ^ 27 ≤ L)
    (hE_pos : 0 < ∫ ω : Ω₀,
      sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) ∂P) :
    ∃ 𝒞 : Set ((𝕋 → ℝ) × ℝ), 𝒞.Finite ∧
      (∀ p ∈ 𝒞, Measurable p.1 ∧ (∀ y : 𝕋, 0 ≤ p.1 y) ∧ 0 < p.2) ∧
      {ω : Ω₀ | L * (∫ ω' : Ω₀,
          sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω')) '' ℱ) ∂P) ≤
          sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ)} ⊆
        ⋃ p ∈ 𝒞, {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)} ∧
      (∑' p : 𝒞, P {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤ 1 / 2 ∧
      Summable (fun p : 𝒞 ↦
        P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ∧
      (∑' p : 𝒞, P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤ 1 / 2 := by
  classical
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let L₀ : ℝ := 8 * (10 : ℝ) ^ 27
  obtain ⟨X, _, B₀, π, hπ, Λ, hB₀_meas, -, hP_B₀, hΛ_fin, hΛ_ne, hΛ_nn, hE_mult_pos, htrans⟩ :=
    exists_discretized_multiset_excursion_reduction hN hind hY hℱ_fin hmeas hnn hLinf
      (L₀ := L₀) (L := L) (by positivity) (by dsimp [L₀]; linarith) hE_pos
  let μ := pushforwardSimplex ν π hπ
  let ν_wt : X → ℝ := fun a ↦ Real.exp 1 * (N : ℝ) * (μ.weights a : ℝ)
  let m_wt : X → ℝ := fun a ↦ 2 * (N : ℝ) * (μ.weights a : ℝ)
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hν_nn : ∀ a : X, 0 ≤ ν_wt a :=
    fun a ↦ mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg N)) (μ.weights a).2
  have hm_le : ∀ a : X, m_wt a ≤ ν_wt a := fun a ↦
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2_le_e (Nat.cast_nonneg N)) (μ.weights a).2
  let ℱ_M : Set (X → ℕ) :=
    {S : X → ℕ | L₀ * (∫ W, sSup ((fun lam ↦ ∑ a, (W a : ℝ) * lam a) '' Λ)
        ∂multinomialMeasure N μ) ≤ sSup ((fun lam ↦ ∑ a, (S a : ℝ) * lam a) '' Λ)} ∩
      (multisetSphere X N : Set (X → ℕ))
  have : Finite ℱ_M := ((multisetSphere X N).finite_toSet.subset Set.inter_subset_right).to_subtype
  have hcov_M : HasMultisetCoverOfCostLe ν_wt (1 / 2) ℱ_M :=
    (hasMultisetCoverOfCostLe_multinomial_excursion (L := L₀) le_rfl hN μ hΛ_ne hΛ_nn
      (fun _ ↦ (hΛ_fin.image _).bddAbove) hE_mult_pos).mono Set.inter_subset_left
  obtain ⟨𝒢_all, h𝒢_all_cov, h𝒢_all_cost, h𝒢_all_pruned⟩ :=
    exists_pruned_multisetCover_of_hasMultisetCoverOfCostLe hν_nn hm_le hcov_M
  choose g_cov hg_mem hg_le using fun S : ℱ_M ↦ (isMultisetCover_def _ _).mp h𝒢_all_cov S.1 S.2
  let 𝒢 : Set (X → ℕ) := Set.range g_cov
  have : Finite 𝒢 := (Set.finite_range g_cov).to_subtype
  have h𝒢_sub : 𝒢 ⊆ 𝒢_all := by rintro _ ⟨S, rfl⟩; exact hg_mem S
  have h𝒢_cost : (∑' G : 𝒢, ENNReal.ofReal (multisetTermWeight ν_wt G.1)) ≤
      ENNReal.ofReal (1 / 2) :=
    (tsum_comp_le_tsum_of_injective (Set.inclusion_injective h𝒢_sub)
      (fun G : 𝒢_all ↦ ENNReal.ofReal (multisetTermWeight ν_wt G.1))).trans h𝒢_all_cost
  have hG_ne : ∀ G : 𝒢, G.1 ≠ 0 := by
    rintro ⟨G, hG⟩ rfl
    have h0 : ENNReal.ofReal (multisetTermWeight ν_wt (⟨0, hG⟩ : 𝒢).1) = 1 := by simp
    have h1 : (1 : ℝ≥0∞) ≤ ∑' H : 𝒢, ENNReal.ofReal (multisetTermWeight ν_wt H.1) :=
      h0 ▸ le_tsum (fun H : 𝒢 ↦ ENNReal.ofReal (multisetTermWeight ν_wt H.1)) (⟨0, hG⟩ : 𝒢)
    exact not_lt_of_ge (h1.trans h𝒢_cost) (ENNReal.ofReal_lt_one.mpr (by norm_num))
  have hwit : ∀ G : 𝒢, ∃ p : (𝕋 → ℝ) × ℝ,
      Measurable p.1 ∧ (∀ y : 𝕋, 0 ≤ p.1 y) ∧ 0 < p.2 ∧
      {ω : Ω₀ | G.1 ≤ empiricalCount (fun i : Fin N ↦ π (Y i ω))} ⊆
        {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)} ∧
      P.real {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)} ≤
        multisetTermWeight ν_wt G.1 := fun G ↦ by
    obtain ⟨g, t, hg_m, hg_nn, ht_pos, hsub, hprob⟩ :=
      exists_empirical_halfspace_of_pruned_multiset hN hind hY hπ (hG_ne G)
        (h𝒢_all_pruned G.1 (h𝒢_sub G.2))
    exact ⟨(g, t), hg_m, hg_nn, ht_pos, hsub, hprob⟩
  choose φ hφ_meas hφ_nn hφ_pos hφ_sub hφ_prob using hwit
  let 𝒞₀ : Set ((𝕋 → ℝ) × ℝ) := Set.range φ
  obtain ⟨p₀, hp₀_meas, hp₀_nn, hp₀_pos, hp₀_cov, hp₀_null⟩ :=
    exists_null_indicator_halfSpace hN hB₀_meas hP_B₀
  let E_ev : (𝕋 → ℝ) × ℝ → Set Ω₀ := fun p ↦
    {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)}
  let 𝒞 : Set ((𝕋 → ℝ) × ℝ) := insert p₀ 𝒞₀
  have h𝒞_fin : 𝒞.Finite := (Set.finite_range φ).insert p₀
  have : Finite 𝒞 := h𝒞_fin.to_subtype
  have hofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ← one_div]
  have h𝒞₀_tsum : (∑' p : 𝒞₀, P (E_ev p.1)) ≤ 1 / 2 := by
    let sec : 𝒞₀ → 𝒢 := fun p ↦ p.2.choose
    have hsec : ∀ p : 𝒞₀, φ (sec p) = p.1 := fun p ↦ p.2.choose_spec
    have hsec_inj : Function.Injective sec := fun p₁ p₂ hEq ↦
      Subtype.ext (by rw [← hsec p₁, ← hsec p₂, hEq])
    let wG : 𝒢 → ℝ≥0∞ := fun G ↦ ENNReal.ofReal (multisetTermWeight ν_wt G.1)
    calc (∑' p : 𝒞₀, P (E_ev p.1))
        ≤ ∑' p : 𝒞₀, wG (sec p) := tsum_le_tsum fun p ↦ by
          rw [← hsec p, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal (hφ_prob (sec p))
      _ ≤ ∑' G : 𝒢, wG G := tsum_comp_le_tsum_of_injective hsec_inj wG
      _ ≤ ENNReal.ofReal (1 / 2) := h𝒢_cost
      _ = 1 / 2 := hofReal_half
  have htsum_ennreal : (∑' p : 𝒞, P (E_ev p.1)) ≤ 1 / 2 := by
    have hEq : (∑' p : 𝒞, P (E_ev p.1)) = ∑' p : 𝒞₀, P (E_ev p.1) := by
      rw [tsum_subtype 𝒞 (fun q ↦ P (E_ev q)), tsum_subtype 𝒞₀ (fun q ↦ P (E_ev q))]
      congr 1; funext q
      by_cases hq : q ∈ 𝒞₀
      · simp [𝒞, hq]
      · by_cases hp : q = p₀
        · subst hp
          rw [Set.indicator_of_mem (Set.mem_insert q 𝒞₀), Set.indicator_of_notMem hq]
          exact hp₀_null
        · simp [𝒞, hq, hp]
    exact hEq.trans_le h𝒞₀_tsum
  have hsum_real : Summable (fun p : 𝒞 ↦ P.real (E_ev p.1)) := Summable.of_finite
  have hpeq : (fun p : 𝒞 ↦ ENNReal.ofReal (P.real (E_ev p.1))) = fun p : 𝒞 ↦ P (E_ev p.1) := by
    funext p; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  have htsum_real : (∑' p : 𝒞, P.real (E_ev p.1)) ≤ 1 / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      (by rwa [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real, hpeq,
        hofReal_half])
  refine ⟨𝒞, h𝒞_fin, Set.forall_mem_insert.mpr ⟨⟨hp₀_meas, hp₀_nn, hp₀_pos⟩,
    by rintro p ⟨G, rfl⟩; exact ⟨hφ_meas G, hφ_nn G, hφ_pos G⟩⟩,
    fun ω hω ↦ ?_, htsum_ennreal, hsum_real, htsum_real⟩
  by_cases hB₀ : ∃ i : Fin N, Y i ω ∈ B₀
  · exact Set.mem_biUnion (Set.mem_insert p₀ 𝒞₀) (hp₀_cov hB₀)
  · push Not at hB₀
    let S : ℱ_M := ⟨empiricalCount (fun i : Fin N ↦ π (Y i ω)), htrans ω hω hB₀⟩
    let G : 𝒢 := ⟨g_cov S, ⟨S, rfl⟩⟩
    exact Set.mem_biUnion (x := φ G) (Set.mem_insert_of_mem p₀ ⟨G, rfl⟩) (hφ_sub G (hg_le S))

/-- Universal-constant half-space covering theorem for positive empirical processes: there exists a
universal constant $L > 0$ valid across all measurable spaces, probability laws $\nu$, sample sizes
$N \ge 1$, i.i.d. samples $Y_0, \dots, Y_{N-1}$ with law $\nu$, and finite collections $\mathcal{F}$
of measurable nonnegative $L^\infty(\nu)$ functions with strictly positive expected empirical
supremum $E > 0$, yielding a finite collection $\mathcal{C}$ of pairs $(g, t)$ ($g \ge 0$
measurable, $t > 0$) covering $\{L E \le \sup_{f \in \mathcal{F}} Z_f\}$ with total probability at
most $1 / 2$. -/
theorem exists_const_empirical_halfSpace_cover :
    ∃ L > (0 : ℝ), ∀ (Ω₀ 𝕋 : Type*) [MeasurableSpace Ω₀] [MeasurableSpace 𝕋]
      (P : Measure Ω₀) (ν : Measure 𝕋) [IsProbabilityMeasure ν]
      (N : ℕ) (Y : Fin N → Ω₀ → 𝕋) (ℱ : Set (𝕋 → ℝ)),
      1 ≤ N → iIndepFun Y P → (∀ i : Fin N, HasLaw (Y i) ν P) →
      ℱ.Finite → (∀ f ∈ ℱ, Measurable f) → (∀ f ∈ ℱ, ∀ y : 𝕋, 0 ≤ f y) →
      (∀ f ∈ ℱ, MemLp f ⊤ ν) →
      0 < (∫ ω : Ω₀,
        sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) ∂P) →
      ∃ 𝒞 : Set ((𝕋 → ℝ) × ℝ), 𝒞.Finite ∧
        (∀ p ∈ 𝒞, Measurable p.1 ∧ (∀ y : 𝕋, 0 ≤ p.1 y) ∧ 0 < p.2) ∧
        {ω : Ω₀ | L * (∫ ω' : Ω₀,
            sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω')) '' ℱ) ∂P) ≤
            sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ)} ⊆
          ⋃ p ∈ 𝒞, {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)} ∧
        (∑' p : 𝒞, P {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤ 1 / 2 ∧
        Summable (fun p : 𝒞 ↦
          P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ∧
        (∑' p : 𝒞, P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤ 1 / 2 :=
  ⟨17 * (10 : ℝ) ^ 27, by positivity,
    fun _ _ _ _ _ _ _ _ _ _ hN hind hY hfin hmeas hnn hLinf hE ↦
      exists_empirical_halfSpace_cover hN hind hY hfin hmeas hnn hLinf le_rfl hE⟩

end FiniteEmpiricalProcess

/-! ### 2. Extension to Infinite Uniformly Totally Bounded $L^\infty$ Families -/

section TotallyBoundedEmpiricalProcess

private lemma empirical_avg_le_sSup_add_of_net {𝕋 : Type*} {N : ℕ} (hN : 1 ≤ N)
    {ℱ ℱ₀ : Set (𝕋 → ℝ)} (hℱ₀_fin : ℱ₀.Finite) {ε : ℝ}
    (hnet : ∀ f ∈ ℱ, ∃ f₀ ∈ ℱ₀, ∀ y : 𝕋, |f y - f₀ y| ≤ ε)
    (y : Fin N → 𝕋) {f : 𝕋 → ℝ} (hf : f ∈ ℱ) :
    (1 / (N : ℝ)) * ∑ i : Fin N, f (y i) ≤
      sSup ((fun g : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, g (y i)) '' ℱ₀) + ε := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨f₀, hf₀, hf_approx⟩ := hnet f hf
  have hsum_le : ∑ i : Fin N, f (y i) ≤ (∑ i : Fin N, f₀ (y i)) + (N : ℝ) * ε := by
    calc ∑ i : Fin N, f (y i)
        ≤ ∑ i : Fin N, (f₀ (y i) + ε) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [(abs_sub_le_iff.mp (hf_approx (y i))).1]
      _ = (∑ i : Fin N, f₀ (y i)) + (N : ℝ) * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hdiv_le : (1 / (N : ℝ)) * ∑ i : Fin N, f (y i) ≤
      (1 / (N : ℝ)) * (∑ i : Fin N, f₀ (y i)) + ε := by
    calc (1 / (N : ℝ)) * ∑ i : Fin N, f (y i)
        ≤ (1 / (N : ℝ)) * ((∑ i : Fin N, f₀ (y i)) + (N : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / (N : ℝ)) * (∑ i : Fin N, f₀ (y i)) + ε := by field_simp
  linarith [le_csSup
    (hℱ₀_fin.image (fun g : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, g (y i))).bddAbove
    ⟨f₀, hf₀, rfl⟩]

private lemma bddAbove_empirical_sSup_of_totallyBounded {𝕋 : Type*} {N : ℕ} (hN : 1 ≤ N)
    {ℱ : Set (𝕋 → ℝ)}
    (htot : ∀ ε > 0, ∃ ℱ₀ ⊆ ℱ, ℱ₀.Finite ∧ ∀ f ∈ ℱ, ∃ f₀ ∈ ℱ₀, ∀ y : 𝕋, |f y - f₀ y| ≤ ε)
    (y : Fin N → 𝕋) :
    BddAbove ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (y i)) '' ℱ) := by
  obtain ⟨ℱ₁, -, hℱ₁_fin, hnet₁⟩ := htot 1 one_pos
  exact ⟨sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (y i)) '' ℱ₁) + 1,
    by rintro _ ⟨f, hf, rfl⟩; exact empirical_avg_le_sSup_add_of_net hN hℱ₁_fin hnet₁ y hf⟩

private lemma empirical_sSup_approx_of_uniform_net {𝕋 : Type*} {N : ℕ} (hN : 1 ≤ N)
    {ℱ ℱ₀ : Set (𝕋 → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ₀_sub : ℱ₀ ⊆ ℱ) (hℱ₀_fin : ℱ₀.Finite)
    {ε : ℝ} (hnet : ∀ f ∈ ℱ, ∃ f₀ ∈ ℱ₀, ∀ y : 𝕋, |f y - f₀ y| ≤ ε)
    (hbdd : ∀ y : Fin N → 𝕋,
      BddAbove ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (y i)) '' ℱ))
    (y : Fin N → 𝕋) :
    sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (y i)) '' ℱ₀) ≤
      sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (y i)) '' ℱ) ∧
    sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (y i)) '' ℱ) ≤
      sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (y i)) '' ℱ₀) + ε := by
  have ⟨f_base, hf_base⟩ := hℱ_ne
  obtain ⟨f₀_base, hf₀_base, -⟩ := hnet f_base hf_base
  refine ⟨csSup_le_csSup (hbdd y) ⟨_, ⟨f₀_base, hf₀_base, rfl⟩⟩ (Set.image_mono hℱ₀_sub),
    csSup_le (hℱ_ne.image _) ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact empirical_avg_le_sSup_add_of_net hN hℱ₀_fin hnet y hf

private lemma integrable_finite_subfamily_sSup {Ω₀ 𝕋 : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace 𝕋] {P : Measure Ω₀}
    {ν : Measure 𝕋} [IsProbabilityMeasure ν] {N : ℕ} (hN : 1 ≤ N)
    {Y : Fin N → Ω₀ → 𝕋} (hind : iIndepFun Y P) (hY : ∀ i : Fin N, HasLaw (Y i) ν P)
    {ℱ ℱ₀ : Set (𝕋 → ℝ)} (hℱ₀_sub : ℱ₀ ⊆ ℱ) (hℱ₀_fin : ℱ₀.Finite) (hℱ₀_ne : ℱ₀.Nonempty)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hnn : ∀ f ∈ ℱ, ∀ y : 𝕋, 0 ≤ f y)
    (hLinf : ∀ f ∈ ℱ, MemLp f ⊤ ν) :
    Integrable (fun ω : Ω₀ ↦
      sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ₀)) P := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlaw⟩ :=
    exists_measurable_grid_discretization ν hℱ₀_fin hℱ₀_ne (fun f hf ↦ hmeas f (hℱ₀_sub hf))
      (fun f hf ↦ hnn f (hℱ₀_sub hf)) (fun f hf ↦ hLinf f (hℱ₀_sub hf)) one_pos
  exact (hlaw hN hind hY).2.1

private lemma integrable_empirical_sSup_of_totallyBounded {Ω₀ 𝕋 : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace 𝕋] {P : Measure Ω₀}
    {ν : Measure 𝕋} [IsProbabilityMeasure ν] {N : ℕ} (hN : 1 ≤ N)
    {Y : Fin N → Ω₀ → 𝕋} (hind : iIndepFun Y P) (hY : ∀ i : Fin N, HasLaw (Y i) ν P)
    {ℱ : Set (𝕋 → ℝ)} (hℱ_ne : ℱ.Nonempty) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hnn : ∀ f ∈ ℱ, ∀ y : 𝕋, 0 ≤ f y) (hLinf : ∀ f ∈ ℱ, MemLp f ⊤ ν)
    (htot : ∀ ε > 0, ∃ ℱ₀ ⊆ ℱ, ℱ₀.Finite ∧ ∀ f ∈ ℱ, ∃ f₀ ∈ ℱ₀, ∀ y : 𝕋, |f y - f₀ y| ≤ ε) :
    Integrable (fun ω : Ω₀ ↦
      sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ)) P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hbdd := bddAbove_empirical_sSup_of_totallyBounded hN htot
  have ⟨f_base, hf_base⟩ := hℱ_ne
  choose ℱ_n hℱ_n_sub hℱ_n_fin hℱ_n_net using fun n : ℕ ↦
    htot (1 / ((n : ℝ) + 1)) (by positivity)
  have hℱ_n_ne : ∀ n : ℕ, (ℱ_n n).Nonempty := fun n ↦
    let ⟨f₀, hf₀, _⟩ := hℱ_n_net n f_base hf_base; ⟨f₀, hf₀⟩
  let Z_sup : Ω₀ → ℝ := fun ω ↦
    sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ)
  let Z_n : ℕ → Ω₀ → ℝ := fun n ω ↦
    sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ_n n)
  have hZ_n_int : ∀ n : ℕ, Integrable (Z_n n) P := fun n ↦
    integrable_finite_subfamily_sSup hN hind hY (hℱ_n_sub n) (hℱ_n_fin n) (hℱ_n_ne n)
      hmeas hnn hLinf
  have hbounds : ∀ (ω : Ω₀) (n : ℕ),
      Z_n n ω ≤ Z_sup ω ∧ Z_sup ω ≤ Z_n n ω + 1 / ((n : ℝ) + 1) :=
    fun ω n ↦ empirical_sSup_approx_of_uniform_net hN hℱ_ne (hℱ_n_sub n) (hℱ_n_fin n)
      (hℱ_n_net n) hbdd (fun i ↦ Y i ω)
  have hZ_eq_iSup : Z_sup = fun ω ↦ ⨆ n : ℕ, Z_n n ω := by
    funext ω
    have hbdd_range : BddAbove (Set.range fun n : ℕ ↦ Z_n n ω) :=
      ⟨Z_sup ω, by rintro _ ⟨n, rfl⟩; exact (hbounds ω n).1⟩
    refine le_antisymm ?_ (ciSup_le fun n ↦ (hbounds ω n).1)
    by_contra hlt; push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    linarith [le_ciSup hbdd_range n, (hbounds ω n).2]
  have hZ_aemeas : AEMeasurable Z_sup P :=
    hZ_eq_iSup ▸ AEMeasurable.iSup fun n ↦ (hZ_n_int n).aemeasurable
  refine ((hZ_n_int 0).add (integrable_const 1)).mono' hZ_aemeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  change ‖Z_sup ω‖ ≤ Z_n 0 ω + 1
  have hZ_nn : 0 ≤ Z_sup ω :=
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hnn f_base hf_base (Y i ω))).trans
      (le_csSup (hbdd (fun i ↦ Y i ω)) ⟨f_base, hf_base, rfl⟩)
  rw [Real.norm_of_nonneg hZ_nn]
  linarith [(hbounds ω 0).2, show (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 by norm_num]

/-- Explicit-constant ($L \ge 18 \cdot 10^{27}$) half-space covering theorem for arbitrary
(possibly infinite or uncountable) uniformly totally bounded families $\mathcal{F}$ of measurable
nonnegative $L^\infty(\nu)$ functions with strictly positive expected empirical supremum $E > 0$:
for $N \ge 1$ and i.i.d. samples $Y_0, \dots, Y_{N-1}$ with law $\nu$, there exists a finite
collection $\mathcal{C}$ of measurable pairs $(g, t)$ ($g \ge 0$, $t > 0$) whose empirical
half-spaces pointwise cover $\{L E \le \sup_{f \in \mathcal{F}} Z_f\}$ with total `Measure` and
`Measure.real` probability at most $1 / 2$. -/
theorem exists_empirical_halfSpace_cover_of_totallyBounded {Ω₀ 𝕋 : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace 𝕋] {P : Measure Ω₀}
    {ν : Measure 𝕋} [IsProbabilityMeasure ν] {N : ℕ} (hN : 1 ≤ N)
    {Y : Fin N → Ω₀ → 𝕋} (hind : iIndepFun Y P) (hY : ∀ i : Fin N, HasLaw (Y i) ν P)
    {ℱ : Set (𝕋 → ℝ)} (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hnn : ∀ f ∈ ℱ, ∀ y : 𝕋, 0 ≤ f y) (hLinf : ∀ f ∈ ℱ, MemLp f ⊤ ν)
    (htot : ∀ ε > 0, ∃ ℱ₀ ⊆ ℱ, ℱ₀.Finite ∧ ∀ f ∈ ℱ, ∃ f₀ ∈ ℱ₀, ∀ y : 𝕋, |f y - f₀ y| ≤ ε)
    {L : ℝ} (hL : 18 * (10 : ℝ) ^ 27 ≤ L)
    (hE_pos : 0 < ∫ ω : Ω₀,
      sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) ∂P) :
    ∃ 𝒞 : Set ((𝕋 → ℝ) × ℝ), 𝒞.Finite ∧
      (∀ p ∈ 𝒞, Measurable p.1 ∧ (∀ y : 𝕋, 0 ≤ p.1 y) ∧ 0 < p.2) ∧
      {ω : Ω₀ | L * (∫ ω' : Ω₀,
          sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω')) '' ℱ) ∂P) ≤
          sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ)} ⊆
        ⋃ p ∈ 𝒞, {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)} ∧
      (∑' p : 𝒞, P {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤ 1 / 2 ∧
      Summable (fun p : 𝒞 ↦
        P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ∧
      (∑' p : 𝒞, P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤ 1 / 2 := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hℱ_ne : ℱ.Nonempty := nonempty_of_empirical_integral_pos hE_pos
  have hbdd := bddAbove_empirical_sSup_of_totallyBounded hN htot
  let Z_sup : Ω₀ → ℝ := fun ω ↦
    sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ)
  let E : ℝ := ∫ ω : Ω₀, Z_sup ω ∂P
  have hE_gt : 0 < E := hE_pos
  have hZ_int : Integrable Z_sup P :=
    integrable_empirical_sSup_of_totallyBounded hN hind hY hℱ_ne hmeas hnn hLinf htot
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_fin, hℱ₀_net⟩ := htot (E / 4) (by linarith)
  have ⟨f_base, hf_base⟩ := hℱ_ne
  obtain ⟨f₀_base, hf₀_base, -⟩ := hℱ₀_net f_base hf_base
  let Z₀ : Ω₀ → ℝ := fun ω ↦
    sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ₀)
  have hZ₀_int : Integrable Z₀ P :=
    integrable_finite_subfamily_sSup hN hind hY hℱ₀_sub hℱ₀_fin ⟨f₀_base, hf₀_base⟩ hmeas hnn hLinf
  have hpt : ∀ ω : Ω₀, Z₀ ω ≤ Z_sup ω ∧ Z_sup ω ≤ Z₀ ω + E / 4 :=
    fun ω ↦ empirical_sSup_approx_of_uniform_net hN hℱ_ne hℱ₀_sub hℱ₀_fin hℱ₀_net hbdd
      (fun i ↦ Y i ω)
  let E₀ : ℝ := ∫ ω : Ω₀, Z₀ ω ∂P
  have hE₀_le_E : E₀ ≤ E := integral_mono hZ₀_int hZ_int fun ω ↦ (hpt ω).1
  have hE_le_E₀ : E ≤ E₀ + E / 4 := by
    calc E ≤ ∫ ω : Ω₀, (Z₀ ω + E / 4) ∂P :=
          integral_mono hZ_int (hZ₀_int.add (integrable_const (E / 4))) fun ω ↦ (hpt ω).2
      _ = E₀ + E / 4 := by
          rw [integral_add hZ₀_int (integrable_const (E / 4)), integral_const, probReal_univ,
            one_smul]
  let L₁ : ℝ := 17 * (10 : ℝ) ^ 27
  obtain ⟨𝒞, h𝒞_fin, h𝒞_props, h𝒞_cov, htsum_ennreal, hsum_real, htsum_real⟩ :=
    exists_empirical_halfSpace_cover hN hind hY hℱ₀_fin (fun f hf ↦ hmeas f (hℱ₀_sub hf))
      (fun f hf ↦ hnn f (hℱ₀_sub hf)) (fun f hf ↦ hLinf f (hℱ₀_sub hf))
      (L := L₁) le_rfl (by linarith : 0 < E₀)
  refine ⟨𝒞, h𝒞_fin, h𝒞_props, fun ω hω ↦ h𝒞_cov ?_, htsum_ennreal, hsum_real, htsum_real⟩
  change L₁ * E₀ ≤ Z₀ ω
  calc L₁ * E₀
      ≤ L₁ * E := mul_le_mul_of_nonneg_left hE₀_le_E (by positivity)
    _ ≤ (L - 1 / 4) * E := mul_le_mul_of_nonneg_right (by dsimp [L₁]; linarith) hE_gt.le
    _ = L * E - E / 4 := by ring
    _ ≤ Z_sup ω - E / 4 := by linarith [show L * E ≤ Z_sup ω from hω]
    _ ≤ Z₀ ω := by linarith [(hpt ω).2]

/-- Universal-constant half-space covering theorem for arbitrary uniformly totally bounded families
of measurable nonnegative $L^\infty(\nu)$ functions with strictly positive expected empirical
supremum $E > 0$: there exists $L > 0$ valid across all measurable spaces, probability laws $\nu$,
sample sizes $N \ge 1$, and i.i.d. samples, producing a finite measurable half-space cover
$\mathcal{C}$ of $\{L E \le \sup_{f \in \mathcal{F}} Z_f\}$ with total probability at most
$1 / 2$. -/
theorem exists_const_empirical_halfSpace_cover_of_totallyBounded :
    ∃ L > (0 : ℝ), ∀ (Ω₀ 𝕋 : Type*) [MeasurableSpace Ω₀] [MeasurableSpace 𝕋]
      (P : Measure Ω₀) (ν : Measure 𝕋) [IsProbabilityMeasure ν]
      (N : ℕ) (Y : Fin N → Ω₀ → 𝕋) (ℱ : Set (𝕋 → ℝ)),
      1 ≤ N → iIndepFun Y P → (∀ i : Fin N, HasLaw (Y i) ν P) →
      (∀ f ∈ ℱ, Measurable f) → (∀ f ∈ ℱ, ∀ y : 𝕋, 0 ≤ f y) → (∀ f ∈ ℱ, MemLp f ⊤ ν) →
      (∀ ε > 0, ∃ ℱ₀ ⊆ ℱ, ℱ₀.Finite ∧ ∀ f ∈ ℱ, ∃ f₀ ∈ ℱ₀, ∀ y : 𝕋, |f y - f₀ y| ≤ ε) →
      0 < (∫ ω : Ω₀,
        sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) ∂P) →
      ∃ 𝒞 : Set ((𝕋 → ℝ) × ℝ), 𝒞.Finite ∧
        (∀ p ∈ 𝒞, Measurable p.1 ∧ (∀ y : 𝕋, 0 ≤ p.1 y) ∧ 0 < p.2) ∧
        {ω : Ω₀ | L * (∫ ω' : Ω₀,
            sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω')) '' ℱ) ∂P) ≤
            sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ)} ⊆
          ⋃ p ∈ 𝒞, {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)} ∧
        (∑' p : 𝒞, P {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤ 1 / 2 ∧
        Summable (fun p : 𝒞 ↦
          P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ∧
        (∑' p : 𝒞, P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤ 1 / 2 :=
  ⟨18 * (10 : ℝ) ^ 27, by positivity,
    fun _ _ _ _ _ _ _ _ _ _ hN hind hY hmeas hnn hLinf htot hE ↦
      exists_empirical_halfSpace_cover_of_totallyBounded hN hind hY hmeas hnn hLinf htot le_rfl hE⟩

/-- Explicit-constant ($L \ge 18 \cdot 10^{27}$) half-space covering theorem for countable
families $\mathcal{F}$ of measurable nonnegative $L^\infty(\nu)$ functions that are totally
bounded in the $L^\infty(\nu)$ seminorm (`eLpNorm · ⊤ ν`), with strictly positive expected
empirical supremum $E > 0$: excising a single $\nu$-null measurable set reduces to a uniformly
totally bounded family, yielding a finite measurable half-space cover $\mathcal{C}$ of
$\{L E \le \sup_{f \in \mathcal{F}} Z_f\}$ on all of $\Omega_0$ with total probability at most
$1 / 2$. -/
theorem exists_empirical_halfSpace_cover_of_countable_eLpNorm_totallyBounded {Ω₀ 𝕋 : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace 𝕋] {P : Measure Ω₀}
    {ν : Measure 𝕋} [IsProbabilityMeasure ν] {N : ℕ} (hN : 1 ≤ N)
    {Y : Fin N → Ω₀ → 𝕋} (hind : iIndepFun Y P) (hY : ∀ i : Fin N, HasLaw (Y i) ν P)
    {ℱ : Set (𝕋 → ℝ)} (hℱ_count : ℱ.Countable) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hnn : ∀ f ∈ ℱ, ∀ y : 𝕋, 0 ≤ f y) (hLinf : ∀ f ∈ ℱ, MemLp f ⊤ ν)
    (htot : ∀ ε > 0, ∃ ℱ₀ ⊆ ℱ, ℱ₀.Finite ∧
      ∀ f ∈ ℱ, ∃ f₀ ∈ ℱ₀, eLpNorm (f - f₀) ⊤ ν ≤ ENNReal.ofReal ε)
    {L : ℝ} (hL : 18 * (10 : ℝ) ^ 27 ≤ L)
    (hE_pos : 0 < ∫ ω : Ω₀,
      sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) ∂P) :
    ∃ 𝒞 : Set ((𝕋 → ℝ) × ℝ), 𝒞.Finite ∧
      (∀ p ∈ 𝒞, Measurable p.1 ∧ (∀ y : 𝕋, 0 ≤ p.1 y) ∧ 0 < p.2) ∧
      {ω : Ω₀ | L * (∫ ω' : Ω₀,
          sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω')) '' ℱ) ∂P) ≤
          sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ)} ⊆
        ⋃ p ∈ 𝒞, {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)} ∧
      (∑' p : 𝒞, P {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤ 1 / 2 ∧
      Summable (fun p : 𝒞 ↦
        P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ∧
      (∑' p : 𝒞, P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤ 1 / 2 := by
  classical
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have : Countable ℱ := hℱ_count.to_subtype
  choose ℱ_n hℱ_n_sub hℱ_n_fin hℱ_n_net using fun n : ℕ ↦
    htot (1 / ((n : ℝ) + 1)) (by positivity)
  choose g hgm hg_le using fun (n : ℕ) (f : ℱ) ↦ hℱ_n_net n f.1 f.2
  let B : ℕ × ℱ → Set 𝕋 := fun p ↦ {y : 𝕋 | 1 / ((p.1 : ℝ) + 1) < |p.2.1 y - g p.1 p.2 y|}
  have hB_meas : ∀ p : ℕ × ℱ, MeasurableSet (B p) := fun p ↦
    measurableSet_Ioi.preimage
      (continuous_abs.measurable.comp
        ((hmeas p.2.1 p.2.2).sub (hmeas _ (hℱ_n_sub p.1 (hgm p.1 p.2)))))
  have hB_null : ∀ p : ℕ × ℱ, ν (B p) = 0 := fun p ↦ by
    have hdiff_Lp : MemLp (p.2.1 - g p.1 p.2) ⊤ ν :=
      (hLinf p.2.1 p.2.2).sub (hLinf _ (hℱ_n_sub p.1 (hgm p.1 p.2)))
    have hae : ∀ᵐ y ∂ν, |p.2.1 y - g p.1 p.2 y| ≤ 1 / ((p.1 : ℝ) + 1) := by
      filter_upwards [ae_le_eLpNormEssSup (f := p.2.1 - g p.1 p.2) (μ := ν)] with y hy
      have hen : (‖(p.2.1 - g p.1 p.2) y‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (1 / ((p.1 : ℝ) + 1)) := by
        calc (‖(p.2.1 - g p.1 p.2) y‖₊ : ℝ≥0∞)
            ≤ eLpNormEssSup (p.2.1 - g p.1 p.2) ν := hy
          _ = eLpNorm (p.2.1 - g p.1 p.2) ⊤ ν :=
              (eLpNorm_exponent_top hdiff_Lp.aestronglyMeasurable).symm
          _ ≤ ENNReal.ofReal (1 / ((p.1 : ℝ) + 1)) := hg_le p.1 p.2
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hen
      rw [ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs,
        ENNReal.toReal_ofReal (by positivity)] at htr
      exact htr
    exact measure_mono_null (fun y (hy : 1 / ((p.1 : ℝ) + 1) < |p.2.1 y - g p.1 p.2 y|) ↦
      hy.not_ge) (ae_iff.mp hae)
  let N₀ : Set 𝕋 := ⋃ p : ℕ × ℱ, B p
  have hN₀_meas : MeasurableSet N₀ := MeasurableSet.iUnion hB_meas
  have hN₀_null : ν N₀ = 0 := measure_iUnion_null hB_null
  have hP_E₀ : P {ω : Ω₀ | ∃ i : Fin N, Y i ω ∈ N₀} = 0 := by
    have hunion : {ω : Ω₀ | ∃ i : Fin N, Y i ω ∈ N₀} = ⋃ i : Fin N, (Y i) ⁻¹' N₀ := by
      ext ω; simp
    rw [hunion]
    refine measure_iUnion_null fun i ↦ ?_
    rw [← Measure.map_apply_of_aemeasurable (hY i).aemeasurable hN₀_meas, (hY i).map_eq, hN₀_null]
  have hae_not_E₀ : ∀ᵐ ω ∂P, ∀ i : Fin N, Y i ω ∉ N₀ := by
    rw [ae_iff]; convert hP_E₀ using 2; ext ω; simp
  let trunc : (𝕋 → ℝ) → (𝕋 → ℝ) := fun f ↦ N₀ᶜ.indicator f
  let ℱ_trunc : Set (𝕋 → ℝ) := trunc '' ℱ
  have hℱ_trunc_meas : ∀ f ∈ ℱ_trunc, Measurable f := by
    rintro _ ⟨f, hf, rfl⟩
    exact (hmeas f hf).indicator hN₀_meas.compl
  have hℱ_trunc_nn : ∀ f ∈ ℱ_trunc, ∀ y : 𝕋, 0 ≤ f y := by
    rintro _ ⟨f, hf, rfl⟩ y
    exact Set.indicator_nonneg (fun z _ ↦ hnn f hf z) y
  have hℱ_trunc_Linf : ∀ f ∈ ℱ_trunc, MemLp f ⊤ ν := by
    rintro _ ⟨f, hf, rfl⟩
    exact (hLinf f hf).indicator hN₀_meas.compl.nullMeasurableSet
  have hℱ_trunc_tot : ∀ ε > 0, ∃ ℱ₀ ⊆ ℱ_trunc, ℱ₀.Finite ∧
      ∀ f ∈ ℱ_trunc, ∃ f₀ ∈ ℱ₀, ∀ y : 𝕋, |f y - f₀ y| ≤ ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨trunc '' ℱ_n n, Set.image_mono (hℱ_n_sub n), (hℱ_n_fin n).image trunc, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨trunc (g n ⟨f, hf⟩), Set.mem_image_of_mem trunc (hgm n ⟨f, hf⟩), fun y ↦ ?_⟩
    by_cases hy : y ∈ N₀
    · simp [trunc, hy, hε.le]
    · have hy_not_B : y ∉ B (n, ⟨f, hf⟩) := fun hmem ↦ hy (Set.mem_iUnion.mpr ⟨(n, ⟨f, hf⟩), hmem⟩)
      have hle_n : |f y - g n ⟨f, hf⟩ y| ≤ 1 / ((n : ℝ) + 1) := by
        simpa [B] using hy_not_B
      simpa [trunc, hy] using hle_n.trans hn.le
  let Z : Ω₀ → ℝ := fun ω ↦
    sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ)
  let Z_trunc : Ω₀ → ℝ := fun ω ↦
    sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ_trunc)
  have hZ_eq_on : ∀ ω : Ω₀, (∀ i : Fin N, Y i ω ∉ N₀) → Z_trunc ω = Z ω := fun ω hω ↦ by
    have himg : (fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ_trunc =
        (fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ := by
      ext r; simp only [Set.mem_image, ℱ_trunc]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
        refine ⟨f, hf, ?_⟩
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [trunc, hω i]
      · rintro ⟨f, hf, rfl⟩
        refine ⟨trunc f, ⟨f, hf, rfl⟩, ?_⟩
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [trunc, hω i]
    simp only [Z_trunc, Z, himg]
  have hE_eq : (∫ ω : Ω₀, Z_trunc ω ∂P) = ∫ ω : Ω₀, Z ω ∂P :=
    integral_congr_ae (hae_not_E₀.mono fun ω hω ↦ hZ_eq_on ω hω)
  have hE_trunc_pos : 0 < ∫ ω : Ω₀, Z_trunc ω ∂P := hE_eq.symm ▸ hE_pos
  obtain ⟨𝒞₁, h𝒞₁_fin, h𝒞₁_props, h𝒞₁_cov, h𝒞₁_tsum, _, _⟩ :=
    exists_empirical_halfSpace_cover_of_totallyBounded hN hind hY hℱ_trunc_meas hℱ_trunc_nn
      hℱ_trunc_Linf hℱ_trunc_tot hL hE_trunc_pos
  obtain ⟨p₀, hp₀_meas, hp₀_nn, hp₀_pos, hp₀_cov, hp₀_null⟩ :=
    exists_null_indicator_halfSpace hN hN₀_meas hP_E₀
  let E_ev : (𝕋 → ℝ) × ℝ → Set Ω₀ := fun p ↦
    {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)}
  let 𝒞 : Set ((𝕋 → ℝ) × ℝ) := insert p₀ 𝒞₁
  have h𝒞_fin : 𝒞.Finite := h𝒞₁_fin.insert p₀
  have : Finite 𝒞 := h𝒞_fin.to_subtype
  have hofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ← one_div]
  have htsum_ennreal : (∑' p : 𝒞, P (E_ev p.1)) ≤ 1 / 2 := by
    have hEq : (∑' p : 𝒞, P (E_ev p.1)) = ∑' p : 𝒞₁, P (E_ev p.1) := by
      rw [tsum_subtype 𝒞 (fun q ↦ P (E_ev q)), tsum_subtype 𝒞₁ (fun q ↦ P (E_ev q))]
      congr 1; funext q
      by_cases hq : q ∈ 𝒞₁
      · simp [𝒞, hq]
      · by_cases hp : q = p₀
        · subst hp
          rw [Set.indicator_of_mem (Set.mem_insert q 𝒞₁), Set.indicator_of_notMem hq]
          exact hp₀_null
        · simp [𝒞, hq, hp]
    exact hEq.trans_le h𝒞₁_tsum
  have hsum_real : Summable (fun p : 𝒞 ↦ P.real (E_ev p.1)) := Summable.of_finite
  have hpeq : (fun p : 𝒞 ↦ ENNReal.ofReal (P.real (E_ev p.1))) = fun p : 𝒞 ↦ P (E_ev p.1) := by
    funext p; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  have htsum_real : (∑' p : 𝒞, P.real (E_ev p.1)) ≤ 1 / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      (by rwa [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real, hpeq,
        hofReal_half])
  refine ⟨𝒞, h𝒞_fin, Set.forall_mem_insert.mpr ⟨⟨hp₀_meas, hp₀_nn, hp₀_pos⟩, h𝒞₁_props⟩,
    fun ω hω ↦ ?_, htsum_ennreal, hsum_real, htsum_real⟩
  by_cases hE₀ : ∃ i : Fin N, Y i ω ∈ N₀
  · exact Set.mem_biUnion (Set.mem_insert p₀ 𝒞₁) (hp₀_cov hE₀)
  · push Not at hE₀
    have hmem : ω ∈ {ω' : Ω₀ | L * (∫ ω'' : Ω₀, Z_trunc ω'' ∂P) ≤ Z_trunc ω'} := by
      change L * (∫ ω'' : Ω₀, Z_trunc ω'' ∂P) ≤ Z_trunc ω
      rw [hE_eq, hZ_eq_on ω hE₀]
      exact hω
    obtain ⟨p, hp𝒞₁, hpω⟩ := Set.mem_iUnion₂.mp (h𝒞₁_cov hmem)
    exact Set.mem_biUnion (Set.mem_insert_of_mem p₀ hp𝒞₁) hpω

/-- Universal-constant half-space covering theorem for countable families of measurable nonnegative
$L^\infty(\nu)$ functions that are totally bounded in the $L^\infty(\nu)$ seminorm
(`eLpNorm · ⊤ ν`) with strictly positive expected empirical supremum $E > 0$. -/
theorem exists_const_empirical_halfSpace_cover_of_countable_eLpNorm_totallyBounded :
    ∃ L > (0 : ℝ), ∀ (Ω₀ 𝕋 : Type*) [MeasurableSpace Ω₀] [MeasurableSpace 𝕋]
      (P : Measure Ω₀) (ν : Measure 𝕋) [IsProbabilityMeasure ν]
      (N : ℕ) (Y : Fin N → Ω₀ → 𝕋) (ℱ : Set (𝕋 → ℝ)),
      1 ≤ N → iIndepFun Y P → (∀ i : Fin N, HasLaw (Y i) ν P) →
      ℱ.Countable → (∀ f ∈ ℱ, Measurable f) → (∀ f ∈ ℱ, ∀ y : 𝕋, 0 ≤ f y) →
      (∀ f ∈ ℱ, MemLp f ⊤ ν) →
      (∀ ε > 0, ∃ ℱ₀ ⊆ ℱ, ℱ₀.Finite ∧
        ∀ f ∈ ℱ, ∃ f₀ ∈ ℱ₀, eLpNorm (f - f₀) ⊤ ν ≤ ENNReal.ofReal ε) →
      0 < (∫ ω : Ω₀,
        sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) ∂P) →
      ∃ 𝒞 : Set ((𝕋 → ℝ) × ℝ), 𝒞.Finite ∧
        (∀ p ∈ 𝒞, Measurable p.1 ∧ (∀ y : 𝕋, 0 ≤ p.1 y) ∧ 0 < p.2) ∧
        {ω : Ω₀ | L * (∫ ω' : Ω₀,
            sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω')) '' ℱ) ∂P) ≤
            sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ)} ⊆
          ⋃ p ∈ 𝒞, {ω : Ω₀ | p.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1 (Y i ω)} ∧
        (∑' p : 𝒞, P {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤ 1 / 2 ∧
        Summable (fun p : 𝒞 ↦
          P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ∧
        (∑' p : 𝒞, P.real {ω : Ω₀ | p.1.2 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, p.1.1 (Y i ω)}) ≤ 1 / 2 :=
  ⟨18 * (10 : ℝ) ^ 27, by positivity,
    fun _ _ _ _ _ _ _ _ _ _ hN hind hY hcnt hmeas hnn hLinf htot hE ↦
      exists_empirical_halfSpace_cover_of_countable_eLpNorm_totallyBounded hN hind hY hcnt hmeas hnn
        hLinf htot le_rfl hE⟩

end TotallyBoundedEmpiricalProcess

/-! ### 3. Symmetric Subtuple Witnesses on Empirical Excursions -/

section SymmetricSubtupleCover

private lemma measureReal_multisetTupleSet_le_pow_mul_termWeight {𝕋 X : Type*}
    [MeasurableSpace 𝕋] [Fintype X] (ν : Measure 𝕋) [IsProbabilityMeasure ν]
    {π : 𝕋 → X} (hπ : ∀ a : X, MeasurableSet (π ⁻¹' {a}))
    {N k : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c) {G : X → ℕ} (hG_sum : ∑ a : X, G a = k) :
    (Measure.pi fun _ : Fin k ↦ ν).real (multisetTupleSet π G k) ≤
      (c * (k : ℝ) / (N : ℝ)) ^ k *
        multisetTermWeight
          (fun a : X ↦ c⁻¹ * (N : ℝ) * ((pushforwardSimplex ν π hπ).weights a : ℝ)) G := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  let μ := pushforwardSimplex ν π hπ
  rw [measureReal_pi_multisetTupleSet ν hπ hG_sum]
  calc (k.factorial : ℝ) * multisetTermWeight (fun a : X ↦ (μ.weights a : ℝ)) G
      ≤ (k : ℝ) ^ k * multisetTermWeight (fun a : X ↦ (μ.weights a : ℝ)) G :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow k)
          (multisetTermWeight_nonneg (fun a ↦ (μ.weights a).2) G)
    _ = ((c * (k : ℝ) / (N : ℝ)) * (c⁻¹ * (N : ℝ))) ^ k *
          multisetTermWeight (fun a : X ↦ (μ.weights a : ℝ)) G := by
        congr 2; field_simp [hc.ne', hN_ne]
    _ = (c * (k : ℝ) / (N : ℝ)) ^ k *
          multisetTermWeight (fun a : X ↦ (c⁻¹ * (N : ℝ)) * (μ.weights a : ℝ)) G := by
        rw [mul_pow, mul_assoc, ← hG_sum,
          ← multisetTermWeight_const_mul (c⁻¹ * (N : ℝ)) (fun a : X ↦ (μ.weights a : ℝ)) G]

/-- Explicit-constant ($L \ge 4 (\lceil c^{-1} \rceil + 1) \cdot 10^{27} + 1$) symmetric subtuple
witness covering theorem: for any $c > 0$, $N \ge 1$, i.i.d. sample $Y_0, \dots, Y_{N-1}$ with law
$\nu$, and finite family $\mathcal{F}$ of measurable nonnegative $L^\infty(\nu)$ functions with
strictly positive expected empirical supremum $E > 0$, there exists a sequence of symmetric
measurable tuple sets $V_k \subseteq \mathbb{T}^k$ with
$\nu^{\otimes k}(V_k) \le \frac{1}{2}(c k / N)^k$ for all $k \ge 1$ furnishing a strictly monotone
subtuple witness of length $1 \le k \le N$ on the $L$-excursion event. -/
theorem exists_symmetric_tuple_cover_of_empirical_excursion {Ω₀ 𝕋 : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace 𝕋] {P : Measure Ω₀}
    {ν : Measure 𝕋} [IsProbabilityMeasure ν] {N : ℕ} (hN : 1 ≤ N)
    {Y : Fin N → Ω₀ → 𝕋} (hind : iIndepFun Y P) (hY : ∀ i : Fin N, HasLaw (Y i) ν P)
    {ℱ : Set (𝕋 → ℝ)} (hℱ_fin : ℱ.Finite) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hnn : ∀ f ∈ ℱ, ∀ y : 𝕋, 0 ≤ f y) (hLinf : ∀ f ∈ ℱ, MemLp f ⊤ ν)
    {c L : ℝ} (hc : 0 < c) (hL : 4 * ((Nat.ceil c⁻¹ + 1 : ℕ) : ℝ) * (10 : ℝ) ^ 27 + 1 ≤ L)
    (hE_pos : 0 < ∫ ω : Ω₀,
      sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) ∂P) :
    ∃ V : ∀ k : ℕ, Set (Fin k → 𝕋),
      (∀ k : ℕ, IsSymmetricTupleSet (V k) ∧ MeasurableSet (V k)) ∧
      (∀ k : ℕ, 1 ≤ k → (Measure.pi fun _ : Fin k ↦ ν) (V k) ≤
          ENNReal.ofReal ((1 / 2) * (c * (k : ℝ) / (N : ℝ)) ^ k)) ∧
      (∀ k : ℕ, 1 ≤ k →
        (Measure.pi fun _ : Fin k ↦ ν).real (V k) ≤ (1 / 2) * (c * (k : ℝ) / (N : ℝ)) ^ k) ∧
      ∀ ω : Ω₀, L * (∫ ω' : Ω₀,
          sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω')) '' ℱ) ∂P) ≤
          sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ ∃ ι : Fin k → Fin N,
          StrictMono ι ∧ (fun j : Fin k ↦ Y (ι j) ω) ∈ V k := by
  classical
  let L₀ : ℝ := 2 * ((Nat.ceil c⁻¹ + 1 : ℕ) : ℝ) * (10 : ℝ) ^ 27
  have hceil_nn : 0 ≤ ((Nat.ceil c⁻¹ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨X, _, B₀, π, hπ, Λ, hB₀_meas, hB₀_null, -, hΛ_fin, hΛ_ne, hΛ_nn, hE_mult_pos, htrans⟩ :=
    exists_discretized_multiset_excursion_reduction hN hind hY hℱ_fin hmeas hnn hLinf
      (L₀ := L₀) (L := L) (by positivity) (by dsimp [L₀]; linarith) hE_pos
  let μ := pushforwardSimplex ν π hπ
  let ν_c : X → ℝ := fun a ↦ c⁻¹ * (N : ℝ) * (μ.weights a : ℝ)
  have hν_c_nn : ∀ a : X, 0 ≤ ν_c a :=
    fun a ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) (Nat.cast_nonneg N)) (μ.weights a).2
  let ℱ_M : Set (X → ℕ) :=
    {S : X → ℕ | L₀ * (∫ W, sSup ((fun lam ↦ ∑ a, (W a : ℝ) * lam a) '' Λ)
        ∂multinomialMeasure N μ) ≤ sSup ((fun lam ↦ ∑ a, (S a : ℝ) * lam a) '' Λ)} ∩
      (multisetSphere X N : Set (X → ℕ))
  have hℱ_M_fin : ℱ_M.Finite := (multisetSphere X N).finite_toSet.subset Set.inter_subset_right
  have hcov_M : HasMultisetCoverOfCostLe ν_c (1 / 2) ℱ_M :=
    (hasMultisetCoverOfCostLe_multinomial_excursion_const_mul (inv_pos.mpr hc) le_rfl hN μ hΛ_ne
      hΛ_nn (fun _ ↦ (hΛ_fin.image _).bddAbove) hE_mult_pos).mono Set.inter_subset_left
  obtain ⟨𝒢, h𝒢_cov, h𝒢_cost⟩ :=
    (hasMultisetCoverOfCostLe_iff_exists_finset_of_finite hℱ_M_fin hν_c_nn (by norm_num)).mp hcov_M
  let 𝒢' : Finset (X → ℕ) := 𝒢.filter fun G ↦ ∑ a : X, G a ≤ N
  have h𝒢'_cost : ∑ G ∈ 𝒢', multisetTermWeight ν_c G ≤ 1 / 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ 𝒢)
      fun G _ _ ↦ multisetTermWeight_nonneg hν_c_nn G).trans h𝒢_cost
  have h𝒢'_pos_sum : ∀ G ∈ 𝒢', 1 ≤ ∑ a : X, G a := fun G hG ↦ by
    by_contra hlt
    have hsum0 : ∑ a : X, G a = 0 := by omega
    have hG0 : G = 0 := funext fun a ↦ (Finset.sum_eq_zero_iff.mp hsum0) a (Finset.mem_univ a)
    subst hG0
    linarith [show (1 : ℝ) ≤ ∑ H ∈ 𝒢', multisetTermWeight ν_c H by
      simpa using Finset.single_le_sum (fun H _ ↦ multisetTermWeight_nonneg hν_c_nn H) hG]
  let B₀_tuple : ∀ k : ℕ, Set (Fin k → 𝕋) := fun k ↦ {y : Fin k → 𝕋 | ∀ j : Fin k, y j ∈ B₀}
  let V : ∀ k : ℕ, Set (Fin k → 𝕋) := fun k ↦
    if k = 0 then ∅
    else (⋃ G ∈ 𝒢'.filter (fun G ↦ ∑ a : X, G a = k), multisetTupleSet π G k) ∪ B₀_tuple k
  have hV_real : ∀ k : ℕ, 1 ≤ k →
      (Measure.pi fun _ : Fin k ↦ ν).real (V k) ≤ (1 / 2) * (c * (k : ℝ) / (N : ℝ)) ^ k := by
    intro k hk
    have hk_ne : k ≠ 0 := by omega
    let Q_k : Measure (Fin k → 𝕋) := Measure.pi fun _ : Fin k ↦ ν
    have hB₀_k_null : Q_k (B₀_tuple k) = 0 := by
      let j₀ : Fin k := ⟨0, hk⟩
      have hpre : Q_k ((fun y : Fin k → 𝕋 ↦ y j₀) ⁻¹' B₀) = 0 := by
        rw [(measurePreserving_eval (fun _ : Fin k ↦ ν) j₀).measure_preimage
          hB₀_meas.nullMeasurableSet, hB₀_null]
      exact measure_mono_null (fun y hy ↦ hy j₀) hpre
    have hB₀_k_real : Q_k.real (B₀_tuple k) = 0 := by rw [measureReal_def, hB₀_k_null]; simp
    have hck_nn : 0 ≤ (c * (k : ℝ) / (N : ℝ)) ^ k :=
      pow_nonneg (div_nonneg (mul_nonneg hc.le (Nat.cast_nonneg k)) (Nat.cast_nonneg N)) k
    let 𝒢_k : Finset (X → ℕ) := 𝒢'.filter fun G ↦ ∑ a : X, G a = k
    simp only [V, hk_ne, ↓reduceIte]
    calc Q_k.real ((⋃ G ∈ 𝒢_k, multisetTupleSet π G k) ∪ B₀_tuple k)
        ≤ Q_k.real (⋃ G ∈ 𝒢_k, multisetTupleSet π G k) + Q_k.real (B₀_tuple k) :=
          measureReal_union_le _ _
      _ ≤ (∑ G ∈ 𝒢_k, Q_k.real (multisetTupleSet π G k)) + 0 :=
          add_le_add (measureReal_biUnion_finset_le 𝒢_k _) hB₀_k_real.le
      _ = ∑ G ∈ 𝒢_k, Q_k.real (multisetTupleSet π G k) := add_zero _
      _ ≤ ∑ G ∈ 𝒢_k, (c * (k : ℝ) / (N : ℝ)) ^ k * multisetTermWeight ν_c G :=
          Finset.sum_le_sum fun G hG ↦
            measureReal_multisetTupleSet_le_pow_mul_termWeight ν hπ hN hc
              (Finset.mem_filter.mp hG).2
      _ = (c * (k : ℝ) / (N : ℝ)) ^ k * ∑ G ∈ 𝒢_k, multisetTermWeight ν_c G :=
          (Finset.mul_sum 𝒢_k _ _).symm
      _ ≤ (c * (k : ℝ) / (N : ℝ)) ^ k * ∑ G ∈ 𝒢', multisetTermWeight ν_c G :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ 𝒢')
              fun G _ _ ↦ multisetTermWeight_nonneg hν_c_nn G) hck_nn
      _ ≤ (c * (k : ℝ) / (N : ℝ)) ^ k * (1 / 2) := mul_le_mul_of_nonneg_left h𝒢'_cost hck_nn
      _ = (1 / 2) * (c * (k : ℝ) / (N : ℝ)) ^ k := mul_comm _ _
  refine ⟨V, ?_, ?_, hV_real, ?_⟩
  · intro k
    by_cases hk : k = 0
    · subst hk; simp [V]
    · simp only [V, hk, ↓reduceIte]
      have hEq : B₀_tuple k = ⋂ j : Fin k, (fun y : Fin k → 𝕋 ↦ y j) ⁻¹' B₀ := by
        ext y; simp [B₀_tuple]
      exact ⟨(IsSymmetricTupleSet.biUnion fun G _ ↦
          isSymmetricTupleSet_multisetTupleSet π G k).union
            (IsSymmetricTupleSet.of_imp fun σ y hy j ↦ hy (σ j)),
        (Finset.measurableSet_biUnion _ fun G _ ↦ measurableSet_multisetTupleSet hπ G k).union
          (hEq ▸ MeasurableSet.iInter fun j ↦ hB₀_meas.preimage (measurable_pi_apply j))⟩
  · intro k hk
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi fun _ : Fin k ↦ ν) (V k)),
      ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (hV_real k hk)
  · intro ω hω
    by_cases hB₀ : ∃ i₀ : Fin N, Y i₀ ω ∈ B₀
    · obtain ⟨i₀, hi₀⟩ := hB₀
      refine ⟨1, le_rfl, hN, fun _ ↦ i₀,
        fun a b hab ↦ False.elim (hab.ne (Subsingleton.elim a b)), ?_⟩
      simp only [V, one_ne_zero, ↓reduceIte]; exact Or.inr fun _ ↦ hi₀
    · push Not at hB₀
      have hmem := htrans ω hω hB₀
      obtain ⟨G, hG_mem, hG_le⟩ := (isMultisetCover_def _ _).mp h𝒢_cov _ hmem
      have hG_le_N : ∑ a : X, G a ≤ N :=
        (Finset.sum_le_sum fun a _ ↦ hG_le a).trans_eq (mem_multisetSphere_iff.mp hmem.2)
      have hG_in : G ∈ 𝒢' := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hG_mem, hG_le_N⟩
      set k : ℕ := ∑ a : X, G a
      have hk_ge : 1 ≤ k := h𝒢'_pos_sum G hG_in
      have hk_ne : k ≠ 0 := by omega
      obtain ⟨ι, hι, hι_mem⟩ :=
        exists_strictMono_mem_multisetTupleSet (y := fun i : Fin N ↦ Y i ω) hG_le rfl
      refine ⟨k, hk_ge, hG_le_N, ι, hι, ?_⟩
      simp only [V, hk_ne, ↓reduceIte]
      exact Or.inl (Set.mem_biUnion (x := G) (Finset.mem_filter.mpr ⟨hG_in, rfl⟩) hι_mem)

/-- Universal-constant symmetric subtuple witness covering theorem: for every $c > 0$, there exists
$L > 0$ valid across all measurable spaces, probability laws $\nu$, sample sizes $N \ge 1$, i.i.d.
samples $Y_0, \dots, Y_{N-1}$ with law $\nu$, and finite collections $\mathcal{F}$ of measurable
nonnegative $L^\infty(\nu)$ functions with strictly positive expected empirical supremum $E > 0$,
yielding symmetric measurable tuple sets $V_k \subseteq \mathbb{T}^k$ with
$\nu^{\otimes k}(V_k) \le \frac{1}{2}(c k / N)^k$ for all $k \ge 1$ and a strictly monotone
subtuple witness of length $1 \le k \le N$ on the $L$-excursion event. -/
theorem exists_const_symmetric_tuple_cover_of_empirical_excursion :
    ∀ c > (0 : ℝ), ∃ L > (0 : ℝ), ∀ (Ω₀ 𝕋 : Type*) [MeasurableSpace Ω₀] [MeasurableSpace 𝕋]
      (P : Measure Ω₀) (ν : Measure 𝕋) [IsProbabilityMeasure ν]
      (N : ℕ) (Y : Fin N → Ω₀ → 𝕋) (ℱ : Set (𝕋 → ℝ)),
      1 ≤ N → iIndepFun Y P → (∀ i : Fin N, HasLaw (Y i) ν P) →
      ℱ.Finite → (∀ f ∈ ℱ, Measurable f) → (∀ f ∈ ℱ, ∀ y : 𝕋, 0 ≤ f y) →
      (∀ f ∈ ℱ, MemLp f ⊤ ν) →
      0 < (∫ ω : Ω₀,
        sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) ∂P) →
      ∃ V : ∀ k : ℕ, Set (Fin k → 𝕋),
        (∀ k : ℕ, IsSymmetricTupleSet (V k) ∧ MeasurableSet (V k)) ∧
        (∀ k : ℕ, 1 ≤ k → (Measure.pi fun _ : Fin k ↦ ν) (V k) ≤
            ENNReal.ofReal ((1 / 2) * (c * (k : ℝ) / (N : ℝ)) ^ k)) ∧
        (∀ k : ℕ, 1 ≤ k → (Measure.pi fun _ : Fin k ↦ ν).real (V k) ≤
            (1 / 2) * (c * (k : ℝ) / (N : ℝ)) ^ k) ∧
        ∀ ω : Ω₀, L * (∫ ω' : Ω₀,
            sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω')) '' ℱ) ∂P) ≤
            sSup ((fun f : 𝕋 → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f (Y i ω)) '' ℱ) →
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ ∃ ι : Fin k → Fin N,
            StrictMono ι ∧ (fun j : Fin k ↦ Y (ι j) ω) ∈ V k :=
  fun c hc ↦ ⟨4 * ((Nat.ceil c⁻¹ + 1 : ℕ) : ℝ) * (10 : ℝ) ^ 27 + 1, by positivity,
    fun _ _ _ _ _ _ _ _ _ _ hN hind hY hfin hmeas hnn hLinf hE ↦
      exists_symmetric_tuple_cover_of_empirical_excursion hN hind hY hfin hmeas hnn hLinf hc le_rfl
        hE⟩

end SymmetricSubtupleCover

/-! ### 4. Hypothesis Sharpness and Concrete `[Nontrivial]` Witnesses on `Fin 2` -/

section Witnesses

/-- Sharpness of $0 < E$ in `exists_empirical_halfSpace_cover`: on $\mathbb{T} = \mathrm{Fin}\;2$
with uniform probability measure $\nu$, sample size $N = 1$, and singleton nonnegative $L^\infty$
family $\mathcal{F} = \{0\}$, the expected empirical supremum vanishes ($E = 0$) and the excursion
set equals `Set.univ` of probability $1 > 1 / 2$, defeating every half-space cover of cost at most
$1 / 2$ for every $L \in \mathbb{R}$. -/
theorem not_exists_empirical_halfSpace_cover_zero_singleton :
    let ν : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
    let Y : Fin 1 → Fin 2 → Fin 2 := fun _ ω ↦ ω
    let ℱ : Set (Fin 2 → ℝ) := {0}
    IsProbabilityMeasure ν ∧ iIndepFun Y ν ∧ (∀ i : Fin 1, HasLaw (Y i) ν ν) ∧
      ℱ.Nonempty ∧ ℱ.Finite ∧
      (∀ f ∈ ℱ, Measurable f ∧ (∀ y : Fin 2, 0 ≤ f y) ∧ MemLp f ⊤ ν) ∧
      (∫ ω : Fin 2,
        sSup ((fun f : Fin 2 → ℝ ↦ (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, f (Y i ω)) '' ℱ) ∂ν) = 0 ∧
      ∀ L : ℝ, ¬ ∃ 𝒞 : Set ((Fin 2 → ℝ) × ℝ),
        ({ω : Fin 2 | L * (∫ ω' : Fin 2, sSup ((fun f : Fin 2 → ℝ ↦
              (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, f (Y i ω')) '' ℱ) ∂ν) ≤
            sSup ((fun f : Fin 2 → ℝ ↦ (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, f (Y i ω)) '' ℱ)} ⊆
          ⋃ p ∈ 𝒞, {ω : Fin 2 | p.2 ≤ (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, p.1 (Y i ω)}) ∧
        (∑' p : 𝒞, ν {ω : Fin 2 | p.1.2 ≤ (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, p.1.1 (Y i ω)}) ≤
          1 / 2 := by
  classical
  intro ν Y ℱ
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  have hsSup : ∀ ω : Fin 2,
      sSup ((fun f : Fin 2 → ℝ ↦ (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, f (Y i ω)) '' ℱ) = 0 :=
    fun _ ↦ by simp [ℱ]
  have hE0 : (∫ ω : Fin 2,
      sSup ((fun f : Fin 2 → ℝ ↦ (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, f (Y i ω)) '' ℱ) ∂ν) = 0 := by
    simp_rw [hsSup]; simp
  refine ⟨hprob, iIndepFun.of_subsingleton, fun _ ↦ ⟨measurable_id.aemeasurable, Measure.map_id⟩,
    Set.singleton_nonempty 0, Set.finite_singleton 0,
    fun f hf ↦ Set.mem_singleton_iff.mp hf ▸ ⟨measurable_const, fun _ ↦ le_rfl, MemLp.zero⟩,
    hE0, ?_⟩
  intro L ⟨𝒞, hcov, hcost⟩
  let E_ev : (Fin 2 → ℝ) × ℝ → Set (Fin 2) := fun p ↦
    {ω : Fin 2 | p.2 ≤ (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, p.1 (Y i ω)}
  have huniv : ∀ ω : Fin 2, ω ∈ ⋃ p ∈ 𝒞, E_ev p := fun ω ↦
    hcov (by rw [Set.mem_ofPred_eq, hE0, hsSup ω, mul_zero])
  obtain ⟨p₀, hp₀, h0⟩ := Set.mem_iUnion₂.mp (huniv 0)
  obtain ⟨p₁, hp₁, h1⟩ := Set.mem_iUnion₂.mp (huniv 1)
  have huniv_sub : (Set.univ : Set (Fin 2)) ⊆ E_ev p₀ ∪ E_ev p₁ := fun ω _ ↦ by
    fin_cases ω <;> [exact Or.inl h0; exact Or.inr h1]
  have h1_le_add : (1 : ℝ≥0∞) ≤ ν (E_ev p₀) + ν (E_ev p₁) :=
    measure_univ.symm.trans_le ((measure_mono huniv_sub).trans (measure_union_le _ _))
  let q₀ : 𝒞 := ⟨p₀, hp₀⟩
  let q₁ : 𝒞 := ⟨p₁, hp₁⟩
  by_cases hq : q₀ = q₁
  · have hp_eq : p₀ = p₁ := congrArg Subtype.val hq
    have huniv_p₀ : (Set.univ : Set (Fin 2)) ⊆ E_ev p₀ := fun ω _ ↦ by
      fin_cases ω <;> [exact h0; exact hp_eq ▸ h1]
    have hle_half : (1 : ℝ≥0∞) ≤ 1 / 2 :=
      ((measure_univ.symm.trans_le (measure_mono huniv_p₀)).trans
        (le_tsum (fun q : 𝒞 ↦ ν (E_ev q.1)) q₀)).trans hcost
    norm_num at hle_half
  · have hadd_le : ν (E_ev p₀) + ν (E_ev p₁) ≤ ∑' q : 𝒞, ν (E_ev q.1) := by
      have hpair := sum_le_tsum (f := fun q : 𝒞 ↦ ν (E_ev q.1)) ({q₀, q₁} : Finset 𝒞)
      rwa [Finset.sum_pair hq] at hpair
    have hle_half : (1 : ℝ≥0∞) ≤ 1 / 2 := (h1_le_add.trans hadd_le).trans hcost
    norm_num at hle_half

private lemma pair_indicators_fin_two_hypotheses
    {ν : Measure (Fin 2)} (hν : ν = uniformOn (Set.univ : Set (Fin 2)))
    {P : Measure (Fin 2 → Fin 2)} (hP : P = Measure.pi fun _ : Fin 2 ↦ ν)
    {Y : Fin 2 → (Fin 2 → Fin 2) → Fin 2} (hY_def : Y = fun i ω ↦ ω i)
    {ℱ : Set (Fin 2 → ℝ)}
    (hℱ_def : ℱ = {Set.indicator {(0 : Fin 2)} 1, Set.indicator {(1 : Fin 2)} 1}) :
    IsProbabilityMeasure ν ∧ 1 ≤ (2 : ℕ) ∧ iIndepFun Y P ∧ (∀ i : Fin 2, HasLaw (Y i) ν P) ∧
      ℱ.Finite ∧ (∀ f ∈ ℱ, Measurable f) ∧ (∀ f ∈ ℱ, ∀ y : Fin 2, 0 ≤ f y) ∧
      (∀ f ∈ ℱ, MemLp f ⊤ ν) ∧
      0 < (∫ ω : Fin 2 → Fin 2,
        sSup ((fun f : Fin 2 → ℝ ↦ (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, f (Y i ω)) '' ℱ) ∂P) := by
  subst hν hP hY_def hℱ_def
  have hprob : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 2))) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  have hfin : ({Set.indicator {(0 : Fin 2)} (1 : Fin 2 → ℝ),
      Set.indicator {(1 : Fin 2)} 1} : Set (Fin 2 → ℝ)).Finite :=
    (Set.finite_singleton _).insert _
  have hlb_pt : ∀ ω : Fin 2 → Fin 2, (1 / 2 : ℝ) ≤
      sSup ((fun f : Fin 2 → ℝ ↦ (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, f (ω i)) ''
        ({Set.indicator {(0 : Fin 2)} 1, Set.indicator {(1 : Fin 2)} 1} : Set (Fin 2 → ℝ))) := by
    intro ω
    have hmem : Set.indicator {ω 0} (1 : Fin 2 → ℝ) ∈
        ({Set.indicator {(0 : Fin 2)} 1, Set.indicator {(1 : Fin 2)} 1} : Set (Fin 2 → ℝ)) := by
      by_cases h0 : ω 0 = 0
      · exact Or.inl (by simp [h0])
      · exact Or.inr (by simp [show ω 0 = 1 by omega])
    refine le_trans ?_ (le_csSup (hfin.image _).bddAbove ⟨_, hmem, rfl⟩)
    have hnn1 : (0 : ℝ) ≤ Set.indicator {ω 0} (1 : Fin 2 → ℝ) (ω 1) :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (ω 1)
    dsimp only; rw [Fin.sum_univ_two]
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
    linarith
  have hle_int : (1 / 2 : ℝ) ≤ ∫ ω : Fin 2 → Fin 2,
      sSup ((fun f : Fin 2 → ℝ ↦ (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, f (ω i)) ''
        ({Set.indicator {(0 : Fin 2)} 1, Set.indicator {(1 : Fin 2)} 1} : Set (Fin 2 → ℝ)))
      ∂(Measure.pi fun _ : Fin 2 ↦ uniformOn (Set.univ : Set (Fin 2))) := by
    calc (1 / 2 : ℝ) = ∫ _ : Fin 2 → Fin 2, (1 / 2 : ℝ)
          ∂(Measure.pi fun _ : Fin 2 ↦ uniformOn (Set.univ : Set (Fin 2))) := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ _ := integral_mono (integrable_const _) Integrable.of_finite hlb_pt
  refine ⟨hprob, by norm_num,
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ _) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id),
    fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ _) i).hasLaw, hfin,
    fun f _ ↦ measurable_of_finite f, ?_, ?_, by linarith⟩
  · rintro f (rfl | rfl) y <;> exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  · rintro f (rfl | rfl) <;>
      refine memLp_top_of_bound (measurable_of_finite _).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y ↦ ?_) <;> (fin_cases y <;> simp)

/-- Concrete `[Nontrivial]` active witness on `Fin 2` ($N = 2$, uniform probability measure $\nu$,
$\mathcal{F} = \{\mathbf{1}_{\{0\}}, \mathbf{1}_{\{1\}}\}$, $L = 17 \cdot 10^{27}$) verifying joint
satisfiability of all hypotheses and the conclusion of `exists_empirical_halfSpace_cover`. -/
theorem exists_empirical_halfSpace_cover_pair_indicators_fin_two :
    let ν : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
    let P : Measure (Fin 2 → Fin 2) := Measure.pi fun _ : Fin 2 ↦ ν
    let Y : Fin 2 → (Fin 2 → Fin 2) → Fin 2 := fun i ω ↦ ω i
    let ℱ : Set (Fin 2 → ℝ) := {Set.indicator {(0 : Fin 2)} 1, Set.indicator {(1 : Fin 2)} 1}
    let L : ℝ := 17 * (10 : ℝ) ^ 27
    (IsProbabilityMeasure ν ∧ 1 ≤ (2 : ℕ) ∧ iIndepFun Y P ∧ (∀ i : Fin 2, HasLaw (Y i) ν P) ∧
      ℱ.Finite ∧ (∀ f ∈ ℱ, Measurable f) ∧ (∀ f ∈ ℱ, ∀ y : Fin 2, 0 ≤ f y) ∧
      (∀ f ∈ ℱ, MemLp f ⊤ ν) ∧ 17 * (10 : ℝ) ^ 27 ≤ L ∧
      0 < (∫ ω : Fin 2 → Fin 2,
        sSup ((fun f : Fin 2 → ℝ ↦ (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, f (Y i ω)) '' ℱ) ∂P)) ∧
    ∃ 𝒞 : Set ((Fin 2 → ℝ) × ℝ), 𝒞.Finite ∧
      (∀ p ∈ 𝒞, Measurable p.1 ∧ (∀ y : Fin 2, 0 ≤ p.1 y) ∧ 0 < p.2) ∧
      {ω : Fin 2 → Fin 2 | L * (∫ ω' : Fin 2 → Fin 2,
          sSup ((fun f : Fin 2 → ℝ ↦ (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, f (Y i ω')) '' ℱ) ∂P) ≤
          sSup ((fun f : Fin 2 → ℝ ↦ (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, f (Y i ω)) '' ℱ)} ⊆
        ⋃ p ∈ 𝒞, {ω : Fin 2 → Fin 2 | p.2 ≤ (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, p.1 (Y i ω)} ∧
      (∑' p : 𝒞,
        P {ω : Fin 2 → Fin 2 | p.1.2 ≤ (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, p.1.1 (Y i ω)}) ≤
        1 / 2 ∧
      Summable (fun p : 𝒞 ↦
        P.real {ω : Fin 2 → Fin 2 | p.1.2 ≤ (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, p.1.1 (Y i ω)}) ∧
      (∑' p : 𝒞,
        P.real {ω : Fin 2 → Fin 2 | p.1.2 ≤ (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, p.1.1 (Y i ω)}) ≤
        1 / 2 := by
  intro ν P Y ℱ L
  obtain ⟨hprob, hN, hind, hY, hfin, hmeas, hnn, hLinf, hE⟩ :=
    pair_indicators_fin_two_hypotheses rfl rfl rfl rfl
  exact ⟨⟨hprob, hN, hind, hY, hfin, hmeas, hnn, hLinf, le_rfl, hE⟩,
    exists_empirical_halfSpace_cover hN hind hY hfin hmeas hnn hLinf le_rfl hE⟩

/-- Concrete `[Nontrivial]` active witness on `Fin 2` ($N = 2$, uniform probability measure $\nu$,
$\mathcal{F} = \{\mathbf{1}_{\{0\}}, \mathbf{1}_{\{1\}}\}$, $c = 1$,
$L = 4 (\lceil 1^{-1} \rceil + 1) \cdot 10^{27} + 1$) verifying joint satisfiability of all
hypotheses and the conclusion of `exists_symmetric_tuple_cover_of_empirical_excursion`. -/
theorem exists_symmetric_tuple_cover_pair_indicators_fin_two :
    let ν : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
    let P : Measure (Fin 2 → Fin 2) := Measure.pi fun _ : Fin 2 ↦ ν
    let Y : Fin 2 → (Fin 2 → Fin 2) → Fin 2 := fun i ω ↦ ω i
    let ℱ : Set (Fin 2 → ℝ) := {Set.indicator {(0 : Fin 2)} 1, Set.indicator {(1 : Fin 2)} 1}
    let c : ℝ := 1
    let L : ℝ := 4 * ((Nat.ceil c⁻¹ + 1 : ℕ) : ℝ) * (10 : ℝ) ^ 27 + 1
    (IsProbabilityMeasure ν ∧ 1 ≤ (2 : ℕ) ∧ iIndepFun Y P ∧ (∀ i : Fin 2, HasLaw (Y i) ν P) ∧
      ℱ.Finite ∧ (∀ f ∈ ℱ, Measurable f) ∧ (∀ f ∈ ℱ, ∀ y : Fin 2, 0 ≤ f y) ∧
      (∀ f ∈ ℱ, MemLp f ⊤ ν) ∧ 0 < c ∧
      4 * ((Nat.ceil c⁻¹ + 1 : ℕ) : ℝ) * (10 : ℝ) ^ 27 + 1 ≤ L ∧
      0 < (∫ ω : Fin 2 → Fin 2,
        sSup ((fun f : Fin 2 → ℝ ↦ (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, f (Y i ω)) '' ℱ) ∂P)) ∧
    ∃ V : ∀ k : ℕ, Set (Fin k → Fin 2),
      (∀ k : ℕ, IsSymmetricTupleSet (V k) ∧ MeasurableSet (V k)) ∧
      (∀ k : ℕ, 1 ≤ k → (Measure.pi fun _ : Fin k ↦ ν) (V k) ≤
          ENNReal.ofReal ((1 / 2) * (c * (k : ℝ) / ((2 : ℕ) : ℝ)) ^ k)) ∧
      (∀ k : ℕ, 1 ≤ k → (Measure.pi fun _ : Fin k ↦ ν).real (V k) ≤
          (1 / 2) * (c * (k : ℝ) / ((2 : ℕ) : ℝ)) ^ k) ∧
      ∀ ω : Fin 2 → Fin 2, L * (∫ ω' : Fin 2 → Fin 2,
          sSup ((fun f : Fin 2 → ℝ ↦ (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, f (Y i ω')) '' ℱ) ∂P) ≤
          sSup ((fun f : Fin 2 → ℝ ↦ (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, f (Y i ω)) '' ℱ) →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ ∃ ι : Fin k → Fin 2,
          StrictMono ι ∧ (fun j : Fin k ↦ Y (ι j) ω) ∈ V k := by
  intro ν P Y ℱ c L
  obtain ⟨hprob, hN, hind, hY, hfin, hmeas, hnn, hLinf, hE⟩ :=
    pair_indicators_fin_two_hypotheses rfl rfl rfl rfl
  exact ⟨⟨hprob, hN, hind, hY, hfin, hmeas, hnn, hLinf, one_pos, le_rfl, hE⟩,
    exists_symmetric_tuple_cover_of_empirical_excursion hN hind hY hfin hmeas hnn hLinf one_pos
      le_rfl hE⟩

end Witnesses

end Papers.arxiv_2204_10309

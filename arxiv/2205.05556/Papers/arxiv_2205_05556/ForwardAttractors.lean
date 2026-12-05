module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Huy, Peter E. Kloeden, Christian
   Pötzsche, "Forward and Pullback Dynamics of Nonautonomous Integrodifference Equations: Basic
   Constructions", arXiv:2205.05556 (v1), https://arxiv.org/abs/2205.05556, DOI:
   https://doi.org/10.1007/s10884-020-09887-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05556.PullbackConvergence
public import Papers.arxiv_2205_05556.ForwardLimitSets

/-!
# Forward Attractors and Forward Limit Sets Starting in $\mathcal{A}^\star$

Formalization of Subsection 4.3 ("Forward attractors") of `arXiv:2205.05556v1` under standard Lean
axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations
* `semilinear_forwardAbsorbing`, `semilinear_forwardRadius_tendsto_const`,
  `semilinear_forwardAbsorbing_const`, `exists_forwardAbsorbing_of_isForwardAttractor`.
* `forwardStarOmega_eq_iInter_closure_iUnion`, `forwardStarOmega_subset_U`,
  `forwardStarOmega_eq_forwardFibreLimitSet_pullbackCore`, `forwardStarOmega_nonempty`,
  `isCompact_forwardStarOmega`, `mem_forwardStarOmega_iff_seq`,
  `forwardStarOmega_subset_forwardOmegaMinus`, `forwardStarOmega_subset_forwardOmegaPlus`,
  `tendsto_hausdorffESemidist_pullbackCoreFibre_forwardStarOmega`,
  `tendsto_hausdorffSemidist_pullbackCoreFibre_forwardStarOmega`.
* `forwardOmegaPlus_eq_forwardStarOmega_of_forwardAttractsNonaut`,
  `forwardAttractsNonaut_pullbackCore_of_eq_of_cover`, `forwardAttractsNonaut_pullbackCore_iff`,
  `isForwardAttractor_pullbackCore`, `thm418_cor419_oscillatory_counterexample`,
  `forwardStarOmega_L1003_seq_counterexample`.

## Source correspondence
* `ForwardPullbackDynamics.tex` (`arXiv:2205.05556v1`): Subsection
  4.3 (L949–1100), Propositions 4.16–4.17, Theorem 4.18, and Corollary 4.19.

## Formalization Notes
* Sequential characterization of $\omega_{\mathcal{A}}^\star$ (L1003–1006): requires
  $a_n \in \mathcal{A}^\star(\tau)$ rather than $a_n \in \mathcal{A}(\tau + s_n)$
  (`forwardStarOmega_L1003_seq_counterexample`).
* Theorem 4.18 `(⇐)` and Corollary 4.19: require asymptotic
  covering of $\omega_{\mathcal{A}}^\star$ by $\mathcal{A}^\star(t)$
  (`thm418_cor419_oscillatory_counterexample`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology
open scoped NNReal ENNReal

section SemilinearForwardAbsorbing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
private lemma norm_le_of_mem_ball' {x u : X} {M : ℝ} (h : u ∈ Metric.ball x M) :
    ‖u‖ ≤ M + ‖x‖ := by
  have hux : ‖u - x‖ < M := by simpa [dist_eq_norm] using h
  exact (by abel_nf : ‖u‖ = ‖(u - x) + x‖) ▸ (norm_add_le _ _).trans (add_le_add hux.le le_rfl)

/-- Semilinear forward absorbing set and forward dissipativity under bounded radius $R_\tau$. -/
theorem semilinear_forwardAbsorbing {I : Set ℤ} (hI : IsDiscreteInterval I)
    (htop : IsUnboundedAbove I) {U : Set X} {F : ℤ → X → X} (L : ℤ → X →L[ℝ] X) (N : ℤ → X → X)
    (hMaps : ∀ t ∈ I, MapsTo (F t) U U)
    (hSemilin : ∀ t ∈ stepSet I, ∀ u ∈ U, F t u = L t u + N t u)
    {α a b R : ℤ → ℝ} {K ρ : ℝ} (hρ : 0 < ρ) (hα : ∀ t, 0 ≤ α t) (hK : 1 ≤ K)
    (hLin : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖linTransition L t s‖ ≤ K * ∏ r ∈ Finset.Ico s t, α r)
    (ha : ∀ t, 0 ≤ a t) (hN : ∀ t ∈ stepSet I, ∀ u ∈ U, ‖N t u‖ ≤ b t + a t * ‖u‖)
    (hProd : ∀ τ ∈ I,
      Tendsto (fun s : ℕ ↦ ∏ r ∈ Finset.Ico τ (τ + s), (α r + K * a r)) atTop (𝓝 0))
    (hR : ∀ τ ∈ I, Tendsto (fun s : ℕ ↦
      K * ∑ m ∈ Finset.Ico τ (τ + s), b m * ∏ r ∈ Finset.Ico (m + 1) (τ + s), (α r + K * a r))
      atTop (𝓝 (R τ))) (hRBdd : BddAbove (R '' I)) :
    let 𝒜 : Set (ℤ × X) := {p ∈ I ×ˢ U | ‖p.2‖ ≤ ρ + ⨆ τ : I, R τ.1}
    IsForwardAbsorbing I U F 𝒜 ∧ IsForwardDissipative I U F := by
  intro 𝒜; have hBddSub : BddAbove (range fun τ : I ↦ R τ.1) := by
    rcases hRBdd with ⟨B, hB⟩; exact ⟨B, by rintro _ ⟨τ, rfl⟩; exact hB ⟨τ.1, τ.2, rfl⟩⟩
  let Rsup : ℝ := ⨆ τ : I, R τ.1
  have h𝒜_bdd : IsBoundedNonaut I 𝒜 := isBoundedNonaut_iff.mpr
    ⟨ρ + max Rsup 0 + 1, 0, by linarith [le_max_right Rsup 0], fun t _ u hu ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact (mem_nonautFibre_iff.mp hu).2.trans_lt (by linarith [le_max_left Rsup 0])⟩
  have hMaps' : ∀ t ∈ stepSet I, MapsTo (F t) U U := fun t ht ↦ hMaps t (mem_stepSet_iff.mp ht).1
  have hAbs : IsForwardAbsorbing I U F 𝒜 := by
    rw [isForwardAbsorbing_iff]; refine ⟨fun _ hp ↦ hp.1, h𝒜_bdd, fun τ hτ ℬ hℬ_sub hℬ_bdd ↦ ?_⟩
    rcases isBoundedNonaut_iff.mp hℬ_bdd with ⟨M, x₀, _, hBall⟩
    let C : ℝ := M + ‖x₀‖
    have hlim1 : Tendsto (fun s : ℕ ↦
        K * C * ∏ r ∈ Finset.Ico τ (τ + s), (α r + K * a r)) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds.mul (hProd τ hτ))
    rcases eventually_atTop.mp (hlim1.eventually (Iic_mem_nhds (half_pos hρ))) with ⟨S₁, hS₁⟩
    rcases eventually_atTop.mp ((hR τ hτ).eventually
      (Iic_mem_nhds (lt_add_of_pos_right (R τ) (half_pos hρ)))) with ⟨S₂, hS₂⟩
    refine ⟨max (max S₁ S₂) 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
      fun s hs _ ⟨u, hu, heq⟩ ↦ ?_⟩
    have huU : u ∈ U := (hℬ_sub (mem_nonautFibre_iff.mp hu)).2
    have hτs : τ + (s : ℤ) ∈ I := hI.add_nat_mem htop hτ s
    have hbound := norm_genSol_semilinear_le (U := fun _ ↦ U) hI L N hMaps' hSemilin hα hK hLin
      ha hN hτ hτs (by omega) huU
    have hprod_nn : 0 ≤ ∏ r ∈ Finset.Ico τ (τ + s), (α r + K * a r) :=
      Finset.prod_nonneg fun r _ ↦ add_nonneg (hα r) (mul_nonneg (zero_le_one.trans hK) (ha r))
    have hunorm : ‖u‖ ≤ C := norm_le_of_mem_ball' (hBall τ hτ hu)
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    have ht1 : K * ‖u‖ * ∏ r ∈ Finset.Ico τ (τ + s), (α r + K * a r) ≤ ρ / 2 :=
      (by gcongr : K * ‖u‖ * _ ≤ K * C * _).trans
        (hS₁ s (((le_max_left S₁ S₂).trans (le_max_left _ _)).trans hs))
    have ht2 := hS₂ s (((le_max_right S₁ S₂).trans (le_max_left _ _)).trans hs)
    have hRle : R τ ≤ Rsup := le_ciSup hBddSub ⟨τ, hτ⟩
    rw [← heq]; refine mem_nonautFibre_iff.mpr ⟨⟨hτs, genSol_mem (U := fun _ ↦ U) hI hMaps' hτ hτs
      (by omega) huU⟩, ?_⟩; dsimp only; linarith
  exact ⟨hAbs, isForwardDissipative_iff.mpr ⟨𝒜, hAbs⟩⟩

/-- Constant-parameter evaluation $R_\tau = K b / (1 - \alpha - K a)$ of the forward radius. -/
theorem semilinear_forwardRadius_tendsto_const {α a b K : ℝ} (hα : 0 ≤ α) (hK : 1 ≤ K)
    (ha : 0 ≤ a) (hlt : α + K * a < 1) (τ : ℤ) :
    Tendsto (fun s : ℕ ↦ K * ∑ m ∈ Finset.Ico τ (τ + s),
      b * ∏ _ ∈ Finset.Ico (m + 1) (τ + s), (α + K * a)) atTop (𝓝 (K * b / (1 - α - K * a))) := by
  set q : ℝ := α + K * a
  have hq0 : 0 ≤ q := add_nonneg hα (mul_nonneg (zero_le_one.trans hK) ha)
  have hsum_eq (s : ℕ) : (∑ m ∈ Finset.Ico τ (τ + s),
      b * ∏ _ ∈ Finset.Ico (m + 1) (τ + s), q) = b * ∑ k ∈ Finset.range s, q ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun m _ ↦ (τ + (s : ℤ) - 1 - m).toNat)
      (fun m hm ↦ by rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega)
      (fun _ h1 _ h2 _ ↦ by rw [Finset.mem_Ico] at h1 h2; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; exact
        ⟨τ + (s : ℤ) - 1 - (k : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun m hm ↦ by
        rw [Finset.mem_Ico] at hm; rw [Finset.prod_const]; congr 2; rw [Int.card_Ico]; omega)
  simp_rw [hsum_eq, geom_sum_eq hlt.ne]
  have hlim : Tendsto (fun s : ℕ ↦ K * (b * ((q ^ s - 1) / (q - 1)))) atTop
      (𝓝 (K * (b * ((0 - 1) / (q - 1))))) := tendsto_const_nhds.mul (tendsto_const_nhds.mul
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hlt).sub_const 1).div_const (q - 1)))
  rwa [show K * (b * ((0 - 1) / (q - 1))) = K * b / (1 - α - K * a) by
    rw [show q - 1 = -(1 - α - K * a) by dsimp [q]; ring, show (0 : ℝ) - 1 = -1 by ring,
      neg_div_neg_eq, mul_one_div, mul_div_assoc']] at hlim

/-- Constant-parameter specialization of semilinear forward dissipativity. -/
theorem semilinear_forwardAbsorbing_const {I : Set ℤ} (hI : IsDiscreteInterval I)
    (htop : IsUnboundedAbove I) {U : Set X} {F : ℤ → X → X} (L : ℤ → X →L[ℝ] X) (N : ℤ → X → X)
    (hMaps : ∀ t ∈ I, MapsTo (F t) U U)
    (hSemilin : ∀ t ∈ stepSet I, ∀ u ∈ U, F t u = L t u + N t u)
    {α a b K ρ : ℝ} (hρ : 0 < ρ) (hα : 0 ≤ α) (hK : 1 ≤ K) (ha : 0 ≤ a) (hlt : α + K * a < 1)
    (hLin : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖linTransition L t s‖ ≤ K * ∏ _ ∈ Finset.Ico s t, α)
    (hN : ∀ t ∈ stepSet I, ∀ u ∈ U, ‖N t u‖ ≤ b + a * ‖u‖) :
    let 𝒜 : Set (ℤ × X) := {p ∈ I ×ˢ U | ‖p.2‖ ≤ ρ + K * b / (1 - α - K * a)}
    IsForwardAbsorbing I U F 𝒜 ∧ IsForwardDissipative I U F := by
  intro 𝒜; have : Nonempty I := (isDiscreteInterval_iff.mp hI).1.to_subtype
  have hProd (τ : ℤ) :
      Tendsto (fun s : ℕ ↦ ∏ _ ∈ Finset.Ico τ (τ + s), (α + K * a)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (add_nonneg hα (mul_nonneg (zero_le_one.trans hK) ha))
      hlt).congr fun s ↦ by rw [Finset.prod_const, Int.card_Ico]; congr 1; omega
  let c : ℝ := K * b / (1 - α - K * a)
  have hmain := semilinear_forwardAbsorbing (R := fun _ ↦ c) hI htop L N hMaps hSemilin hρ
    (fun _ ↦ hα) hK hLin (fun _ ↦ ha) hN (fun τ _ ↦ hProd τ)
    (fun τ _ ↦ semilinear_forwardRadius_tendsto_const hα hK ha hlt τ)
    ⟨c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hset : ({p ∈ I ×ˢ U | ‖p.2‖ ≤ ρ + ⨆ _ : I, c} : Set (ℤ × X)) = 𝒜 := by
    dsimp only [𝒜]; rw [ciSup_const]
  exact ⟨hset ▸ hmain.1, hmain.2⟩

end SemilinearForwardAbsorbing

section Proposition417

/-- Every bounded forward attractor $\mathcal{A}^+$ on a closed state space $U \subseteq X$ admits
a nonempty, positively invariant, closed, and bounded forward absorbing set. -/
theorem exists_forwardAbsorbing_of_isForwardAttractor {X : Type*} [MetricSpace X] {I : Set ℤ}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) {U : Set X} (hU_cl : IsClosed U)
    {F : ℤ → X → X} (hCont : ∀ t ∈ I, ContinuousOn (F t) U) (hMaps : ∀ t ∈ I, MapsTo (F t) U U)
    {𝒜plus : Set (ℤ × X)} (hAttr : IsForwardAttractor I U F 𝒜plus)
    (hBdd : IsBoundedNonaut I 𝒜plus) :
    ∃ 𝒜 ⊆ I ×ˢ U, IsFibreNonempty I 𝒜 ∧ IsPosInvariant I F 𝒜 ∧
      IsFibreClosed I 𝒜 ∧ IsForwardAbsorbing I U F 𝒜 := by
  rcases isForwardAttractor_iff.mp hAttr with ⟨hSub_p, hNe_p, _, hInv_p, hAtt_p⟩
  rcases isBoundedNonaut_iff.mp hBdd with ⟨R₀, x₀, hR₀, hBall₀⟩
  let D : ℕ → Set X := fun n ↦ Metric.ball x₀ ((n : ℝ) + 1) ∩ U
  have hDn_bdd (n : ℕ) : IsBoundedNonaut I (I ×ˢ D n) := isBoundedNonaut_iff.mpr
    ⟨(n : ℝ) + 1, x₀, by positivity, fun _ ht _ hx ↦ ((nonautFibre_prod ht) ▸ hx).1⟩
  have hMaps' : ∀ t ∈ stepSet I, MapsTo (F t) U U := fun t ht ↦ hMaps t (mem_stepSet_iff.mp ht).1
  have hexS (τ : ℤ) (n : ℕ) : ∃ S : ℕ, 0 < S ∧
      (τ ∈ I → ∀ s ≥ S, genSol F (τ + s) τ '' D n ⊆ Metric.ball x₀ (R₀ + 1) ∩ U) := by
    by_cases hτ : τ ∈ I
    · obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp ((forwardAttractsNonaut_iff.mp
        (hAtt_p (I ×ˢ D n) (prod_mono_right inter_subset_right) (hDn_bdd n))) τ hτ)
        (ENNReal.ofReal (1 / 3)) (ENNReal.ofReal_pos.mpr (by norm_num))
      refine ⟨max N 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
        fun _ s hs _ ⟨u, hu, heq⟩ ↦ ?_⟩
      have hτs : τ + (s : ℤ) ∈ I := hI.add_nat_mem htop hτ s
      have hlt := (hN s ((le_max_left N 1).trans hs)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num : (1 / 3 : ℝ) < 1 / 2))
      obtain ⟨z, hz, hdz⟩ := Metric.exists_dist_lt_of_hausdorffESemidist_lt hlt
        ⟨u, by rwa [nonautFibre_prod hτ], rfl⟩
      have hz0 : dist z x₀ < R₀ := Metric.mem_ball.mp (hBall₀ (τ + s) hτs hz)
      exact heq ▸ ⟨Metric.mem_ball.mpr (by linarith [dist_triangle (genSol F (τ + s) τ u) z x₀]),
        genSol_mem (U := fun _ ↦ U) hI hMaps' hτ hτs (by omega) hu.2⟩
    · exact ⟨1, Nat.zero_lt_one, fun hτ' ↦ absurd hτ' hτ⟩
  choose S hS_pos hS_sub using hexS
  let G : ℤ → Set X := fun t ↦ nonautFibre 𝒜plus t ∪
    ⋃ (τ ∈ I) (n : ℕ) (s ≥ S τ n) (_ : t = τ + s), genSol F t τ '' D n
  let 𝒜 : Set (ℤ × X) := {p : ℤ × X | p.1 ∈ I ∧ p.2 ∈ closure (G p.1)}
  have hFibre (t : ℤ) (ht : t ∈ I) : nonautFibre 𝒜 t = closure (G t) := by
    ext x; simp [𝒜, mem_nonautFibre_iff, ht]
  have hG_sub (t : ℤ) (ht : t ∈ I) : G t ⊆ Metric.ball x₀ (R₀ + 1) ∩ U := by
    rintro y (hyA | hyU)
    · exact ⟨Metric.ball_subset_ball (by linarith) (hBall₀ t ht hyA),
        (hSub_p (mem_nonautFibre_iff.mp hyA)).2⟩
    · simp only [mem_iUnion, exists_prop] at hyU
      rcases hyU with ⟨τ, hτ, n, s, hs, rfl, hyD⟩; exact hS_sub τ n hτ s hs hyD
  have hCl_sub (t : ℤ) (ht : t ∈ I) : closure (G t) ⊆ Metric.closedBall x₀ (R₀ + 1) ∩ U :=
    (closure_mono (hG_sub t ht)).trans (closure_minimal
      (inter_subset_inter_left U Metric.ball_subset_closedBall)
      (Metric.isClosed_closedBall.inter hU_cl))
  have h𝒜_sub : 𝒜 ⊆ I ×ˢ U := fun ⟨t, _⟩ hx ↦ ⟨hx.1, (hCl_sub t hx.1 hx.2).2⟩
  have h𝒜_ne : IsFibreNonempty I 𝒜 := isFibreNonempty_iff.mpr fun t ht ↦ hFibre t ht ▸
    ((isFibreNonempty_iff.mp hNe_p) t ht).mono (subset_union_left.trans subset_closure)
  have h𝒜_cl : IsFibreClosed I 𝒜 := isFibreClosed_iff.mpr fun t ht ↦
    hFibre t ht ▸ isClosed_closure
  have h𝒜_bdd : IsBoundedNonaut I 𝒜 := isBoundedNonaut_iff.mpr ⟨R₀ + 2, x₀, by linarith,
    fun t ht _ hx ↦ Metric.closedBall_subset_ball (by linarith)
      (hCl_sub t ht (hFibre t ht ▸ hx)).1⟩
  have hG_inv (t : ℤ) (ht : t ∈ stepSet I) : F t '' G t ⊆ G (t + 1) := by
    rintro _ ⟨y, hyA | hyU, rfl⟩
    · exact Or.inl (by rw [← (isInvariant_iff.mp hInv_p) t ht]; exact ⟨y, hyA, rfl⟩)
    · simp only [mem_iUnion, exists_prop] at hyU
      rcases hyU with ⟨τ, hτ, n, s, hs, rfl, u, hu, rfl⟩; refine Or.inr ?_
      simp only [mem_iUnion, exists_prop]; exact ⟨τ, hτ, n, s + 1, by omega,
        by push_cast; ring, u, hu, genSol_succ_of_le F (by omega) u⟩
  have h𝒜_pos : IsPosInvariant I F 𝒜 := by
    rw [isPosInvariant_iff]; intro t ht; rcases mem_stepSet_iff.mp ht with ⟨ht1, ht2⟩
    rw [hFibre t ht1, hFibre (t + 1) ht2]; rintro _ ⟨x, hx, rfl⟩
    obtain ⟨seq, hseqG, hseqLim⟩ := mem_closure_iff_seq_limit.mp hx
    exact isClosed_closure.mem_of_tendsto
      (((hCont t ht1).continuousWithinAt (hCl_sub t ht1 hx).2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseqLim
          (Eventually.of_forall fun k ↦ (hG_sub t ht1 (hseqG k)).2)))
      (Eventually.of_forall fun k ↦ subset_closure (hG_inv t ht ⟨seq k, hseqG k, rfl⟩))
  have h𝒜_abs : IsForwardAbsorbing I U F 𝒜 := by
    rw [isForwardAbsorbing_iff]; refine ⟨h𝒜_sub, h𝒜_bdd, fun τ hτ ℬ hℬ_sub hℬ_bdd ↦ ?_⟩
    rcases isBoundedNonaut_iff.mp hℬ_bdd with ⟨M, y₀, _, hBallB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (M + dist y₀ x₀)
    have hSubDn : nonautFibre ℬ τ ⊆ D n := fun u hu ↦ ⟨Metric.mem_ball.mpr
      (by have := Metric.mem_ball.mp (hBallB τ hτ hu); linarith [dist_triangle u y₀ x₀]),
      (hℬ_sub (mem_nonautFibre_iff.mp hu)).2⟩
    refine ⟨S τ n, hS_pos τ n, fun s hs ↦ ?_⟩
    rw [hFibre (τ + s) (hI.add_nat_mem htop hτ s)]
    refine (image_mono hSubDn).trans (Subset.trans ?_ (subset_union_right.trans subset_closure))
    intro y hy; simp only [mem_iUnion, exists_prop]; exact ⟨τ, hτ, n, s, hs, rfl, hy⟩
  exact ⟨𝒜, h𝒜_sub, h𝒜_ne, h𝒜_pos, h𝒜_cl, h𝒜_abs⟩

end Proposition417

section ForwardStarOmega

/-- `forwardStarOmega F 𝒜` is closed in any topological space. -/
lemma isClosed_forwardStarOmega {X : Type*} [TopologicalSpace X] (F : ℤ → X → X)
    (𝒜 : Set (ℤ × X)) : IsClosed (forwardStarOmega F 𝒜) :=
  forwardStarOmega_def F 𝒜 ▸ isClosed_iInter fun _ ↦ isClosed_closure

/-- Under invariance of `pullbackCore Set.univ F 𝒜`, $\omega_{\mathcal{A}}^\star =
\bigcap_{\tau \in \mathbb{Z}} \overline{\bigcup_{s \ge 0} \mathcal{A}^\star(\tau + s)}$. -/
theorem forwardStarOmega_eq_iInter_closure_iUnion {X : Type*} [TopologicalSpace X] {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} (hInv : IsInvariant Set.univ F (pullbackCore Set.univ F 𝒜)) :
    forwardStarOmega F 𝒜 = ⋂ τ : ℤ, closure (⋃ s : ℕ, pullbackCoreFibre F 𝒜 (τ + s)) := by
  rw [forwardStarOmega_def]
  refine iInter_congr fun τ ↦ congrArg closure (iUnion_congr fun s ↦ ?_)
  simpa [nonautFibre_pullbackCore] using
    hInv.image_genSol_eq isDiscreteInterval_univ (τ := τ) (t := τ + s) trivial trivial (by omega)

/-- Under invariance of `pullbackCore Set.univ F 𝒜`, $\omega_{\mathcal{A}}^\star =
\Omega_{\mathcal{A}^\star}(\tau_0)$ for every $\tau_0 \in \mathbb{Z}$. -/
theorem forwardStarOmega_eq_forwardFibreLimitSet_pullbackCore {X : Type*} [TopologicalSpace X]
    {F : ℤ → X → X} {𝒜 : Set (ℤ × X)}
    (hInv : IsInvariant Set.univ F (pullbackCore Set.univ F 𝒜)) (τ₀ : ℤ) :
    forwardStarOmega F 𝒜 = forwardFibreLimitSet F (pullbackCore Set.univ F 𝒜) τ₀ := by
  rw [forwardStarOmega_eq_iInter_closure_iUnion hInv, forwardFibreLimitSet_def]
  have himg (t : ℕ) : genSol F (τ₀ + (t : ℕ)) τ₀ ''
      nonautFibre (pullbackCore Set.univ F 𝒜) τ₀ = pullbackCoreFibre F 𝒜 (τ₀ + t) := by
    simpa [nonautFibre_pullbackCore] using hInv.image_genSol_eq isDiscreteInterval_univ
      (τ := τ₀) (t := τ₀ + t) trivial trivial (by omega)
  simp_rw [himg]; let C : ℤ → Set X := fun m ↦ closure (⋃ s : ℕ, pullbackCoreFibre F 𝒜 (m + s))
  have hC_anti : ∀ {m₁ m₂ : ℤ}, m₁ ≤ m₂ → C m₂ ⊆ C m₁ := fun {m₁ m₂} hle ↦
    closure_mono (iUnion_subset fun s ↦ subset_iUnion_of_subset ((m₂ - m₁).toNat + s)
      (by rw [show m₁ + (((m₂ - m₁).toNat + s : ℕ) : ℤ) = m₂ + s by omega]))
  have hRHS (n : ℕ) : closure (⋃ t ≥ n, pullbackCoreFibre F 𝒜 (τ₀ + (t : ℕ))) = C (τ₀ + n) :=
    congrArg closure (Subset.antisymm
      (iUnion₂_subset fun t ht ↦ subset_iUnion_of_subset (t - n)
        (by rw [show (τ₀ + (n : ℤ)) + ((t - n : ℕ) : ℤ) = τ₀ + (t : ℤ) by omega]))
      (iUnion_subset fun s ↦ subset_iUnion₂_of_subset (n + s) (by omega)
        (by rw [show τ₀ + ((n + s : ℕ) : ℤ) = (τ₀ + (n : ℤ)) + (s : ℤ) by push_cast; ring])))
  simp_rw [hRHS]; exact Subset.antisymm (iInter_mono' fun n ↦ ⟨τ₀ + n, Subset.rfl⟩)
    (iInter_mono' fun τ ↦ ⟨(τ - τ₀).toNat, hC_anti (by omega)⟩)

section ForwardStarOmegaMetric

variable {X : Type*} [MetricSpace X] {U : Set X} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} {K : Set X}

section StandingPAC

variable (hU_cl : IsClosed U) (hCont : ∀ t, ContinuousOn (F t) U) (hMaps : ∀ t, MapsTo (F t) U U)
  (h𝒜_sub : 𝒜 ⊆ univ ×ˢ U) (h𝒜_ne : IsFibreNonempty univ 𝒜) (hpos : IsPosInvariant univ F 𝒜)
  (hcl : IsFibreClosed univ 𝒜) (h𝒜_bdd : IsBoundedNonaut univ 𝒜)
  (hPAC : IsPullbackAsymptoticallyCompact univ (fun _ ↦ U) F)
include hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC

private lemma core_pac :
    pullbackCore Set.univ F 𝒜 ⊆ 𝒜 ∧ IsFibreNonempty Set.univ (pullbackCore Set.univ F 𝒜) ∧
      IsFibreCompact Set.univ (pullbackCore Set.univ F 𝒜) ∧
      IsInvariant Set.univ F (pullbackCore Set.univ F 𝒜) := by
  have h := pullbackCore_properties isDiscreteInterval_univ isUnboundedBelow_univ
    (fun _ _ ↦ hU_cl) (fun t _ ↦ hCont t) (fun t _ ↦ hMaps t)
    (fun ⟨_, _⟩ hx ↦ mem_extDomain_iff.mpr ⟨trivial, (h𝒜_sub hx).2⟩) h𝒜_ne hpos hcl h𝒜_bdd hPAC
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private lemma core_fwd (hFAC : IsForwardAsymptoticallyCompactWith Set.univ U F 𝒜 K) :
    IsFibreNonempty Set.univ (pullbackCore Set.univ F 𝒜) ∧
      IsInvariant Set.univ F (pullbackCore Set.univ F 𝒜) ∧
      IsForwardAsymptoticallyCompactWith Set.univ U F (pullbackCore Set.univ F 𝒜) K := by
  obtain ⟨hsub, hne, _, hinv⟩ := core_pac hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC
  rcases isForwardAsymptoticallyCompactWith_iff.mp hFAC with ⟨hKU, hKc, hAttr⟩
  exact ⟨hne, hinv, isForwardAsymptoticallyCompactWith_iff.mpr ⟨hKU, hKc,
    fun τ hτ ↦ forwardAttractsFrom_iff.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (forwardAttractsFrom_iff.mp (hAttr τ hτ)) (fun _ ↦ bot_le) fun _ ↦
        Metric.hausdorffESemidist_mono_left (image_mono (nonautFibre_mono hsub τ)))⟩⟩

/-- Equality $\omega_{\mathcal{A}}^\star = \bigcap_{\tau \in \mathbb{Z}}
\overline{\bigcup_{s \ge 0} \mathcal{A}^\star(\tau + s)}$ under pullback compactness. -/
theorem forwardStarOmega_eq_iInter_of_pac :
    forwardStarOmega F 𝒜 = ⋂ τ : ℤ, closure (⋃ s : ℕ, pullbackCoreFibre F 𝒜 (τ + s)) :=
  forwardStarOmega_eq_iInter_closure_iUnion
    (core_pac hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC).2.2.2

/-- Bounds $\omega_{\mathcal{A}}^\star \subseteq K \subseteq U$ under asymptotic compactness. -/
theorem forwardStarOmega_subset_U (hFAC : IsForwardAsymptoticallyCompactWith univ U F 𝒜 K) :
    forwardStarOmega F 𝒜 ⊆ K ∧ forwardStarOmega F 𝒜 ⊆ U := by
  obtain ⟨_, hinv, hfac⟩ := core_fwd hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC hFAC
  have hsubK : forwardStarOmega F 𝒜 ⊆ K :=
    forwardStarOmega_eq_forwardFibreLimitSet_pullbackCore hinv 0 ▸
      forwardFibreLimitSet_subset hfac (mem_univ (0 : ℤ))
  exact ⟨hsubK, hsubK.trans (isForwardAsymptoticallyCompactWith_iff.mp hFAC).1⟩

/-- Nonemptiness of $\omega_{\mathcal{A}}^\star$ under asymptotic compactness. -/
theorem forwardStarOmega_nonempty (hFAC : IsForwardAsymptoticallyCompactWith univ U F 𝒜 K) :
    (forwardStarOmega F 𝒜).Nonempty :=
  let ⟨hne, hinv, hfac⟩ := core_fwd hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC hFAC
  forwardStarOmega_eq_forwardFibreLimitSet_pullbackCore hinv 0 ▸
    forwardFibreLimitSet_nonempty hne hfac (mem_univ (0 : ℤ))

/-- Compactness of $\omega_{\mathcal{A}}^\star$ under asymptotic compactness. -/
theorem isCompact_forwardStarOmega (hFAC : IsForwardAsymptoticallyCompactWith univ U F 𝒜 K) :
    IsCompact (forwardStarOmega F 𝒜) :=
  let ⟨_, hinv, hfac⟩ := core_fwd hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC hFAC
  forwardStarOmega_eq_forwardFibreLimitSet_pullbackCore hinv 0 ▸
    isCompact_forwardFibreLimitSet hfac (mem_univ (0 : ℤ))

/-- Sequential characterization of $\omega_{\mathcal{A}}^\star$ on $\mathcal{A}^\star(\tau)$. -/
theorem mem_forwardStarOmega_iff_seq (τ : ℤ) {u : X} :
    u ∈ forwardStarOmega F 𝒜 ↔ ∃ (s : ℕ → ℕ) (a : ℕ → X), Tendsto s atTop atTop ∧
      (∀ n, a n ∈ pullbackCoreFibre F 𝒜 τ) ∧
      Tendsto (fun n ↦ genSol F (τ + s n) τ (a n)) atTop (𝓝 u) := by
  rw [forwardStarOmega_eq_forwardFibreLimitSet_pullbackCore
    (core_pac hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC).2.2.2 τ,
    mem_forwardFibreLimitSet_iff_seq]; simp [nonautFibre_pullbackCore]

/-- Inclusion $\omega_{\mathcal{A}}^\star \subseteq \omega_{\mathcal{A}}^-$ on $\mathbb{Z}$. -/
theorem forwardStarOmega_subset_forwardOmegaMinus :
    forwardStarOmega F 𝒜 ⊆ forwardOmegaMinus univ F 𝒜 := by
  obtain ⟨hsub, _, _, hinv⟩ := core_pac hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC
  rw [forwardOmegaMinus_def]
  exact subset_iInter₂ fun τ _ ↦ forwardStarOmega_eq_forwardFibreLimitSet_pullbackCore hinv τ ▸
    forwardFibreLimitSet_mono hsub τ

/-- Inclusion $\omega_{\mathcal{A}}^\star \subseteq \omega_{\mathcal{A}}^+$ on $\mathbb{Z}$. -/
theorem forwardStarOmega_subset_forwardOmegaPlus :
    forwardStarOmega F 𝒜 ⊆ forwardOmegaPlus univ F 𝒜 :=
  (forwardStarOmega_subset_forwardOmegaMinus hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd
    hPAC).trans (forwardOmegaMinus_subset_forwardOmegaPlus isDiscreteInterval_univ F 𝒜)

/-- Forward attraction $\lim_{t \to \infty} \mathrm{dist}(\mathcal{A}^\star(t),
\omega_{\mathcal{A}}^\star) = 0$ in `Metric.hausdorffESemidist`. -/
theorem tendsto_hausdorffESemidist_pullbackCoreFibre_forwardStarOmega
    (hFAC : IsForwardAsymptoticallyCompactWith univ U F 𝒜 K) :
    Tendsto (fun t : ℕ ↦ Metric.hausdorffESemidist (pullbackCoreFibre F 𝒜 t)
      (forwardStarOmega F 𝒜)) atTop (𝓝 0) := by
  obtain ⟨_, hinv, hfac⟩ := core_fwd hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC hFAC
  have hAttr := forwardAttractsFrom_iff.mp
    (forwardAttractsFrom_forwardFibreLimitSet hfac (mem_univ (0 : ℤ)))
  rw [← forwardStarOmega_eq_forwardFibreLimitSet_pullbackCore hinv 0] at hAttr
  refine hAttr.congr fun t ↦ ?_; have heq := hinv.image_genSol_eq isDiscreteInterval_univ
    (τ := (0 : ℤ)) (t := (0 : ℤ) + t) trivial trivial (by omega)
  simpa [nonautFibre_pullbackCore] using congrArg (Metric.hausdorffESemidist · _) heq

/-- Real `Metric.hausdorffSemidist` convergence of $\mathcal{A}^\star(t)$ to
$\omega_{\mathcal{A}}^\star$ and $\omega_{\mathcal{A}}^-$. -/
theorem tendsto_hausdorffSemidist_pullbackCoreFibre_forwardStarOmega
    (hFAC : IsForwardAsymptoticallyCompactWith univ U F 𝒜 K) :
    Tendsto (fun t : ℕ ↦
      Metric.hausdorffSemidist (pullbackCoreFibre F 𝒜 t) (forwardStarOmega F 𝒜)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ ↦ Metric.hausdorffSemidist (pullbackCoreFibre F 𝒜 t)
      (forwardOmegaMinus univ F 𝒜)) atTop (𝓝 0) := by
  have hE := tendsto_hausdorffESemidist_pullbackCoreFibre_forwardStarOmega
    hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC hFAC
  have hEMinus := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE (fun _ ↦ bot_le)
    fun _ ↦ Metric.hausdorffESemidist_anti_right (forwardStarOmega_subset_forwardOmegaMinus hU_cl
      hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC)
  simp only [Metric.hausdorffSemidist_def]
  exact ⟨ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE,
    ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hEMinus⟩

/-- If $\mathcal{A}^\star$ forward attracts $\mathcal{A}$, then
$\omega_{\mathcal{A}}^+ = \omega_{\mathcal{A}}^\star$. -/
theorem forwardOmegaPlus_eq_forwardStarOmega_of_forwardAttractsNonaut
    (hFAC : IsForwardAsymptoticallyCompactWith univ U F 𝒜 K)
    (hAttr : ForwardAttractsNonaut univ F (pullbackCore univ F 𝒜) 𝒜) :
    forwardOmegaPlus univ F 𝒜 = forwardStarOmega F 𝒜 := by
  refine Subset.antisymm ?_
    (forwardStarOmega_subset_forwardOmegaPlus hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC)
  rw [forwardOmegaPlus_def]; refine closure_minimal (iUnion₂_subset fun τ _ v hv ↦ ?_)
    (isClosed_forwardStarOmega F 𝒜)
  obtain ⟨s, b, hs, hb, hlim⟩ := mem_forwardFibreLimitSet_iff_seq.mp hv
  have hE_core := tendsto_hausdorffESemidist_pullbackCoreFibre_forwardStarOmega
    hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC hFAC
  have hE_attr : Tendsto (fun n ↦ Metric.hausdorffESemidist
      (genSol F (τ + s n) τ '' nonautFibre 𝒜 τ) (pullbackCoreFibre F 𝒜 (τ + s n)))
      atTop (𝓝 0) := by
    have h0 := (forwardAttractsNonaut_iff.mp hAttr) τ (mem_univ τ)
    simp only [nonautFibre_pullbackCore (mem_univ _)] at h0; exact h0.comp hs
  let tNat : ℕ → ℕ := fun n ↦ (τ + (s n : ℤ)).toNat
  have htNat_tend : Tendsto tNat atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hs (M + (-τ).toNat)
    exact ⟨N, fun n hn ↦ by have := hN n hn; dsimp [tNat]; omega⟩
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hs (-τ).toNat
  have hE_star : Tendsto (fun n ↦
      Metric.hausdorffESemidist (pullbackCoreFibre F 𝒜 (τ + s n)) (forwardStarOmega F 𝒜))
      atTop (𝓝 0) := (hE_core.comp htNat_tend).congr' (eventually_atTop.mpr ⟨N₀, fun n hn ↦ by
    have := hN₀ n hn; dsimp only [Function.comp_def, tNat]
    rw [show (((τ + (s n : ℤ)).toNat : ℕ) : ℤ) = τ + (s n : ℤ) by omega]⟩)
  have hed_v : Tendsto (fun n ↦ edist v (genSol F (τ + s n) τ (b n))) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ((ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_iff_dist_tendsto_zero.mp hlim)).congr fun n ↦ by
        dsimp only [Function.comp_def]; rw [edist_comm, edist_dist]
  have hUpper : Tendsto (fun n ↦ edist v (genSol F (τ + s n) τ (b n)) + (Metric.hausdorffESemidist
      (genSol F (τ + s n) τ '' nonautFibre 𝒜 τ) (pullbackCoreFibre F 𝒜 (τ + s n)) +
      Metric.hausdorffESemidist (pullbackCoreFibre F 𝒜 (τ + s n)) (forwardStarOmega F 𝒜)))
      atTop (𝓝 0) := by simpa using hed_v.add (hE_attr.add hE_star)
  have hinf0 : Metric.infEDist v (forwardStarOmega F 𝒜) = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hUpper fun n ↦
      (Metric.infEDist_le_infEDist_add_hausdorffESemidist v
        (pullbackCoreFibre F 𝒜 (τ + s n)) (forwardStarOmega F 𝒜)).trans
        ((add_le_add (Metric.infEDist_le_edist_add_infEDist.trans (add_le_add le_rfl
          (Metric.infEDist_le_hausdorffESemidist
            (s := genSol F (τ + s n) τ '' nonautFibre 𝒜 τ) ⟨b n, hb n, rfl⟩)))
          le_rfl).trans_eq (add_assoc _ _ _))) bot_le
  exact (Metric.mem_iff_infEDist_zero_of_closed (isClosed_forwardStarOmega F 𝒜)).mpr hinf0

end StandingPAC

/-- Under asymptotic covering $\lim_{t \to \infty} \mathrm{dist}(\omega_{\mathcal{A}}^\star,
\mathcal{A}^\star(t)) = 0$, $\omega_{\mathcal{A}}^+ = \omega_{\mathcal{A}}^\star$ implies that
$\mathcal{A}^\star$ forward attracts $\mathcal{A}$. -/
theorem forwardAttractsNonaut_pullbackCore_of_eq_of_cover
    (hFAC : IsForwardAsymptoticallyCompactWith univ U F 𝒜 K)
    (hCover : Tendsto (fun t : ℕ ↦
      Metric.hausdorffESemidist (forwardStarOmega F 𝒜) (pullbackCoreFibre F 𝒜 t)) atTop (𝓝 0))
    (hEq : forwardOmegaPlus univ F 𝒜 = forwardStarOmega F 𝒜) :
    ForwardAttractsNonaut univ F (pullbackCore univ F 𝒜) 𝒜 := by
  rw [forwardAttractsNonaut_iff]; intro τ hτ; simp only [nonautFibre_pullbackCore (mem_univ _)]
  have h1 := forwardAttractsFrom_iff.mp (forwardAttractsFrom_forwardOmegaPlus hFAC hτ)
  let tNat : ℕ → ℕ := fun s ↦ (τ + (s : ℤ)).toNat
  have htNat : Tendsto tNat atTop atTop := tendsto_atTop_atTop.mpr fun M ↦
    ⟨M + (-τ).toNat, fun s hs ↦ by dsimp [tNat]; omega⟩
  have h2 : Tendsto (fun s : ℕ ↦ Metric.hausdorffESemidist (forwardOmegaPlus univ F 𝒜)
      (pullbackCoreFibre F 𝒜 (τ + s))) atTop (𝓝 0) := hEq ▸ (hCover.comp htNat).congr'
    (eventually_atTop.mpr ⟨(-τ).toNat, fun s hs ↦ by dsimp only [Function.comp_def, tNat]; rw [
      show (((τ + (s : ℤ)).toNat : ℕ) : ℤ) = τ + (s : ℤ) by omega]⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h1.add h2)
    (fun _ ↦ bot_le) fun s ↦ Metric.hausdorffESemidist_triangle _ _ _

/-- Equivalence between forward attraction of $\mathcal{A}$ by $\mathcal{A}^\star$ and
$\omega_{\mathcal{A}}^+ = \omega_{\mathcal{A}}^\star$ under asymptotic covering. -/
theorem forwardAttractsNonaut_pullbackCore_iff (hU_cl : IsClosed U)
    (hCont : ∀ t, ContinuousOn (F t) U) (hMaps : ∀ t, MapsTo (F t) U U)
    (h𝒜_sub : 𝒜 ⊆ univ ×ˢ U) (h𝒜_ne : IsFibreNonempty univ 𝒜) (hpos : IsPosInvariant univ F 𝒜)
    (hcl : IsFibreClosed univ 𝒜) (h𝒜_bdd : IsBoundedNonaut univ 𝒜)
    (hPAC : IsPullbackAsymptoticallyCompact univ (fun _ ↦ U) F)
    (hFAC : IsForwardAsymptoticallyCompactWith univ U F 𝒜 K)
    (hCover : Tendsto (fun t : ℕ ↦
      Metric.hausdorffESemidist (forwardStarOmega F 𝒜) (pullbackCoreFibre F 𝒜 t)) atTop (𝓝 0)) :
    ForwardAttractsNonaut univ F (pullbackCore univ F 𝒜) 𝒜 ↔
      forwardOmegaPlus univ F 𝒜 = forwardStarOmega F 𝒜 :=
  ⟨forwardOmegaPlus_eq_forwardStarOmega_of_forwardAttractsNonaut
      hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC hFAC,
    forwardAttractsNonaut_pullbackCore_of_eq_of_cover hFAC hCover⟩

/-- Under forward absorption, pullback and forward asymptotic compactness, asymptotic covering of
$\omega_{\mathcal{A}}^\star$, and $\omega_{\mathcal{A}}^+ = \omega_{\mathcal{A}}^\star$,
`pullbackCore univ F 𝒜` is a forward attractor. -/
theorem isForwardAttractor_pullbackCore (hU_cl : IsClosed U)
    (hCont : ∀ t, ContinuousOn (F t) U) (hMaps : ∀ t, MapsTo (F t) U U)
    (hAbs : IsForwardAbsorbing univ U F 𝒜) (h𝒜_ne : IsFibreNonempty univ 𝒜)
    (hpos : IsPosInvariant univ F 𝒜) (hcl : IsFibreClosed univ 𝒜)
    (hPAC : IsPullbackAsymptoticallyCompact univ (fun _ ↦ U) F)
    (hFAC : IsForwardAsymptoticallyCompactWith univ U F 𝒜 K)
    (hCover : Tendsto (fun t : ℕ ↦
      Metric.hausdorffESemidist (forwardStarOmega F 𝒜) (pullbackCoreFibre F 𝒜 t)) atTop (𝓝 0))
    (hEq : forwardOmegaPlus univ F 𝒜 = forwardStarOmega F 𝒜) :
    IsForwardAttractor univ U F (pullbackCore univ F 𝒜) := by
  rcases isForwardAbsorbing_iff.mp hAbs with ⟨h𝒜_sub, h𝒜_bdd, hAbsorb⟩
  obtain ⟨hsub, hne, hcpct, hinv⟩ := core_pac hU_cl hCont hMaps h𝒜_sub h𝒜_ne hpos hcl h𝒜_bdd hPAC
  have hAttr𝒜 := forwardAttractsNonaut_pullbackCore_of_eq_of_cover hFAC hCover hEq
  rw [isForwardAttractor_iff]; refine ⟨hsub.trans h𝒜_sub, hne, hcpct, hinv,
    fun ℬ hℬ_sub hℬ_bdd ↦ forwardAttractsNonaut_iff.mpr fun τ _ ↦ ?_⟩
  obtain ⟨S, _, hS⟩ := hAbsorb τ (mem_univ τ) ℬ hℬ_sub hℬ_bdd
  have hAttrShift := (forwardAttractsNonaut_iff.mp hAttr𝒜) (τ + S) (mem_univ _)
  let dNat : ℕ → ℕ := fun s ↦ s - S
  have hdNat : Tendsto dNat atTop atTop := tendsto_atTop_atTop.mpr fun M ↦
    ⟨M + S, fun s hs ↦ by dsimp [dNat]; omega⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hAttrShift.comp hdNat)
    (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨S, fun s hs ↦ ?_⟩)
  dsimp only [Function.comp_def, dNat]
  have htime : (τ + (S : ℤ)) + ((s - S : ℕ) : ℤ) = τ + (s : ℤ) := by omega
  rw [htime]; refine Metric.hausdorffESemidist_mono_left fun _ ⟨u, hu, heq⟩ ↦ ?_
  rw [← heq, ← htime, ← genSol_process F (by omega : τ ≤ τ + S) (by omega) u]
  exact ⟨genSol F (τ + S) τ u, hS S le_rfl ⟨u, hu, rfl⟩, rfl⟩

end ForwardStarOmegaMetric

end ForwardStarOmega

section Counterexample

private lemma compact_univ_prod_props {Y : Type*} [MetricSpace Y] {U : Set Y}
    (hU_cpct : IsCompact U) (hU_ne : U.Nonempty) {F : ℤ → Y → Y}
    (hMaps : ∀ t : ℤ, MapsTo (F t) U U) :
    IsFibreNonempty Set.univ (Set.univ ×ˢ U) ∧ IsFibreClosed Set.univ (Set.univ ×ˢ U) ∧
      IsBoundedNonaut Set.univ (Set.univ ×ˢ U) ∧ IsPosInvariant Set.univ F (Set.univ ×ˢ U) ∧
      IsForwardAbsorbing Set.univ U F (Set.univ ×ˢ U) ∧
      IsPullbackAsymptoticallyCompact Set.univ (fun _ ↦ U) F ∧
      IsStronglyForwardAsymptoticallyCompactWith Set.univ U F (Set.univ ×ˢ U) U := by
  have hGenU (τ t : ℤ) (hle : τ ≤ t) : genSol F t τ '' U ⊆ U := fun _ ⟨x, hx, heq⟩ ↦
    heq ▸ genSol_mem (U := fun _ ↦ U) isDiscreteInterval_univ (fun r _ ↦ hMaps r)
      trivial trivial hle hx
  rcases hU_cpct.isBounded.subset_ball hU_ne.some with ⟨R, hR⟩
  have hBdd : IsBoundedNonaut Set.univ (Set.univ ×ˢ U) := isBoundedNonaut_iff.mpr
    ⟨max R 1, hU_ne.some, lt_of_lt_of_le one_pos (le_max_right R 1), fun t ht x hx ↦
      Metric.ball_subset_ball (le_max_left R 1) (hR (by rwa [nonautFibre_prod ht] at hx))⟩
  have hAbs : IsForwardAbsorbing Set.univ U F (Set.univ ×ˢ U) := isForwardAbsorbing_iff.mpr
    ⟨Subset.rfl, hBdd, fun τ _ ℬ hℬ_sub _ ↦ ⟨1, one_pos, fun s _ _ ⟨x, hx, heq⟩ ↦ by
      rw [nonautFibre_prod trivial]
      exact hGenU τ (τ + s) (by omega) ⟨x, (hℬ_sub (mem_nonautFibre_iff.mp hx)).2, heq⟩⟩⟩
  refine ⟨isFibreNonempty_iff.mpr fun t ht ↦ ⟨hU_ne.some, by
      rw [nonautFibre_prod ht]; exact hU_ne.some_mem⟩,
    isFibreClosed_iff.mpr fun t ht ↦ by rw [nonautFibre_prod ht]; exact hU_cpct.isClosed, hBdd,
    isPosInvariant_iff.mpr fun t _ _ ⟨x, hx, heq⟩ ↦ heq ▸ by
      rw [nonautFibre_prod trivial] at hx ⊢; exact hMaps t hx, hAbs,
    isPullbackAsymptoticallyCompact_iff.mpr fun τ _ s _ a _ ha ↦
      let ⟨y, _, k, hk, hlim⟩ := hU_cpct.tendsto_subseq fun n ↦
        hGenU (τ - s n) τ (by omega) ⟨a n, ha n, rfl⟩
      ⟨y, k, hk, hlim⟩,
    isStronglyForwardAsymptoticallyCompactWith_iff.mpr ⟨Subset.rfl, hU_cpct, fun s τ _ _ _ _ ↦ by
      have h0 (n : ℕ) : Metric.hausdorffESemidist
          (genSol F (τ n + s n) (τ n) '' nonautFibre (Set.univ ×ˢ U) (τ n)) U = 0 := by
        rw [nonautFibre_prod trivial, Metric.hausdorffESemidist_eq_zero_iff_subset_closure]
        exact (hGenU (τ n) (τ n + s n) (by omega)).trans subset_closure
      simp only [h0, tendsto_const_nhds_iff]⟩⟩

/-- Right-hand side $F_t(x) = 1$ ($t < 0$), $F_t(x) = -x$ ($t \ge 0$). -/
def exOscRhs (t : ℤ) (x : ℝ) : ℝ := if t < 0 then 1 else -x

/-- Unfolding lemma for `exOscRhs`. -/
lemma exOscRhs_def : exOscRhs = fun t x ↦ if t < 0 then 1 else -x := by rfl

/-- Pointwise evaluation of `exOscRhs`. -/
@[simp] lemma exOscRhs_apply (t : ℤ) (x : ℝ) : exOscRhs t x = if t < 0 then 1 else -x := by rfl

private lemma exOscRhs_genSol_nonneg {τ : ℤ} (hτ : 0 ≤ τ) (s : ℕ) (x : ℝ) :
    genSol exOscRhs (τ + s) τ x = (-1 : ℝ) ^ s * x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show τ + ((s + 1 : ℕ) : ℤ) = (τ + s) + 1 by push_cast; ring,
      genSol_succ_of_le _ (by omega), ih, exOscRhs_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), pow_succ]; ring

private lemma exOscRhs_genSol_from_neg {σ t : ℤ} (hσ : σ < 0) (hle : σ < t) (x : ℝ) :
    genSol exOscRhs t σ x = if t ≤ 0 then 1 else (-1 : ℝ) ^ t.toNat := by
  have hneg {r : ℤ} (h1 : σ < r) (h2 : r ≤ 0) : genSol exOscRhs r σ x = 1 := by
    nth_rw 1 [show r = (r - 1) + 1 by omega]
    rw [genSol_succ_of_le _ (by omega), exOscRhs_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  by_cases ht0 : t ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]; exact hneg hle ht0
  · push Not at ht0; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht0)]
    conv_lhs => rw [show t = (0 : ℤ) + t.toNat by omega]
    rw [← genSol_process exOscRhs (by omega : σ ≤ 0) (by omega) x, hneg hσ le_rfl,
      exOscRhs_genSol_nonneg le_rfl t.toNat 1, mul_one]

/-- Counterexample on $X = \mathbb{R}$, $U = K = \{-1, 1\}$, $\mathcal{A} = \mathbb{Z} \times U$
where $\omega_{\mathcal{A}}^+ = \omega_{\mathcal{A}}^\star = U$ while $\mathcal{A}^\star$ neither
forward attracts $\mathcal{A}$ nor forms a forward attractor. -/
theorem thm418_cor419_oscillatory_counterexample :
    let U : Set ℝ := {-1, 1}; let 𝒜 : Set (ℤ × ℝ) := Set.univ ×ˢ U
    IsClosed U ∧ IsCompact U ∧ (∀ t : ℤ, ContinuousOn (exOscRhs t) U ∧ MapsTo (exOscRhs t) U U) ∧
      IsFibreNonempty Set.univ 𝒜 ∧ IsFibreClosed Set.univ 𝒜 ∧
      IsPosInvariant Set.univ exOscRhs 𝒜 ∧ IsForwardAbsorbing Set.univ U exOscRhs 𝒜 ∧
      IsPullbackAsymptoticallyCompact Set.univ (fun _ ↦ U) exOscRhs ∧
      IsStronglyForwardAsymptoticallyCompactWith Set.univ U exOscRhs 𝒜 U ∧
      (∀ ε : ℝ, 0 < ε → ∀ T : ℕ, 0 < T → ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ (Set.univ : Set ℤ),
        ∀ u₀ ∈ nonautFibre 𝒜 τ ∪ U, ∀ v₀ ∈ nonautFibre 𝒜 τ ∪ U, dist u₀ v₀ < δ → ∀ s ≤ T,
          dist (genSol exOscRhs (τ + s) τ u₀) (genSol exOscRhs (τ + s) τ v₀) < ε) ∧
      IsAsymptoticallyPosInvariant Set.univ exOscRhs (forwardOmegaPlus Set.univ exOscRhs 𝒜) ∧
      IsAsymptoticallyNegInvariant Set.univ exOscRhs (forwardOmegaPlus Set.univ exOscRhs 𝒜) ∧
      (∀ t : ℤ, pullbackCoreFibre exOscRhs 𝒜 t = if t ≤ 0 then {1} else {(-1 : ℝ) ^ t.toNat}) ∧
      forwardOmegaPlus Set.univ exOscRhs 𝒜 = U ∧ forwardStarOmega exOscRhs 𝒜 = U ∧
      ¬ ForwardAttractsNonaut Set.univ exOscRhs (pullbackCore Set.univ exOscRhs 𝒜) 𝒜 ∧
      ¬ IsForwardAttractor Set.univ U exOscRhs (pullbackCore Set.univ exOscRhs 𝒜) := by
  intro U 𝒜; have hU_cpct : IsCompact U := isCompact_singleton.union isCompact_singleton
  have hPowU (n : ℕ) : (-1 : ℝ) ^ n ∈ U := by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hMaps (t : ℤ) : MapsTo (exOscRhs t) U U := fun x hx ↦ by
    rw [exOscRhs_apply]; split_ifs; · exact Or.inr rfl
    rcases hx with rfl | rfl <;> [exact Or.inr (by norm_num); exact Or.inl rfl]
  have hCont (t : ℤ) : ContinuousOn (exOscRhs t) U := by
    rw [show exOscRhs t = fun x ↦ if t < 0 then 1 else -x from by ext; rfl]
    split_ifs <;> [exact continuousOn_const; exact continuous_neg.continuousOn]
  have hLipGen (τ : ℤ) (s : ℕ) (x y : ℝ) :
      dist (genSol exOscRhs (τ + s) τ x) (genSol exOscRhs (τ + s) τ y) ≤ dist x y := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show τ + ((s + 1 : ℕ) : ℤ) = (τ + s) + 1 by push_cast; ring,
        genSol_succ_of_le _ (by omega), genSol_succ_of_le _ (by omega)]
      refine le_trans ?_ ih; simp only [exOscRhs_apply]; split_ifs <;> [simp; simp [dist_neg_neg]]
  obtain ⟨h𝒜_ne, h𝒜_cl, h𝒜_bdd, hPos, hAbs, hPAC, hSFAC⟩ :=
    compact_univ_prod_props hU_cpct ⟨1, Or.inr rfl⟩ hMaps
  have hEqui : ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, 0 < T → ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ (Set.univ : Set ℤ),
      ∀ u₀ ∈ nonautFibre 𝒜 τ ∪ U, ∀ v₀ ∈ nonautFibre 𝒜 τ ∪ U, dist u₀ v₀ < δ → ∀ s ≤ T,
        dist (genSol exOscRhs (τ + s) τ u₀) (genSol exOscRhs (τ + s) τ v₀) < ε :=
    fun ε hε _ _ ↦ ⟨ε, hε, fun τ _ u₀ _ v₀ _ hd s _ ↦ (hLipGen τ s u₀ v₀).trans_lt hd⟩
  have hCore (t : ℤ) : pullbackCoreFibre exOscRhs 𝒜 t =
      if t ≤ 0 then {1} else {(-1 : ℝ) ^ t.toNat} := by
    rw [pullbackCoreFibre_def]; ext y
    simp only [show ∀ s : ℕ, nonautFibre 𝒜 (t - s) = U from fun _ ↦ nonautFibre_prod trivial,
      mem_iInter]; by_cases ht0 : t ≤ 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht0 h), mem_singleton_iff]
      refine ⟨fun hy ↦ ?_, fun hy s ↦ ?_⟩
      · rcases hy 1 with ⟨_, _, hxy⟩
        rwa [exOscRhs_genSol_from_neg (by omega) (by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd ht0 h), eq_comm] at hxy
      · subst hy; rcases s with _ | s
        · exact ⟨1, Or.inr rfl, by simp⟩
        · exact ⟨1, Or.inr rfl, by rw [exOscRhs_genSol_from_neg (by omega) (by omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd ht0 h)]⟩
    · push Not at ht0; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht0)),
        mem_singleton_iff]; refine ⟨fun hy ↦ ?_, fun hy s ↦ ?_⟩
      · rcases hy (t.toNat + 1) with ⟨_, _, hxy⟩
        rwa [exOscRhs_genSol_from_neg (by omega) (by omega),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht0)), eq_comm] at hxy
      · subst hy; by_cases hst : (s : ℤ) ≤ t
        · refine ⟨(-1 : ℝ) ^ (t - s).toNat, hPowU _, ?_⟩
          have h1 := exOscRhs_genSol_nonneg (τ := t - s) (by omega) s ((-1 : ℝ) ^ (t - s).toNat)
          rwa [show (t - (s : ℤ)) + (s : ℤ) = t by omega, ← pow_add,
            show s + (t - (s : ℤ)).toNat = t.toNat by omega] at h1
        · exact ⟨1, Or.inr rfl, by rw [exOscRhs_genSol_from_neg (by omega) (by omega),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht0))]⟩
  have hFAC := hSFAC.isForwardAsymptoticallyCompactWith
    isDiscreteInterval_univ isUnboundedAbove_univ hPos
  have hOm0 : forwardFibreLimitSet exOscRhs 𝒜 0 = U := by
    refine Subset.antisymm (forwardFibreLimitSet_subset hFAC (mem_univ 0))
      fun y hy ↦ mem_forwardFibreLimitSet_iff_seq.mpr ⟨fun n ↦ 2 * n, fun _ ↦ y,
        tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩,
        fun _ ↦ by rwa [nonautFibre_prod trivial], ?_⟩
    have heq (n : ℕ) : genSol exOscRhs ((0 : ℤ) + (2 * n : ℕ)) 0 y = y := by
      rw [exOscRhs_genSol_nonneg le_rfl (2 * n) y, pow_mul]; norm_num
    simp only [heq]; exact tendsto_const_nhds
  have hOmPlus : forwardOmegaPlus Set.univ exOscRhs 𝒜 = U :=
    Subset.antisymm (forwardOmegaPlus_subset hFAC)
      (hOm0 ▸ forwardFibreLimitSet_subset_forwardOmegaPlus exOscRhs 𝒜 (mem_univ 0))
  have hStarOm : forwardStarOmega exOscRhs 𝒜 = U := by
    refine Subset.antisymm ((forwardStarOmega_subset_U hU_cpct.isClosed hCont hMaps Subset.rfl
      h𝒜_ne hPos h𝒜_cl h𝒜_bdd hPAC hFAC).2) ?_
    rw [forwardStarOmega_eq_iInter_of_pac hU_cpct.isClosed hCont hMaps Subset.rfl h𝒜_ne hPos h𝒜_cl
      h𝒜_bdd hPAC]
    rintro y (rfl | rfl) <;> refine mem_iInter.mpr fun τ ↦ subset_closure (mem_iUnion.mpr ?_)
    · let k : ℕ := (max τ 0).toNat + 1; refine ⟨((2 * k + 1 : ℕ) - τ).toNat, ?_⟩
      rw [show τ + ((((2 * k + 1 : ℕ) - τ).toNat : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) by
        dsimp [k]; omega, hCore, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        Int.toNat_natCast, pow_add, pow_mul]; norm_num
    · let k : ℕ := (max τ 0).toNat + 1; refine ⟨((2 * k : ℕ) - τ).toNat, ?_⟩
      rw [show τ + ((((2 * k : ℕ) - τ).toNat : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) by dsimp [k]; omega,
        hCore, ite_eq_right_iff.mpr (fun h ↦ absurd h (by dsimp [k]; omega)),
        Int.toNat_natCast, pow_mul]; norm_num
  have hGenU (τ t : ℤ) (hle : τ ≤ t) : genSol exOscRhs t τ '' U ⊆ U := fun _ ⟨x, hx, heq⟩ ↦
    heq ▸ genSol_mem (U := fun _ ↦ U) isDiscreteInterval_univ (fun r _ ↦ hMaps r)
      trivial trivial hle hx
  have hAPI : IsAsymptoticallyPosInvariant Set.univ exOscRhs
      (forwardOmegaPlus Set.univ exOscRhs 𝒜) :=
    isAsymptoticallyPosInvariant_forwardOmegaPlus isUnboundedAbove_univ hFAC fun s τ _ _ ↦ by
      rw [hOmPlus]; have h0 (n : ℕ) : Metric.hausdorffESemidist
          (genSol exOscRhs (τ n + s n) (τ n) '' U) U = 0 :=
        Metric.hausdorffESemidist_eq_zero_iff_subset_closure.mpr
          ((hGenU _ _ (by omega)).trans subset_closure)
      simp only [h0, tendsto_const_nhds_iff]
  have hANI := isAsymptoticallyNegInvariant_forwardOmegaPlus isDiscreteInterval_univ
    isUnboundedAbove_univ hPos hSFAC hEqui
  have hNotAttr : ¬ ForwardAttractsNonaut Set.univ exOscRhs
      (pullbackCore Set.univ exOscRhs 𝒜) 𝒜 := fun hAtt ↦ by
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp
      ((forwardAttractsNonaut_iff.mp hAtt) 0 (mem_univ 0)) 1 zero_lt_one
    have h1 := hN (N + 1) (Nat.le_succ N)
    rw [nonautFibre_pullbackCore (mem_univ _), nonautFibre_prod (mem_univ 0),
      show (0 : ℤ) + ((N + 1 : ℕ) : ℤ) = ((N + 1 : ℕ) : ℤ) by simp, hCore,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Int.toNat_natCast] at h1
    have hneg_mem : -((-1 : ℝ) ^ (N + 1)) ∈ genSol exOscRhs ((N + 1 : ℕ) : ℤ) 0 '' U :=
      ⟨-1, Or.inl rfl, by simpa using exOscRhs_genSol_nonneg (τ := 0) le_rfl (N + 1) (-1)⟩
    have hge2 : (ENNReal.ofReal 2 : ℝ≥0∞) ≤ Metric.hausdorffESemidist
        (genSol exOscRhs ((N + 1 : ℕ) : ℤ) 0 '' U) {(-1 : ℝ) ^ (N + 1)} := by
      refine le_trans ?_ (Metric.infEDist_le_hausdorffESemidist hneg_mem)
      rw [Metric.infEDist_singleton, edist_dist, Real.dist_eq,
        show -((-1 : ℝ) ^ (N + 1)) - (-1 : ℝ) ^ (N + 1) = -(2 * (-1 : ℝ) ^ (N + 1)) by ring,
        abs_neg, abs_mul, abs_of_pos two_pos, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have hle1 : (ENNReal.ofReal 2 : ℝ≥0∞) ≤ ENNReal.ofReal 1 := by simpa using hge2.trans h1
    rw [ENNReal.ofReal_le_ofReal_iff zero_le_one] at hle1; norm_num at hle1
  exact ⟨hU_cpct.isClosed, hU_cpct, fun t ↦ ⟨hCont t, hMaps t⟩, h𝒜_ne, h𝒜_cl, hPos, hAbs, hPAC,
    hSFAC, hEqui, hAPI, hANI, hCore, hOmPlus, hStarOm, hNotAttr,
    fun hFA ↦ hNotAttr ((isForwardAttractor_iff.mp hFA).2.2.2.2 𝒜 Subset.rfl h𝒜_bdd)⟩

/-- Counterexample on $X = \mathbb{R}$, $U = K = [0, 1]$, and $\mathcal{A} = \mathbb{Z} \times U$
with $F_t(x) = 0$ ($t < 0$) and $F_t(x) = x$ ($t \ge 0$), where
$\omega_{\mathcal{A}}^\star = \{0\}$ while $a_n \in \mathcal{A}(\tau + s_n)$ yields limit
$1 \notin \omega_{\mathcal{A}}^\star$. -/
theorem forwardStarOmega_L1003_seq_counterexample :
    let U : Set ℝ := Set.Icc (0 : ℝ) 1; let 𝒜 : Set (ℤ × ℝ) := Set.univ ×ˢ U
    let F : ℤ → ℝ → ℝ := fun t x ↦ if t < 0 then 0 else x
    let s : ℕ → ℕ := fun n ↦ n; let a : ℕ → ℝ := fun _ ↦ 1
    IsClosed U ∧ (∀ t : ℤ, ContinuousOn (F t) U ∧ MapsTo (F t) U U) ∧
      IsFibreNonempty Set.univ 𝒜 ∧ IsPosInvariant Set.univ F 𝒜 ∧ IsFibreClosed Set.univ 𝒜 ∧
      IsBoundedNonaut Set.univ 𝒜 ∧ IsPullbackAsymptoticallyCompact Set.univ (fun _ ↦ U) F ∧
      IsStronglyForwardAsymptoticallyCompactWith Set.univ U F 𝒜 U ∧
      forwardStarOmega F 𝒜 = {0} ∧ Tendsto s atTop atTop ∧
      (∀ n : ℕ, a n ∈ nonautFibre 𝒜 ((0 : ℤ) + s n)) ∧
      Tendsto (fun n ↦ genSol F ((0 : ℤ) + s n) 0 (a n)) atTop (𝓝 (1 : ℝ)) ∧
      (1 : ℝ) ∉ forwardStarOmega F 𝒜 := by
  intro U 𝒜 F s a
  have hMaps (t : ℤ) : MapsTo (F t) U U := fun x hx ↦ by
    dsimp only [F]; split_ifs <;> [exact ⟨le_rfl, zero_le_one⟩; exact hx]
  have hCont (t : ℤ) : ContinuousOn (F t) U := by
    dsimp only [F]; split_ifs <;> [exact continuousOn_const; exact continuousOn_id]
  obtain ⟨h𝒜_ne, h𝒜_cl, h𝒜_bdd, hPos, _, hPAC, hSFAC⟩ :=
    compact_univ_prod_props isCompact_Icc ⟨0, le_rfl, zero_le_one⟩ hMaps
  have hGen0 (τ : ℤ) (k : ℕ) : genSol F (τ + k) τ 0 = 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [show τ + ((k + 1 : ℕ) : ℤ) = (τ + k) + 1 by push_cast; ring,
        genSol_succ_of_le F (by omega), ih]; simp [F]
  have hCore0 (t : ℤ) : pullbackCoreFibre F 𝒜 t = {0} := by
    rw [pullbackCoreFibre_def]; ext y; simp only [mem_iInter, mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy n ↦ ?_⟩
    · rcases hy (t.toNat + 1) with ⟨x, _, hxy⟩; let σ : ℤ := t - (t.toNat + 1 : ℕ)
      have h1 : genSol F (σ + 1) σ x = 0 := by
        rw [genSol_succ_of_le F le_rfl, genSol_self]; dsimp only [F]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [σ]; omega) h
      have h2 := genSol_process F (τ := σ) (s := σ + 1) (t := t) (by dsimp [σ]; omega)
        (by dsimp [σ]; omega) x
      rwa [← h2, h1, show t = (σ + 1) + (t - (σ + 1)).toNat by dsimp [σ]; omega, hGen0,
        eq_comm] at hxy
    · subst hy; exact ⟨0, by rw [nonautFibre_prod trivial]; exact ⟨le_rfl, zero_le_one⟩,
        by simpa [sub_add_cancel] using hGen0 (t - n) n⟩
  have hStar : forwardStarOmega F 𝒜 = {0} := by
    rw [forwardStarOmega_eq_iInter_of_pac isClosed_Icc hCont hMaps Subset.rfl h𝒜_ne hPos h𝒜_cl
      h𝒜_bdd hPAC]; dsimp only [𝒜, U] at hCore0
    simp_rw [hCore0, iUnion_const, closure_singleton, iInter_const]
  have hGen1 (n : ℕ) : genSol F ((0 : ℤ) + (n : ℤ)) 0 1 = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (0 : ℤ) + ((n + 1 : ℕ) : ℤ) = ((0 : ℤ) + n) + 1 by push_cast; ring,
        genSol_succ_of_le F (by omega), ih]; dsimp only [F]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  exact ⟨isClosed_Icc, fun t ↦ ⟨hCont t, hMaps t⟩, h𝒜_ne, hPos, h𝒜_cl, h𝒜_bdd, hPAC, hSFAC, hStar,
    tendsto_id, fun _ ↦ by rw [nonautFibre_prod trivial]; exact ⟨zero_le_one, le_rfl⟩,
    by dsimp only [s, a]; simp_rw [hGen1]; exact tendsto_const_nhds, by rw [hStar]; norm_num⟩

end Counterexample

end Papers.arxiv_2205_05556

end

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

public import Papers.arxiv_2205_05556.PullbackLimitSets

/-!
# Semilinear Pullback Absorbing Sets and Darbo-Contractive Pullback Attractors

Formalization of Proposition 3.2, Theorem 3.3, and Remark 3.4 (Section 3.2) of
`arXiv:2205.05556v1` under standard Lean axioms, re-exporting `PullbackLimitSets`.

## Main declarations

* `semilinear_pullbackDissipative`, `semilinear_uniformlyPullbackDissipative`,
  `semilinear_pullbackRadius_const`, `prop32_unbounded_counterexample`: semilinear pullback
  absorbing sets, constant-parameter radius formula, and unbounded-$R_\tau$ counterexample.
* `isPullbackAsymptoticallyCompact_of_additive`, `existsUnique_isPullbackAttractor_of_additive`,
  `existsUnique_isPullbackAttractor_of_additive_const`,
  `forall_tendsto_prod_darboConst_of_exists_pos`,
  `existsUnique_isPullbackAttractor_of_additive_pos`,
  `existsUnique_isPullbackAttractor_of_additive_pos_const`, `thm33_exists_T_counterexample`,
  `thm33_timeVarying_emptyEntire_counterexample`: Darbo-contractive pullback attractors on
  time-varying and constant domains, plus sharpness counterexamples.
* `pullbackLimitSet_periodic`, `pullbackCore_periodic`, `isPullbackAttractor_periodic`,
  `tendsto_prod_darboConst_of_periodic`: $\theta$-periodicity results.

## Source correspondence

* `ForwardPullbackDynamics.tex` (`arXiv:2205.05556v1`):
  Section 3.2, Proposition 3.2 (, L411–435) and Theorem 3.3 / Remark 3.4
  (, L437–460, L975).

## Formalization Notes

* Proposition 3.2: boundedness requires $\sup_{\tau \in \mathbb{I}} R_\tau <
  \infty$ (`prop32_unbounded_counterexample`).
* Theorem 3.3: single-time Darbo product decay requires positive factors
  (`thm33_exists_T_counterexample`), and time-varying domains $U_t$ require a bounded
  fibrewise-nonempty subset of $\mathcal{U}$ (`thm33_timeVarying_emptyEntire_counterexample`,
  automatic on constant nonempty $U_0$). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology
open scoped NNReal ENNReal

private lemma mem_U_of_sub' {X : Type*} {I : Set ℤ} {U : ℤ → Set X} {𝒜 : Set (ℤ × X)}
    (h : 𝒜 ⊆ extDomain I U) {t : ℤ} {x : X} (hx : x ∈ nonautFibre 𝒜 t) : x ∈ U t :=
  (mem_extDomain_iff.mp (h (mem_nonautFibre_iff.mp hx))).2

private lemma not_mem_ball_of_abs_add_lt {M x₀ y : ℝ} (hy0 : 0 ≤ y) (hgt : |x₀| + M < y)
    (hd : dist y x₀ < M) : False := by
  have h := abs_sub_abs_le_abs_sub y x₀
  rw [Real.dist_eq] at hd; rw [abs_of_nonneg hy0] at h; linarith

private lemma isCompletelyContinuousOn_const {Y : Type*} [PseudoMetricSpace Y] (c : Y)
    (D : Set Y) : IsCompletelyContinuousOn (fun _ ↦ c) D :=
  isCompletelyContinuousOn_iff.mpr ⟨continuousOn_const,
    HasDarboWith.lipschitzOnWith ((LipschitzWith.const c).lipschitzOnWith)⟩

private lemma prod_Ico_split {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℤ → ℝ) :
    ∏ s ∈ Finset.Ico a c, f s = (∏ s ∈ Finset.Ico a b, f s) * ∏ s ∈ Finset.Ico b c, f s := by
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) :=
    Finset.disjoint_left.mpr fun s h1 h2 ↦ by rw [Finset.mem_Ico] at h1 h2; omega
  rw [show Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c by
    ext s; simp only [Finset.mem_Ico, Finset.mem_union]; omega, Finset.prod_union hdisj]

/-! ### Semilinear pullback absorbing sets (Proposition 3.2) -/

section SemilinearAbsorbing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
private lemma norm_le_of_mem_ball' {x u : X} {M : ℝ} (h : u ∈ Metric.ball x M) :
    ‖u‖ ≤ M + ‖x‖ := by
  have hux : ‖u - x‖ < M := by simpa [dist_eq_norm] using h
  exact (by abel_nf : ‖u‖ = ‖(u - x) + x‖) ▸ (norm_add_le _ _).trans (add_le_add hux.le le_rfl)

omit [NormedSpace ℝ X] in
private lemma isBoundedNonaut_of_bddRadius {I : Set ℤ} {U : ℤ → Set X} {ρ : ℝ} {R : ℤ → ℝ}
    (hρ : 0 < ρ) (hRBdd : BddAbove (R '' I)) :
    IsBoundedNonaut I {p ∈ extDomain I U | ‖p.2‖ ≤ ρ + R p.1} := by
  rcases hRBdd with ⟨B, hB⟩
  exact isBoundedNonaut_iff.mpr ⟨ρ + max B 0 + 1, 0, by linarith [le_max_right B 0],
    fun t ht u hu ↦ by
      have hRt := (hB ⟨t, ht, rfl⟩).trans (le_max_left B 0)
      rw [Metric.mem_ball, dist_zero_right]
      exact (mem_nonautFibre_iff.mp hu).2.trans_lt (by linarith)⟩

/-- When $\sup_{\tau \in \mathbb{I}} R_\tau < \infty$, the set
$\{(\tau, u) \in \mathcal{U} : \|u\| \le \rho + R_\tau\}$ is pullback absorbing and the semilinear
difference equation is pullback dissipative. -/
theorem semilinear_pullbackDissipative {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {U : ℤ → Set X} {F : ℤ → X → X}
    (L : ℤ → X →L[ℝ] X) (N : ℤ → X → X)
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    (hSemilin : ∀ t ∈ stepSet I, ∀ u ∈ U t, F t u = L t u + N t u)
    {α a b : ℤ → ℝ} {K ρ : ℝ} (hρ : 0 < ρ) (hα : ∀ t, 0 ≤ α t) (hK : 1 ≤ K)
    (hLin : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖linTransition L t s‖ ≤ K * ∏ r ∈ Finset.Ico s t, α r)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hN : ∀ t ∈ stepSet I, ∀ u ∈ U t, ‖N t u‖ ≤ b t + a t * ‖u‖)
    (hProd : ∀ τ ∈ I, Tendsto (fun s : ℕ ↦ ∏ r ∈ Finset.Ico (τ - (s : ℤ)) τ, (α r + K * a r))
      atTop (𝓝 0))
    (hSum : ∀ τ ∈ I, Summable fun n : ℕ ↦
      b (τ - 1 - (n : ℤ)) * ∏ r ∈ Finset.Ico (τ - (n : ℤ)) τ, (α r + K * a r))
    (hRBdd : BddAbove (semilinearPullbackRadius α a b K '' I)) :
    let 𝒜 : Set (ℤ × X) :=
      {p ∈ extDomain I U | ‖p.2‖ ≤ ρ + semilinearPullbackRadius α a b K p.1}
    IsPullbackAbsorbing I U F 𝒜 ∧ IsPullbackDissipative I U F := by
  intro 𝒜
  have hpt := semilinear_pullback_absorbing_pointwise hI hbot L N hMaps hSemilin hρ hα hK hLin ha
    hb hN hProd hSum
  have hAbs : IsPullbackAbsorbing I U F 𝒜 :=
    isPullbackAbsorbing_iff.mpr ⟨hpt.1, isBoundedNonaut_of_bddRadius hρ hRBdd, hpt.2⟩
  exact ⟨hAbs, isPullbackDissipative_iff.mpr ⟨𝒜, hAbs⟩⟩

/-- Under bounded $R_\tau$ and uniform decay of $\sup_{\tau \in \mathbb{I}}
\prod_{r=\tau-s}^{\tau-1} (\alpha_r + K a_r)$, the semilinear difference equation admits a
uniformly pullback absorbing set and is uniformly pullback dissipative. -/
theorem semilinear_uniformlyPullbackDissipative {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {U : ℤ → Set X} {F : ℤ → X → X}
    (L : ℤ → X →L[ℝ] X) (N : ℤ → X → X)
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    (hSemilin : ∀ t ∈ stepSet I, ∀ u ∈ U t, F t u = L t u + N t u)
    {α a b : ℤ → ℝ} {K ρ : ℝ} (hρ : 0 < ρ) (hα : ∀ t, 0 ≤ α t) (hK : 1 ≤ K)
    (hLin : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖linTransition L t s‖ ≤ K * ∏ r ∈ Finset.Ico s t, α r)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hN : ∀ t ∈ stepSet I, ∀ u ∈ U t, ‖N t u‖ ≤ b t + a t * ‖u‖)
    (hBddProd : ∀ s : ℕ, BddAbove (range fun τ : I ↦
      ∏ r ∈ Finset.Ico (τ.1 - (s : ℤ)) τ.1, (α r + K * a r)))
    (hUnif : Tendsto (fun s : ℕ ↦ ⨆ τ : I, ∏ r ∈ Finset.Ico (τ.1 - (s : ℤ)) τ.1, (α r + K * a r))
      atTop (𝓝 0))
    (hSum : ∀ τ ∈ I, Summable fun n : ℕ ↦
      b (τ - 1 - (n : ℤ)) * ∏ r ∈ Finset.Ico (τ - (n : ℤ)) τ, (α r + K * a r))
    (hRBdd : BddAbove (semilinearPullbackRadius α a b K '' I)) :
    let 𝒜 : Set (ℤ × X) :=
      {p ∈ extDomain I U | ‖p.2‖ ≤ ρ + semilinearPullbackRadius α a b K p.1}
    IsUniformlyPullbackAbsorbing I U F 𝒜 ∧ IsUniformlyPullbackDissipative I U F := by
  intro 𝒜
  have hUnifAbs : IsUniformlyPullbackAbsorbing I U F 𝒜 := by
    rw [isUniformlyPullbackAbsorbing_iff]
    refine ⟨fun _ hp ↦ hp.1, isBoundedNonaut_of_bddRadius hρ hRBdd, fun ℬ hℬ_sub hℬ_bdd ↦ ?_⟩
    rcases isBoundedNonaut_iff.mp hℬ_bdd with ⟨M, x₀, _, hBall⟩
    let C : ℝ := M + ‖x₀‖
    have hKC : 0 ≤ K * C := mul_nonneg (zero_le_one.trans hK) (by positivity)
    have hlim : Tendsto (fun s : ℕ ↦ K * C *
        ⨆ τ : I, ∏ r ∈ Finset.Ico (τ.1 - (s : ℤ)) τ.1, (α r + K * a r)) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds.mul hUnif)
    rcases eventually_atTop.mp (hlim.eventually (Iic_mem_nhds hρ)) with ⟨S₀, hS₀⟩
    refine ⟨max S₀ 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun τ hτ s hs ↦ ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hsI : τ - (s : ℤ) ∈ I := hI.sub_nat_mem hbot hτ s
    have huU : u ∈ U (τ - (s : ℤ)) := mem_U_of_sub' hℬ_sub hu
    have hbound := norm_genSol_semilinear_le hI L N hMaps hSemilin hα hK hLin ha hN hsI hτ
      (by omega) huU
    have hunorm := norm_le_of_mem_ball' (hBall _ hsI hu)
    have hprod_nn : 0 ≤ ∏ r ∈ Finset.Ico (τ - (s : ℤ)) τ, (α r + K * a r) :=
      Finset.prod_nonneg fun r _ ↦ add_nonneg (hα r) (mul_nonneg (zero_le_one.trans hK) (ha r))
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    have hsup_le : K * ‖u‖ * ∏ r ∈ Finset.Ico (τ - (s : ℤ)) τ, (α r + K * a r) ≤ ρ :=
      (by gcongr : K * ‖u‖ * _ ≤ K * C * _).trans
        ((mul_le_mul_of_nonneg_left (le_ciSup (hBddProd s) ⟨τ, hτ⟩) hKC).trans
          (hS₀ s (le_trans (le_max_left _ _) hs)))
    exact mem_nonautFibre_iff.mpr ⟨mem_extDomain_iff.mpr ⟨hτ, genSol_mem hI hMaps hsI hτ
      (by omega) huU⟩, hbound.trans (add_le_add hsup_le
      (semilinear_sum_Ico_le_radius hα hK ha hb (hSum τ hτ) s))⟩
  exact ⟨hUnifAbs, isUniformlyPullbackDissipative_iff.mpr ⟨𝒜, hUnifAbs⟩⟩

/-- Constant-parameter simplification of the pullback radius series $R_\tau$. -/
theorem semilinear_pullbackRadius_const {α a b K : ℝ} (hα : 0 ≤ α) (hK : 1 ≤ K) (ha : 0 ≤ a)
    (hlt : α + K * a < 1) (τ : ℤ) :
    semilinearPullbackRadius (fun _ ↦ α) (fun _ ↦ a) (fun _ ↦ b) K τ =
      K * b / (1 - α - K * a) := by
  have hprod (n : ℕ) : ∏ _ ∈ Finset.Ico (τ - (n : ℤ)) τ, (α + K * a) = (α + K * a) ^ n := by
    rw [Finset.prod_const]; congr 1; simp [Int.card_Ico]
  rw [semilinearPullbackRadius_def]; simp_rw [hprod]
  rw [tsum_mul_left, tsum_geometric_of_lt_one
    (add_nonneg hα (mul_nonneg (zero_le_one.trans hK) ha)) hlt]
  ring_nf

/-- Counterexample showing that pointwise finiteness $R_\tau < \infty$ does not imply boundedness
or pullback dissipativity: on $\mathbb{R}$ with $b_t = \max(0, t + 1)$, one has
$R_\tau = \max(0, \tau) < \infty$ for all $\tau \in \mathbb{Z}$, yet the radius-bounded set
$\mathcal{A}$ is unbounded and the equation is not pullback dissipative. -/
theorem prop32_unbounded_counterexample :
    let F : ℤ → ℝ → ℝ := fun t _ ↦ max 0 ((t + 1 : ℤ) : ℝ)
    let 𝒜 : Set (ℤ × ℝ) :=
      {p ∈ extDomain Set.univ (fun _ ↦ Set.univ) |
        ‖p.2‖ ≤ 1 + semilinearPullbackRadius (fun _ ↦ 0) (fun _ ↦ 0)
          (fun t ↦ max 0 ((t + 1 : ℤ) : ℝ)) 1 p.1}
    (∀ τ : ℤ, semilinearPullbackRadius (fun _ ↦ 0) (fun _ ↦ 0)
        (fun t ↦ max 0 ((t + 1 : ℤ) : ℝ)) 1 τ = max 0 (τ : ℝ)) ∧
      (∀ τ : ℤ, Tendsto (fun s : ℕ ↦
        ∏ _ ∈ Finset.Ico (τ - (s : ℤ)) τ, ((0 : ℝ) + 1 * 0)) atTop (𝓝 0)) ∧
      (∀ τ : ℤ, Summable fun n : ℕ ↦
        max 0 ((τ - 1 - (n : ℤ) + 1 : ℤ) : ℝ) *
          ∏ _ ∈ Finset.Ico (τ - (n : ℤ)) τ, ((0 : ℝ) + 1 * 0)) ∧
      ¬ IsBoundedNonaut Set.univ 𝒜 ∧
      ¬ IsPullbackDissipative Set.univ (fun _ ↦ Set.univ) F := by
  intro F 𝒜
  have hterm (τ : ℤ) : ∀ n : ℕ, max (0 : ℝ) ((τ - 1 - (n : ℤ) + 1 : ℤ) : ℝ) *
      ∏ _ ∈ Finset.Ico (τ - (n : ℤ)) τ, ((0 : ℝ) + 1 * 0) = if n = 0 then max 0 (τ : ℝ) else 0
    | 0 => by simp
    | n + 1 => by
      rw [Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) (by ring), mul_zero]; simp
  have hR (τ : ℤ) : semilinearPullbackRadius (fun _ ↦ 0) (fun _ ↦ 0)
      (fun t ↦ max 0 ((t + 1 : ℤ) : ℝ)) 1 τ = max 0 (τ : ℝ) := by
    rw [semilinearPullbackRadius_def, one_mul]; simp_rw [hterm]; rw [tsum_ite_eq]
  have hProd (τ : ℤ) : Tendsto (fun s : ℕ ↦
      ∏ _ ∈ Finset.Ico (τ - (s : ℤ)) τ, ((0 : ℝ) + 1 * 0)) atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) fun s hs ↦
      Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) (by ring)
  have hSum (τ : ℤ) : Summable fun n : ℕ ↦ max (0 : ℝ) ((τ - 1 - (n : ℤ) + 1 : ℤ) : ℝ) *
      ∏ _ ∈ Finset.Ico (τ - (n : ℤ)) τ, ((0 : ℝ) + 1 * 0) := by
    simp_rw [hterm]
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
  have hUnbdd : ¬ IsBoundedNonaut Set.univ 𝒜 := fun hB ↦ by
    rcases isBoundedNonaut_iff.mp hB with ⟨M, x₀, _, hBall⟩
    obtain ⟨t, ht⟩ := exists_nat_gt (|x₀| + M)
    have hmem : (t : ℝ) ∈ nonautFibre 𝒜 (t : ℤ) := mem_nonautFibre_iff.mpr
      ⟨mem_extDomain_iff.mpr ⟨trivial, trivial⟩, by
        dsimp only; rw [hR (t : ℤ), Int.cast_natCast, max_eq_right (Nat.cast_nonneg t),
          Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg t)]; linarith⟩
    exact not_mem_ball_of_abs_add_lt (Nat.cast_nonneg t) ht (hBall (t : ℤ) trivial hmem)
  have hNotDiss : ¬ IsPullbackDissipative Set.univ (fun _ ↦ Set.univ) F := fun hD ↦ by
    rcases isPullbackDissipative_iff.mp hD with ⟨ℬ, hAbs⟩
    have hAbs' := isPullbackAbsorbing_iff.mp hAbs
    rcases isBoundedNonaut_iff.mp hAbs'.2.1 with ⟨M, x₀, _, hBall⟩
    let 𝒞 : Set (ℤ × ℝ) := Set.univ ×ˢ ({0} : Set ℝ)
    have h𝒞_bdd : IsBoundedNonaut Set.univ 𝒞 := isBoundedNonaut_iff.mpr ⟨1, 0, zero_lt_one,
      fun _ _ _ hx ↦ by simp [𝒞] at hx; simp [hx]⟩
    obtain ⟨t, ht⟩ := exists_nat_gt (|x₀| + M)
    rcases hAbs'.2.2 (t : ℤ) trivial 𝒞 (fun _ _ ↦ mem_extDomain_iff.mpr ⟨trivial, trivial⟩)
        h𝒞_bdd with ⟨S, hS_pos, hS⟩
    have hgen : genSol F (t : ℤ) ((t : ℤ) - S) 0 = (t : ℝ) := by
      nth_rw 1 [show (t : ℤ) = ((t : ℤ) - S + ((S - 1 : ℕ) : ℤ)) + 1 by omega]
      rw [genSol_succ_of_le F (by omega)]; dsimp only [F]
      rw [show ((t : ℤ) - S + ((S - 1 : ℕ) : ℤ) + 1 : ℤ) = (t : ℤ) by omega, Int.cast_natCast]
      exact max_eq_right (Nat.cast_nonneg t)
    exact not_mem_ball_of_abs_add_lt (Nat.cast_nonneg t) ht
      (hBall (t : ℤ) trivial (hS S le_rfl ⟨0, by simp [𝒞], hgen⟩))
  exact ⟨hR, hProd, hSum, hUnbdd, hNotDiss⟩

end SemilinearAbsorbing

/-! ### Darbo-contractive pullback attractors (Theorem 3.3 & Remark 3.4) -/

section PullbackTheorem33

variable {X : Type*} [NormedAddCommGroup X]

/-- Under uniform pullback dissipativity, an additive equation $F_t = G_t + K_t$ with $K_t$
completely continuous and $\prod_{s=-\infty}^{T-1} \mathrm{dar}(G_s) = 0$ for all
$T \in \mathbb{I}$ is pullback asymptotically compact. -/
theorem isPullbackAsymptoticallyCompact_of_additive [CompleteSpace X] {I : Set ℤ}
    (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I) {U : ℤ → Set X}
    {F G K : ℤ → X → X} (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    (hAdd : ∀ t ∈ stepSet I, ∀ u ∈ U t, F t u = G t u + K t u)
    (hG : ∀ t ∈ stepSet I, HasDarboCondition (G t) (U t))
    (hK : ∀ t ∈ stepSet I, IsCompletelyContinuousOn (K t) (U t))
    (hDiss : IsUniformlyPullbackDissipative I U F)
    (hProd : ∀ T ∈ I, Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T - (n : ℤ)) T,
      darboConst (G s) (U s)) atTop (𝓝 0)) :
    IsPullbackAsymptoticallyCompact I U F := by
  rcases isUniformlyPullbackDissipative_iff.mp hDiss with ⟨𝒜, hAbs⟩
  have hAbs' := isUniformlyPullbackAbsorbing_iff.mp hAbs
  rcases isBoundedNonaut_iff.mp hAbs'.2.1 with ⟨R₀, x₀, hR₀, hBall𝒜⟩
  rw [isPullbackAsymptoticallyCompact_iff]; intro τ hτ s hs a ha_bdd ha_U
  let ℬ : Set (ℤ × X) := {p : ℤ × X | p.1 ∈ I ∧ ∃ n : ℕ, p.1 = τ - s n ∧ p.2 = a n}
  have hℬ_sub : ℬ ⊆ extDomain I U := by
    rintro ⟨t, x⟩ ⟨ht, n, rfl, rfl⟩; exact mem_extDomain_iff.mpr ⟨ht, ha_U n⟩
  have hℬ_bdd : IsBoundedNonaut I ℬ := by
    rcases ha_bdd.subset_ball 0 with ⟨M, hM⟩
    exact isBoundedNonaut_iff.mpr ⟨max M 1, 0, by positivity, fun _ _ _ hx ↦ by
      rcases mem_nonautFibre_iff.mp hx with ⟨_, n, _, rfl⟩
      exact (Metric.ball_subset_ball (le_max_left M 1)) (hM (mem_range_self n))⟩
  rcases hAbs'.2.2 ℬ hℬ_sub hℬ_bdd with ⟨S₀, _, hS₀⟩
  let x : ℕ → X := fun n ↦ genSol F τ (τ - s n) (a n)
  have hekur_le (m : ℕ) : Metric.eKuratowskiMeasure (range x) ≤
      ENNReal.ofReal ((∏ r ∈ Finset.Ico (τ - (m : ℤ)) τ, darboConst (G r) (U r)) * (2 * R₀)) := by
    have hsplit : range x = (x '' {n | s n < m + S₀}) ∪ (x '' {n | m + S₀ ≤ s n}) := by
      ext z; simp only [mem_range, mem_union, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨n, hn⟩ ↦ (lt_or_ge (s n) (m + S₀)).imp (fun h ↦ ⟨n, h, hn⟩)
        (fun h ↦ ⟨n, h, hn⟩), by rintro (⟨n, _, rfl⟩ | ⟨n, _, rfl⟩) <;> exact ⟨n, rfl⟩⟩
    have hfin : (x '' {n : ℕ | s n < m + S₀}).Finite := by
      rcases (tendsto_atTop.mp hs (m + S₀)).exists_forall_of_atTop with ⟨N, hN⟩
      exact ((Set.finite_lt_nat N).subset fun n hn ↦
        lt_of_not_ge fun hle ↦ not_le_of_gt hn (hN n hle)).image x
    have hτm : τ - (m : ℤ) ∈ I := hI.sub_nat_mem hbot hτ m
    have hdarbo := hasDarboWith_genSol_additive hI hMaps hAdd hG hK hτm hτ (by omega)
    have htail_sub : x '' {n : ℕ | m + S₀ ≤ s n} ⊆
        genSol F τ (τ - m) '' nonautFibre 𝒜 (τ - m) := by
      rintro _ ⟨n, hn, rfl⟩
      have hms : m + S₀ ≤ s n := hn
      have hproc : x n = genSol F τ (τ - m)
          (genSol F (τ - m) ((τ - m) - ((s n - m : ℕ) : ℤ)) (a n)) := by
        dsimp only [x]; rw [genSol_process F (by omega) (by omega)]; congr 1; omega
      have ha_ℬ : a n ∈ nonautFibre ℬ ((τ - (m : ℤ)) - ((s n - m : ℕ) : ℤ)) :=
        mem_nonautFibre_iff.mpr ⟨by
          rw [show (τ - (m : ℤ)) - ((s n - m : ℕ) : ℤ) = τ - (s n : ℤ) by omega]
          exact hI.sub_nat_mem hbot hτ (s n), n, by omega, rfl⟩
      exact hproc ▸ ⟨_, hS₀ (τ - m) hτm (s n - m) (Nat.le_sub_of_add_le' hms) ⟨a n, ha_ℬ, rfl⟩,
        rfl⟩
    have h𝒜_bdd : IsBounded (nonautFibre 𝒜 (τ - m)) :=
      Metric.isBounded_ball.subset (hBall𝒜 (τ - m) hτm)
    have hdarbo' := (hasDarboWith_iff.mp hdarbo).2.2 (nonautFibre 𝒜 (τ - m))
      (fun _ hz ↦ mem_U_of_sub' hAbs'.1 hz) h𝒜_bdd
    have hball_kur : Metric.kuratowskiMeasure (nonautFibre 𝒜 (τ - m)) ≤ 2 * R₀ :=
      (Metric.kuratowskiMeasure_mono ((hBall𝒜 (τ - m) hτm).trans Metric.ball_subset_closedBall)
        Metric.isBounded_closedBall).trans (Metric.kuratowskiMeasure_closedBall_le hR₀.le)
    have hprod_nn : 0 ≤ ∏ r ∈ Finset.Ico (τ - (m : ℤ)) τ, darboConst (G r) (U r) :=
      Finset.prod_nonneg fun _ _ ↦ darboConst_nonneg _ _
    have himg_bdd : IsBounded (genSol F τ (τ - m) '' nonautFibre 𝒜 (τ - m)) :=
      (mapsBoundedOn_iff.mp (hasDarboWith_iff.mp hdarbo).1) _
        (fun _ hz ↦ mem_U_of_sub' hAbs'.1 hz) h𝒜_bdd
    rw [hsplit, Metric.eKuratowskiMeasure_union, hfin.eKuratowskiMeasure_eq_zero, zero_max]
    exact (Metric.eKuratowskiMeasure_mono htail_sub).trans
      ((Metric.ofReal_kuratowskiMeasure himg_bdd).symm.trans_le
        (ENNReal.ofReal_le_ofReal (hdarbo'.trans (mul_le_mul_of_nonneg_left hball_kur hprod_nn))))
  have hlim_rhs : Tendsto (fun m : ℕ ↦ ENNReal.ofReal
      ((∏ r ∈ Finset.Ico (τ - (m : ℤ)) τ, darboConst (G r) (U r)) * (2 * R₀))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (by simpa [zero_mul] using (hProd τ hτ).mul_const (2 * R₀))
  have hcpct : IsCompact (closure (range x)) :=
    Metric.eKuratowskiMeasure_eq_zero_iff_isCompact_closure.mp
      (le_antisymm (ge_of_tendsto' hlim_rhs hekur_le) zero_le)
  exact (hcpct.isSeqCompact fun n ↦ subset_closure (mem_range_self n)).elim
    fun y ⟨_, k, hk, hlim⟩ ↦ ⟨y, k, hk, hlim⟩

/-- An additive difference equation $F_t = G_t + K_t$ that is uniformly pullback dissipative and
satisfies $\prod_{s=-\infty}^{T-1} \mathrm{dar}(G_s) = 0$ for all $T \in \mathbb{I}$ admits a
unique bounded pullback attractor whenever $\mathcal{U}$ admits a bounded fibrewise-nonempty
subset. -/
theorem existsUnique_isPullbackAttractor_of_additive [CompleteSpace X] {I : Set ℤ}
    (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I) {U : ℤ → Set X}
    (hU_cl : ∀ t ∈ I, IsClosed (U t)) {F G K : ℤ → X → X}
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    (hAdd : ∀ t ∈ stepSet I, ∀ u ∈ U t, F t u = G t u + K t u)
    (hG_cont : ∀ t ∈ stepSet I, ContinuousOn (G t) (U t))
    (hG : ∀ t ∈ stepSet I, HasDarboCondition (G t) (U t))
    (hK : ∀ t ∈ stepSet I, IsCompletelyContinuousOn (K t) (U t))
    (hDiss : IsUniformlyPullbackDissipative I U F)
    (hNe : ∃ ℬ₀ ⊆ extDomain I U, IsBoundedNonaut I ℬ₀ ∧ IsFibreNonempty I ℬ₀)
    (hProd : ∀ T ∈ I, Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T - (n : ℤ)) T,
      darboConst (G s) (U s)) atTop (𝓝 0)) :
    ∃! 𝒜 : Set (ℤ × X), IsPullbackAttractor I U F 𝒜 ∧ IsBoundedNonaut I 𝒜 := by
  have hPAC := isPullbackAsymptoticallyCompact_of_additive hI hbot hMaps hAdd hG hK hDiss hProd
  have hCont : ∀ t ∈ stepSet I, ContinuousOn (F t) (U t) := fun t ht ↦
    ((hG_cont t ht).add (isCompletelyContinuousOn_iff.mp (hK t ht)).1).congr (hAdd t ht)
  rcases isUniformlyPullbackDissipative_iff.mp hDiss with ⟨𝒜, hAbs⟩
  have hAbs' := isUniformlyPullbackAbsorbing_iff.mp hAbs
  have h𝒜_ne : IsFibreNonempty I 𝒜 := by
    rcases hNe with ⟨ℬ₀, hℬ₀_sub, hℬ₀_bdd, hℬ₀_ne⟩
    rcases hAbs'.2.2 ℬ₀ hℬ₀_sub hℬ₀_bdd with ⟨S, _, hS⟩
    refine isFibreNonempty_iff.mpr fun τ hτ ↦ ?_
    rcases (isFibreNonempty_iff.mp hℬ₀_ne) (τ - S) (hI.sub_nat_mem hbot hτ S) with ⟨u, hu⟩
    exact ⟨genSol F τ (τ - S) u, hS τ hτ S le_rfl ⟨u, hu, rfl⟩⟩
  let 𝒜star := pullbackLimitSet I F 𝒜
  have hprops :=
    pullbackLimitSet_properties hI hbot hU_cl hCont hMaps hAbs'.1 hAbs'.2.1 h𝒜_ne hPAC
  have h𝒜star_bdd : IsBoundedNonaut I 𝒜star := by
    rcases isBoundedNonaut_iff.mp hAbs'.2.1 with ⟨R, x₀, hR, hBall⟩
    rcases hAbs'.2.2 𝒜 hAbs'.1 hAbs'.2.1 with ⟨S, _, hS⟩
    refine isBoundedNonaut_iff.mpr ⟨R + 1, x₀, by positivity, fun τ hτ y hy ↦ ?_⟩
    rw [nonautFibre_pullbackLimitSet hτ, pullbackLimitFibre_def, mem_iInter] at hy
    have hsub : ⋃ t ≥ S, genSol F τ (τ - (t : ℕ)) '' nonautFibre 𝒜 (τ - (t : ℕ)) ⊆
        Metric.closedBall x₀ R :=
      iUnion₂_subset fun t ht ↦ ((hS τ hτ t ht).trans (hBall τ hτ)).trans
        Metric.ball_subset_closedBall
    exact (Metric.closedBall_subset_ball (by linarith))
      (Metric.isClosed_closedBall.closure_subset_iff.mpr hsub (hy S))
  have hAtt : IsPullbackAttractor I U F 𝒜star :=
    isPullbackAttractor_iff.mpr ⟨hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1,
      fun ℬ hℬ_sub hℬ_bdd ↦ pullbackAttracts_of_absorbed hI hbot hprops.2.2.2.2 fun τ hτ ↦
        let ⟨S, hS0, hS⟩ := hAbs'.2.2 ℬ hℬ_sub hℬ_bdd; ⟨S, hS0, hS τ hτ⟩⟩
  exact ⟨𝒜star, ⟨hAtt, h𝒜star_bdd⟩, fun _ hℬ ↦ isPullbackAttractor_unique hI hbot hℬ.1 hℬ.2 hAtt
    h𝒜star_bdd⟩

/-- On a constant closed nonempty state set $U_0 \subseteq X$, a uniformly pullback dissipative
additive difference equation $F_t = G_t + K_t$ satisfying
$\prod_{s=-\infty}^{T-1} \mathrm{dar}(G_s) = 0$ for all $T \in \mathbb{I}$ admits a unique bounded
pullback attractor. -/
theorem existsUnique_isPullbackAttractor_of_additive_const [CompleteSpace X] {I : Set ℤ}
    (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I) {U₀ : Set X}
    (hU_cl : IsClosed U₀) (hU_ne : U₀.Nonempty) {F G K : ℤ → X → X}
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) U₀ U₀)
    (hAdd : ∀ t ∈ stepSet I, ∀ u ∈ U₀, F t u = G t u + K t u)
    (hG_cont : ∀ t ∈ stepSet I, ContinuousOn (G t) U₀)
    (hG : ∀ t ∈ stepSet I, HasDarboCondition (G t) U₀)
    (hK : ∀ t ∈ stepSet I, IsCompletelyContinuousOn (K t) U₀)
    (hDiss : IsUniformlyPullbackDissipative I (fun _ ↦ U₀) F)
    (hProd : ∀ T ∈ I, Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T - (n : ℤ)) T,
      darboConst (G s) U₀) atTop (𝓝 0)) :
    ∃! 𝒜 : Set (ℤ × X), IsPullbackAttractor I (fun _ ↦ U₀) F 𝒜 ∧ IsBoundedNonaut I 𝒜 := by
  refine existsUnique_isPullbackAttractor_of_additive hI hbot (fun _ _ ↦ hU_cl) hMaps hAdd
    hG_cont hG hK hDiss ⟨I ×ˢ {hU_ne.some}, ?_, ?_, ?_⟩ hProd
  · rintro ⟨t, x⟩ ⟨ht, hx⟩; dsimp only at ht hx
    rw [mem_singleton_iff.mp hx]; exact mem_extDomain_iff.mpr ⟨ht, hU_ne.some_mem⟩
  · exact isBoundedNonaut_iff.mpr ⟨1, hU_ne.some, zero_lt_one, fun t ht x hx ↦ by
      rw [nonautFibre_prod ht, mem_singleton_iff] at hx; simp [hx]⟩
  · exact isFibreNonempty_iff.mpr fun t ht ↦ ⟨hU_ne.some, by simp [nonautFibre_prod ht]⟩

/-- Propagation of the infinite Darbo product condition from a single time $T_0 \in \mathbb{I}$
to all $T \in \mathbb{I}$ when every single-step Darbo constant is strictly positive. -/
theorem forall_tendsto_prod_darboConst_of_exists_pos {I : Set ℤ} (hI : IsDiscreteInterval I)
    {U : ℤ → Set X} {G : ℤ → X → X}
    (hpos : ∀ s ∈ stepSet I, 0 < darboConst (G s) (U s)) {T₀ : ℤ} (hT₀ : T₀ ∈ I)
    (hlim : Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T₀ - (n : ℤ)) T₀,
      darboConst (G s) (U s)) atTop (𝓝 0)) :
    ∀ T ∈ I, Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T - (n : ℤ)) T,
      darboConst (G s) (U s)) atTop (𝓝 0) := by
  intro T hT; rcases le_or_gt T T₀ with hTT₀ | hT₀T
  · let m : ℕ := (T₀ - T).toNat
    let c : ℝ := ∏ s ∈ Finset.Ico T T₀, darboConst (G s) (U s)
    have hc_pos : 0 < c := Finset.prod_pos fun s hs ↦ by
      rw [Finset.mem_Ico] at hs; exact hpos s (hI.mem_stepSet_of_lt hT hT₀ hs.1 hs.2)
    have hlim' := (hlim.comp (tendsto_add_atTop_nat m)).div_const c
    simp only [zero_div] at hlim'
    refine hlim'.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show T₀ - ((n + m : ℕ) : ℤ) = T - (n : ℤ) by dsimp [m]; omega,
      prod_Ico_split (b := T) (by omega) hTT₀, mul_div_cancel_right₀ _ hc_pos.ne']
  · let m : ℕ := (T - T₀).toNat
    let c : ℝ := ∏ s ∈ Finset.Ico T₀ T, darboConst (G s) (U s)
    have hlim' : Tendsto (fun n : ℕ ↦
        (∏ s ∈ Finset.Ico (T₀ - ((n - m : ℕ) : ℤ)) T₀, darboConst (G s) (U s)) * c)
        atTop (𝓝 0) := by
      simpa [zero_mul] using (hlim.comp (tendsto_sub_atTop_nat m)).mul_const c
    refine hlim'.congr' (eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩)
    dsimp only; rw [show T - (n : ℤ) = T₀ - ((n - m : ℕ) : ℤ) by dsimp [m]; omega]
    exact (prod_Ico_split (b := T₀) (by dsimp [m]; omega) hT₀T.le _).symm

/-- When every single-step Darbo constant is strictly positive and $\mathcal{U}$ admits a bounded
fibrewise-nonempty subset, convergence of the Darbo product to $0$ at a single time
$T_0 \in \mathbb{I}$ suffices for existence and uniqueness of a bounded pullback attractor. -/
theorem existsUnique_isPullbackAttractor_of_additive_pos [CompleteSpace X] {I : Set ℤ}
    (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I) {U : ℤ → Set X}
    (hU_cl : ∀ t ∈ I, IsClosed (U t)) {F G K : ℤ → X → X}
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    (hAdd : ∀ t ∈ stepSet I, ∀ u ∈ U t, F t u = G t u + K t u)
    (hG_cont : ∀ t ∈ stepSet I, ContinuousOn (G t) (U t))
    (hG : ∀ t ∈ stepSet I, HasDarboCondition (G t) (U t))
    (hG_pos : ∀ s ∈ stepSet I, 0 < darboConst (G s) (U s))
    (hK : ∀ t ∈ stepSet I, IsCompletelyContinuousOn (K t) (U t))
    (hDiss : IsUniformlyPullbackDissipative I U F)
    (hNe : ∃ ℬ₀ ⊆ extDomain I U, IsBoundedNonaut I ℬ₀ ∧ IsFibreNonempty I ℬ₀)
    {T₀ : ℤ} (hT₀ : T₀ ∈ I)
    (hProd : Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T₀ - (n : ℤ)) T₀,
      darboConst (G s) (U s)) atTop (𝓝 0)) :
    ∃! 𝒜 : Set (ℤ × X), IsPullbackAttractor I U F 𝒜 ∧ IsBoundedNonaut I 𝒜 :=
  existsUnique_isPullbackAttractor_of_additive hI hbot hU_cl hMaps hAdd hG_cont hG hK hDiss hNe
    (forall_tendsto_prod_darboConst_of_exists_pos hI hG_pos hT₀ hProd)

/-- On a constant closed nonempty state set $U_0 \subseteq X$ with strictly positive single-step
Darbo constants, convergence of the Darbo product to $0$ at a single time $T_0 \in \mathbb{I}$
yields a unique bounded pullback attractor. -/
theorem existsUnique_isPullbackAttractor_of_additive_pos_const [CompleteSpace X] {I : Set ℤ}
    (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I) {U₀ : Set X}
    (hU_cl : IsClosed U₀) (hU_ne : U₀.Nonempty) {F G K : ℤ → X → X}
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) U₀ U₀)
    (hAdd : ∀ t ∈ stepSet I, ∀ u ∈ U₀, F t u = G t u + K t u)
    (hG_cont : ∀ t ∈ stepSet I, ContinuousOn (G t) U₀)
    (hG : ∀ t ∈ stepSet I, HasDarboCondition (G t) U₀)
    (hG_pos : ∀ s ∈ stepSet I, 0 < darboConst (G s) U₀)
    (hK : ∀ t ∈ stepSet I, IsCompletelyContinuousOn (K t) U₀)
    (hDiss : IsUniformlyPullbackDissipative I (fun _ ↦ U₀) F)
    {T₀ : ℤ} (hT₀ : T₀ ∈ I)
    (hProd : Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T₀ - (n : ℤ)) T₀,
      darboConst (G s) U₀) atTop (𝓝 0)) :
    ∃! 𝒜 : Set (ℤ × X), IsPullbackAttractor I (fun _ ↦ U₀) F 𝒜 ∧ IsBoundedNonaut I 𝒜 :=
  existsUnique_isPullbackAttractor_of_additive_const hI hbot hU_cl hU_ne hMaps hAdd hG_cont hG hK
    hDiss (forall_tendsto_prod_darboConst_of_exists_pos (U := fun _ ↦ U₀) hI hG_pos hT₀ hProd)

/-- Counterexample showing that Darbo product decay at a single time $T \in \mathbb{I}$ does not
suffice without positivity of the single-step factors: on $\ell^\infty(\mathbb{N}, \mathbb{R})$
with $U_t = \bar B_1(0)$, $G_t = \mathrm{id}$ for $t < 0$, and $G_t = 0$ for $t \ge 0$, the Darbo
product vanishes at $T = 1$ and the system is uniformly pullback dissipative, yet no pullback
attractor exists. -/
theorem thm33_exists_T_counterexample :
    let X := lp (fun _ : ℕ ↦ ℝ) ⊤
    let U : ℤ → Set X := fun _ ↦ Metric.closedBall 0 1
    let G : ℤ → X → X := fun t u ↦ if t < 0 then u else 0
    let K : ℤ → X → X := fun _ _ ↦ 0
    let F : ℤ → X → X := fun t u ↦ G t u + K t u
    (∀ t : ℤ, MapsTo (F t) (U t) (U (t + 1))) ∧
      (∀ t : ℤ, ContinuousOn (G t) (U t)) ∧
      (∀ t : ℤ, HasDarboCondition (G t) (U t)) ∧
      (∀ t : ℤ, IsCompletelyContinuousOn (K t) (U t)) ∧
      IsUniformlyPullbackDissipative Set.univ U F ∧
      (∃ T ∈ (Set.univ : Set ℤ), Tendsto (fun n : ℕ ↦
        ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, darboConst (G s) (U s)) atTop (𝓝 0)) ∧
      ¬ ∃ 𝒜 : Set (ℤ × X), IsPullbackAttractor Set.univ U F 𝒜 := by
  intro X U G K F
  have hMaps : ∀ t : ℤ, MapsTo (F t) (U t) (U (t + 1)) := fun t u hu ↦ by
    dsimp only [F, G, K, U] at hu ⊢; rw [add_zero]; split_ifs <;> simp [hu]
  have hG_cont : ∀ t : ℤ, ContinuousOn (G t) (U t) := fun t ↦ by
    by_cases ht : t < 0
    · exact (show G t = id by ext u; simp [G, ht]) ▸ continuousOn_id
    · exact (show G t = fun _ ↦ (0 : X) by ext u; simp [G, ht]) ▸ continuousOn_const
  have hG_dar : ∀ t : ℤ, HasDarboCondition (G t) (U t) := fun t ↦ by
    rw [hasDarboCondition_iff]; by_cases ht : t < 0
    · exact ⟨1, (show G t = id by ext u; simp [G, ht]) ▸ hasDarboWith_id (U t)⟩
    · exact ⟨0, (show G t = fun _ ↦ (0 : X) by ext u; simp [G, ht]) ▸
        (isCompletelyContinuousOn_iff.mp (isCompletelyContinuousOn_const 0 (U t))).2⟩
  let ℬ : Set (ℤ × X) := Set.univ ×ˢ Metric.closedBall 0 1
  have hℬ_sub : ℬ ⊆ extDomain Set.univ U := fun ⟨_, _⟩ hx ↦ mem_extDomain_iff.mpr ⟨trivial, hx.2⟩
  have hℬ_bdd : IsBoundedNonaut Set.univ ℬ := isBoundedNonaut_iff.mpr ⟨2, 0, two_pos,
    fun _ _ _ hx ↦ Metric.closedBall_subset_ball one_lt_two (by simpa [ℬ] using hx)⟩
  have hDiss : IsUniformlyPullbackDissipative Set.univ U F :=
    isUniformlyPullbackDissipative_iff.mpr ⟨ℬ, isUniformlyPullbackAbsorbing_iff.mpr ⟨hℬ_sub,
      hℬ_bdd, fun 𝒞 h𝒞_sub _ ↦ ⟨1, one_pos, fun τ _ s _ _ ⟨u, hu, hxu⟩ ↦ hxu ▸
        mem_nonautFibre_iff.mpr ⟨trivial, genSol_mem isDiscreteInterval_univ
          (fun t _ ↦ hMaps t) trivial trivial (by omega) (mem_U_of_sub' h𝒞_sub hu)⟩⟩⟩⟩
  have hT1 : ∃ T ∈ (Set.univ : Set ℤ), Tendsto (fun n : ℕ ↦
      ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, darboConst (G s) (U s)) atTop (𝓝 0) :=
    ⟨1, trivial, tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
      have hG0 : G 0 = fun _ ↦ (0 : X) := by ext u; simp [G]
      exact Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (hG0 ▸ (isCompletelyContinuousOn_const (0 : X) (U 0)).darboConst_eq_zero)⟩
  have hNo : ¬ ∃ 𝒜 : Set (ℤ × X), IsPullbackAttractor Set.univ U F 𝒜 := fun ⟨𝒜, h𝒜⟩ ↦ by
    have h𝒜' := isPullbackAttractor_iff.mp h𝒜
    have hgen_id (u : X) (s : ℕ) : genSol F 0 (-(s : ℤ)) u = u := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [← genSol_process F (τ := -((s + 1 : ℕ) : ℤ)) (s := -(s : ℤ)) (t := 0)
          (by omega) (by omega)]
        have h1 : genSol F (-(s : ℤ)) (-((s + 1 : ℕ) : ℤ)) u = u := by
          nth_rw 1 [show (-(s : ℤ)) = (-((s + 1 : ℕ) : ℤ)) + 1 by omega]
          rw [genSol_succ_of_le F le_rfl, genSol_self]
          dsimp only [F, G, K]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, add_zero]
        rw [h1, ih]
    have hconst : Tendsto (fun _ : ℕ ↦ Metric.hausdorffESemidist
        (Metric.closedBall (0 : X) 1) (nonautFibre 𝒜 0)) atTop (𝓝 0) :=
      ((pullbackAttracts_iff.mp (h𝒜'.2.2.2.2 ℬ hℬ_sub hℬ_bdd)) 0 trivial).congr fun s ↦ by
        congr 1; ext y; simp only [mem_image, mem_nonautFibre_iff, ℬ, mem_prod, mem_univ,
          true_and, zero_sub, hgen_id _ s, exists_eq_right]
    have he0 : Metric.hausdorffESemidist (Metric.closedBall (0 : X) 1) (nonautFibre 𝒜 0) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hconst
    have hcpct := (isFibreCompact_iff.mp h𝒜'.2.2.1) 0 trivial
    have hle := Metric.kuratowskiMeasure_mono
      (hcpct.isClosed.hausdorffESemidist_eq_zero_iff.mp he0) hcpct.isBounded
    rw [Metric.kuratowskiMeasure_closedBall_lp_top zero_le_one,
      (Metric.kuratowskiMeasure_eq_zero_iff_of_isBounded hcpct.isBounded).mpr
        hcpct.totallyBounded] at hle
    linarith
  exact ⟨hMaps, hG_cont, hG_dar, fun t ↦ isCompletelyContinuousOn_const 0 (U t), hDiss, hT1, hNo⟩

/-- Counterexample showing that time-varying closed nonempty domains $U_t \subseteq X$ require a
bounded fibrewise-nonempty subset of $\mathcal{U}$: on $\mathbb{R}$ with
$U_t = \{\max(0, -t)\}$, $G_t = 0$, and $K_t = \max(0, -(t + 1))$, the system is uniformly
pullback dissipative and all Darbo products vanish, yet no bounded pullback attractor exists. -/
theorem thm33_timeVarying_emptyEntire_counterexample :
    let U : ℤ → Set ℝ := fun t ↦ {max (0 : ℝ) (-t)}
    let G : ℤ → ℝ → ℝ := fun _ _ ↦ 0
    let K : ℤ → ℝ → ℝ := fun t _ ↦ max (0 : ℝ) (-((t + 1 : ℤ) : ℝ))
    let F : ℤ → ℝ → ℝ := fun t u ↦ G t u + K t u
    (∀ t : ℤ, (U t).Nonempty ∧ IsClosed (U t)) ∧
      (∀ t : ℤ, MapsTo (F t) (U t) (U (t + 1))) ∧
      (∀ t : ℤ, ContinuousOn (G t) (U t)) ∧
      (∀ t : ℤ, HasDarboCondition (G t) (U t)) ∧
      (∀ t : ℤ, IsCompletelyContinuousOn (K t) (U t)) ∧
      IsUniformlyPullbackDissipative Set.univ U F ∧
      (∀ T ∈ (Set.univ : Set ℤ), Tendsto (fun n : ℕ ↦
        ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, darboConst (G s) (U s)) atTop (𝓝 0)) ∧
      ¬ ∃ 𝒜star : Set (ℤ × ℝ),
        IsPullbackAttractor Set.univ U F 𝒜star ∧ IsBoundedNonaut Set.univ 𝒜star := by
  intro U G K F
  have hMaps : ∀ t : ℤ, MapsTo (F t) (U t) (U (t + 1)) := fun t u _ ↦ by simp [F, G, K, U]
  have hG_cc : ∀ t : ℤ, IsCompletelyContinuousOn (G t) (U t) := fun t ↦
    isCompletelyContinuousOn_const 0 (U t)
  have hDiss : IsUniformlyPullbackDissipative Set.univ U F := by
    let 𝒜 : Set (ℤ × ℝ) := {p : ℤ × ℝ | 0 ≤ p.1 ∧ p.2 = 0}
    refine isUniformlyPullbackDissipative_iff.mpr ⟨𝒜, isUniformlyPullbackAbsorbing_iff.mpr
      ⟨fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ mem_extDomain_iff.mpr ⟨trivial, by
        dsimp only at ht hx; subst hx; simp [U, ht]⟩,
      isBoundedNonaut_iff.mpr ⟨1, 0, zero_lt_one, fun _ _ _ hx ↦ by
        rcases mem_nonautFibre_iff.mp hx with ⟨_, rfl⟩; simp⟩,
      fun ℬ hℬ_sub hℬ_bdd ↦ ?_⟩⟩
    rcases isBoundedNonaut_iff.mp hℬ_bdd with ⟨M, x₀, hM, hBall⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (|x₀| + M)
    refine ⟨N + 1, Nat.succ_pos N, fun τ _ s hs ↦ ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    by_cases hτ : 0 ≤ τ
    · have hval : genSol F τ (τ - s) u = 0 := by
        nth_rw 1 [show τ = (τ - 1) + 1 by omega]
        rw [genSol_succ_of_le F (by omega)]; simp [F, G, K, hτ]
      exact mem_nonautFibre_iff.mpr ⟨hτ, hval⟩
    · have huU : u = (s : ℝ) - τ := by
        have hm := mem_singleton_iff.mp (mem_U_of_sub' hℬ_sub hu)
        have hpos : (0 : ℝ) ≤ (s : ℝ) - τ :=
          sub_nonneg.mpr (by exact_mod_cast (by omega : τ ≤ (s : ℤ)))
        simpa [U, max_eq_right hpos] using hm
      have hgt : |x₀| + M < u := by
        have hNs : (N : ℝ) ≤ s := Nat.cast_le.mpr (by omega)
        have hτ0 : (τ : ℝ) < 0 := Int.cast_lt_zero.mpr (by omega)
        linarith
      exact False.elim (not_mem_ball_of_abs_add_lt (by linarith [abs_nonneg x₀]) hgt
        (hBall _ trivial hu))
  have hProd : ∀ T ∈ (Set.univ : Set ℤ), Tendsto (fun n : ℕ ↦
      ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, darboConst (G s) (U s)) atTop (𝓝 0) := fun T _ ↦
    tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦
      Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) (hG_cc _).darboConst_eq_zero
  have hNo : ¬ ∃ 𝒜star : Set (ℤ × ℝ),
      IsPullbackAttractor Set.univ U F 𝒜star ∧ IsBoundedNonaut Set.univ 𝒜star := by
    rintro ⟨𝒜star, hAtt, hBdd⟩
    rcases (isFibreNonempty_iff.mp (isPullbackAttractor_iff.mp hAtt).2.1) 0 trivial with ⟨u₀, hu₀⟩
    have hmem := (isPullbackAttractor_eq_bounded_entire_solutions isDiscreteInterval_univ
      isUnboundedBelow_univ hAtt hBdd).subset (mem_nonautFibre_iff.mp hu₀)
    rcases hmem with ⟨_, φ, hφ_ent, hφ_bdd, _⟩
    rcases hφ_bdd.subset_ball 0 with ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hφn : φ (-(n : ℤ)) = (n : ℝ) := by
      simpa [U, max_eq_right (Nat.cast_nonneg n)] using
        mem_singleton_iff.mp ((isEntireSolution_iff.mp hφ_ent).1 (-(n : ℤ)) trivial)
    have hball : (n : ℝ) ∈ Metric.ball (0 : ℝ) M := hM ⟨-(n : ℤ), trivial, hφn⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)] at hball
    linarith
  exact ⟨fun _ ↦ ⟨singleton_nonempty _, isClosed_singleton⟩, hMaps,
    fun t ↦ (isCompletelyContinuousOn_iff.mp (hG_cc t)).1,
    fun t ↦ hasDarboCondition_iff.mpr ⟨0, (isCompletelyContinuousOn_iff.mp (hG_cc t)).2⟩,
    fun t ↦ isCompletelyContinuousOn_const _ (U t), hDiss, hProd, hNo⟩

omit [NormedAddCommGroup X] in
private lemma image_genSol_periodic_shift {θ : ℕ} {U : ℤ → Set X} {F : ℤ → X → X}
    (hper : IsPeriodicSystem θ U F) {𝒜₁ 𝒜₂ : Set (ℤ × X)}
    (hfib : ∀ s : ℤ, nonautFibre 𝒜₁ (s + θ) = nonautFibre 𝒜₂ s) (t : ℤ) (r : ℕ) :
    genSol F (t + θ) (t + θ - r) '' nonautFibre 𝒜₁ (t + θ - r) =
      genSol F t (t - r) '' nonautFibre 𝒜₂ (t - r) := by
  have hper_eq := fun x ↦ genSol_periodic hper (τ := t - (r : ℤ)) (t := t) (by omega) x
  ext y; simp only [mem_image, show t + θ - (r : ℤ) = t - (r : ℤ) + θ by ring, hfib (t - r)]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (hper_eq x).symm.trans hxy⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (hper_eq x).trans hxy⟩⟩

/-- For a $\theta$-periodic difference equation and a $\theta$-periodic set $\mathcal{A}$ on
$\mathbb{Z}$, `pullbackLimitSet Set.univ F 𝒜` is $\theta$-periodic. -/
theorem pullbackLimitSet_periodic {θ : ℕ} {U : ℤ → Set X} {F : ℤ → X → X}
    (hper : IsPeriodicSystem θ U F) {𝒜 : Set (ℤ × X)}
    (h𝒜_per : IsPeriodicNonaut Set.univ θ 𝒜) :
    IsPeriodicNonaut Set.univ θ (pullbackLimitSet Set.univ F 𝒜) := by
  rw [isPeriodicNonaut_iff]; intro t _ _
  rw [nonautFibre_pullbackLimitSet trivial, nonautFibre_pullbackLimitSet trivial,
    pullbackLimitFibre_def, pullbackLimitFibre_def]
  exact iInter_congr fun s ↦ congrArg closure (iUnion₂_congr fun r _ ↦
    (image_genSol_periodic_shift hper
      (fun u ↦ ((isPeriodicNonaut_iff.mp h𝒜_per) u trivial trivial).symm) t r).symm)

omit [NormedAddCommGroup X] in
/-- For a $\theta$-periodic difference equation and a $\theta$-periodic set $\mathcal{A}$ on
$\mathbb{Z}$, `pullbackCore Set.univ F 𝒜` is $\theta$-periodic. -/
theorem pullbackCore_periodic {θ : ℕ} {U : ℤ → Set X} {F : ℤ → X → X}
    (hper : IsPeriodicSystem θ U F) {𝒜 : Set (ℤ × X)}
    (h𝒜_per : IsPeriodicNonaut Set.univ θ 𝒜) :
    IsPeriodicNonaut Set.univ θ (pullbackCore Set.univ F 𝒜) := by
  rw [isPeriodicNonaut_iff]; intro t _ _
  rw [nonautFibre_pullbackCore trivial, nonautFibre_pullbackCore trivial,
    pullbackCoreFibre_def, pullbackCoreFibre_def]
  exact iInter_congr fun s ↦ (image_genSol_periodic_shift hper
    (fun u ↦ ((isPeriodicNonaut_iff.mp h𝒜_per) u trivial trivial).symm) t s).symm

/-- Every bounded pullback attractor of a $\theta$-periodic difference equation on $\mathbb{Z}$
is $\theta$-periodic. -/
theorem isPullbackAttractor_periodic {θ : ℕ} {U : ℤ → Set X} {F : ℤ → X → X}
    (hper : IsPeriodicSystem θ U F) {𝒜 : Set (ℤ × X)}
    (h𝒜 : IsPullbackAttractor Set.univ U F 𝒜) (hB : IsBoundedNonaut Set.univ 𝒜) :
    IsPeriodicNonaut Set.univ θ 𝒜 := by
  have hper' := isPeriodicSystem_iff.mp hper
  have h𝒜' := isPullbackAttractor_iff.mp h𝒜
  let 𝒜shift : Set (ℤ × X) := {p : ℤ × X | (p.1 + θ, p.2) ∈ 𝒜}
  have hfib_shift (t : ℤ) : nonautFibre 𝒜shift t = nonautFibre 𝒜 (t + θ) := by
    ext x; simp [𝒜shift, mem_nonautFibre_iff]
  have hshift_sub : 𝒜shift ⊆ extDomain Set.univ U := fun ⟨t, _⟩ hx ↦
    mem_extDomain_iff.mpr ⟨trivial, (hper'.2.1 t) ▸ (mem_extDomain_iff.mp (h𝒜'.1 hx)).2⟩
  have hshift_ne : IsFibreNonempty Set.univ 𝒜shift := isFibreNonempty_iff.mpr fun t _ ↦
    (hfib_shift t).symm ▸ (isFibreNonempty_iff.mp h𝒜'.2.1) (t + θ) trivial
  have hshift_cpct : IsFibreCompact Set.univ 𝒜shift := isFibreCompact_iff.mpr fun t _ ↦
    (hfib_shift t).symm ▸ (isFibreCompact_iff.mp h𝒜'.2.2.1) (t + θ) trivial
  have hshift_inv : IsInvariant Set.univ F 𝒜shift := isInvariant_iff.mpr fun t _ ↦ by
    rw [hfib_shift t, hfib_shift (t + 1), ← hper'.2.2 t,
      show t + 1 + (θ : ℤ) = t + (θ : ℤ) + 1 by ring]
    exact (isInvariant_iff.mp h𝒜'.2.2.2.1) (t + θ) (mem_stepSet_iff.mpr ⟨trivial, trivial⟩)
  have hshift_bdd : IsBoundedNonaut Set.univ 𝒜shift := by
    rcases isBoundedNonaut_iff.mp hB with ⟨R, x₀, hR, hBall⟩
    exact isBoundedNonaut_iff.mpr
      ⟨R, x₀, hR, fun t _ ↦ (hfib_shift t).symm ▸ hBall (t + θ) trivial⟩
  have hshift_attr : ∀ ℬ ⊆ extDomain Set.univ U, IsBoundedNonaut Set.univ ℬ →
      PullbackAttracts Set.univ F 𝒜shift ℬ := fun ℬ hℬ_sub hℬ_bdd ↦ by
    let ℬshift : Set (ℤ × X) := {p : ℤ × X | (p.1 - θ, p.2) ∈ ℬ}
    have hℬshift_sub : ℬshift ⊆ extDomain Set.univ U := fun ⟨t, _⟩ hx ↦ by
      have hUt : U (t - θ) = U t := by simpa using (hper'.2.1 (t - θ)).symm
      exact mem_extDomain_iff.mpr ⟨trivial, hUt ▸ (mem_extDomain_iff.mp (hℬ_sub hx)).2⟩
    have hℬshift_bdd : IsBoundedNonaut Set.univ ℬshift := by
      rcases isBoundedNonaut_iff.mp hℬ_bdd with ⟨R, x₀, hR, hBall⟩
      refine isBoundedNonaut_iff.mpr ⟨R, x₀, hR, fun t _ x hx ↦ ?_⟩
      have hx' : (t - θ, x) ∈ ℬ := by simpa [ℬshift] using mem_nonautFibre_iff.mp hx
      exact hBall (t - θ) trivial (mem_nonautFibre_iff.mpr hx')
    rw [pullbackAttracts_iff]; intro τ _
    refine ((pullbackAttracts_iff.mp (h𝒜'.2.2.2.2 ℬshift hℬshift_sub hℬshift_bdd))
      (τ + θ) trivial).congr fun s ↦ ?_
    rw [image_genSol_periodic_shift (𝒜₂ := ℬ) hper
      (fun u ↦ by ext x; simp [ℬshift, mem_nonautFibre_iff]) τ s, hfib_shift τ]
  have heq := isPullbackAttractor_unique isDiscreteInterval_univ isUnboundedBelow_univ h𝒜 hB
    (isPullbackAttractor_iff.mpr ⟨hshift_sub, hshift_ne, hshift_cpct, hshift_inv, hshift_attr⟩)
    hshift_bdd
  exact isPeriodicNonaut_iff.mpr fun t _ _ ↦
    (congrArg (fun S ↦ nonautFibre S t) heq).trans (hfib_shift t)

/-- For $\theta$-periodic $G$ and $U$ on $\mathbb{Z}$, $\prod_{s=0}^{\theta-1}
\mathrm{dar}(G_s) < 1$ implies $\lim_{n \to \infty} \prod_{s=T-n}^{T-1} \mathrm{dar}(G_s) = 0$
for all $T \in \mathbb{Z}$. -/
theorem tendsto_prod_darboConst_of_periodic {θ : ℕ} (hθ : 0 < θ) {U : ℤ → Set X}
    {G : ℤ → X → X} (hU : ∀ t : ℤ, U (t + θ) = U t) (hG : ∀ t : ℤ, G (t + θ) = G t)
    (hlt : ∏ s ∈ Finset.range θ, darboConst (G (s : ℤ)) (U (s : ℤ)) < 1) (T : ℤ) :
    Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, darboConst (G s) (U s))
      atTop (𝓝 0) := by
  let d : ℤ → ℝ := fun s ↦ darboConst (G s) (U s)
  have hd_per (s : ℤ) : d (s + θ) = d s := by dsimp only [d]; rw [hG s, hU s]
  have hd_shift (s : ℤ) (k : ℕ) : d (s + (k * θ : ℕ)) = d s := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hd_per, ih]
  let q : ℝ := ∏ s ∈ Finset.range θ, d (s : ℤ)
  have hq_nn : 0 ≤ q := Finset.prod_nonneg fun _ _ ↦ darboConst_nonneg _ _
  have hblock0 : ∏ s ∈ Finset.Ico (0 : ℤ) θ, d s = q :=
    Finset.prod_bij (fun s _ ↦ s.toNat) (fun _ _ ↦ by simp_all [Finset.mem_Ico])
      (fun _ hs₁ _ hs₂ _ ↦ by simp_all [Finset.mem_Ico]; omega)
      (fun i _ ↦ ⟨(i : ℤ), Finset.mem_Ico.mpr ⟨by omega, by simp_all⟩, by simp⟩)
      (fun s hs ↦ by rw [Finset.mem_Ico] at hs; rw [Int.toNat_of_nonneg hs.1])
  have hblock_step (a : ℤ) : ∏ s ∈ Finset.Ico (a + 1) (a + 1 + θ), d s =
      ∏ s ∈ Finset.Ico a (a + θ), d s := by
    rw [show Finset.Ico (a + 1) (a + 1 + θ) = insert (a + θ) (Finset.Ico (a + 1) (a + θ)) by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.prod_insert (by simp),
      show Finset.Ico a (a + θ) = insert a (Finset.Ico (a + 1) (a + θ)) by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.prod_insert (by simp),
      hd_per]
  have hblock (a : ℤ) : ∏ s ∈ Finset.Ico a (a + θ), d s = q := by
    induction a using Int.induction_on with
    | zero => simpa [zero_add] using hblock0
    | succ a ih => simpa [add_assoc] using (hblock_step a).trans ih
    | pred a ih =>
      have hstep := hblock_step (-(a : ℤ) - 1)
      rw [show -(a : ℤ) - 1 + 1 = -(a : ℤ) by ring] at hstep
      simpa [sub_eq_add_neg, add_assoc] using hstep.symm.trans ih
  have hpow (k : ℕ) (a : ℤ) : ∏ s ∈ Finset.Ico (a - (k * θ : ℕ)) a, d s = q ^ k := by
    induction k generalizing a with
    | zero => simp
    | succ k ih =>
      have hb : ∏ s ∈ Finset.Ico (a - ((k + 1) * θ : ℕ)) (a - (k * θ : ℕ)), d s = q := by
        have := hblock (a - ((k + 1) * θ : ℕ))
        rwa [show a - ((k + 1) * θ : ℕ) + (θ : ℤ) = a - (k * θ : ℕ) by push_cast; ring] at this
      rw [prod_Ico_split (b := a - (k * θ : ℕ)) (by rw [Nat.succ_mul, Nat.cast_add]; omega)
        (by omega), hb, ih a, pow_succ']
  let M : ℝ := (Finset.range θ).sup' ⟨0, Finset.mem_range.mpr hθ⟩
    (fun r ↦ ∏ s ∈ Finset.Ico (T - (r : ℤ)) T, d s)
  have hle_M (n : ℕ) : ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, d s ≤ M * q ^ (n / θ) := by
    let k := n / θ; let r := n % θ
    have hkr : (n : ℤ) = (k * θ : ℕ) + (r : ℤ) := by
      exact_mod_cast (Nat.div_add_mod n θ).symm.trans (by ring)
    have hrem_eq : ∏ s ∈ Finset.Ico (T - (n : ℤ)) (T - (k * θ : ℕ)), d s =
        ∏ s ∈ Finset.Ico (T - (r : ℤ)) T, d s :=
      Finset.prod_bij (fun s _ ↦ s + (k * θ : ℕ))
        (fun s hs ↦ by rw [Finset.mem_Ico] at hs ⊢; rw [hkr] at hs; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun s hs ↦ ⟨s - (k * θ : ℕ), Finset.mem_Ico.mpr
          ⟨by rw [Finset.mem_Ico] at hs; rw [hkr]; omega,
            by rw [Finset.mem_Ico] at hs; omega⟩, by omega⟩) (fun s _ ↦ (hd_shift s k).symm)
    have hrem_le : ∏ s ∈ Finset.Ico (T - (r : ℤ)) T, d s ≤ M :=
      Finset.le_sup' (fun i : ℕ ↦ ∏ s ∈ Finset.Ico (T - (i : ℤ)) T, d s)
        (Finset.mem_range.mpr (Nat.mod_lt n hθ))
    rw [prod_Ico_split (b := T - (k * θ : ℕ)) (by rw [hkr]; omega) (by omega), hrem_eq, hpow k T]
    exact mul_le_mul_of_nonneg_right hrem_le (pow_nonneg hq_nn k)
  have hdiv_lim : Tendsto (fun n : ℕ ↦ n / θ) atTop atTop := tendsto_atTop.mpr fun b ↦
    eventually_atTop.mpr ⟨b * θ, fun n hn ↦ (Nat.le_div_iff_mul_le hθ).mpr hn⟩
  have hpow_lim : Tendsto (fun n : ℕ ↦ M * q ^ (n / θ)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hlt).comp hdiv_lim)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ darboConst_nonneg _ _) hle_M

end PullbackTheorem33

end Papers.arxiv_2205_05556

end

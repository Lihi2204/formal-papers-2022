module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, Bharat Kumar, Deepmala, A. K.
   Das, "Solution of Tensor Complementarity Problem Using Homotopy Function", arXiv:2205.02042,
   https://arxiv.org/abs/2205.02042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02042.PathClassification
public import Papers.arxiv_2205_02042.GlobalBoundedness

/-!
# Global Convergence of the Homotopy Path and Tensor Complementarity Solutions

Formalization of Section 3, Theorem 3.4, Remark 3.1,
Remark 3.2, and the predictor direction sign theorem of Dutta, Kumar, Deepmala,
and Das (`arXiv:2205.02042`):

1. **Limit set at `μ = 0` and global convergence (`homotopyLimitSet`,
   `homotopyCurve_approaches_zero`, `exists_limitPoint_limitSystem`)**: under interior
   initialization `v^{(0)} ∈ 𝓕₁`, regular-value transversality on `𝓕₁ × (0, 2)`, boundedness
   of the zero locus `H_{v^{(0)}}⁻¹(0) ∩ (𝓕₁ × (0, 1])`, and a uniform positive lower bound on
   the `z₂`-block (guarding against the `z₂ = 0` boundary phenomenon at `μ ∈ (0, 1)`), the
   connected homotopy path `Γ_v^{(0)}` parameterized by `ℝ` approaches `μ = 0` and has a
   nonempty limit set `l ⊆ 𝓕̄₁` every point of which solves the limiting system.
2. **Recovery of `TCP(A, q)` solutions (`isTCPSolution_of_limitSystem`,
   `exists_limitPoint_isTCPSolution`, Remark 3.1 `\label{mmf}`)**: any `v̄ = (x̄, w̄, z̄₁, z̄₂)` in
   `𝓕̄₁` solving the `μ = 0` limit system satisfies `z̄₁ ∘ x̄ = 0`, `z̄₂ ∘ w̄ = 0`,
   `x̄ ∘ w̄ = 0`, and `w̄ = A x̄^{m - 1} + q`, so `x̄` solves `TCP(A, q)`.
3. **Tangent ODE compatibility and initial direction along smooth homotopy curves
   (`differentiableAt_homotopyFun_curve_eq_zero`, `initial_tangent_mu_neg`,
   `exists_smooth_homotopyCurve_tangent_ode`, Remark 3.2 `\label{ss}`)**: differentiating
   `H(v(s), v^{(0)}, μ(s)) = 0` yields `DH(v(s), v^{(0)}, μ(s)) (dv/ds, dμ/ds) = 0`, and under
   regularity of `0` there exists a `C^∞` injective homotopy curve satisfying the tangent ODE
   everywhere with unit-norm initial direction `τ^{(0)}` and `(deriv γ 0).2 < 0`.
4. **Fréchet-bridged predictor direction sign theorem (`augmentedFDerivPredictorMatrix`,
   `augmentedFDerivPredictorMatrix_eq`, `det_augmentedFDerivPredictorMatrix_neg`,
   `sign_det_augmentedFDerivPredictorMatrix_eq_neg_one`)**: identifying the top `4n` rows of
   `augmentedPredictorMatrix A q v₀` directly with `fderiv ℝ` of `H_{v₀}` at `(v₀, 1)`, yielding
   strictly negative determinant and sign `-1` on `interiorDomain ι`.
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2205_02042

/-! ### Part 1: Global Convergence of the Homotopy Path (Theorem 3.4 `\label{3.7}`) -/

section GlobalConvergence

/-- The `μ = 0` limit set `l = {v̄ ∈ StateSpace ι | (v̄, 0) ∈ closure Γ_v^{(0)}}` of the
homotopy path `homotopyCurve A q v₀`. -/
def homotopyLimitSet {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v₀ : StateSpace ι) : Set (StateSpace ι) :=
  {vBar | (vBar, (0 : ℝ)) ∈ closure (homotopyCurve A q v₀)}

/-- Definitional expansion of `homotopyLimitSet`. -/
theorem homotopyLimitSet_def {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v₀ : StateSpace ι) :
    homotopyLimitSet A q v₀ = {vBar | (vBar, (0 : ℝ)) ∈ closure (homotopyCurve A q v₀)} := by
  rfl

/-- Membership characterization for `homotopyLimitSet`. -/
@[simp]
theorem mem_homotopyLimitSet {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v₀ vBar : StateSpace ι) :
    vBar ∈ homotopyLimitSet A q v₀ ↔ (vBar, (0 : ℝ)) ∈ closure (homotopyCurve A q v₀) := by
  rfl

/-- Approach to `μ = 0` along the homotopy curve: when `v₀ ∈ interiorDomain ι`, `0` is a regular
value of `H_{v₀}` on `homotopyOpenDomain ι`, `homotopyZeroSet A q v₀` is bounded, and the
`z₂`-coordinates admit a uniform positive lower bound on `homotopyZeroSet A q v₀` (ruling out
`∂𝓕₁ × (0, 1)` limit points with `z̄_{2i} = 0`), the connected homotopy path
`homotopyCurve A q v₀` contains points with arbitrarily small `μ > 0`. -/
theorem homotopyCurve_approaches_zero (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0)
    (hbdd : Bornology.IsBounded (homotopyZeroSet A q v₀))
    (hz₂ : ∃ δ > 0, ∀ p ∈ homotopyZeroSet A q v₀, ∀ i, δ ≤ p.1.2.2.2 i) :
    ∀ ε > 0, ∃ p ∈ homotopyCurve A q v₀, p.2 < ε := by
  classical
  let φ₀ : regularHomotopyComponent m A q hv₀ ≃ₜ ℝ :=
    (nonempty_homeomorph_real_regularHomotopyComponent m A q hv₀ hreg).some
  let c₀ : regularHomotopyComponent m A q hv₀ :=
    ⟨regularHomotopyBasepoint m A q hv₀, basepoint_mem_regularHomotopyComponent m A q hv₀⟩
  rcases (exists_mu_lt_one_and_gt_one_in_regularHomotopyComponent m A q hv₀ hreg).1 with
    ⟨z₁, hz₁C, hz₁_lt⟩
  let c₁ : regularHomotopyComponent m A q hv₀ := ⟨z₁, hz₁C⟩
  have hc₁_ne : c₁ ≠ c₀ := by
    intro h
    have hval : z₁.1.1.2 = 1 := congrArg (fun x : regularHomotopyComponent m A q hv₀ ↦ x.1.1.1.2) h
    linarith
  have hφ₀_ne : φ₀ c₁ ≠ φ₀ c₀ := fun h ↦ hc₁_ne (φ₀.injective h)
  let φ : regularHomotopyComponent m A q hv₀ ≃ₜ ℝ :=
    if φ₀ c₀ < φ₀ c₁ then φ₀ else φ₀.trans (Homeomorph.neg ℝ)
  let t₀ : ℝ := φ c₀
  let t₁ : ℝ := φ c₁
  have ht₀_lt_t₁ : t₀ < t₁ := by
    dsimp [t₀, t₁, φ]
    split_ifs with hlt
    · exact hlt
    · push Not at hlt
      simp only [Homeomorph.trans_apply, Homeomorph.coe_neg, neg_lt_neg_iff]
      exact lt_of_le_of_ne hlt hφ₀_ne
  let pt_path : ℝ → StateSpace ι × ℝ := fun t ↦ (φ.symm t).1.1.1
  let μ_path : ℝ → ℝ := fun t ↦ (pt_path t).2
  have hpt_cont : Continuous pt_path :=
    continuous_subtype_val.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp φ.symm.continuous))
  have hμ_cont : Continuous μ_path := continuous_snd.comp hpt_cont
  have hpt_t₀ : pt_path t₀ = (v₀, 1) := by
    dsimp [pt_path, t₀]; rw [φ.symm_apply_apply]; rfl
  have hμ_t₀ : μ_path t₀ = 1 := by dsimp [μ_path]; rw [hpt_t₀]
  have hμ_t₁ : μ_path t₁ = z₁.1.1.2 := by
    dsimp [μ_path, pt_path, t₁]; rw [φ.symm_apply_apply]
  have hpt_mem_open : ∀ t : ℝ, pt_path t ∈ homotopyOpenDomain ι := fun t ↦ (φ.symm t).1.1.2
  have hpt_zero : ∀ t : ℝ, homotopyFun m A q (pt_path t).1 v₀ (pt_path t).2 = 0 :=
    fun t ↦ (φ.symm t).1.2
  have hμ_le_one : ∀ t ≥ t₀, μ_path t ≤ 1 := by
    intro t ht
    by_contra hgt
    push Not at hgt
    have ht_ne_t₀ : t ≠ t₀ := fun h ↦ by subst h; linarith [hμ_t₀]
    have ht₀_lt_t : t₀ < t := lt_of_le_of_ne ht (Ne.symm ht_ne_t₀)
    have hex_one : ∃ s > t₀, μ_path s = 1 := by
      by_cases ht_lt_t₁ : t < t₁
      · rcases intermediate_value_Icc' (le_of_lt ht_lt_t₁) hμ_cont.continuousOn
          ⟨by linarith [hμ_t₁], le_of_lt hgt⟩ with ⟨s, hs_mem, hs_eq⟩
        exact ⟨s, lt_of_lt_of_le ht₀_lt_t hs_mem.1, hs_eq⟩
      · push Not at ht_lt_t₁
        rcases intermediate_value_Icc ht_lt_t₁ hμ_cont.continuousOn
          ⟨by linarith [hμ_t₁], le_of_lt hgt⟩ with ⟨s, hs_mem, hs_eq⟩
        exact ⟨s, lt_of_lt_of_le ht₀_lt_t₁ hs_mem.1, hs_eq⟩
    rcases hex_one with ⟨s, hs_gt, hs_eq⟩
    have hH1 : homotopyFun m A q (pt_path s).1 v₀ 1 = 0 := by
      have hh := hpt_zero s; change homotopyFun m A q (pt_path s).1 v₀ (μ_path s) = 0 at hh
      rwa [hs_eq] at hh
    have hv_eq : (pt_path s).1 = v₀ :=
      (homotopyFun_one_eq_zero_iff m A q hv₀ (pt_path s).1).mp hH1
    have hpt_eq : pt_path s = (v₀, 1) := Prod.ext hv_eq hs_eq
    have hc_eq : φ.symm s = c₀ :=
      Subtype.ext (Subtype.ext (Subtype.ext hpt_eq))
    have hs_eq_t₀ : s = t₀ := by
      calc s = φ (φ.symm s) := (φ.apply_symm_apply s).symm
        _ = φ c₀ := congrArg φ hc_eq
        _ = t₀ := rfl
    linarith
  have hpt_mem_curve : ∀ t ≥ t₀, pt_path t ∈ homotopyCurve A q v₀ := by
    have hsub_zero : pt_path '' Set.Ici t₀ ⊆ homotopyZeroSet A q v₀ := by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_homotopyZeroSet]
      refine ⟨(hpt_mem_open t).1, ⟨(hpt_mem_open t).2.1, hμ_le_one t ht⟩, hpt_zero t⟩
    have hconn : IsConnected (pt_path '' Set.Ici t₀) :=
      isConnected_Ici.image pt_path hpt_cont.continuousOn
    have hsub_curve : pt_path '' Set.Ici t₀ ⊆ homotopyCurve A q v₀ :=
      hconn.isPreconnected.subset_connectedComponentIn
        ⟨t₀, Set.mem_Ici.mpr le_rfl, hpt_t₀⟩ hsub_zero
    intro t ht
    exact hsub_curve ⟨t, ht, rfl⟩
  by_contra hno
  push Not at hno
  rcases hno with ⟨ε, hε_pos, hε_le⟩
  rcases hz₂ with ⟨δ, hδ_pos, hz₂_ge⟩
  let seq : ℕ → StateSpace ι × ℝ := fun k ↦ pt_path (t₀ + k)
  have hseq_curve : ∀ k : ℕ, seq k ∈ homotopyCurve A q v₀ := fun k ↦
    hpt_mem_curve (t₀ + k) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hseq_zero : ∀ k : ℕ, seq k ∈ homotopyZeroSet A q v₀ := fun k ↦
    homotopyCurve_subset_homotopyZeroSet A q v₀ (hseq_curve k)
  have hseq_cl : ∀ k : ℕ, seq k ∈ closure (homotopyZeroSet A q v₀) := fun k ↦
    subset_closure (hseq_zero k)
  rcases hbdd.isCompact_closure.tendsto_subseq hseq_cl with
    ⟨⟨vBar, muBar⟩, _, ψ, hψ_mono, hψ_lim⟩
  have hmu_ge : ε ≤ muBar :=
    ge_of_tendsto (continuous_snd.continuousAt.tendsto.comp hψ_lim)
      (Eventually.of_forall fun k ↦ hε_le _ (hseq_curve (ψ k)))
  have hmu_pos : 0 < muBar := lt_of_lt_of_le hε_pos hmu_ge
  have hmu_le : muBar ≤ 1 :=
    le_of_tendsto (continuous_snd.continuousAt.tendsto.comp hψ_lim)
      (Eventually.of_forall fun k ↦ (mem_homotopyZeroSet A q v₀ (seq (ψ k))).mp
        (hseq_zero (ψ k)) |>.2.1.2)
  rcases limitPoint_pos_x_w_z1_of_isBounded hv₀ hbdd
    (fun k ↦ hseq_zero (ψ k)) hψ_lim hmu_pos with ⟨hx_pos, hw_pos, hz₁_pos⟩
  have hz₂_pos : ∀ i : ι, 0 < vBar.2.2.2 i := fun i ↦ by
    have hlim_i : Tendsto (fun k ↦ (seq (ψ k)).1.2.2.2 i) atTop (𝓝 (vBar.2.2.2 i)) :=
      ((continuous_apply i).comp ((continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_fst))))).continuousAt.tendsto.comp hψ_lim
    exact lt_of_lt_of_le hδ_pos
      (ge_of_tendsto hlim_i (Eventually.of_forall fun k ↦ hz₂_ge _ (hseq_zero (ψ k)) i))
  have hvBar_int : vBar ∈ interiorDomain ι :=
    mem_interiorDomain.mpr ⟨hx_pos, hw_pos, hz₁_pos, hz₂_pos⟩
  have hmuBar_open : muBar ∈ Set.Ioo (0 : ℝ) 2 := ⟨hmu_pos, by linarith⟩
  have hH_bar : homotopyFun m A q vBar v₀ muBar = 0 := by
    have hcont_H : Continuous (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) :=
      ((contDiff_homotopyFun m A q).continuous).comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    exact tendsto_nhds_unique (hcont_H.continuousAt.tendsto.comp hψ_lim)
      (tendsto_const_nhds.congr fun k ↦
        ((mem_homotopyZeroSet A q v₀ (seq (ψ k))).mp (hseq_zero (ψ k))).2.2.symm)
  let zBar : RegularHomotopyLevel m A q v₀ := ⟨⟨(vBar, muBar), hvBar_int, hmuBar_open⟩, hH_bar⟩
  have hlevel_lim : Tendsto (fun k ↦ (φ.symm (t₀ + ψ k)).1) atTop (𝓝 zBar) := by
    rw [tendsto_subtype_rng, tendsto_subtype_rng]
    exact hψ_lim
  have hzBar_comp : zBar ∈ regularHomotopyComponent m A q hv₀ :=
    isClosed_connectedComponent.mem_of_tendsto hlevel_lim
      (Eventually.of_forall fun k ↦ (φ.symm (t₀ + ψ k)).2)
  let cBar : regularHomotopyComponent m A q hv₀ := ⟨zBar, hzBar_comp⟩
  have hc_lim : Tendsto (fun k ↦ φ.symm (t₀ + ψ k)) atTop (𝓝 cBar) := by
    rw [tendsto_subtype_rng]
    exact hlevel_lim
  have hcoord_lim : Tendsto (fun k : ℕ ↦ t₀ + (ψ k : ℝ)) atTop (𝓝 (φ cBar)) := by
    have h := φ.continuous.continuousAt.tendsto.comp hc_lim
    simpa only [Function.comp_def, φ.apply_symm_apply] using h
  have hcoord_top : Tendsto (fun k : ℕ ↦ t₀ + (ψ k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop t₀ (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop)
  exact not_tendsto_atTop_of_tendsto_nhds hcoord_lim hcoord_top

/-- Nonemptiness of the `μ = 0` limit set and limit-system satisfaction: under the hypotheses of
`homotopyCurve_approaches_zero`, the `μ = 0` limit set `homotopyLimitSet A q v₀` is nonempty,
contained in `closureDomain ι`, and every `v̄ ∈ homotopyLimitSet A q v₀` satisfies
`limitSystem A q v̄`. -/
theorem exists_limitPoint_limitSystem (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0)
    (hbdd : Bornology.IsBounded (homotopyZeroSet A q v₀))
    (hz₂ : ∃ δ > 0, ∀ p ∈ homotopyZeroSet A q v₀, ∀ i, δ ≤ p.1.2.2.2 i) :
    (homotopyLimitSet A q v₀).Nonempty ∧
      homotopyLimitSet A q v₀ ⊆ closureDomain ι ∧
      ∀ vBar ∈ homotopyLimitSet A q v₀, limitSystem A q vBar := by
  have happ := homotopyCurve_approaches_zero m A q hv₀ hreg hbdd hz₂
  choose seq hseq_mem hseq_lt using fun k : ℕ ↦
    happ (1 / ((k : ℝ) + 1)) (by positivity)
  have hseq_zero : ∀ k : ℕ, seq k ∈ homotopyZeroSet A q v₀ := fun k ↦
    homotopyCurve_subset_homotopyZeroSet A q v₀ (hseq_mem k)
  have hseq_cl : ∀ k : ℕ, seq k ∈ closure (homotopyZeroSet A q v₀) := fun k ↦
    subset_closure (hseq_zero k)
  have hmu_tendsto : Tendsto (fun k : ℕ ↦ (seq k).2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ le_of_lt ((mem_homotopyZeroSet A q v₀ (seq k)).mp (hseq_zero k)).2.1.1)
      (fun k ↦ le_of_lt (hseq_lt k))
  rcases hbdd.isCompact_closure.tendsto_subseq hseq_cl with
    ⟨⟨vBar, muBar⟩, _, ψ, hψ_mono, hψ_lim⟩
  have hmu_eq : muBar = 0 :=
    tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp hψ_lim)
      (hmu_tendsto.comp hψ_mono.tendsto_atTop)
  have hlim0 : Tendsto (fun k ↦ seq (ψ k)) atTop (𝓝 (vBar, (0 : ℝ))) :=
    hmu_eq ▸ hψ_lim
  have hvBar_mem : vBar ∈ homotopyLimitSet A q v₀ :=
    mem_closure_of_tendsto hlim0 (Eventually.of_forall fun k ↦ hseq_mem (ψ k))
  have hsub_cl : homotopyLimitSet A q v₀ ⊆ closureDomain ι := by
    intro w hw
    have hcl_sub : closure (homotopyCurve A q v₀) ⊆ closureDomain ι ×ˢ Set.Icc (0 : ℝ) 1 := by
      refine closure_minimal (fun p hp ↦ ?_) (isClosed_closureDomain.prod isClosed_Icc)
      have hp0 := (mem_homotopyZeroSet A q v₀ p).mp (homotopyCurve_subset_homotopyZeroSet A q v₀ hp)
      exact ⟨interiorDomain_subset_closureDomain hp0.1,
        le_of_lt hp0.2.1.1, hp0.2.1.2⟩
    exact (hcl_sub hw).1
  have hsol : ∀ w ∈ homotopyLimitSet A q v₀, limitSystem A q w := by
    intro w hw
    have hcont_H : Continuous (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) :=
      ((contDiff_homotopyFun m A q).continuous).comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have hcl_H : closure (homotopyCurve A q v₀) ⊆
        {p : StateSpace ι × ℝ | homotopyFun m A q p.1 v₀ p.2 = 0} := by
      refine closure_minimal
        (fun p hp ↦
          ((mem_homotopyZeroSet A q v₀ p).mp
            (homotopyCurve_subset_homotopyZeroSet A q v₀ hp)).2.2)
        (isClosed_singleton.preimage hcont_H)
    exact (homotopyFun_zero_eq_zero_iff m A q w v₀).mp (hcl_H hw)
  exact ⟨⟨vBar, hvBar_mem⟩, hsub_cl, hsol⟩

end GlobalConvergence

/-! ### Part 2: Recovery of `TCP(A, q)` Solutions (Remark 3.1 `\label{mmf}`) -/

section TCPSolutionRecovery

/-- Every `v̄ = (x̄, w̄, z̄₁, z̄₂) ∈ closureDomain ι` solving `limitSystem A q v̄` at `μ = 0`
satisfies `z̄₁ ∘ x̄ = 0`, `z̄₂ ∘ w̄ = 0`, `x̄ ∘ w̄ = 0`, `w̄ = A x̄^{m - 1} + q`, and
`Complementarity.IsTCPSolution A q x̄`. -/
theorem isTCPSolution_of_limitSystem {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {vBar : StateSpace ι} (hvBar : vBar ∈ closureDomain ι)
    (hlim : limitSystem A q vBar) :
    (∀ i, vBar.2.2.1 i * vBar.1 i = 0) ∧
      (∀ i, vBar.2.2.2 i * vBar.2.1 i = 0) ∧
      (∀ i, vBar.1 i * vBar.2.1 i = 0) ∧
      vBar.2.1 = Complementarity.tensorMulVec A vBar.1 + q ∧
      Complementarity.IsTCPSolution A q vBar.1 := by
  rcases mem_closureDomain.mp hvBar with ⟨hx_nonneg, hw_nonneg, _, hz₂_nonneg⟩
  rcases (limitSystem_iff A q vBar).mp hlim with ⟨_, hz₁x, hz₂w_xw, hw_eq_sub⟩
  have hw_eq : vBar.2.1 = Complementarity.tensorMulVec A vBar.1 + q := sub_eq_zero.mp hw_eq_sub
  have hz₂w : ∀ i, vBar.2.2.2 i * vBar.2.1 i = 0 := fun i ↦ by
    have h1 : 0 ≤ vBar.2.2.2 i * vBar.2.1 i := mul_nonneg (hz₂_nonneg i) (hw_nonneg i)
    have h2 : 0 ≤ vBar.1 i * vBar.2.1 i := mul_nonneg (hx_nonneg i) (hw_nonneg i)
    linarith [hz₂w_xw i]
  have hxw : ∀ i, vBar.1 i * vBar.2.1 i = 0 := fun i ↦ by
    have h1 : 0 ≤ vBar.2.2.2 i * vBar.2.1 i := mul_nonneg (hz₂_nonneg i) (hw_nonneg i)
    have h2 : 0 ≤ vBar.1 i * vBar.2.1 i := mul_nonneg (hx_nonneg i) (hw_nonneg i)
    linarith [hz₂w_xw i]
  have htcp : Complementarity.IsTCPSolution A q vBar.1 := by
    rw [Complementarity.isTCPSolution_iff]
    refine ⟨hx_nonneg, ?_, ?_⟩
    · intro i; rw [← congrFun hw_eq i]; exact hw_nonneg i
    · intro i; rw [← congrFun hw_eq i]; exact hxw i
  exact ⟨hz₁x, hz₂w, hxw, hw_eq, htcp⟩

/-- Necessity of the limiting system: any solution `x` of `TCP(A, q)` lifts to a nonnegative
state `v̄ = (x, w, w, x) ∈ closureDomain ι` solving the `μ = 0` limiting system
`limitSystem A q v̄`. -/
theorem limitSystem_of_isTCPSolution {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {x : ι → ℝ} (hx : Complementarity.IsTCPSolution A q x) :
    let w := Complementarity.tensorMulVec A x + q
    (x, w, w, x) ∈ closureDomain ι ∧ limitSystem A q (x, w, w, x) := by
  intro w
  rcases Complementarity.isTCPSolution_iff.mp hx with ⟨hx_nn, hw_nn, hcomp⟩
  refine ⟨mem_closureDomain.mpr ⟨hx_nn, hw_nn, hw_nn, hx_nn⟩, ?_⟩
  rw [limitSystem_iff]
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, sub_self w⟩
  · simp [sub_self]
  · rw [mul_comm]; exact hcomp i
  · dsimp; linarith [hcomp i]

/-- Necessary and sufficient characterization: `x` solves `TCP(A, q)` if and only if it is the
`x`-component of a nonnegative solution `v̄ ∈ closureDomain ι` of the limiting system
`limitSystem A q v̄` (equivalently `homotopyFun m A q v̄ v₀ 0 = 0`). -/
theorem isTCPSolution_iff_exists_limitSystem {m : ℕ} {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (x : ι → ℝ) :
    Complementarity.IsTCPSolution A q x ↔
      ∃ w z₁ z₂ : ι → ℝ, (x, w, z₁, z₂) ∈ closureDomain ι ∧ limitSystem A q (x, w, z₁, z₂) := by
  refine ⟨fun hx ↦ ?_, fun ⟨w, z₁, z₂, hcl, hlim⟩ ↦
    (isTCPSolution_of_limitSystem A q hcl hlim).2.2.2.2⟩
  let w := Complementarity.tensorMulVec A x + q
  exact ⟨w, w, x, limitSystem_of_isTCPSolution A q hx⟩

/-- Endpoint recovery at `μ = 0`: if `v ∈ closureDomain ι` satisfies
`homotopyFun m A q v v₀ 0 = 0`, then `v.1` solves `TCP(A, q)`. -/
theorem isTCPSolution_of_homotopyFun_zero (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) {v : StateSpace ι}
    (hv : v ∈ closureDomain ι) (hzero : homotopyFun m A q v v₀ 0 = 0) :
    Complementarity.IsTCPSolution A q v.1 :=
  (isTCPSolution_of_limitSystem A q hv ((homotopyFun_zero_eq_zero_iff m A q v v₀).mp hzero)).2.2.2.2

/-- Combining `exists_limitPoint_limitSystem` with `isTCPSolution_of_limitSystem` yields a
limit point `v̄ ∈ homotopyLimitSet A q v₀` whose `x̄`-component solves `TCP(A, q)`. -/
theorem exists_limitPoint_isTCPSolution (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0)
    (hbdd : Bornology.IsBounded (homotopyZeroSet A q v₀))
    (hz₂ : ∃ δ > 0, ∀ p ∈ homotopyZeroSet A q v₀, ∀ i, δ ≤ p.1.2.2.2 i) :
    ∃ vBar ∈ homotopyLimitSet A q v₀, Complementarity.IsTCPSolution A q vBar.1 := by
  rcases exists_limitPoint_limitSystem m A q hv₀ hreg hbdd hz₂ with
    ⟨⟨vBar, hvBar_mem⟩, hsub_cl, hsol⟩
  refine ⟨vBar, hvBar_mem, ?_⟩
  exact (isTCPSolution_of_limitSystem A q (hsub_cl hvBar_mem) (hsol vBar hvBar_mem)).2.2.2.2

/-- **Repaired global `TCP(A, q)` convergence under `IsR0Tensor`, slack boundedness, and uniform
`z₂`-positivity**: combining `bounded_homotopyZeroSet_of_isR0Tensor` with
`exists_limitPoint_isTCPSolution`. -/
theorem exists_limitPoint_isTCPSolution_of_isR0Tensor {m : ℕ} (hm : 2 ≤ m) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hR0 : Complementarity.IsR0Tensor A)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0)
    (hslacks : ∀ s : ℕ → StateSpace ι × ℝ,
      (∀ k, s k ∈ homotopyZeroSet A q v₀) →
      Bornology.IsBounded (Set.range fun k ↦ (s k).1.1) →
      Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.2.2))
    (hz₂ : ∃ δ > 0, ∀ p ∈ homotopyZeroSet A q v₀, ∀ i, δ ≤ p.1.2.2.2 i) :
    ∃ vBar ∈ homotopyLimitSet A q v₀, Complementarity.IsTCPSolution A q vBar.1 :=
  exists_limitPoint_isTCPSolution m A q hv₀ hreg
    (bounded_homotopyZeroSet_of_isR0Tensor hm hv₀ hR0 hslacks) hz₂

/-- **Joint non-vacuity witness for global convergence**: on `m = 2`, `ι = Fin 2`,
`A = Complementarity.idTensor 2 (Fin 2)` (an `R₀`-tensor), and `q = -1`, intersecting the dense
regular-parameter set (`dense_isRegularValue_homotopyFun`) with the open box `idTensorWitnessBox`
produces a regular interior starting point `v₀ ∈ interiorDomain (Fin 2)` for which
`homotopyZeroSet A q v₀` is bounded, `z₂ ≥ 1 / 32` uniformly, and the homotopy path produces a
limit point `v̄ ∈ homotopyLimitSet A q v₀` whose `x̄`-block solves `TCP(A, q)`. -/
theorem exists_regular_bounded_isTCPSolution_witness :
    ∃ v₀ ∈ interiorDomain (Fin 2),
      Complementarity.IsR0Tensor (Complementarity.idTensor 2 (Fin 2)) ∧
        TauCeti.IsRegularValue 𝓘(ℝ, StateSpace (Fin 2) × ℝ) 𝓘(ℝ, StateSpace (Fin 2))
          (fun p : homotopyOpenDomain (Fin 2) ↦
            homotopyFun 2 (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) p.1.1 v₀ p.1.2) 0 ∧
        Bornology.IsBounded
          (homotopyZeroSet (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) v₀) ∧
        (∃ δ > 0,
          ∀ p ∈ homotopyZeroSet (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) v₀,
            ∀ i, δ ≤ p.1.2.2.2 i) ∧
        ∃ vBar ∈ homotopyLimitSet (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) v₀,
          Complementarity.IsTCPSolution (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1)
            vBar.1 := by
  let W : TopologicalSpace.Opens (StateSpace (Fin 2)) :=
    ⟨interiorDomain (Fin 2), isOpen_interiorDomain⟩
  let U : Set W := Subtype.val ⁻¹' idTensorWitnessBox
  have hU_open : IsOpen U := isOpen_idTensorWitnessBox.preimage continuous_subtype_val
  have hU_ne : U.Nonempty :=
    ⟨⟨(fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1),
        idTensorWitnessBox_subset_interiorDomain ones_mem_idTensorWitnessBox⟩,
      ones_mem_idTensorWitnessBox⟩
  obtain ⟨⟨v₀, hv₀_int⟩, hv₀_box, hreg⟩ :=
    (dense_isRegularValue_homotopyFun 2 (Complementarity.idTensor 2 (Fin 2))
      (fun _ ↦ -1)).inter_open_nonempty U hU_open hU_ne
  have hR0 : Complementarity.IsR0Tensor (Complementarity.idTensor 2 (Fin 2)) :=
    Complementarity.isR0Tensor_idTensor (by decide : 2 ≤ 2)
  have hbdd : Bornology.IsBounded
      (homotopyZeroSet (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) v₀) :=
    (isBounded_homotopyZeroSet_idTensor_fin2 hv₀_box).1
  have hz₂ : ∃ δ > 0,
      ∀ p ∈ homotopyZeroSet (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) v₀,
        ∀ i, δ ≤ p.1.2.2.2 i :=
    ⟨1 / 32, by norm_num, fun p hp i ↦ (idTensorWitnessBox_z2_bounds hv₀_box hp i).1⟩
  have hreg' : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace (Fin 2) × ℝ) 𝓘(ℝ, StateSpace (Fin 2))
      (fun p : homotopyOpenDomain (Fin 2) ↦
        homotopyFun 2 (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1) p.1.1 v₀ p.1.2) 0 :=
    hreg
  exact ⟨v₀, hv₀_int, hR0, hreg', hbdd, hz₂,
    exists_limitPoint_isTCPSolution 2 (Complementarity.idTensor 2 (Fin 2)) (fun _ ↦ -1)
      hv₀_int hreg' hbdd hz₂⟩

end TCPSolutionRecovery

/-! ### Part 3: Tangent ODE Compatibility Along Parameterized Paths (Remark 3.2 `\label{ss}`) -/

section TangentODE

/-- Tangent ODE along `H(v(s), v^{(0)}, μ(s)) = 0`: differentiating
`H(v(s), v^{(0)}, μ(s)) = 0` with respect to the curve parameter `s` yields
`DH(v(s), v^{(0)}, μ(s)) (dv/ds, dμ/ds) = 0`. -/
theorem differentiableAt_homotopyFun_curve_eq_zero (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) (γ : ℝ → StateSpace ι × ℝ) (s : ℝ)
    (hγ : DifferentiableAt ℝ γ s)
    (hzero : ∀ᶠ t in 𝓝 s, homotopyFun m A q (γ t).1 v₀ (γ t).2 = 0) :
    fderiv ℝ (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) (γ s) (deriv γ s) = 0 := by
  let H_slice : StateSpace ι × ℝ → StateSpace ι := fun p ↦ homotopyFun m A q p.1 v₀ p.2
  have hH_diff : DifferentiableAt ℝ H_slice (γ s) :=
    (((contDiff_homotopyFun m A q).comp
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).differentiable (by simp)) (γ s)
  have hcomp : HasDerivAt (H_slice ∘ γ) (fderiv ℝ H_slice (γ s) (deriv γ s)) s :=
    hH_diff.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt
  have hderiv_zero : deriv (H_slice ∘ γ) s = 0 := by
    have hev : (H_slice ∘ γ) =ᶠ[𝓝 s] fun _ ↦ (0 : StateSpace ι) := hzero
    rw [hev.deriv_eq, deriv_const]
  rw [← hderiv_zero]
  exact hcomp.deriv.symm

/-- Exact matrix-vector identification bridging `fderiv ℝ (H_{v₀}) (v₀, 1)` with the top
`4 |ι|` rows of `augmentedPredictorMatrix A q v₀` from `PredictorDirection.lean`. -/
theorem stateSpaceEquivFun_fderiv_homotopyFun_slice_at_one (m : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι)
    (dv : StateSpace ι) (dμ : ℝ) (p : Fin 4 × ι) :
    stateSpaceEquivFun ι
        (fderiv ℝ (fun u : StateSpace ι × ℝ ↦ homotopyFun m A q u.1 v₀ u.2) (v₀, 1) (dv, dμ))
        p =
      (augmentedPredictorMatrix A q v₀ *ᵥ packStateMu dv dμ) (Sum.inl p) := by
  rw [fderiv_homotopyFun_slice_at_one]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique (α := Unit),
    Finset.sum_singleton, augmentedPredictorMatrix_inl_inl, augmentedPredictorMatrix_inl_inr]
  have hleft :
      (∑ x : Fin 4 × ι, initialJacobianV v₀ p x * packStateMu dv dμ (Sum.inl x)) =
        match p.1 with
        | 0 => dv.1 p.2
        | 1 => v₀.2.2.1 p.2 * dv.1 p.2 + v₀.1 p.2 * dv.2.2.1 p.2
        | 2 => v₀.2.2.2 p.2 * dv.2.1 p.2 + v₀.2.1 p.2 * dv.2.2.2 p.2
        | 3 => dv.2.1 p.2 := by
    rw [Fintype.sum_prod_type]
    have hinner (c : Fin 4) :
        (∑ j : ι, initialJacobianV v₀ p (c, j) * packStateMu dv dμ (Sum.inl (c, j))) =
          initialJacobianV v₀ p (c, p.2) * packStateMu dv dμ (Sum.inl (c, p.2)) := by
      refine Finset.sum_eq_single p.2 (fun j _ hjp ↦ ?_)
        (fun hp ↦ absurd (Finset.mem_univ p.2) hp)
      rcases p with ⟨r, i⟩
      dsimp at hjp ⊢
      fin_cases r <;> fin_cases c <;>
        simp [initialJacobianV_apply, Ne.symm hjp]
    simp_rw [hinner, Fin.sum_univ_four]
    rcases p with ⟨r, i⟩
    fin_cases r <;>
      simp [initialJacobianV_apply]
  have hright :
      initialDerivativeMu A q v₀ p * packStateMu dv dμ (Sum.inr ()) =
        match p.1 with
        | 0 => -dμ * (v₀.2.1 p.2 - v₀.2.2.1 p.2 +
            ((m : ℝ) - 1) *
              ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v₀.1)ᵀ *ᵥ
                (v₀.1 - v₀.2.2.2)) p.2)
        | 1 => -(dμ * (v₀.2.2.1 p.2 * v₀.1 p.2))
        | 2 => -(dμ * (v₀.2.2.2 p.2 * v₀.2.1 p.2 + v₀.1 p.2 * v₀.2.1 p.2))
        | 3 => dμ * (Complementarity.tensorMulVec A v₀.1 p.2 + q p.2 - v₀.2.1 p.2) := by
    rcases p with ⟨r, i⟩
    fin_cases r <;> simp [initialDerivativeMu_apply] <;> ring
  rw [hleft, hright]
  rcases p with ⟨r, i⟩
  fin_cases r <;>
    simp only [stateSpaceEquivFun_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    ring

/-- Initial tangent condition at `s = 0`: at `(v^{(0)}, 1)` with `v^{(0)} ∈ interiorDomain ι`,
the unit initial predictor direction `τ^{(0)}` satisfies `‖τ^{(0)}‖₂² = 1`, `τ^{(0)}_μ < 0`, and
lies in `ker DH(v^{(0)}, v^{(0)}, 1)`. -/
theorem initial_tangent_mu_neg (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    let τ₀ := positivePredictorDirection A q v₀
    (∑ z : (Fin 4 × ι) ⊕ Unit, (τ₀ z) ^ 2 = 1) ∧
      τ₀ (Sum.inr ()) < 0 ∧
      fderiv ℝ (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) (v₀, 1)
        ((fun i ↦ τ₀ (Sum.inl (0, i)), fun i ↦ τ₀ (Sum.inl (1, i)),
          fun i ↦ τ₀ (Sum.inl (2, i)), fun i ↦ τ₀ (Sum.inl (3, i))),
         τ₀ (Sum.inr ())) = 0 := by
  refine ⟨norm_sq_positivePredictorDirection A q v₀,
    positivePredictorDirection_inr_neg A q v₀, ?_⟩
  let c : ℝ := (initialPredictorNorm A q v₀)⁻¹
  let d₀ : StateSpace ι × ℝ :=
    ((fun i ↦ initialTangentVec A q v₀ (0, i), fun i ↦ initialTangentVec A q v₀ (1, i),
      fun i ↦ initialTangentVec A q v₀ (2, i), fun i ↦ initialTangentVec A q v₀ (3, i)),
     (-1 : ℝ))
  have hdir :
      ((fun i ↦ positivePredictorDirection A q v₀ (Sum.inl (0, i)),
        fun i ↦ positivePredictorDirection A q v₀ (Sum.inl (1, i)),
        fun i ↦ positivePredictorDirection A q v₀ (Sum.inl (2, i)),
        fun i ↦ positivePredictorDirection A q v₀ (Sum.inl (3, i))),
       positivePredictorDirection A q v₀ (Sum.inr ())) = c • d₀ := by
    ext <;> simp [c, d₀]
  rw [hdir, map_smul, fderiv_homotopyFun_slice_initialTangent_eq_zero m A q hv₀, smul_zero]

/-- Smooth homotopy curve with unit initial predictor tangent, `dμ/ds(0) < 0`, and global
tangent-ODE compatibility along the curve. -/
theorem exists_smooth_homotopyCurve_tangent_ode (m : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι}
    (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    ∃ γ : ℝ → StateSpace ι × ℝ,
      ContDiff ℝ ∞ γ ∧
      γ 0 = (v₀, 1) ∧
      Function.Injective γ ∧
      (∀ t, (γ t).1 ∈ interiorDomain ι ∧ (γ t).2 ∈ Set.Ioo (0 : ℝ) 2 ∧
        homotopyFun m A q (γ t).1 v₀ (γ t).2 = 0) ∧
      γ '' Set.Ici 0 ⊆ homotopyCurve A q v₀ ∧
      deriv γ 0 = unpackStateMu (positivePredictorDirection A q v₀) ∧
      (∑ z : (Fin 4 × ι) ⊕ Unit,
        (packStateMu (deriv γ 0).1 (deriv γ 0).2 z) ^ 2 = 1) ∧
      (deriv γ 0).2 < 0 ∧
      ∀ s : ℝ,
        fderiv ℝ (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2)
          (γ s) (deriv γ s) = 0 := by
  rcases exists_smooth_curve_in_regularHomotopyComponent_with_predictor m A q hv₀ hreg with
    ⟨γ, hcd, h0, hinj, hmem, hsub, hderiv⟩
  have hpack :
      packStateMu (deriv γ 0).1 (deriv γ 0).2 = positivePredictorDirection A q v₀ := by
    rw [hderiv, packStateMu_unpackStateMu]
  refine ⟨γ, hcd, h0, hinj, hmem, hsub, hderiv, ?_, ?_, fun s ↦ ?_⟩
  · rw [hpack]
    exact norm_sq_positivePredictorDirection A q v₀
  · have hmu : (deriv γ 0).2 = positivePredictorDirection A q v₀ (Sum.inr ()) := by
      rw [← packStateMu_inr (deriv γ 0).1 (deriv γ 0).2 (), hpack]
    rw [hmu]
    exact positivePredictorDirection_inr_neg A q v₀
  · exact differentiableAt_homotopyFun_curve_eq_zero m A q v₀ γ s
      ((hcd.differentiable (by simp)) s) (Eventually.of_forall fun t ↦ (hmem t).2.2)

end TangentODE

/-! ### Part 4: Fréchet-Bridged Predictor Direction Sign Theorem -/

section PredictorSignBridge

/-- The augmented `(4n + 1) × (4n + 1)` predictor matrix constructed directly from the Fréchet
derivative `fderiv ℝ (fun u ↦ homotopyFun m A q u.1 v₀ u.2) (v₀, 1)` on the first `4n` rows and
the unit initial predictor direction `positivePredictorDirection A q v₀` on the bottom row. -/
noncomputable def augmentedFDerivPredictorMatrix (m : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    Matrix ((Fin 4 × ι) ⊕ Unit) ((Fin 4 × ι) ⊕ Unit) ℝ :=
  fun r c ↦ match r with
  | Sum.inl p =>
    stateSpaceEquivFun ι
      (fderiv ℝ (fun u : StateSpace ι × ℝ ↦ homotopyFun m A q u.1 v₀ u.2) (v₀, 1)
        (unpackStateMu (Pi.single c 1))) p
  | Sum.inr _ => positivePredictorDirection A q v₀ c

/-- Definitional expansion of `augmentedFDerivPredictorMatrix`. -/
theorem augmentedFDerivPredictorMatrix_def (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    augmentedFDerivPredictorMatrix m A q v₀ =
      fun r c ↦ match r with
      | Sum.inl p =>
        stateSpaceEquivFun ι
          (fderiv ℝ (fun u : StateSpace ι × ℝ ↦ homotopyFun m A q u.1 v₀ u.2) (v₀, 1)
            (unpackStateMu (Pi.single c 1))) p
      | Sum.inr _ => positivePredictorDirection A q v₀ c := by
  rfl

/-- Top-row evaluation of `augmentedFDerivPredictorMatrix`. -/
@[simp]
theorem augmentedFDerivPredictorMatrix_inl (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) (p : Fin 4 × ι)
    (c : (Fin 4 × ι) ⊕ Unit) :
    augmentedFDerivPredictorMatrix m A q v₀ (Sum.inl p) c =
      stateSpaceEquivFun ι
        (fderiv ℝ (fun u : StateSpace ι × ℝ ↦ homotopyFun m A q u.1 v₀ u.2) (v₀, 1)
          (unpackStateMu (Pi.single c 1))) p := by
  rfl

/-- Bottom-row evaluation of `augmentedFDerivPredictorMatrix`. -/
@[simp]
theorem augmentedFDerivPredictorMatrix_inr (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) (u : Unit)
    (c : (Fin 4 × ι) ⊕ Unit) :
    augmentedFDerivPredictorMatrix m A q v₀ (Sum.inr u) c =
      positivePredictorDirection A q v₀ c := by
  rfl

/-- Exact identification between `augmentedFDerivPredictorMatrix` and
`augmentedPredictorMatrix`. -/
theorem augmentedFDerivPredictorMatrix_eq (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    augmentedFDerivPredictorMatrix m A q v₀ = augmentedPredictorMatrix A q v₀ := by
  ext r c
  rcases r with p | u
  · rw [augmentedFDerivPredictorMatrix_inl]
    have hfd := stateSpaceEquivFun_fderiv_homotopyFun_slice_at_one m A q v₀
      (unpackStateMu (Pi.single c (1 : ℝ))).1 (unpackStateMu (Pi.single c (1 : ℝ))).2 p
    have hprod : ((unpackStateMu (Pi.single c (1 : ℝ))).1,
        (unpackStateMu (Pi.single c (1 : ℝ))).2) = unpackStateMu (Pi.single c (1 : ℝ)) := rfl
    rw [hprod] at hfd
    rw [hfd, packStateMu_unpackStateMu, Matrix.mulVec_single]
    simp only [Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply]
  · rw [augmentedFDerivPredictorMatrix_inr]
    rcases c with k | w
    · rw [positivePredictorDirection_inl, augmentedPredictorMatrix_inr_inl]
    · rw [positivePredictorDirection_inr, augmentedPredictorMatrix_inr_inr]

/-- Determinant negativity for the Fréchet-bridged augmented predictor matrix on
`interiorDomain ι`. -/
theorem det_augmentedFDerivPredictorMatrix_neg (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    (augmentedFDerivPredictorMatrix m A q v₀).det < 0 := by
  rw [augmentedFDerivPredictorMatrix_eq]
  exact det_augmentedPredictorMatrix_neg A q hv₀

/-- Sign characterization for the determinant of the Fréchet-bridged augmented predictor matrix on
`interiorDomain ι`. -/
theorem sign_det_augmentedFDerivPredictorMatrix_eq_neg_one (m : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι}
    (hv₀ : v₀ ∈ interiorDomain ι) :
    Real.sign (augmentedFDerivPredictorMatrix m A q v₀).det = -1 :=
  Real.sign_of_neg (det_augmentedFDerivPredictorMatrix_neg m A q hv₀)

end PredictorSignBridge

end Papers.arxiv_2205_02042

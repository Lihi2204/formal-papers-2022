module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Pirani, Mehdi Hosseinzadeh, Joshua
   A. Taylor, Bruno Sinopoli, "Optimal Active Fault Detection in Inverter-Based Grids",
   arXiv:2209.06760 (v1), https://arxiv.org/abs/2209.06760. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06760.PerturbationDesign

/-!
# Optimal Perturbation Design, Bang-Bang Optimality, and Inverter Witness (`arXiv:2209.06760v1`)

Problem 1, equivalence between minimizing $\hat{J}_d$, maximizing $\phi$,
and maximizing Mahalanobis separation, bang-bang extreme-point optimality, passive trigger
indicator, tradeoff monotonicity and harmonic suboptimality (Section IV), and end-to-end
instantiations on `paperInverterCircuit` (including Example 1).

## Main declarations

- `feasiblePerturbationSet`, `exists_optimal_perturbation_bound`,
  `isMinOn_modeBhattacharyyaBound_iff_isMaxOn_phi`, `isMaxOn_modeBhattacharyyaPhi_iff_mahalanobis`,
  `exists_bangBang_dominating_modeBhattacharyyaPhi`, `exists_bangBang_optimal_perturbation_bound`.
- `passiveFaultIndicator`, `passiveFaultIndicator_eq_zero_iff`, `optimalBhattacharyyaBound`,
  `optimalBhattacharyyaBound_antitone_in_bound`,
  `exists_strictly_better_than_passive_of_diffMarkov_ne_zero`, `harmonicPerturbationSet`,
  `optimalBhattacharyyaBound_le_harmonic`.
- `inverter_diffMarkov_one_eq_zero`, `inverter_horizon_one_bound_eq_passive`,
  `paperInverter_active_perturbation_strictly_improves_passive`,
  `paperInverter_example1_active_improves_passive`.

## Formalization Notes

None.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2209_06760

/-! ### 4. Perturbation Optimization (`Problem 1`, Eq. (24)), Equivalence & Bang-Bang Optimality -/

section PerturbationOptimization

/-- Feasible perturbation hypercube $\{\Delta u_{0:N-1} : \|\Delta u_{0:N-1}\|_\infty \le \gamma\}$
(`Problem 1(i)` and Eq. (24)). -/
def feasiblePerturbationSet (N : ℕ) (np : Type*) (γ : ℝ) : Set (Fin N → np → ℝ) :=
  {du | ∀ k j, |du k j| ≤ γ}

lemma feasiblePerturbationSet_def (N : ℕ) (np : Type*) (γ : ℝ) :
    feasiblePerturbationSet N np γ = {du | ∀ k j, |du k j| ≤ γ} := by rfl

@[simp, grind =] lemma mem_feasiblePerturbationSet_iff {N : ℕ} {np : Type*} {γ : ℝ}
    {du : Fin N → np → ℝ} :
    du ∈ feasiblePerturbationSet N np γ ↔ ∀ k j, |du k j| ≤ γ := by exact Iff.rfl

/-- `feasiblePerturbationSet N np γ` is nonempty whenever `0 ≤ γ` (containing `0`). -/
theorem nonempty_feasiblePerturbationSet (N : ℕ) (np : Type*) {γ : ℝ} (hγ : 0 ≤ γ) :
    (feasiblePerturbationSet N np γ).Nonempty :=
  ⟨0, fun _ _ ↦ by simpa using hγ⟩

/-- `feasiblePerturbationSet N np γ` is compact in the product topology on `Fin N → np → ℝ`. -/
theorem isCompact_feasiblePerturbationSet (N : ℕ) (np : Type*) (γ : ℝ) :
    IsCompact (feasiblePerturbationSet N np γ) := by
  have heq : feasiblePerturbationSet N np γ =
      Set.pi Set.univ fun _ : Fin N ↦ Set.pi Set.univ fun _ : np ↦ Set.Icc (-γ) γ := by
    ext du; simp only [mem_feasiblePerturbationSet_iff, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Continuity of `modeBhattacharyyaPhi` with respect to the perturbation sequence `du`. -/
theorem continuous_modeBhattacharyyaPhi {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) :
    Continuous (modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N) := by
  let d₀ := stackedOutputMean Mh N uNomH - stackedOutputMean Mf N uNomF
  let ΔG := stackedMarkovMatrix Mh Eh N - stackedMarkovMatrix Mf Ef N
  let W := (stackedOutputCov Mh N + stackedOutputCov Mf N)⁻¹
  let cLog := (1 / 2 : ℝ) *
    Real.log (((1 / 2 : ℝ) • (stackedOutputCov Mh N + stackedOutputCov Mf N)).det /
      Real.sqrt ((stackedOutputCov Mh N).det * (stackedOutputCov Mf N).det))
  have hphi_eq : modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N = fun du ↦
      (1 / 4 : ℝ) * dotProduct (d₀ + ΔG *ᵥ (fun q : Fin N × np ↦ du q.1 q.2))
        (W *ᵥ (d₀ + ΔG *ᵥ (fun q : Fin N × np ↦ du q.1 q.2))) + cLog := by
    ext du
    rw [modeBhattacharyyaPhi_def, gaussianBhattacharyyaPhi_def]
    dsimp only
    rw [← outputMeanDiff_def, outputMeanDiff_eq_affine Mh Mf uNomH uNomF Eh Ef N du]
  rw [hphi_eq]
  have hvec : Continuous fun du : Fin N → np → ℝ ↦
      d₀ + ΔG *ᵥ (fun q : Fin N × np ↦ du q.1 q.2) := by
    refine continuous_pi fun p ↦ continuous_const.add ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hdot : Continuous fun v : Fin (N + 1) × nz → ℝ ↦ dotProduct v (W *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  exact (continuous_const.mul (hdot.comp hvec)).add continuous_const

/-- Continuity of `modeBhattacharyyaBound` with respect to the perturbation sequence `du`. -/
theorem continuous_modeBhattacharyyaBound {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (ph pf : ℝ) (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) :
    Continuous (modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N) := by
  have hfun : modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N = fun du ↦
      Real.sqrt (ph * pf) * Real.exp (-modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N du) :=
    funext fun du ↦ modeBhattacharyyaBound_def ph pf Mh Mf uNomH uNomF Eh Ef N du
  rw [hfun]
  exact continuous_const.mul
    (Real.continuous_exp.comp (continuous_modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N).neg)

/-- **Existence of an optimal active fault detection perturbation**:
for every `γ ≥ 0`, `modeBhattacharyyaBound` attains its minimum over `feasiblePerturbationSet`. -/
theorem exists_optimal_perturbation_bound {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (ph pf : ℝ) (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ duStar ∈ feasiblePerturbationSet N np γ,
      IsMinOn (modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N)
        (feasiblePerturbationSet N np γ) duStar :=
  (isCompact_feasiblePerturbationSet N np γ).exists_isMinOn
    (nonempty_feasiblePerturbationSet N np hγ)
    (continuous_modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N).continuousOn

/-- **Remark (`Body.tex:346-348`)**: for `0 < ph` and `0 < pf`, minimizing
`modeBhattacharyyaBound` on `S` is equivalent to maximizing `modeBhattacharyyaPhi` on `S`. -/
theorem isMinOn_modeBhattacharyyaBound_iff_isMaxOn_phi {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    {ph pf : ℝ} (hph : 0 < ph) (hpf : 0 < pf)
    (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ)
    (S : Set (Fin N → np → ℝ)) (duStar : Fin N → np → ℝ) :
    IsMinOn (modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N) S duStar ↔
      IsMaxOn (modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N) S duStar := by
  have hsqrt : 0 < Real.sqrt (ph * pf) := Real.sqrt_pos.mpr (mul_pos hph hpf)
  refine ⟨fun h du hdu ↦ ?_, fun h du hdu ↦ ?_⟩
  · have hle : modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N duStar ≤
        modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N du := h hdu
    rwa [modeBhattacharyyaBound_def, modeBhattacharyyaBound_def,
      mul_le_mul_iff_right₀ hsqrt, Real.exp_le_exp, neg_le_neg_iff] at hle
  · have hle : modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N du ≤
        modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N duStar := h hdu
    change modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N duStar ≤
      modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N du
    rwa [modeBhattacharyyaBound_def, modeBhattacharyyaBound_def,
      mul_le_mul_iff_right₀ hsqrt, Real.exp_le_exp, neg_le_neg_iff]

/-- **Remark (`Body.tex:346-348`, expected output separation)**: since $\Sigma_{y|h}$ and
$\Sigma_{y|f}$ do not depend on $\Delta u$, maximizing `modeBhattacharyyaPhi` on `S` is equivalent
to maximizing the Mahalanobis quadratic separation in `outputMeanDiff`. -/
theorem isMaxOn_modeBhattacharyyaPhi_iff_mahalanobis {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ)
    (S : Set (Fin N → np → ℝ)) (duStar : Fin N → np → ℝ) :
    IsMaxOn (modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N) S duStar ↔
      IsMaxOn (fun du : Fin N → np → ℝ ↦
        let d := outputMeanDiff Mh Mf uNomH uNomF Eh Ef N du
        dotProduct d ((stackedOutputCov Mh N + stackedOutputCov Mf N)⁻¹ *ᵥ d)) S duStar := by
  refine ⟨fun h du hdu ↦ ?_, fun h du hdu ↦ ?_⟩
  · have hle : modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N du ≤
        modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N duStar := h hdu
    rw [modeBhattacharyyaPhi_def, modeBhattacharyyaPhi_def,
      gaussianBhattacharyyaPhi_le_gaussianBhattacharyyaPhi_same_cov_iff] at hle
    simpa [outputMeanDiff_def] using hle
  · have hle :
        let d := outputMeanDiff Mh Mf uNomH uNomF Eh Ef N du
        let dStar := outputMeanDiff Mh Mf uNomH uNomF Eh Ef N duStar
        dotProduct d ((stackedOutputCov Mh N + stackedOutputCov Mf N)⁻¹ *ᵥ d) ≤
          dotProduct dStar ((stackedOutputCov Mh N + stackedOutputCov Mf N)⁻¹ *ᵥ dStar) := h hdu
    change modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N du ≤
      modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N duStar
    rw [modeBhattacharyyaPhi_def, modeBhattacharyyaPhi_def,
      gaussianBhattacharyyaPhi_le_gaussianBhattacharyyaPhi_same_cov_iff]
    simpa [outputMeanDiff_def] using hle

private lemma dotProduct_mulVec_symm_of_posDef {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (u v : ι → ℝ) :
    dotProduct u (W *ᵥ v) = dotProduct v (W *ᵥ u) := by
  have hWT : Wᵀ = W := by simpa [Matrix.IsHermitian] using hW.isHermitian
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWT, dotProduct_comm]

private lemma mahalanobis_coord_step {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (d₀ : ι → ℝ) (G : Matrix ι κ ℝ) (u : κ → ℝ) (e : κ) {γ : ℝ} (hu : |u e| ≤ γ) :
    ∃ s ∈ ({γ, -γ} : Set ℝ),
      dotProduct (d₀ + G *ᵥ u) (W *ᵥ (d₀ + G *ᵥ u)) ≤
        dotProduct (d₀ + G *ᵥ Function.update u e s)
          (W *ᵥ (d₀ + G *ᵥ Function.update u e s)) := by
  have hub : -γ ≤ u e ∧ u e ≤ γ := abs_le.mp hu
  let col : ι → ℝ := fun i ↦ G i e
  let cur : ι → ℝ := d₀ + G *ᵥ u
  have hstep : ∀ s : ℝ, dotProduct (d₀ + G *ᵥ Function.update u e s)
      (W *ᵥ (d₀ + G *ᵥ Function.update u e s)) =
      dotProduct cur (W *ᵥ cur) + 2 * (s - u e) * dotProduct cur (W *ᵥ col) +
        (s - u e) ^ 2 * dotProduct col (W *ᵥ col) := fun s ↦ by
    have hvec : d₀ + G *ᵥ Function.update u e s = cur + (s - u e) • col := by
      ext i; simp only [cur, col, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self,
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      ring
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
      dotProduct_mulVec_symm_of_posDef hW col cur, smul_eq_mul]; ring
  have hpick : ∀ s : ℝ, 0 ≤ (s - u e) * dotProduct cur (W *ᵥ col) →
      dotProduct cur (W *ᵥ cur) ≤ dotProduct (d₀ + G *ᵥ Function.update u e s)
        (W *ᵥ (d₀ + G *ᵥ Function.update u e s)) := fun s hs ↦ by
    rw [hstep s]
    have h1 : 0 ≤ 2 * (s - u e) * dotProduct cur (W *ᵥ col) := by linarith
    have h2 : 0 ≤ (s - u e) ^ 2 * dotProduct col (W *ᵥ col) :=
      mul_nonneg (sq_nonneg _) (hW.posSemidef.dotProduct_mulVec_nonneg col)
    linarith
  by_cases hlin : 0 ≤ dotProduct cur (W *ᵥ col)
  · exact ⟨γ, Set.mem_insert _ _, hpick γ (mul_nonneg (sub_nonneg.mpr hub.2) hlin)⟩
  · exact ⟨-γ, Set.mem_insert_of_mem _ rfl,
      hpick (-γ) (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hub.1) (le_of_not_ge hlin))⟩

/-- **Bang-bang extreme-point optimality for `modeBhattacharyyaPhi`**: for every feasible
perturbation `du ∈ feasiblePerturbationSet N np γ` (`0 ≤ γ`), a bang-bang vertex perturbation
`duBB` (`duBB k j ∈ {γ, -γ}`) achieves at least as large a Bhattacharyya distance. -/
theorem exists_bangBang_dominating_modeBhattacharyyaPhi {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    {Mh : DiscreteStateSpace nxh nu nz} {Mf : DiscreteStateSpace nxf nu nz}
    (hMh : Mh.IsWellPosed) (hMf : Mf.IsWellPosed)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    {du : Fin N → np → ℝ} (hdu : du ∈ feasiblePerturbationSet N np γ) :
    ∃ duBB : Fin N → np → ℝ, (∀ k j, duBB k j = γ ∨ duBB k j = -γ) ∧
      duBB ∈ feasiblePerturbationSet N np γ ∧
      modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N du ≤
        modeBhattacharyyaPhi Mh Mf uNomH uNomF Eh Ef N duBB := by
  classical
  let d₀ := stackedOutputMean Mh N uNomH - stackedOutputMean Mf N uNomF
  let ΔG := stackedMarkovMatrix Mh Eh N - stackedMarkovMatrix Mf Ef N
  let W := (stackedOutputCov Mh N + stackedOutputCov Mf N)⁻¹
  have hW : W.PosDef := ((posDef_stackedOutputCov hMh N).add (posDef_stackedOutputCov hMf N)).inv
  let toFlat : (Fin N → np → ℝ) → (Fin N × np → ℝ) := fun x q ↦ x q.1 q.2
  let ofFlat : (Fin N × np → ℝ) → (Fin N → np → ℝ) := fun v k j ↦ v (k, j)
  have hclaim : ∀ S : Finset (Fin N × np), ∃ v : Fin N × np → ℝ,
      (∀ q, |v q| ≤ γ) ∧ (∀ q ∈ S, v q = γ ∨ v q = -γ) ∧
      dotProduct (d₀ + ΔG *ᵥ toFlat du) (W *ᵥ (d₀ + ΔG *ᵥ toFlat du)) ≤
        dotProduct (d₀ + ΔG *ᵥ v) (W *ᵥ (d₀ + ΔG *ᵥ v)) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      exact ⟨toFlat du, fun q ↦ hdu q.1 q.2, fun _ h ↦ (Finset.notMem_empty _ h).elim, le_rfl⟩
    | @insert e S he ih =>
      obtain ⟨v, hv_feas, hv_bb, hv_le⟩ := ih
      obtain ⟨s, hs_mem, hs_le⟩ := mahalanobis_coord_step hW d₀ ΔG v e (hv_feas e)
      have hs_abs : |s| ≤ γ := by
        rcases hs_mem with rfl | hneg
        · simp [abs_of_nonneg hγ]
        · rw [Set.mem_singleton_iff] at hneg; subst hneg; simp [abs_of_nonneg hγ]
      refine ⟨Function.update v e s, fun q ↦ ?_, fun q hq ↦ ?_, hv_le.trans hs_le⟩
      · by_cases hqe : q = e <;> [subst hqe; rw [Function.update_of_ne hqe]] <;>
          [simpa using hs_abs; exact hv_feas q]
      · rcases Finset.mem_insert.mp hq with rfl | hqS
        · rw [Function.update_self]; simpa using hs_mem
        · rw [Function.update_of_ne (fun h ↦ by subst h; exact he hqS)]; exact hv_bb q hqS
  obtain ⟨v, hv_feas, hv_bb, hv_le⟩ := hclaim Finset.univ
  refine ⟨ofFlat v, fun k j ↦ hv_bb (k, j) (Finset.mem_univ _), fun k j ↦ hv_feas (k, j), ?_⟩
  rw [modeBhattacharyyaPhi_def, modeBhattacharyyaPhi_def,
    gaussianBhattacharyyaPhi_le_gaussianBhattacharyyaPhi_same_cov_iff]
  dsimp only
  rw [← outputMeanDiff_def, ← outputMeanDiff_def,
    outputMeanDiff_eq_affine Mh Mf uNomH uNomF Eh Ef N du,
    outputMeanDiff_eq_affine Mh Mf uNomH uNomF Eh Ef N (ofFlat v)]
  exact hv_le

/-- **Existence of a bang-bang optimal perturbation sequence for Eq. (24)**:
for every `γ ≥ 0`, the global minimum of `modeBhattacharyyaBound` over
`feasiblePerturbationSet N np γ` is attained at a bang-bang vertex `duStar k j ∈ {γ, -γ}`. -/
theorem exists_bangBang_optimal_perturbation_bound {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (ph pf : ℝ) {Mh : DiscreteStateSpace nxh nu nz} {Mf : DiscreteStateSpace nxf nu nz}
    (hMh : Mh.IsWellPosed) (hMf : Mf.IsWellPosed)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ duStar : Fin N → np → ℝ,
      (∀ k j, duStar k j = γ ∨ duStar k j = -γ) ∧
      duStar ∈ feasiblePerturbationSet N np γ ∧
      IsMinOn (modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N)
        (feasiblePerturbationSet N np γ) duStar := by
  obtain ⟨du₀, hdu₀_mem, hdu₀_min⟩ :=
    exists_optimal_perturbation_bound ph pf Mh Mf uNomH uNomF Eh Ef N hγ
  obtain ⟨duBB, hduBB_bb, hduBB_mem, hphi_le⟩ :=
    exists_bangBang_dominating_modeBhattacharyyaPhi hMh hMf uNomH uNomF Eh Ef N hγ hdu₀_mem
  refine ⟨duBB, hduBB_bb, hduBB_mem, fun du hdu ↦ ?_⟩
  have hle : modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N duBB ≤
      modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N du₀ := by
    rw [modeBhattacharyyaBound_def, modeBhattacharyyaBound_def]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg hphi_le)) (Real.sqrt_nonneg _)
  exact hle.trans (hdu₀_min hdu)

end PerturbationOptimization

/-! ### 5. Passive Trigger Indicator, Tradeoff Monotonicity, and Harmonic Comparison -/

section TradeoffAndHarmonicComparison

/-- Passive FCL proximity indicator $m = |I_i^{\mathrm{ref}} - \zeta_U|$ (`Remark`,
`Body.tex:356-360`) used to gate activation of the perturbation sequence $\Delta u$. -/
def passiveFaultIndicator {ι : Type*} (iRef zetaU : ι → ℝ) (j : ι) : ℝ :=
  |iRef j - zetaU j|

lemma passiveFaultIndicator_def {ι : Type*} (iRef zetaU : ι → ℝ) :
    passiveFaultIndicator iRef zetaU = fun j ↦ |iRef j - zetaU j| := by rfl

@[simp, grind =] lemma passiveFaultIndicator_apply {ι : Type*} (iRef zetaU : ι → ℝ) (j : ι) :
    passiveFaultIndicator iRef zetaU j = |iRef j - zetaU j| := by rfl

/-- The passive fault indicator vanishes identically iff $I_i^{\mathrm{ref}} = \zeta_U$. -/
theorem passiveFaultIndicator_eq_zero_iff {ι : Type*} (iRef zetaU : ι → ℝ) :
    passiveFaultIndicator iRef zetaU = 0 ↔ iRef = zetaU := by
  simp only [funext_iff, passiveFaultIndicator_apply, Pi.zero_apply, abs_eq_zero, sub_eq_zero]

/-- Optimal Bhattacharyya risk bound $\hat{J}_d^*(\gamma)$ over `feasiblePerturbationSet`. -/
noncomputable def optimalBhattacharyyaBound {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (ph pf : ℝ) (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (γ : ℝ) : ℝ :=
  sInf ((modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N) ''
    feasiblePerturbationSet N np γ)

lemma optimalBhattacharyyaBound_def {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (ph pf : ℝ) (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) (γ : ℝ) :
    optimalBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N γ =
      sInf ((modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N) ''
        feasiblePerturbationSet N np γ) := by rfl

/-- **Section IV-A Detection-Performance Tradeoff (`Body.tex:412-414`)**: increasing `0 ≤ γ₁ ≤ γ₂`
monotonically decreases the optimal Bhattacharyya risk bound $\hat{J}_d^*(\gamma)$. -/
theorem optimalBhattacharyyaBound_antitone_in_bound {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (ph pf : ℝ) (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    optimalBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N γ₂ ≤
      optimalBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N γ₁ := by
  have hsub : feasiblePerturbationSet N np γ₁ ⊆ feasiblePerturbationSet N np γ₂ :=
    fun _ hdu k j ↦ (hdu k j).trans hγ
  have hne : ((modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N) ''
      feasiblePerturbationSet N np γ₁).Nonempty :=
    (nonempty_feasiblePerturbationSet N np hγ₁).image _
  have hbdd : BddBelow ((modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N) ''
      feasiblePerturbationSet N np γ₂) :=
    ⟨0, by rintro _ ⟨du, _, rfl⟩; rw [modeBhattacharyyaBound_def]; positivity⟩
  exact csInf_le_csInf hbdd hne (Set.image_mono hsub)

/-- **Strict superiority of active perturbation over passive detection (`γ = 0`)**: whenever
`0 < ph`, `0 < pf`, `0 < γ`, both modes are well-posed, and the differential impulse-response
matrix `stackedMarkovMatrix Mh Eh N - stackedMarkovMatrix Mf Ef N` is nonzero, there exists
`du ∈ feasiblePerturbationSet N np γ` strictly improving on `du = 0`. -/
theorem exists_strictly_better_than_passive_of_diffMarkov_ne_zero {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    {ph pf : ℝ} (hph : 0 < ph) (hpf : 0 < pf)
    {Mh : DiscreteStateSpace nxh nu nz} {Mf : DiscreteStateSpace nxf nu nz}
    (hMh : Mh.IsWellPosed) (hMf : Mf.IsWellPosed)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hG : stackedMarkovMatrix Mh Eh N - stackedMarkovMatrix Mf Ef N ≠ 0) :
    ∃ du ∈ feasiblePerturbationSet N np γ,
      modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N du <
        modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N 0 := by
  classical
  let d₀ := stackedOutputMean Mh N uNomH - stackedOutputMean Mf N uNomF
  let ΔG := stackedMarkovMatrix Mh Eh N - stackedMarkovMatrix Mf Ef N
  let W := (stackedOutputCov Mh N + stackedOutputCov Mf N)⁻¹
  have hW : W.PosDef := ((posDef_stackedOutputCov hMh N).add (posDef_stackedOutputCov hMf N)).inv
  obtain ⟨p₀, q₀, hpq⟩ : ∃ (p : Fin (N + 1) × nz) (q : Fin N × np), ΔG p q ≠ 0 := by
    by_contra! hall; exact hG (Matrix.ext fun p q ↦ hall p q)
  let col : Fin (N + 1) × nz → ℝ := fun p ↦ ΔG p q₀
  have hcol_pos : 0 < dotProduct col (W *ᵥ col) :=
    hW.dotProduct_mulVec_pos (fun h ↦ hpq (congrFun h p₀))
  let spike (s : ℝ) : Fin N → np → ℝ := fun k j ↦ if (k, j) = q₀ then s else 0
  have hd_spike : ∀ s : ℝ,
      d₀ + ΔG *ᵥ (fun q : Fin N × np ↦ spike s q.1 q.2) = d₀ + s • col := fun s ↦ by
    ext p; simp only [spike, col, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₀),
      Finset.sum_eq_zero fun q hq ↦ by simp [Finset.ne_of_mem_erase hq]]
    simp [mul_comm]
  have hpar : dotProduct (d₀ + γ • col) (W *ᵥ (d₀ + γ • col)) +
      dotProduct (d₀ - γ • col) (W *ᵥ (d₀ - γ • col)) =
      2 * dotProduct d₀ (W *ᵥ d₀) + 2 * γ ^ 2 * dotProduct col (W *ᵥ col) := by
    rw [sub_eq_add_neg, ← neg_smul, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
      dotProduct_mulVec_symm_of_posDef hW col d₀, smul_eq_mul]; ring
  have hstrict : dotProduct d₀ (W *ᵥ d₀) < dotProduct (d₀ + γ • col) (W *ᵥ (d₀ + γ • col)) ∨
      dotProduct d₀ (W *ᵥ d₀) < dotProduct (d₀ + (-γ) • col) (W *ᵥ (d₀ + (-γ) • col)) := by
    have h2 : 0 < 2 * γ ^ 2 * dotProduct col (W *ᵥ col) := by positivity
    rw [neg_smul, ← sub_eq_add_neg]; by_contra! hboth; linarith
  have hd0_eq : outputMeanDiff Mh Mf uNomH uNomF Eh Ef N 0 = d₀ := by
    rw [outputMeanDiff_eq_affine Mh Mf uNomH uNomF Eh Ef N 0]
    change d₀ + ΔG *ᵥ (0 : Fin N × np → ℝ) = d₀; rw [Matrix.mulVec_zero, add_zero]
  have hfinish : ∀ s : ℝ, |s| ≤ γ →
      dotProduct d₀ (W *ᵥ d₀) < dotProduct (d₀ + s • col) (W *ᵥ (d₀ + s • col)) →
      ∃ du ∈ feasiblePerturbationSet N np γ,
        modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N du <
          modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N 0 := fun s hs hlt ↦ by
    refine ⟨spike s, fun k j ↦ by dsimp only [spike]; split_ifs <;> simp [hs, hγ.le], ?_⟩
    rw [modeBhattacharyyaBound_def, modeBhattacharyyaBound_def,
      mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr (mul_pos hph hpf)), Real.exp_lt_exp, neg_lt_neg_iff,
      lt_iff_not_ge, modeBhattacharyyaPhi_def, modeBhattacharyyaPhi_def,
      gaussianBhattacharyyaPhi_le_gaussianBhattacharyyaPhi_same_cov_iff]
    have hdiff := outputMeanDiff_eq_affine Mh Mf uNomH uNomF Eh Ef N (spike s)
    dsimp only
    rw [← outputMeanDiff_def, ← outputMeanDiff_def, hd0_eq, hdiff, hd_spike s]; linarith
  exact hstrict.elim (hfinish γ (by simp [abs_of_pos hγ])) (hfinish (-γ) (by simp [abs_of_pos hγ]))

/-- Feasible perturbation set restricted to linear combinations of $3^{\mathrm{rd}}$,
$5^{\mathrm{th}}$, and $7^{\mathrm{th}}$ harmonics (`Section IV-C`, `Body.tex:444-446`). -/
def harmonicPerturbationSet (N : ℕ) (np : Type*) (γ ω₀ Ts : ℝ) : Set (Fin N → np → ℝ) :=
  {du ∈ feasiblePerturbationSet N np γ |
    ∃ a₃ b₃ a₅ b₅ a₇ b₇ : np → ℝ, ∀ k : Fin N, ∀ j : np,
      let t := (k.val : ℝ) * Ts
      du k j = a₃ j * Real.cos (3 * ω₀ * t) + b₃ j * Real.sin (3 * ω₀ * t) +
        a₅ j * Real.cos (5 * ω₀ * t) + b₅ j * Real.sin (5 * ω₀ * t) +
        a₇ j * Real.cos (7 * ω₀ * t) + b₇ j * Real.sin (7 * ω₀ * t)}

/-- **Section IV-C Comparison with Harmonic Injection (`Body.tex:444-446`)**: for `γ ≥ 0`, the
optimal Bhattacharyya risk bound over the unrestricted $\ell_\infty$ box is at most that of
$3^{\mathrm{rd}}/5^{\mathrm{th}}/7^{\mathrm{th}}$-harmonic injection. -/
theorem optimalBhattacharyyaBound_le_harmonic {nxh nxf nu nz np : Type*}
    [Fintype nxh] [DecidableEq nxh] [Fintype nxf] [DecidableEq nxf]
    [Fintype nu] [Fintype nz] [DecidableEq nz] [Fintype np]
    (ph pf : ℝ) (Mh : DiscreteStateSpace nxh nu nz) (Mf : DiscreteStateSpace nxf nu nz)
    (uNomH uNomF : ℕ → nu → ℝ) (Eh Ef : Matrix nu np ℝ) (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (ω₀ Ts : ℝ) :
    optimalBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N γ ≤
      sInf ((modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N) ''
        harmonicPerturbationSet N np γ ω₀ Ts) := by
  have hsub : harmonicPerturbationSet N np γ ω₀ Ts ⊆ feasiblePerturbationSet N np γ :=
    fun _ h ↦ h.1
  have hne : ((modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N) ''
      harmonicPerturbationSet N np γ ω₀ Ts).Nonempty :=
    ⟨modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N 0, 0,
      ⟨fun _ _ ↦ by simpa using hγ, 0, 0, 0, 0, 0, 0, fun _ _ ↦ by simp⟩, rfl⟩
  have hbdd : BddBelow ((modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF Eh Ef N) ''
      feasiblePerturbationSet N np γ) :=
    ⟨0, by rintro _ ⟨du, _, rfl⟩; rw [modeBhattacharyyaBound_def]; positivity⟩
  exact csInf_le_csInf hbdd hne (Set.image_mono hsub)

end TradeoffAndHarmonicComparison

/-! ### 6. End-to-End Instantiation on `paperInverterCircuit` -/

section PaperInverterEndToEnd

/-- **Sharpness of `2 ≤ N` on discretized inverter modes**: at horizon `N = 1`, the one-step
impulse-response blocks $C_h B_h E$ and $C_f B_f E$ coincide identically for every
`p : InverterCircuit` and `Ts : ℝ`, so `stackedMarkovMatrix Mh E 1` equals
`stackedMarkovMatrix Mf E 1`. -/
theorem inverter_diffMarkov_one_eq_zero (p : InverterCircuit) (Ts : ℝ)
    (mean0H : Fin 6 → ℝ) (cov0H covWH : Matrix (Fin 6) (Fin 6) ℝ)
    (mean0F : Fin 4 → ℝ) (cov0F covWF : Matrix (Fin 4) (Fin 4) ℝ)
    (covV : Matrix (Fin 2) (Fin 2) ℝ) :
    stackedMarkovMatrix (faultFreeDiscreteMode p Ts mean0H cov0H covWH covV)
        inverterPerturbationMatrix 1 -
      stackedMarkovMatrix (faultyDiscreteMode p Ts mean0F cov0F covWF covV)
        inverterPerturbationMatrix 1 = 0 := by
  ext ⟨t, r⟩ ⟨k, c⟩
  fin_cases t <;> fin_cases r <;> fin_cases k <;> fin_cases c <;>
    simp [stackedMarkovMatrix_apply, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_four]

/-- **No active improvement at `N = 1` on discretized inverter modes**: because
$C_h B_h E = C_f B_f E$, `modeBhattacharyyaBound` at horizon `N = 1` is independent of the
perturbation `du` and equals the passive (`du = 0`) bound. -/
theorem inverter_horizon_one_bound_eq_passive (ph pf : ℝ) (p : InverterCircuit) (Ts : ℝ)
    (mean0H : Fin 6 → ℝ) (cov0H covWH : Matrix (Fin 6) (Fin 6) ℝ)
    (mean0F : Fin 4 → ℝ) (cov0F covWF : Matrix (Fin 4) (Fin 4) ℝ)
    (covV : Matrix (Fin 2) (Fin 2) ℝ)
    (uNomH uNomF : ℕ → Fin 4 → ℝ) (du : Fin 1 → Fin 2 → ℝ) :
    let Mh := faultFreeDiscreteMode p Ts mean0H cov0H covWH covV
    let Mf := faultyDiscreteMode p Ts mean0F cov0F covWF covV
    modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF
        inverterPerturbationMatrix inverterPerturbationMatrix 1 du =
      modeBhattacharyyaBound ph pf Mh Mf uNomH uNomF
        inverterPerturbationMatrix inverterPerturbationMatrix 1 0 := by
  intro Mh Mf
  have hdiff : outputMeanDiff Mh Mf uNomH uNomF
      inverterPerturbationMatrix inverterPerturbationMatrix 1 du =
      outputMeanDiff Mh Mf uNomH uNomF
        inverterPerturbationMatrix inverterPerturbationMatrix 1 0 := by
    rw [outputMeanDiff_eq_affine, outputMeanDiff_eq_affine,
      inverter_diffMarkov_one_eq_zero p Ts mean0H cov0H covWH mean0F cov0F covWF covV,
      Matrix.zero_mulVec, Matrix.zero_mulVec]
  simp only [modeBhattacharyyaBound_def, modeBhattacharyyaPhi_def, gaussianBhattacharyyaPhi_def]
  have hmean :
      (WithLp.toLp 2 (stackedOutputMean Mh 1
          (perturbedInput uNomH inverterPerturbationMatrix (extendPerturbation 1 du)))).ofLp -
        (WithLp.toLp 2 (stackedOutputMean Mf 1
          (perturbedInput uNomF inverterPerturbationMatrix (extendPerturbation 1 du)))).ofLp =
      (WithLp.toLp 2 (stackedOutputMean Mh 1
          (perturbedInput uNomH inverterPerturbationMatrix (extendPerturbation 1 0)))).ofLp -
        (WithLp.toLp 2 (stackedOutputMean Mf 1
          (perturbedInput uNomF inverterPerturbationMatrix (extendPerturbation 1 0)))).ofLp := by
    simpa [outputMeanDiff_def] using hdiff
  rw [hmean]

/-- **End-to-end active fault detection theorem on `paperInverterCircuit` (`Section IV`,
`Body.tex:407-414`)**: for `T_s = 10^{-3}`, `p_{0|h} = p_{0|f} = 1/2`, `N ≥ 2`, and `γ > 0`,
there exists a feasible perturbation strictly improving the Bhattacharyya bound over `du = 0`. -/
theorem paperInverter_active_perturbation_strictly_improves_passive
    (uNomH uNomF : ℕ → Fin 4 → ℝ) {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ : 0 < γ) :
    let Mh := faultFreeDiscreteMode paperInverterCircuit (1 / 1000) 0 1 1 1
    let Mf := faultyDiscreteMode paperInverterCircuit (1 / 1000) 0 1 1 1
    ∃ du ∈ feasiblePerturbationSet N (Fin 2) γ,
      detectionObjective (1 / 2) (1 / 2)
        (horizonOutputGaussian Mh uNomH inverterPerturbationMatrix N du)
        (horizonOutputGaussian Mf uNomF inverterPerturbationMatrix N du)
        zeroOneModeLoss
        (mapModeDetector (1 / 2) (1 / 2)
          (multivariateGaussianPDFReal
            (WithLp.toLp 2 (stackedOutputMean Mh N
              (perturbedInput uNomH inverterPerturbationMatrix (extendPerturbation N du))))
            (stackedOutputCov Mh N))
          (multivariateGaussianPDFReal
            (WithLp.toLp 2 (stackedOutputMean Mf N
              (perturbedInput uNomF inverterPerturbationMatrix (extendPerturbation N du))))
            (stackedOutputCov Mf N))) ≤
        modeBhattacharyyaBound (1 / 2) (1 / 2) Mh Mf uNomH uNomF
          inverterPerturbationMatrix inverterPerturbationMatrix N du ∧
      modeBhattacharyyaBound (1 / 2) (1 / 2) Mh Mf uNomH uNomF
          inverterPerturbationMatrix inverterPerturbationMatrix N du <
        modeBhattacharyyaBound (1 / 2) (1 / 2) Mh Mf uNomH uNomF
          inverterPerturbationMatrix inverterPerturbationMatrix N 0 := by
  intro Mh Mf
  have hMh : Mh.IsWellPosed := by
    simp only [Mh, faultFreeDiscreteMode_def, DiscreteStateSpace.isWellPosed_iff]
    exact ⟨PosDef.one.posSemidef, PosDef.one.posSemidef, PosDef.one⟩
  have hMf : Mf.IsWellPosed := by
    simp only [Mf, faultyDiscreteMode_def, DiscreteStateSpace.isWellPosed_iff]
    exact ⟨PosDef.one.posSemidef, PosDef.one.posSemidef, PosDef.one⟩
  have hG : stackedMarkovMatrix Mh inverterPerturbationMatrix N -
      stackedMarkovMatrix Mf inverterPerturbationMatrix N ≠ 0 := by
    intro h0
    have hent := congrFun (congrFun h0 (⟨2, Nat.succ_le_succ hN⟩, 0)) (⟨0, by omega⟩, 0)
    simp only [Matrix.sub_apply, Matrix.zero_apply, stackedMarkovMatrix_apply,
      show (⟨0, by omega⟩ : Fin N).val < (⟨2, Nat.succ_le_succ hN⟩ : Fin (N + 1)).val from
        by norm_num,
      Nat.reduceSub, pow_one, Mh, Mf, faultFreeDiscreteMode_A, faultFreeDiscreteMode_B,
      faultFreeDiscreteMode_C, faultyDiscreteMode_A, faultyDiscreteMode_B, faultyDiscreteMode_C,
      eulerDiscA_apply, eulerDiscB_apply, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_four,
      paperInverterCircuit_def] at hent
    norm_num at hent
  obtain ⟨du, hdu_feas, hdu_lt⟩ :=
    exists_strictly_better_than_passive_of_diffMarkov_ne_zero
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      hMh hMf uNomH uNomF inverterPerturbationMatrix inverterPerturbationMatrix N hγ hG
  exact ⟨du, hdu_feas,
    detectionObjective_map_horizonOutputGaussian_le
      (by norm_num) (by norm_num) (by norm_num) hMh hMf uNomH uNomF
      inverterPerturbationMatrix inverterPerturbationMatrix N du
      isUnitBoundedModeLoss_zeroOneModeLoss,
    hdu_lt⟩

/-- **Example 1 (`Body.tex:259-261`)**: specialization of
`paperInverter_active_perturbation_strictly_improves_passive` at horizon `N = 8`, perturbation
budget `γ = 1 / 2`, and equal priors `p_{0|h} = p_{0|f} = 1 / 2`. -/
theorem paperInverter_example1_active_improves_passive
    (uNomH uNomF : ℕ → Fin 4 → ℝ) :
    let Mh := faultFreeDiscreteMode paperInverterCircuit (1 / 1000) 0 1 1 1
    let Mf := faultyDiscreteMode paperInverterCircuit (1 / 1000) 0 1 1 1
    ∃ du ∈ feasiblePerturbationSet 8 (Fin 2) (1 / 2),
      detectionObjective (1 / 2) (1 / 2)
        (horizonOutputGaussian Mh uNomH inverterPerturbationMatrix 8 du)
        (horizonOutputGaussian Mf uNomF inverterPerturbationMatrix 8 du)
        zeroOneModeLoss
        (mapModeDetector (1 / 2) (1 / 2)
          (multivariateGaussianPDFReal
            (WithLp.toLp 2 (stackedOutputMean Mh 8
              (perturbedInput uNomH inverterPerturbationMatrix
                (extendPerturbation 8 du))))
            (stackedOutputCov Mh 8))
          (multivariateGaussianPDFReal
            (WithLp.toLp 2 (stackedOutputMean Mf 8
              (perturbedInput uNomF inverterPerturbationMatrix
                (extendPerturbation 8 du))))
            (stackedOutputCov Mf 8))) ≤
        modeBhattacharyyaBound (1 / 2) (1 / 2) Mh Mf uNomH uNomF
          inverterPerturbationMatrix inverterPerturbationMatrix 8 du ∧
      modeBhattacharyyaBound (1 / 2) (1 / 2) Mh Mf uNomH uNomF
          inverterPerturbationMatrix inverterPerturbationMatrix 8 du <
        modeBhattacharyyaBound (1 / 2) (1 / 2) Mh Mf uNomH uNomF
          inverterPerturbationMatrix inverterPerturbationMatrix 8 0 :=
  paperInverter_active_perturbation_strictly_improves_passive
    uNomH uNomF (by norm_num) (by norm_num)

end PaperInverterEndToEnd

attribute [nolint defsWithUnderscore]
  feasiblePerturbationSet passiveFaultIndicator optimalBhattacharyyaBound
  harmonicPerturbationSet

end Papers.arxiv_2209_06760

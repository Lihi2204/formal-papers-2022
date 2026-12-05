module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Théra, Jen-Chih Yao,
   "Primal Characterizations of Error Bounds for Composite-convex Inequalities",
   arXiv:2210.00307, https://arxiv.org/abs/2210.00307. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00307.GeneralErrorBounds

/-!
# Local Error Bound Modulus Formula and Three-Way Equivalence Criteria

This module formalizes Theorems 4.2, 4.3, and Corollary 4.1 of Wei, Théra, and Yao,
*Primal Characterizations of Error Bounds for Composite-convex Inequalities*
(`arXiv:2210.00307v1`), establishing the exact boundary-limsup modulus formula, the three-way
primal equivalence criteria, the global error bound equivalence for the lower Hadamard directional
derivative, and the smooth quadratic counterexamples for fixed-constant sufficiency, under standard
Lean axioms.

## Main declarations

- **Boundary-limsup characterization and exact local error bound modulus formula**:
  `localErrorBoundModulus_eq_limsup_primalExcessAt`,
  `hasLocalErrorBoundAt_iff_limsup_primalExcessAt_lt_top`.
- **Equivalence criteria and global error bounds of the lower Hadamard derivative**:
  `quadTestFun`, `quadTestFun_def`, `counterexample_theorem_four_three_same_constant`,
  `exists_ball_primalExcessAt_le_of_hasLocalErrorBoundWith`,
  `exists_ball_primalExcessAt_le_iff_exists_ball_infEDist_le`,
  `hasLocalErrorBoundWith_of_exists_ball_primalExcessAt_le`,
  `tfae_hasLocalErrorBoundAt_primalExcessAt_infEDist`,
  `localErrorBoundModulus_le_iff_forall_gt_exists_ball`,
  `localErrorBoundModulus_le_iff_forall_gt_exists_ball_infEDist`,
  `solSet_hadamardLowerDeriv_eq_posTangentConeAt`,
  `exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`,
  `counterexample_corollary_four_one_same_constant`,
  `hasLocalErrorBoundWith_of_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`,
  `hasLocalErrorBoundAt_iff_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`.

## Source correspondence

- Theorem 4.2 (Equation (4.13)):
  `hasLocalErrorBoundAt_iff_limsup_primalExcessAt_lt_top`,
  `localErrorBoundModulus_eq_limsup_primalExcessAt`.
- Theorem 4.3:
  `counterexample_theorem_four_three_same_constant`,
  `exists_ball_primalExcessAt_le_of_hasLocalErrorBoundWith`,
  `exists_ball_primalExcessAt_le_iff_exists_ball_infEDist_le`,
  `hasLocalErrorBoundWith_of_exists_ball_primalExcessAt_le`,
  `tfae_hasLocalErrorBoundAt_primalExcessAt_infEDist`,
  `localErrorBoundModulus_le_iff_forall_gt_exists_ball`,
  `localErrorBoundModulus_le_iff_forall_gt_exists_ball_infEDist`.
- Corollary 4.1:
  `solSet_hadamardLowerDeriv_eq_posTangentConeAt`,
  `exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`,
  `counterexample_corollary_four_one_same_constant`,
  `hasLocalErrorBoundWith_of_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`,
  `hasLocalErrorBoundAt_iff_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`.

## Mathematical remarks

- **Fixed-constant sufficiency in Theorem 4.3 and Corollary 4.1(ii)**:
  Theorem 4.3 fixes $\tau > 0$ up front and states that local error bound holding with constant
  $\tau$ is equivalent to the boundary excess bound
  $\mathbf{e}(\varphi'_H(x, \cdot)^{-1}(-\infty, 1], \mathbf{T}^B(\mathbf{S}_\varphi, x)) \le \tau$
  on $\mathrm{bd}(\mathbf{S}_\varphi) \cap \mathbf{B}(\bar{x}, \delta)$, and Corollary 4.1(ii)
  similarly asserts equivalence with the global error bound of $\varphi'_H(x, \cdot) \le 0$ with
  the same constant $\tau$. While the forward implication `(i) → (ii)` and `(ii) ↔ (iii)` hold
  with the exact constant $\tau$, the reverse implication from Theorem 4.1(ii) yields the constant
  $(\tau + \varepsilon + \tau\varepsilon) / (1 - \varepsilon - \tau\varepsilon) > \tau$, so only
  $\tau(\mathbf{S}_\varphi, \bar{x}) \le \tau$ (local error bound for every $\tau' > \tau$, and
  existential equivalence over $\exists \tau > 0$) follows in general. On $\mathbb{X} = \mathbb{R}$,
  the smooth potential $\varphi(x) = x - x^2$ (`quadTestFun`) at $\bar{x} = 0$ with $\tau = 1$
  satisfies all standing and local assumptions while $\mathbf{d}(x, \mathbf{S}_\varphi) = x >
  x - x^2$ for every $x \in (0, 1/2)$, so constant $\tau = 1$ is not attained on any ball around
  $0$ (`counterexample_theorem_four_three_same_constant`,
  `counterexample_corollary_four_one_same_constant`). See also `README.md` (`## Formalization
  Notes`).
-/

@[expose] public section

open Filter Function Metric Set
open scoped Topology Pointwise ENNReal NNReal

namespace Papers.arxiv_2210_00307

/-! ### Section 4.1d: Exact local error bound modulus formula via boundary limsup -/

section ModulusFormula

/-- Exact primal formula for the local error bound modulus: under the boundary zero-level,
epigraphical Shapiro contact, and sublevel Shapiro contact assumptions around
$\bar{x} \in \mathbf{S}_\varphi$ in a real Banach space,
$\tau(\mathbf{S}_\varphi, \bar{x}) = \limsup_{x \xrightarrow{\mathrm{bd}(\mathbf{S}_\varphi)}
\bar{x}} \mathbf{e}(\varphi'_H(x, \cdot)^{-1}(-\infty, 1], \mathbf{T}^B(\mathbf{S}_\varphi, x))$. -/
theorem localErrorBoundModulus_eq_limsup_primalExcessAt {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hbd : ∀ x ∈ frontier (solSet φ), φ x = 0)
    (hepi : HasEpiShapiroContactAt φ xBar)
    (hsh : HasFirstOrderShapiroContactAround (solSet φ) xBar) :
    localErrorBoundModulus φ xBar =
      Filter.limsup (primalExcessAt φ) (𝓝[frontier (solSet φ)] xBar) := by
  have hS_cl : IsClosed (solSet φ) := isClosed_solSet_of_lowerSemicontinuous hlsc
  rw [limsup_frontier_eq_iInf_biSup]
  set α : ℝ≥0∞ := ⨅ δ > (0 : ℝ), ⨆ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ, primalExcessAt φ x
  apply le_antisymm
  · by_cases hα : α = ⊤
    · rw [hα]; exact le_top
    · set a : ℝ := α.toReal
      have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
      have ha_eq : ENNReal.ofReal a = α := ENNReal.ofReal_toReal hα
      rw [← ha_eq]
      refine ENNReal.le_of_forall_pos_le_add fun ν hν _ ↦ ?_
      have hν_real : (0 : ℝ) < ν := NNReal.coe_pos.mpr hν
      set τ₁ : ℝ := a + (ν : ℝ) / 2
      set τ₂ : ℝ := a + (ν : ℝ)
      have hτ₁ : 0 < τ₁ := by positivity
      have hτ₁₂ : τ₁ < τ₂ := by dsimp [τ₁, τ₂]; linarith
      have hα_lt : α < ENNReal.ofReal τ₁ := by
        rw [← ha_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hτ₁).mpr (by dsimp [τ₁]; linarith)
      obtain ⟨r, hr_lt⟩ := iInf_lt_iff.mp hα_lt
      obtain ⟨hr, hsup_lt⟩ := iInf_lt_iff.mp hr_lt
      have hex : ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar r,
          primalExcessAt φ x ≤ ENNReal.ofReal τ₁ :=
        fun x hx ↦ (le_biSup (primalExcessAt φ) hx).trans hsup_lt.le
      have herr :=
        hasLocalErrorBoundWith_of_primalExcessAt_le hprop hlsc hxBar hbd hepi hτ₁ hr hex hτ₁₂
      calc
        localErrorBoundModulus φ xBar ≤ ENNReal.ofReal τ₂ :=
          localErrorBoundModulus_le_of_hasLocalErrorBoundWith herr
        _ ≤ ENNReal.ofReal a + ENNReal.ofReal (ν : ℝ) := ENNReal.ofReal_add_le
        _ = ENNReal.ofReal a + ↑ν := by simp
  · rw [localErrorBoundModulus_def]
    refine le_sInf fun q ⟨τ, _, herr, hq⟩ ↦ ?_
    rw [hq]
    obtain ⟨r, hr, H⟩ :=
      exists_radius_primalExcessAt_le_of_hasLocalErrorBoundWith hprop hxBar hsh herr
    refine iInf₂_le_of_le r hr (iSup₂_le fun x ⟨hx_fr, hx_ball⟩ ↦ ?_)
    have hxS : x ∈ solSet φ := hS_cl.closure_eq ▸ (hx_fr.1 : x ∈ closure (solSet φ))
    exact H x ⟨hxS, hx_ball⟩ (hbd x hx_fr)

/-- Boundary-limsup characterization of local error bounds: under the Shapiro contact and boundary
zero-level hypotheses at $\bar{x} \in \mathbf{S}_\varphi$, $\varphi(x) \le 0$ has a local error
bound at $\bar{x}$ if and only if
$\limsup_{x \xrightarrow{\mathrm{bd}(\mathbf{S}_\varphi)} \bar{x}}
\mathbf{e}(\varphi'_H(x, \cdot)^{-1}(-\infty, 1], \mathbf{T}^B(\mathbf{S}_\varphi, x)) < \infty$. -/
theorem hasLocalErrorBoundAt_iff_limsup_primalExcessAt_lt_top {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hbd : ∀ x ∈ frontier (solSet φ), φ x = 0)
    (hepi : HasEpiShapiroContactAt φ xBar)
    (hsh : HasFirstOrderShapiroContactAround (solSet φ) xBar) :
    HasLocalErrorBoundAt φ xBar ↔
      Filter.limsup (primalExcessAt φ) (𝓝[frontier (solSet φ)] xBar) < ⊤ := by
  rw [hasLocalErrorBoundAt_iff_localErrorBoundModulus_lt_top,
    localErrorBoundModulus_eq_limsup_primalExcessAt hprop hlsc hxBar hbd hepi hsh]

end ModulusFormula

/-! ### Section 4.1e: Quadratic counterexample, three-way equivalence, and global
directional bounds -/

section CounterexampleAndEquivalences

/-- Smooth quadratic test function $\varphi(x) = x - x^2$ on $\mathbb{R}$ (coerced to
$\overline{\mathbb{R}}$), witnessing that the boundary excess bound with constant $\tau = 1$ around
$\bar{x} = 0$ gives local error bound modulus $\tau(\mathbf{S}_\varphi, 0) = 1$ without attaining
local error-bound constant $\tau = 1$ on any neighborhood of $0$. -/
def quadTestFun (x : ℝ) : EReal := ((x - x ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `quadTestFun`. -/
theorem quadTestFun_def (x : ℝ) : quadTestFun x = ((x - x ^ 2 : ℝ) : EReal) := rfl

private theorem solSet_quadTestFun : solSet quadTestFun = (Set.Ioo (0 : ℝ) 1)ᶜ := by
  ext x
  simp only [mem_solSet_iff, quadTestFun_def, EReal.coe_nonpos, mem_compl_iff, mem_Ioo]
  constructor
  · intro h ⟨hx0, hx1⟩
    nlinarith
  · intro h
    by_cases hx0 : 0 < x
    · have hx1 : 1 ≤ x := not_lt.mp fun hlt ↦ h ⟨hx0, hlt⟩
      nlinarith
    · have hx0' : x ≤ 0 := not_lt.mp hx0
      nlinarith

private theorem frontier_solSet_quadTestFun :
    frontier (solSet quadTestFun) = {(0 : ℝ), (1 : ℝ)} := by
  rw [solSet_quadTestFun, frontier_compl, frontier_Ioo zero_lt_one]

private theorem frontier_solSet_quadTestFun_inter_ball_half :
    frontier (solSet quadTestFun) ∩ Metric.ball (0 : ℝ) (1 / 2) = {0} := by
  ext x
  rw [frontier_solSet_quadTestFun]
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, Metric.mem_ball, Real.dist_eq,
    sub_zero]
  constructor
  · rintro ⟨rfl | rfl, hlt⟩
    · rfl
    · norm_num at hlt
  · rintro rfl
    exact ⟨Or.inl rfl, by norm_num⟩

private theorem hadamardLowerDeriv_quadTestFun (u h : ℝ) :
    hadamardLowerDeriv quadTestFun u h = (((1 - 2 * u) * h : ℝ) : EReal) := by
  rw [hadamardLowerDeriv_def]
  have hp_pos : ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 h, 0 < p.1 :=
    tendsto_fst (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
  have hcongr :
      (fun p : ℝ × ℝ ↦ ((p.1⁻¹ : ℝ) : EReal) * (quadTestFun (u + p.1 • p.2) - quadTestFun u))
        =ᶠ[𝓝[>] (0 : ℝ) ×ˢ 𝓝 h]
      fun p : ℝ × ℝ ↦ (((1 - 2 * u) * p.2 - p.1 * p.2 ^ 2 : ℝ) : EReal) := by
    filter_upwards [hp_pos] with p hp
    simp only [quadTestFun_def, smul_eq_mul, ← EReal.coe_sub, ← EReal.coe_mul]
    congr 1
    field_simp [hp.ne']
    ring
  have hlim_real :
      Tendsto (fun p : ℝ × ℝ ↦ (1 - 2 * u) * p.2 - p.1 * p.2 ^ 2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 h) (𝓝 ((1 - 2 * u) * h)) := by
    have ht0 : Tendsto (fun p : ℝ × ℝ ↦ p.1) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 h) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hh0 : Tendsto (fun p : ℝ × ℝ ↦ p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 h) (𝓝 h) := tendsto_snd
    simpa using ((tendsto_const_nhds (x := 1 - 2 * u)).mul hh0).sub (ht0.mul (hh0.pow 2))
  have hlim :
      Tendsto (fun p : ℝ × ℝ ↦ (((1 - 2 * u) * p.2 - p.1 * p.2 ^ 2 : ℝ) : EReal))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 h) (𝓝 (((1 - 2 * u) * h : ℝ) : EReal)) :=
    ((EReal.continuous_coe_iff.mpr continuous_id).tendsto _).comp hlim_real
  have : (𝓝[>] (0 : ℝ) ×ˢ 𝓝 h).NeBot := by infer_instance
  rw [Filter.liminf_congr hcongr, hlim.liminf_eq]

private theorem posTangentConeAt_solSet_quadTestFun_zero :
    posTangentConeAt (solSet quadTestFun) 0 = Set.Iic (0 : ℝ) := by
  ext h
  simp only [mem_Iic]
  constructor
  · intro hh
    have hle := hadamardLowerDeriv_nonpos_of_mem_posTangentConeAt_solSet
      (φ := quadTestFun) (x := 0) (by simp [quadTestFun_def]) hh
    rw [hadamardLowerDeriv_quadTestFun] at hle
    simpa using EReal.coe_nonpos.mp hle
  · intro hh
    have hsub : Set.Iic (0 : ℝ) ⊆ solSet quadTestFun := by
      intro z hz
      rw [solSet_quadTestFun, mem_compl_iff, mem_Ioo]
      rintro ⟨hz0, -⟩
      linarith [mem_Iic.mp hz]
    refine tangentConeAt_mono hsub ?_
    have hmem : h - (0 : ℝ) ∈ posTangentConeAt (Set.Iic (0 : ℝ)) 0 :=
      VariationalAnalysis.sub_mem_posTangentConeAt_of_convex (convex_Iic 0) le_rfl hh
    simpa using hmem

private theorem quadTestFun_properties :
    VariationalAnalysis.IsProperPotential quadTestFun ∧
      LowerSemicontinuous quadTestFun ∧
      (0 : ℝ) ∈ solSet quadTestFun ∧
      (∀ x ∈ frontier (solSet quadTestFun), quadTestFun x = 0) ∧
      HasEpiShapiroContactAt quadTestFun 0 ∧
      HasFirstOrderShapiroContactAround (solSet quadTestFun) 0 ∧
      primalExcessAt quadTestFun 0 ≤ ENNReal.ofReal 1 ∧
      HasGlobalErrorBoundWith (hadamardLowerDeriv quadTestFun 0) 1 ∧
      ¬ HasLocalErrorBoundWith quadTestFun 0 1 := by
  have hprop : VariationalAnalysis.IsProperPotential quadTestFun :=
    ⟨fun z ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hcont : Continuous quadTestFun :=
    (EReal.continuous_coe_iff.mpr ((continuous_id.sub (continuous_pow 2))))
  have hlsc : LowerSemicontinuous quadTestFun := hcont.lowerSemicontinuous
  have hxBar : (0 : ℝ) ∈ solSet quadTestFun := by simp [mem_solSet_iff, quadTestFun_def]
  have hbd : ∀ x ∈ frontier (solSet quadTestFun), quadTestFun x = 0 := by
    rw [frontier_solSet_quadTestFun]
    rintro x (rfl | rfl) <;> simp [quadTestFun_def]
  have hxBar_dom : (0 : ℝ) ∈ effDom quadTestFun := solSet_subset_effDom quadTestFun hxBar
  have hepi : HasEpiShapiroContactAt quadTestFun 0 := by
    rw [hasEpiShapiroContactAt_iff_l1 hlsc hprop hxBar_dom]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun x α u β hx_epi hu_epi hx_b _ hu_b _ ↦ ?_⟩
    rw [mem_realEpigraph_iff, quadTestFun_def, EReal.coe_le_coe_iff] at hx_epi hu_epi
    rcases lt_or_eq_of_le hu_epi with hu_strict | hu_eq
    · have hopen : IsOpen {q : ℝ × ℝ | q.1 - q.1 ^ 2 < q.2} :=
        isOpen_lt (continuous_fst.sub (continuous_fst.pow 2)) continuous_snd
      have hsub_epi : {q : ℝ × ℝ | q.1 - q.1 ^ 2 < q.2} ⊆ realEpigraph quadTestFun := by
        rintro ⟨z, γ⟩ (h : z - z ^ 2 < γ)
        simp only [mem_realEpigraph_iff, quadTestFun_def, EReal.coe_le_coe_iff]
        exact h.le
      have hu_int : (u, β) ∈ interior (realEpigraph quadTestFun) :=
        mem_interior.mpr ⟨{q : ℝ × ℝ | q.1 - q.1 ^ 2 < q.2}, hsub_epi, hopen, hu_strict⟩
      refine ⟨(x - u, α - β), ?_, ?_⟩
      · rw [posTangentConeAt_of_mem_interior hu_int]
        exact mem_univ _
      · simp only [sub_self, norm_zero, abs_zero, add_zero, Real.norm_eq_abs]
        positivity
    · have hu_dom : u ∈ effDom quadTestFun := by
        simp only [mem_effDom_iff, quadTestFun_def]
        exact EReal.coe_lt_top _
      have hβ_eq : (quadTestFun u).toReal = β := by simp [quadTestFun_def, hu_eq]
      set p₂ : ℝ := max (α - β) ((1 - 2 * u) * (x - u))
      refine ⟨(x - u, p₂), ?_, ?_⟩
      · rw [← hβ_eq,
          posTangentConeAt_realEpigraph_eq_epigraph_hadamardLowerDeriv hprop.ne_bot hu_dom]
        simp only [mem_ofPred_eq, hadamardLowerDeriv_quadTestFun, EReal.coe_le_coe_iff]
        exact le_max_right _ _
      · simp only [sub_self, norm_zero, zero_add]
        rcases le_total ((1 - 2 * u) * (x - u)) (α - β) with hle | hge
        · have hp₂ : p₂ = α - β := max_eq_left hle
          rw [hp₂, sub_self, abs_zero]
          positivity
        · have hp₂ : p₂ = (1 - 2 * u) * (x - u) := max_eq_right hge
          have hdiff_le : (1 - 2 * u) * (x - u) - (α - β) ≤ (x - u) ^ 2 := by
            have hquad :
                (1 - 2 * u) * (x - u) - ((x - x ^ 2) - (u - u ^ 2)) = (x - u) ^ 2 := by ring
            linarith
          have habs_eq : |α - β - p₂| = (1 - 2 * u) * (x - u) - (α - β) := by
            rw [hp₂, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
          have hxu_lt : |x - u| ≤ ε := by
            have hx_lt : |x| < ε / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx_b
            have hu_lt : |u| < ε / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hu_b
            have htri : |x - u| ≤ |x| + |u| := by
              simpa [sub_eq_add_neg] using abs_add_le x (-u)
            linarith
          calc
            |α - β - p₂| ≤ (x - u) ^ 2 := habs_eq.trans_le hdiff_le
            _ = |x - u| * |x - u| := by rw [← sq_abs, sq]
            _ ≤ ε * |x - u| := mul_le_mul_of_nonneg_right hxu_lt (abs_nonneg _)
            _ ≤ ε * (‖x - u‖ + |α - β|) := by
                rw [Real.norm_eq_abs]
                nlinarith [abs_nonneg (α - β)]
  have hsh : HasFirstOrderShapiroContactAround (solSet quadTestFun) 0 := by
    rw [hasFirstOrderShapiroContactAround_iff]
    refine ⟨isClosed_solSet_of_lowerSemicontinuous hlsc, 1 / 2, by norm_num, fun x ⟨hxS, hx_b⟩ ↦ ?_⟩
    rw [hasFirstOrderShapiroContactAt_iff]
    refine ⟨isClosed_solSet_of_lowerSemicontinuous hlsc, hxS,
      fun ε hε ↦ ⟨1 / 2, by norm_num, fun z ⟨hzS, hz_b⟩ u ⟨huS, hu_b⟩ ↦ ?_⟩⟩
    have hx_lt : x < 1 / 2 := (le_abs_self x).trans_lt (by simpa [Real.dist_eq] using hx_b)
    have hz_lt1 : z < 1 := by
      have : z - x < 1 / 2 := (le_abs_self (z - x)).trans_lt (by simpa [Real.dist_eq] using hz_b)
      linarith
    have hu_lt1 : u < 1 := by
      have : u - x < 1 / 2 := (le_abs_self (u - x)).trans_lt (by simpa [Real.dist_eq] using hu_b)
      linarith
    have hz_nonpos : z ≤ 0 := by
      by_contra hz_pos
      exact (solSet_quadTestFun ▸ hzS) ⟨not_le.mp hz_pos, hz_lt1⟩
    have hu_nonpos : u ≤ 0 := by
      by_contra hu_pos
      exact (solSet_quadTestFun ▸ huS) ⟨not_le.mp hu_pos, hu_lt1⟩
    have hsub : Set.Iic (0 : ℝ) ⊆ solSet quadTestFun := by
      intro w hw
      rw [solSet_quadTestFun, mem_compl_iff, mem_Ioo]
      rintro ⟨hw0, -⟩
      linarith [mem_Iic.mp hw]
    have hmem : z - u ∈ posTangentConeAt (solSet quadTestFun) u :=
      tangentConeAt_mono hsub
        (VariationalAnalysis.sub_mem_posTangentConeAt_of_convex (convex_Iic 0) hu_nonpos hz_nonpos)
    rw [Metric.infDist_zero_of_mem hmem]
    positivity
  have hsol_deriv : solSet (hadamardLowerDeriv quadTestFun 0) = Set.Iic (0 : ℝ) := by
    ext h
    simp [mem_solSet_iff, hadamardLowerDeriv_quadTestFun]
  have hdir_est : ∀ h : ℝ,
      Metric.infEDist h (Set.Iic (0 : ℝ)) ≤
        ENNReal.ofReal 1 * (hadamardLowerDeriv quadTestFun 0 h).toENNReal := by
    intro h
    rw [hadamardLowerDeriv_quadTestFun]
    simp only [mul_zero, sub_zero, one_mul, ENNReal.ofReal_one]
    rcases le_or_gt h 0 with hh | hh
    · rw [Metric.infEDist_zero_of_mem hh]
      exact zero_le
    · calc
        Metric.infEDist h (Set.Iic (0 : ℝ)) ≤ edist h 0 :=
          Metric.infEDist_le_edist_of_mem (le_rfl : (0 : ℝ) ≤ 0)
        _ = ENNReal.ofReal h := by
          rw [edist_dist, Real.dist_eq, sub_zero, abs_of_pos hh]
  have hex0 : primalExcessAt quadTestFun 0 ≤ ENNReal.ofReal 1 := by
    rw [primalExcessAt_le_iff_forall_infEDist_le zero_lt_one hxBar,
      posTangentConeAt_solSet_quadTestFun_zero]
    exact hdir_est
  have hglob0 : HasGlobalErrorBoundWith (hadamardLowerDeriv quadTestFun 0) 1 := by
    rw [hasGlobalErrorBoundWith_iff, hsol_deriv]
    exact ⟨⟨0, le_rfl⟩, zero_lt_one, hdir_est⟩
  have hnot_err : ¬ HasLocalErrorBoundWith quadTestFun 0 1 := by
    intro herr
    rcases (hasLocalErrorBoundWith_coe_iff.mp herr).2.2 with ⟨δ, hδ, hball⟩
    set x : ℝ := min (δ / 2) (1 / 3)
    have hx_pos : 0 < x := lt_min (half_pos hδ) (by norm_num)
    have hx_le_third : x ≤ 1 / 3 := min_le_right _ _
    have hx_ball : x ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hd_ge : x ≤ Metric.infDist x {z : ℝ | z - z ^ 2 ≤ 0} := by
      refine (Metric.le_infDist ⟨0, by norm_num⟩).mpr fun z hz ↦ ?_
      simp only [mem_ofPred_eq] at hz
      rw [Real.dist_eq]
      by_cases hz0 : z ≤ 0
      · rw [abs_of_nonneg (by linarith)]
        linarith
      · have hz1 : 1 ≤ z := by nlinarith [not_le.mp hz0]
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hle_quad := hball x hx_ball
    have hquad_pos : 0 ≤ x - x ^ 2 := by nlinarith
    rw [one_mul, max_eq_left hquad_pos] at hle_quad
    nlinarith [sq_pos_of_pos hx_pos]
  exact ⟨hprop, hlsc, hxBar, hbd, hepi, hsh, hex0, hglob0, hnot_err⟩

/-- Fixed-constant counterexample on $\mathbb{X} = \mathbb{R}$ for `quadTestFun` at $\bar{x} = 0$
and $\tau = 1$: every standing and local hypothesis holds along with both boundary excess and
directional error-bound conditions at constant $\tau = 1$, yet `HasLocalErrorBoundWith quadTestFun
0 1` fails. -/
theorem counterexample_theorem_four_three_same_constant :
    VariationalAnalysis.IsProperPotential quadTestFun ∧
      LowerSemicontinuous quadTestFun ∧
      (0 : ℝ) ∈ solSet quadTestFun ∧
      (∀ x ∈ frontier (solSet quadTestFun), quadTestFun x = 0) ∧
      HasEpiShapiroContactAt quadTestFun 0 ∧
      HasFirstOrderShapiroContactAround (solSet quadTestFun) 0 ∧
      (∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet quadTestFun) ∩ Metric.ball 0 δ,
        primalExcessAt quadTestFun x ≤ ENNReal.ofReal 1) ∧
      (∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet quadTestFun) ∩ Metric.ball 0 δ,
        ∀ h : ℝ, Metric.infEDist h (posTangentConeAt (solSet quadTestFun) x) ≤
          ENNReal.ofReal 1 * (hadamardLowerDeriv quadTestFun x h).toENNReal) ∧
      ¬ HasLocalErrorBoundWith quadTestFun 0 1 := by
  rcases quadTestFun_properties with ⟨hprop, hlsc, hxBar, hbd, hepi, hsh, hex0, _, hnot_err⟩
  have hex_ball : ∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet quadTestFun) ∩ Metric.ball 0 δ,
      primalExcessAt quadTestFun x ≤ ENNReal.ofReal 1 := by
    refine ⟨1 / 2, by norm_num, fun x hx ↦ ?_⟩
    rw [frontier_solSet_quadTestFun_inter_ball_half, mem_singleton_iff] at hx
    rwa [hx]
  have hdir_ball : ∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet quadTestFun) ∩ Metric.ball 0 δ,
      ∀ h : ℝ, Metric.infEDist h (posTangentConeAt (solSet quadTestFun) x) ≤
        ENNReal.ofReal 1 * (hadamardLowerDeriv quadTestFun x h).toENNReal := by
    refine ⟨1 / 2, by norm_num, fun x hx ↦ ?_⟩
    rw [frontier_solSet_quadTestFun_inter_ball_half, mem_singleton_iff] at hx
    rw [hx]
    exact (primalExcessAt_le_iff_forall_infEDist_le zero_lt_one hxBar).mp hex0
  exact ⟨hprop, hlsc, hxBar, hbd, hepi, hsh, hex_ball, hdir_ball, hnot_err⟩

/-- Exact-constant forward implication from `HasLocalErrorBoundWith φ xBar τ` to the local boundary
primal excess bound with the same constant $\tau > 0$. -/
theorem exists_ball_primalExcessAt_le_of_hasLocalErrorBoundWith {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hbd : ∀ x ∈ frontier (solSet φ), φ x = 0)
    (hsh : HasFirstOrderShapiroContactAround (solSet φ) xBar)
    {τ : ℝ} (herr : HasLocalErrorBoundWith φ xBar τ) :
    ∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ,
      primalExcessAt φ x ≤ ENNReal.ofReal τ := by
  have hS_cl : IsClosed (solSet φ) := isClosed_solSet_of_lowerSemicontinuous hlsc
  obtain ⟨r, hr, H⟩ :=
    exists_radius_primalExcessAt_le_of_hasLocalErrorBoundWith hprop hxBar hsh herr
  refine ⟨r, hr, fun x ⟨hx_fr, hx_ball⟩ ↦ ?_⟩
  have hxS : x ∈ solSet φ := hS_cl.closure_eq ▸ hx_fr.1
  exact H x ⟨hxS, hx_ball⟩ (hbd x hx_fr)

/-- Exact-constant equivalence between the local boundary primal excess bound and the local boundary
directional-derivative distance bound for fixed $\tau > 0$. -/
theorem exists_ball_primalExcessAt_le_iff_exists_ball_infEDist_le {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) {xBar : X} {τ : ℝ} (hτ : 0 < τ) :
    (∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ,
      primalExcessAt φ x ≤ ENNReal.ofReal τ) ↔
    (∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ,
      ∀ h : X, Metric.infEDist h (posTangentConeAt (solSet φ) x) ≤
        ENNReal.ofReal τ * (hadamardLowerDeriv φ x h).toENNReal) := by
  have hS_cl : IsClosed (solSet φ) := isClosed_solSet_of_lowerSemicontinuous hlsc
  constructor
  · rintro ⟨δ, hδ, H⟩
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hxS : x ∈ solSet φ := hS_cl.closure_eq ▸ hx.1.1
    exact (primalExcessAt_le_iff_forall_infEDist_le hτ hxS).mp (H x hx)
  · rintro ⟨δ, hδ, H⟩
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hxS : x ∈ solSet φ := hS_cl.closure_eq ▸ hx.1.1
    exact (primalExcessAt_le_iff_forall_infEDist_le hτ hxS).mpr (H x hx)

/-- Sharp reverse implication from the local boundary primal excess bound with constant $\tau > 0$
to `HasLocalErrorBoundWith φ xBar τ'` for every $\tau' > \tau$. -/
theorem hasLocalErrorBoundWith_of_exists_ball_primalExcessAt_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hbd : ∀ x ∈ frontier (solSet φ), φ x = 0)
    (hepi : HasEpiShapiroContactAt φ xBar)
    {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : τ < τ')
    (hex : ∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ,
      primalExcessAt φ x ≤ ENNReal.ofReal τ) :
    HasLocalErrorBoundWith φ xBar τ' := by
  rcases hex with ⟨δ, hδ, H⟩
  exact hasLocalErrorBoundWith_of_primalExcessAt_le hprop hlsc hxBar hbd hepi hτ hδ H hτ'

/-- Existential three-way equivalence between local error bounds at $\bar{x}$, local boundary
primal excess bounds, and local boundary directional-derivative distance bounds. -/
theorem tfae_hasLocalErrorBoundAt_primalExcessAt_infEDist {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hbd : ∀ x ∈ frontier (solSet φ), φ x = 0)
    (hepi : HasEpiShapiroContactAt φ xBar)
    (hsh : HasFirstOrderShapiroContactAround (solSet φ) xBar) :
    [HasLocalErrorBoundAt φ xBar,
      ∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ,
        primalExcessAt φ x ≤ ENNReal.ofReal τ,
      ∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ,
        ∀ h : X, Metric.infEDist h (posTangentConeAt (solSet φ) x) ≤
          ENNReal.ofReal τ * (hadamardLowerDeriv φ x h).toENNReal].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨τ, hτ, herr⟩
    exact ⟨τ, hτ, exists_ball_primalExcessAt_le_of_hasLocalErrorBoundWith
      hprop hlsc hxBar hbd hsh herr⟩
  tfae_have 2 → 3 := by
    rintro ⟨τ, hτ, hex⟩
    exact ⟨τ, hτ, (exists_ball_primalExcessAt_le_iff_exists_ball_infEDist_le hlsc hτ).mp hex⟩
  tfae_have 3 → 1 := by
    rintro ⟨τ, hτ, hdir⟩
    rcases (exists_ball_primalExcessAt_le_iff_exists_ball_infEDist_le hlsc hτ).mpr hdir with
      ⟨δ, hδ, hex⟩
    exact hasLocalErrorBoundAt_of_primalExcessAt_le hprop hlsc hxBar hbd hepi hτ hδ hex
  tfae_finish

/-- Exact modulus-level equivalence between `localErrorBoundModulus φ xBar ≤ ENNReal.ofReal τ` and
local boundary primal excess bounds for every $\tau' > \tau$. -/
theorem localErrorBoundModulus_le_iff_forall_gt_exists_ball {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hbd : ∀ x ∈ frontier (solSet φ), φ x = 0)
    (hepi : HasEpiShapiroContactAt φ xBar)
    (hsh : HasFirstOrderShapiroContactAround (solSet φ) xBar)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    localErrorBoundModulus φ xBar ≤ ENNReal.ofReal τ ↔
      ∀ τ' > τ, ∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ,
        primalExcessAt φ x ≤ ENNReal.ofReal τ' := by
  rw [localErrorBoundModulus_eq_limsup_primalExcessAt hprop hlsc hxBar hbd hepi hsh,
    limsup_frontier_eq_iInf_biSup]
  constructor
  · intro hle τ' hτ'
    have hτ'_pos : 0 < τ' := hτ.trans_lt hτ'
    have hlt :
        (⨅ δ > (0 : ℝ), ⨆ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ, primalExcessAt φ x) <
          ENNReal.ofReal τ' :=
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hτ'_pos).mpr hτ')
    obtain ⟨δ, hδ_lt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hδ, hsup_lt⟩ := iInf_lt_iff.mp hδ_lt
    exact ⟨δ, hδ, fun x hx ↦ (le_biSup (primalExcessAt φ) hx).trans hsup_lt.le⟩
  · intro H
    refine ENNReal.le_of_forall_pos_le_add fun ν hν _ ↦ ?_
    have hν_real : (0 : ℝ) < ν := NNReal.coe_pos.mpr hν
    obtain ⟨δ, hδ, Hδ⟩ := H (τ + ν) (lt_add_of_pos_right τ hν_real)
    calc
      (⨅ r > (0 : ℝ), ⨆ x ∈ frontier (solSet φ) ∩ Metric.ball xBar r, primalExcessAt φ x)
        ≤ ⨆ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ, primalExcessAt φ x :=
          iInf₂_le δ hδ
      _ ≤ ENNReal.ofReal (τ + ν) := iSup₂_le Hδ
      _ ≤ ENNReal.ofReal τ + ENNReal.ofReal (ν : ℝ) := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal τ + ↑ν := by simp

/-- Exact modulus-level equivalence between `localErrorBoundModulus φ xBar ≤ ENNReal.ofReal τ` and
local boundary directional-derivative distance bounds for every $\tau' > \tau$. -/
theorem localErrorBoundModulus_le_iff_forall_gt_exists_ball_infEDist {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hbd : ∀ x ∈ frontier (solSet φ), φ x = 0)
    (hepi : HasEpiShapiroContactAt φ xBar)
    (hsh : HasFirstOrderShapiroContactAround (solSet φ) xBar)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    localErrorBoundModulus φ xBar ≤ ENNReal.ofReal τ ↔
      ∀ τ' > τ, ∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ,
        ∀ h : X, Metric.infEDist h (posTangentConeAt (solSet φ) x) ≤
          ENNReal.ofReal τ' * (hadamardLowerDeriv φ x h).toENNReal := by
  rw [localErrorBoundModulus_le_iff_forall_gt_exists_ball hprop hlsc hxBar hbd hepi hsh hτ]
  refine forall₂_congr fun τ' hτ' ↦ ?_
  exact exists_ball_primalExcessAt_le_iff_exists_ball_infEDist_le hlsc (hτ.trans_lt hτ')

/-- Under the kernel inclusion `{h | hadamardLowerDeriv φ x h = 0} ⊆ posTangentConeAt (solSet φ) x`
at a boundary zero-level point `x ∈ solSet φ` with `φ x = 0`, the sublevel set
`solSet (hadamardLowerDeriv φ x)` coincides with `posTangentConeAt (solSet φ) x`. -/
theorem solSet_hadamardLowerDeriv_eq_posTangentConeAt {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    {x : X} (hx : x ∈ solSet φ) (hx0 : φ x = 0)
    (hker : {h : X | hadamardLowerDeriv φ x h = 0} ⊆ posTangentConeAt (solSet φ) x) :
    solSet (hadamardLowerDeriv φ x) = posTangentConeAt (solSet φ) x := by
  ext h
  rw [mem_solSet_iff]
  constructor
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact mem_posTangentConeAt_solSet_of_hadamardLowerDeriv_lt_zero hprop.ne_bot hx hlt
    · exact hker heq
  · exact hadamardLowerDeriv_nonpos_of_mem_posTangentConeAt_solSet hx0

/-- Exact-constant forward implication to global directional error bounds: if $\varphi(x) \le 0$ has
a local error bound at $\bar{x}$ with constant $\tau > 0$ under first-order sublevel Shapiro
contact and boundary zero-level hypotheses, then there exists $\delta > 0$ such that for every
$x \in \mathrm{bd}(\mathbf{S}_\varphi) \cap B(\bar{x}, \delta)$, the linearized inequality
$\varphi'_H(x; \cdot) \le 0$ has a global error bound with the same constant $\tau$. -/
theorem exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hbd : ∀ x ∈ frontier (solSet φ), φ x = 0)
    (hsh : HasFirstOrderShapiroContactAround (solSet φ) xBar)
    {τ : ℝ} (herr : HasLocalErrorBoundWith φ xBar τ) :
    ∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ,
      HasGlobalErrorBoundWith (hadamardLowerDeriv φ x) τ := by
  have hS_cl : IsClosed (solSet φ) := isClosed_solSet_of_lowerSemicontinuous hlsc
  have hτ : 0 < τ := herr.pos
  obtain ⟨δ, hδ, hex⟩ :=
    exists_ball_primalExcessAt_le_of_hasLocalErrorBoundWith hprop hlsc hxBar hbd hsh herr
  obtain ⟨δ', hδ', hdir⟩ :=
    (exists_ball_primalExcessAt_le_iff_exists_ball_infEDist_le hlsc hτ).mp ⟨δ, hδ, hex⟩
  refine ⟨δ', hδ', fun x hx ↦ ?_⟩
  have hxS : x ∈ solSet φ := hS_cl.closure_eq ▸ hx.1.1
  have hx0 : φ x = 0 := hbd x hx.1
  have hne_sol : (solSet (hadamardLowerDeriv φ x)).Nonempty :=
    ⟨0, hadamardLowerDeriv_zero_le_zero hprop.ne_bot (solSet_subset_effDom φ hxS)⟩
  have hsub : posTangentConeAt (solSet φ) x ⊆ solSet (hadamardLowerDeriv φ x) :=
    fun h hh ↦ hadamardLowerDeriv_nonpos_of_mem_posTangentConeAt_solSet hx0 hh
  refine ⟨hne_sol, hτ, fun h ↦ ?_⟩
  exact (Metric.infEDist_anti hsub).trans (hdir x hx h)

/-- Fixed-constant counterexample for global directional error bounds on `quadTestFun` at
$\bar{x} = 0$ and $\tau = 1$: the kernel condition $\ker \varphi'_H(x, \cdot) \subseteq
\mathbf{T}^B(\mathbf{S}_\varphi, x)$ and `HasGlobalErrorBoundWith (hadamardLowerDeriv quadTestFun
x) 1` hold on a neighborhood of $0$ along $\mathrm{bd}(\mathbf{S}_\varphi)$, yet
`HasLocalErrorBoundWith quadTestFun 0 1` fails. -/
theorem counterexample_corollary_four_one_same_constant :
    VariationalAnalysis.IsProperPotential quadTestFun ∧
      LowerSemicontinuous quadTestFun ∧
      (0 : ℝ) ∈ solSet quadTestFun ∧
      (∀ x ∈ frontier (solSet quadTestFun), quadTestFun x = 0) ∧
      HasEpiShapiroContactAt quadTestFun 0 ∧
      HasFirstOrderShapiroContactAround (solSet quadTestFun) 0 ∧
      (∃ U ∈ 𝓝 (0 : ℝ), ∀ x ∈ U ∩ frontier (solSet quadTestFun),
        {h : ℝ | hadamardLowerDeriv quadTestFun x h = 0} ⊆
          posTangentConeAt (solSet quadTestFun) x) ∧
      (∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet quadTestFun) ∩ Metric.ball 0 δ,
        HasGlobalErrorBoundWith (hadamardLowerDeriv quadTestFun x) 1) ∧
      ¬ HasLocalErrorBoundWith quadTestFun 0 1 := by
  rcases quadTestFun_properties with ⟨hprop, hlsc, hxBar, hbd, hepi, hsh, _, hglob0, hnot_err⟩
  have hker_nhds : ∃ U ∈ 𝓝 (0 : ℝ), ∀ x ∈ U ∩ frontier (solSet quadTestFun),
      {h : ℝ | hadamardLowerDeriv quadTestFun x h = 0} ⊆
        posTangentConeAt (solSet quadTestFun) x := by
    refine ⟨Metric.ball (0 : ℝ) (1 / 2), Metric.ball_mem_nhds 0 (by norm_num), fun x hx ↦ ?_⟩
    rw [inter_comm, frontier_solSet_quadTestFun_inter_ball_half, mem_singleton_iff] at hx
    rw [hx, posTangentConeAt_solSet_quadTestFun_zero]
    intro h hh
    simp only [mem_ofPred_eq, hadamardLowerDeriv_quadTestFun, mul_zero, sub_zero, one_mul,
      EReal.coe_eq_zero] at hh
    exact hh.le
  have hglob_ball : ∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet quadTestFun) ∩ Metric.ball 0 δ,
      HasGlobalErrorBoundWith (hadamardLowerDeriv quadTestFun x) 1 := by
    refine ⟨1 / 2, by norm_num, fun x hx ↦ ?_⟩
    rw [frontier_solSet_quadTestFun_inter_ball_half, mem_singleton_iff] at hx
    rwa [hx]
  exact ⟨hprop, hlsc, hxBar, hbd, hepi, hsh, hker_nhds, hglob_ball, hnot_err⟩

/-- Sharp reverse implication from local boundary global error bounds of `hadamardLowerDeriv φ x`
with constant $\tau > 0$ (under the local kernel condition $\ker \varphi'_H(x, \cdot) \subseteq
\mathbf{T}^B(\mathbf{S}_\varphi, x)$) to `HasLocalErrorBoundWith φ xBar τ'` for every
$\tau' > \tau$. -/
theorem hasLocalErrorBoundWith_of_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hbd : ∀ x ∈ frontier (solSet φ), φ x = 0)
    (hepi : HasEpiShapiroContactAt φ xBar)
    (hker : ∃ U ∈ 𝓝 xBar, ∀ x ∈ U ∩ frontier (solSet φ),
      {h : X | hadamardLowerDeriv φ x h = 0} ⊆ posTangentConeAt (solSet φ) x)
    {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : τ < τ')
    (hglob : ∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ,
      HasGlobalErrorBoundWith (hadamardLowerDeriv φ x) τ) :
    HasLocalErrorBoundWith φ xBar τ' := by
  have hS_cl : IsClosed (solSet φ) := isClosed_solSet_of_lowerSemicontinuous hlsc
  rcases hker with ⟨U, hU_nhds, hker_U⟩
  obtain ⟨rU, hrU, hball_U⟩ := Metric.mem_nhds_iff.mp hU_nhds
  rcases hglob with ⟨δ, hδ, hglob_δ⟩
  have hdir : ∃ r > (0 : ℝ), ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar r,
      ∀ h : X, Metric.infEDist h (posTangentConeAt (solSet φ) x) ≤
        ENNReal.ofReal τ * (hadamardLowerDeriv φ x h).toENNReal := by
    refine ⟨min δ rU, lt_min hδ hrU, fun x ⟨hx_fr, hx_b⟩ h ↦ ?_⟩
    have hx_δ : x ∈ Metric.ball xBar δ :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hx_b).trans_le (min_le_left δ rU))
    have hx_U : x ∈ U :=
      hball_U (Metric.mem_ball.mpr ((Metric.mem_ball.mp hx_b).trans_le (min_le_right δ rU)))
    have hxS : x ∈ solSet φ := hS_cl.closure_eq ▸ hx_fr.1
    have hset := solSet_hadamardLowerDeriv_eq_posTangentConeAt hprop hxS (hbd x hx_fr)
      (hker_U x ⟨hx_U, hx_fr⟩)
    rw [← hset]
    exact (hglob_δ x ⟨hx_fr, hx_δ⟩).2.2 h
  have hex := (exists_ball_primalExcessAt_le_iff_exists_ball_infEDist_le hlsc hτ).mpr hdir
  exact hasLocalErrorBoundWith_of_exists_ball_primalExcessAt_le
    hprop hlsc hxBar hbd hepi hτ hτ' hex

/-- Existential equivalence between `HasLocalErrorBoundAt φ xBar` and uniform global error bounds of
`hadamardLowerDeriv φ x` on $\mathrm{bd}(\mathbf{S}_\varphi) \cap B(\bar{x}, \delta)$ under the
local kernel condition $\ker \varphi'_H(x, \cdot) \subseteq \mathbf{T}^B(\mathbf{S}_\varphi, x)$. -/
theorem hasLocalErrorBoundAt_iff_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hbd : ∀ x ∈ frontier (solSet φ), φ x = 0)
    (hepi : HasEpiShapiroContactAt φ xBar)
    (hsh : HasFirstOrderShapiroContactAround (solSet φ) xBar)
    (hker : ∃ U ∈ 𝓝 xBar, ∀ x ∈ U ∩ frontier (solSet φ),
      {h : X | hadamardLowerDeriv φ x h = 0} ⊆ posTangentConeAt (solSet φ) x) :
    HasLocalErrorBoundAt φ xBar ↔
      ∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar δ,
        HasGlobalErrorBoundWith (hadamardLowerDeriv φ x) τ := by
  constructor
  · rintro ⟨τ, hτ, herr⟩
    exact ⟨τ, hτ, exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv
      hprop hlsc hxBar hbd hsh herr⟩
  · rintro ⟨τ, hτ, hglob⟩
    exact ⟨τ + 1, by positivity,
      hasLocalErrorBoundWith_of_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv
        hprop hlsc hxBar hbd hepi hker hτ (lt_add_one τ) hglob⟩

end CounterexampleAndEquivalences

end Papers.arxiv_2210_00307

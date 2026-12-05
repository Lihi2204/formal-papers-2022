module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Botond Szabo, Harry van
   Zanten, "Uncertainty quantification for sparse spectral variational approximations in
   Gaussian process regression", arXiv:2212.11031, https://arxiv.org/abs/2212.11031. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralBarron.CosineBasis
public import Papers.arxiv_2212_11031.Contraction
public import Papers.arxiv_2212_11031.Coverage
public import Papers.arxiv_2212_11031.CredibleRadius
public import Papers.arxiv_2212_11031.Defs
public import Papers.arxiv_2212_11031.ExamplesExp
public import Papers.arxiv_2212_11031.ExamplesPoly
public import Papers.arxiv_2212_11031.LowerBound
public import Papers.arxiv_2212_11031.MeanLoss

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Intended-Domain Non-Vacuity Witnesses

This module instantiates the main theorems and corollaries of Nieman, Szabo, and van Zanten
(`arXiv:2212.11031`) on a concrete infinite-dimensional intended-domain space:
`L²((0, 1), Leb)` equipped with the 1-dimensional orthonormal cosine Hilbert basis
`SpectralBarron.cosineHilbertBasis 1` reindexed by `ℕ`, whose continuous representatives
$\varphi_j(x) = \sqrt{2}^{\mathbf{1}_{j > 0}} \cos(\pi j x)$ satisfy the uniform bound
$|\varphi_j(x)| \le \sqrt{2}$ (Assumption `a:bound` / eq. `e:eigbound`).

On this concrete space, we verify joint satisfiability of all hypotheses and invoke:
- `lemma_loss` (`l:loss`), `theorem_contraction` (`t:contraction`),
  `theorem_radius` (`t:radius`), `theorem_coverage` (`t:coverage`),
  `theorem_badcontr` (`t:badcontr`);
- `corollary_polycontr_upper`, `corollary_polycontr_lower` (`c:polycontr`),
  `corollary_polyuq_part1`, `corollary_polyuq_part2`, `corollary_polyuq_part3`,
  `corollary_polyuq_radius` (`c:polyuq`);
- `corollary_expcontr_upper`, `corollary_expcontr_lower` (`c:expcontr`),
  `corollary_expuq_part1`, `corollary_expuq_part2`, `corollary_expuq_part3`,
  `corollary_expuq_radius` (`c:expuq`).

## Main declarations

- `Papers.arxiv_2212_11031.unitCubeMeasure`: uniform probability measure on `(0, 1) ⊆ ℝ¹`
- `Papers.arxiv_2212_11031.cosineBasis1D`: `HilbertBasis ℕ ℝ (Lp ℝ 2 unitCubeMeasure)`
- `Papers.arxiv_2212_11031.cosineRep1D`: uniformly bounded continuous representatives
- `Papers.arxiv_2212_11031.witness_poly_contraction_and_uq`: concrete instantiation of
  `l:loss`, `t:contraction`, `t:radius`, `t:coverage`, `c:polycontr` (upper), and `c:polyuq`
  (all 4 parts)
- `Papers.arxiv_2212_11031.witness_poly_lower_bound`: concrete instantiation of `t:badcontr`
  and `c:polycontr` (lower bound)
- `Papers.arxiv_2212_11031.witness_exp_contraction_and_uq`: concrete instantiation of
  `c:expcontr` (both parts) and `c:expuq` (all 4 parts)

## Source correspondence

- Intended-domain non-vacuity verification for all main theorems and corollaries of
  `variationalUQ.tex` (`arXiv:2212.11031`).
-/

public section

namespace Papers.arxiv_2212_11031

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped InnerProductSpace BigOperators ENNReal NNReal Topology

section ConcreteCosineSetup

/-- Uniform probability measure on the 1-dimensional unit open cube $(0, 1) \subset \mathbb{R}^1$.
-/
noncomputable abbrev unitCubeMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.restrict (SpectralBarron.unitOpenCube 1)

private lemma orthonormal_cosineBasis1D_vec :
    Orthonormal ℝ (fun j : ℕ ↦ SpectralBarron.cosineHilbertBasis 1 (fun _ : Fin 1 ↦ j)) := by
  refine (SpectralBarron.cosineHilbertBasis 1).orthonormal.comp (fun j : ℕ ↦ fun _ : Fin 1 ↦ j) ?_
  intro i j hij
  exact congrFun hij 0

private lemma dense_span_cosineBasis1D_vec :
    ⊤ ≤ (Submodule.span ℝ (Set.range
      (fun j : ℕ ↦
        SpectralBarron.cosineHilbertBasis 1 (fun _ : Fin 1 ↦ j)))).topologicalClosure := by
  have hrange : Set.range (fun j : ℕ ↦ SpectralBarron.cosineHilbertBasis 1 (fun _ : Fin 1 ↦ j)) =
      Set.range (SpectralBarron.cosineHilbertBasis 1) := by
    ext v; simp only [Set.mem_range]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨fun _ ↦ j, hj⟩, fun ⟨k, hk⟩ ↦ ⟨k 0, ?_⟩⟩
    rwa [show (fun _ : Fin 1 ↦ k 0) = k from funext fun i ↦ by rw [Fin.eq_zero i]]
  rw [hrange, (SpectralBarron.cosineHilbertBasis 1).dense_span]

/-- `ℕ`-indexed 1-dimensional orthonormal cosine Hilbert basis of `L²((0, 1), Leb)`. -/
noncomputable def cosineBasis1D : HilbertBasis ℕ ℝ (Lp ℝ 2 unitCubeMeasure) :=
  HilbertBasis.mk orthonormal_cosineBasis1D_vec dense_span_cosineBasis1D_vec

/-- Evaluation of `cosineBasis1D` at index `j`. -/
@[simp] lemma cosineBasis1D_apply (j : ℕ) :
    cosineBasis1D j = SpectralBarron.cosineHilbertBasis 1 (fun _ : Fin 1 ↦ j) := by
  change HilbertBasis.mk orthonormal_cosineBasis1D_vec dense_span_cosineBasis1D_vec j = _
  rw [HilbertBasis.coe_mk]

/-- Concrete continuous representatives $\varphi_j(x) = \sqrt{2}^{\mathbf{1}_{j > 0}} \cos(\pi j x)$
for `cosineBasis1D`. -/
noncomputable def cosineRep1D (j : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  SpectralBarron.normCosineMode (fun _ : Fin 1 ↦ j) x

lemma cosineRep1D_def (j : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    cosineRep1D j x = SpectralBarron.normCosineMode (fun _ : Fin 1 ↦ j) x := by rfl

/-- Measurability of each cosine basis representative `cosineRep1D j`. -/
theorem measurable_cosineRep1D (j : ℕ) : Measurable (cosineRep1D j) := by
  have hcont : Continuous (cosineRep1D j) := by
    change Continuous (fun x ↦ SpectralBarron.normCosineMode (fun _ : Fin 1 ↦ j) x)
    rw [SpectralBarron.normCosineMode_def]
    exact continuous_const.mul (SpectralBarron.continuous_cosineMode _)
  exact hcont.measurable

/-- Each `cosineBasis1D j` is `unitCubeMeasure`-a.e. equal to `cosineRep1D j`. -/
theorem cosineBasis1D_ae_eq_cosineRep1D (j : ℕ) :
    (cosineBasis1D j : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[unitCubeMeasure] cosineRep1D j := by
  rw [cosineBasis1D_apply]
  exact SpectralBarron.coeFn_cosineHilbertBasis (fun _ : Fin 1 ↦ j)

/-- Uniform pointwise bound $|\varphi_j(x)| \le \sqrt{2}$ (Assumption `a:bound` / eq. `e:eigbound`)
on `cosineRep1D`. -/
theorem abs_cosineRep1D_le (j : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    |cosineRep1D j x| ≤ Real.sqrt 2 := by
  rw [cosineRep1D_def, SpectralBarron.normCosineMode_apply, abs_mul]
  have hfac : |SpectralBarron.cosineModeNormFactor (fun _ : Fin 1 ↦ j)| ≤ Real.sqrt 2 := by
    rw [abs_of_pos (SpectralBarron.cosineModeNormFactor_pos _),
      SpectralBarron.cosineModeNormFactor_eq_prod, Fin.prod_univ_one]
    split_ifs
    · exact Real.le_sqrt_of_sq_le (by norm_num)
    · exact le_rfl
  exact (mul_le_mul_of_nonneg_left (SpectralBarron.abs_cosineMode_le_one _ x) (abs_nonneg _)).trans
    (by simpa using hfac)

private lemma floor_rpow_asymp {r : ℝ} (hr : 0 < r) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ r ≤ ((Nat.floor ((n : ℝ) ^ r) : ℕ) : ℝ) ∧
        ((Nat.floor ((n : ℝ) ^ r) : ℕ) : ℝ) ≤ c₂ * (n : ℝ) ^ r := by
  refine ⟨1 / 2, by norm_num, 1, zero_lt_one, ?_⟩
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually_ge_atTop 2] with n hn
  refine ⟨by linarith [Nat.lt_floor_add_one ((n : ℝ) ^ r)], ?_⟩
  rw [one_mul]; exact Nat.floor_le (by linarith)

private lemma ceil_rpow_asymp {r : ℝ} (hr : 0 < r) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ r ≤ ((Nat.ceil ((n : ℝ) ^ r) : ℕ) : ℝ) ∧
        ((Nat.ceil ((n : ℝ) ^ r) : ℕ) : ℝ) ≤ c₂ * (n : ℝ) ^ r := by
  refine ⟨1, zero_lt_one, 2, by norm_num, ?_⟩
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually_ge_atTop 1] with n hn
  refine ⟨by rw [one_mul]; exact Nat.le_ceil _, ?_⟩
  linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (n : ℝ) ^ r)]

private lemma inSobolevSpace_cosineBasis1D_zero (d : ℕ) (β : ℝ) :
    InSobolevSpace cosineBasis1D d β (cosineBasis1D 0) := by
  rw [inSobolevSpace_def]
  refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
  have hne : (0 : ℕ) ≠ j := fun h ↦ hj (Finset.mem_singleton.mpr h.symm)
  rw [cosineBasis1D.orthonormal.inner_eq_zero hne, zero_pow two_ne_zero, mul_zero]

private lemma lamPoly_props {α : ℝ} (hα : 0 < α) :
    let lam : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ)) ^ (-(1 + 2 * α))
    Antitone lam ∧ (∀ j, 0 ≤ lam j) ∧ Summable lam ∧ (∃ j, 0 < lam j) ∧
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ j : ℕ,
        c₁ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / ((1 : ℕ) : ℝ)))) ≤ lam j ∧
          lam j ≤ c₂ * ((j + 1 : ℝ) ^ (-(1 + 2 * α / ((1 : ℕ) : ℝ)))) := by
  intro lam
  have hanti : Antitone lam := fun i j hij ↦
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
      (by linarith)
  have hnn : ∀ j, 0 ≤ lam j := fun j ↦ Real.rpow_nonneg (by positivity) _
  have hsum : Summable lam := ((summable_nat_add_iff
    (f := fun j : ℕ ↦ ((j : ℝ)) ^ (-(1 + 2 * α))) 1).mpr
    (by simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr (by linarith : (1 : ℝ) < 1 + 2 * α)))).congr fun j ↦ by
    simp [lam]
  refine ⟨hanti, hnn, hsum, ⟨0, Real.rpow_pos_of_pos (by positivity) _⟩,
    1, zero_lt_one, 1, zero_lt_one, fun j ↦ ?_⟩
  simp [lam]

private lemma lamExp_props (α : ℝ) :
    let lam : ℕ → ℕ → ℝ := fun n j ↦
      if n < 2 then Real.exp (-((j + 1 : ℝ))) else
        Real.exp (-expRescaling 1 α n * ((j + 1 : ℝ) ^ (1 / ((1 : ℕ) : ℝ))))
    (∀ n, Antitone (lam n)) ∧ (∀ n j, 0 ≤ lam n j) ∧ (∀ n, Summable (lam n)) ∧
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ j : ℕ,
        c₁ * Real.exp (-expRescaling 1 α n * ((j + 1 : ℝ) ^ (1 / ((1 : ℕ) : ℝ)))) ≤ lam n j ∧
          lam n j ≤ c₂ * Real.exp (-expRescaling 1 α n * ((j + 1 : ℝ) ^ (1 / ((1 : ℕ) : ℝ)))) := by
  intro lam
  have hτ_pos : ∀ n : ℕ, 2 ≤ n → 0 < expRescaling 1 α n := fun n hn ↦ by
    rw [expRescaling_def]
    exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
  have hanti : ∀ n, Antitone (lam n) := fun n i j hij ↦ by
    dsimp only [lam]
    split_ifs with hlt
    · exact Real.exp_le_exp.mpr (by linarith [(by exact_mod_cast hij : (i : ℝ) ≤ (j : ℝ))])
    · have hτ := hτ_pos n (by omega)
      simp only [Nat.cast_one, div_one, Real.rpow_one]
      exact Real.exp_le_exp.mpr (by nlinarith [(by exact_mod_cast hij : (i : ℝ) ≤ (j : ℝ))])
  have hnn : ∀ n j, 0 ≤ lam n j := fun n j ↦ by
    dsimp only [lam]; split_ifs <;> exact (Real.exp_pos _).le
  have hsum_exp : ∀ c : ℝ, 0 < c → Summable fun j : ℕ ↦ Real.exp (-c * ((j : ℝ) + 1)) :=
    fun c hc ↦ ((summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (Real.exp (-c))).congr fun j ↦ by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hsum : ∀ n, Summable (lam n) := fun n ↦ by
    dsimp only [lam]
    split_ifs with hlt
    · exact (hsum_exp 1 zero_lt_one).congr fun j ↦ by ring_nf
    · exact (hsum_exp _ (hτ_pos n (by omega))).congr fun j ↦ by simp
  refine ⟨hanti, hnn, hsum, 1, zero_lt_one, 1, zero_lt_one, fun n hn j ↦ ?_⟩
  dsimp only [lam]
  rw [ite_eq_right (by omega : ¬ n < 2)]
  simp only [one_mul, le_refl, and_self]

/-- **Intended-domain witness (general theorems + polynomial corollaries)**:
on `L²((0, 1), Leb)` (with Borel σ-algebra `borel`) and orthonormal cosine basis `cosineBasis1D`,
polynomial eigenvalues $\lambda_j = (j + 1)^{-3}$ ($\alpha = 1, d = 1$), $\sigma = 1$,
$\gamma = 1/20$, and $m_n = \lceil n^{1/3} \rceil$, all hypotheses of `lemma_loss`,
`theorem_contraction`, `theorem_radius`, `theorem_coverage`, `corollary_polycontr_upper`,
`corollary_polyuq_part1`, `corollary_polyuq_part2` (with $m_n' = \lfloor n^{1/4} \rfloor$ and
$\beta = 2$), `corollary_polyuq_part3` ($\beta = 1/2$), and `corollary_polyuq_radius` are jointly
satisfied. -/
theorem witness_poly_contraction_and_uq :
    let _ : MeasurableSpace (Lp ℝ 2 unitCubeMeasure) := borel (Lp ℝ 2 unitCubeMeasure)
    have _ : BorelSpace (Lp ℝ 2 unitCubeMeasure) := ⟨rfl⟩
    let lam : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ)) ^ (-(3 : ℝ))
    let m : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (1 / 3 : ℝ))
    let mLow : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ (1 / 4 : ℝ))
    let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := cosineRep1D 0
    let f₀_L2 : Lp ℝ 2 unitCubeMeasure := cosineBasis1D 0
    let M : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let σ : ℝ := 1
    let γ : ℝ := 1 / 20
    (∃ K > 0, ∀ᶠ n in atTop,
      ∫ ω, ‖varPostMean cosineBasis1D lam σ cosineRep1D (m n) ω.1 ω.2 - f₀_L2‖ ^ 2
        ∂(obsMeasure unitCubeMeasure σ f₀ n) ≤
        K * (biasTerm cosineBasis1D lam σ n (m n) f₀_L2 + varTerm lam σ n (m n))) ∧
    Tendsto
      (fun n : ℕ ↦ ∫ ω, (varPostMeasure cosineBasis1D lam σ cosineRep1D (m n) ω.1 ω.2).real
        {f | M n * Real.sqrt (contractionRateSq cosineBasis1D lam σ n (m n) f₀_L2) ≤ ‖f - f₀_L2‖}
        ∂(obsMeasure unitCubeMeasure σ f₀ n))
      atTop (𝓝 0) ∧
    (∃ C > 0, Tendsto
      (fun n : ℕ ↦ (obsMeasure unitCubeMeasure σ f₀ n).real
        {ω | C⁻¹ * spreadTerm lam σ n (m n) ≤
            credibleRadius cosineBasis1D lam σ cosineRep1D (m n) ω.1 ω.2 γ ^ 2 ∧
          credibleRadius cosineBasis1D lam σ cosineRep1D (m n) ω.1 ω.2 γ ^ 2 ≤
            C * spreadTerm lam σ n (m n)})
      atTop (𝓝 1)) ∧
    Tendsto
      (fun n : ℕ ↦ ∫ ω, (varPostMeasure cosineBasis1D lam σ cosineRep1D (m n) ω.1 ω.2).real
        {f | M n * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ ‖f - f₀_L2‖}
        ∂(obsMeasure unitCubeMeasure σ f₀ n))
      atTop (𝓝 0) ∧
    Tendsto
      (fun n : ℕ ↦ (obsMeasure unitCubeMeasure σ f₀ n).real
        {ω | ‖varPostMean cosineBasis1D lam σ cosineRep1D (m n) ω.1 ω.2 - f₀_L2‖ ≤
          M n * credibleRadius cosineBasis1D lam σ cosineRep1D (m n) ω.1 ω.2 γ})
      atTop (𝓝 1) ∧
    Tendsto
      (fun n : ℕ ↦ (obsMeasure unitCubeMeasure σ f₀ n).real
        {ω | ‖varPostMean cosineBasis1D lam σ cosineRep1D (mLow n) ω.1 ω.2 - f₀_L2‖ ≤
          credibleRadius cosineBasis1D lam σ cosineRep1D (mLow n) ω.1 ω.2 γ})
      atTop (𝓝 1) ∧
    (∃ (g : EuclideanSpace ℝ (Fin 1) → ℝ) (g_L2 : Lp ℝ 2 unitCubeMeasure),
      Measurable g ∧ (∃ M₀, ∀ x, |g x| ≤ M₀) ∧
      (g_L2 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[unitCubeMeasure] g ∧
      InSobolevSpace cosineBasis1D 1 (1 / 2) g_L2 ∧
      ∀ K > 0, Tendsto
        (fun n : ℕ ↦ (obsMeasure unitCubeMeasure σ g n).real
          {ω | ‖varPostMean cosineBasis1D lam σ cosineRep1D (m n) ω.1 ω.2 - g_L2‖ ≤
            K * credibleRadius cosineBasis1D lam σ cosineRep1D (m n) ω.1 ω.2 γ})
        atTop (𝓝 0)) ∧
    (∃ C > 0, Tendsto
      (fun n : ℕ ↦ (obsMeasure unitCubeMeasure σ f₀ n).real
        {ω | credibleRadius cosineBasis1D lam σ cosineRep1D (m n) ω.1 ω.2 γ ≤
          C * (n : ℝ) ^ (-(1 : ℝ) / 3)})
      atTop (𝓝 1)) := by
  intro _ _ lam m mLow f₀ f₀_L2 M σ γ
  have hCφ : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hlam_anti, hlam_nn, hlam_sum, hlam_pos, hlam_poly⟩ := lamPoly_props (α := 1) zero_lt_one
  have hlam_eq : (fun j : ℕ ↦ ((j + 1 : ℝ)) ^ (-(1 + 2 * (1 : ℝ)))) = lam := by
    ext j; dsimp only [lam]; norm_num
  rw [hlam_eq] at hlam_anti hlam_nn hlam_sum hlam_pos hlam_poly
  have hm_asymp := ceil_rpow_asymp (r := 1 / 3) (by norm_num)
  have hmLow_asymp := floor_rpow_asymp (r := 1 / 4) (by norm_num)
  have hm_tendsto := poly_tendsto_sq_mul_log_div_of_rpow (r := 1 / 3) (by norm_num) hm_asymp
  have hM : Tendsto M atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hrad := theorem_radius cosineBasis1D hCφ measurable_cosineRep1D
    cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le hlam_nn hlam_sum (σ := σ) (by norm_num)
    (γ := γ) (by norm_num) (by norm_num) hm_tendsto
  obtain ⟨C_rad, hC_rad, hrad_f⟩ := hrad
  have hpoly_rad := corollary_polyuq_radius cosineBasis1D hCφ measurable_cosineRep1D
    cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le (d := 1) Nat.zero_lt_one (α := 1)
    (σ := σ) (γ := γ) zero_lt_one (by norm_num) (by norm_num) hlam_anti hlam_poly
    ⟨1, zero_lt_one, by
      filter_upwards with n
      simp only [Nat.cast_one, one_mul]
      have : (1 : ℝ) / (1 + 2 * 1) = 1 / 3 := by norm_num
      rw [this]; exact Nat.le_ceil _⟩ hm_tendsto
  obtain ⟨C_pr, hC_pr, hpr_f⟩ := hpoly_rad
  have hpr_goal : Tendsto
      (fun n : ℕ ↦ (obsMeasure unitCubeMeasure σ f₀ n).real
        {ω | credibleRadius cosineBasis1D lam σ cosineRep1D (m n) ω.1 ω.2 γ ≤
          C_pr * (n : ℝ) ^ (-(1 : ℝ) / 3)})
      atTop (𝓝 1) := by
    have hexp : -(1 : ℝ) / (((1 : ℕ) : ℝ) + 2 * 1) = -(1 : ℝ) / 3 := by norm_num
    simpa only [hexp] using hpr_f f₀ (measurable_cosineRep1D 0)
  refine ⟨?_, ?_, ⟨C_rad, hC_rad, hrad_f f₀ (measurable_cosineRep1D 0)⟩, ?_, ?_, ?_, ?_,
    ⟨C_pr, hC_pr, hpr_goal⟩⟩
  · exact lemma_loss cosineBasis1D hCφ measurable_cosineRep1D cosineBasis1D_ae_eq_cosineRep1D
      abs_cosineRep1D_le (measurable_cosineRep1D 0) (abs_cosineRep1D_le 0) f₀_L2
      (cosineBasis1D_ae_eq_cosineRep1D 0) hlam_anti hlam_nn (by norm_num) hm_tendsto
  · exact theorem_contraction cosineBasis1D hCφ measurable_cosineRep1D
      cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le (measurable_cosineRep1D 0)
      (abs_cosineRep1D_le 0) f₀_L2 (cosineBasis1D_ae_eq_cosineRep1D 0) hlam_anti hlam_nn hlam_sum
      hlam_pos (by norm_num) hm_tendsto hM
  · have hexp : -(min (1 : ℝ) 1) / (((1 : ℕ) : ℝ) + 2 * 1) = -(1 : ℝ) / 3 := by norm_num
    simpa only [hexp] using
      corollary_polycontr_upper cosineBasis1D hCφ measurable_cosineRep1D
        cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le (measurable_cosineRep1D 0)
        (abs_cosineRep1D_le 0) f₀_L2 (cosineBasis1D_ae_eq_cosineRep1D 0) (d := 1) Nat.zero_lt_one
        (α := 1) (β := 1) (r := 1 / 3) (σ := σ) zero_lt_one zero_lt_one (by norm_num)
        (by norm_num) (by norm_num) (inSobolevSpace_cosineBasis1D_zero 1 1) hlam_anti hlam_poly
        hm_asymp hM
  · exact corollary_polyuq_part1 cosineBasis1D hCφ measurable_cosineRep1D
      cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le (measurable_cosineRep1D 0)
      (abs_cosineRep1D_le 0) f₀_L2 (cosineBasis1D_ae_eq_cosineRep1D 0) (d := 1) Nat.zero_lt_one
      (α := 1) (β := 1) (r := 1 / 3) (σ := σ) (γ := γ) zero_lt_one le_rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (inSobolevSpace_cosineBasis1D_zero 1 1) hlam_anti hlam_poly hm_asymp hM
  · exact corollary_polyuq_part2 cosineBasis1D hCφ measurable_cosineRep1D
      cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le (measurable_cosineRep1D 0)
      (abs_cosineRep1D_le 0) f₀_L2 (cosineBasis1D_ae_eq_cosineRep1D 0) (d := 1) Nat.zero_lt_one
      (α := 1) (β := 2) (r := 1 / 4) (σ := σ) (γ := γ) zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (inSobolevSpace_cosineBasis1D_zero 1 2) hlam_anti hlam_poly hmLow_asymp
  · exact corollary_polyuq_part3 cosineBasis1D hCφ measurable_cosineRep1D
      cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le (d := 1) Nat.zero_lt_one (α := 1)
      (β := 1 / 2) (r := 1 / 3) (σ := σ) (γ := γ) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam_anti hlam_poly hm_asymp

/-- **Intended-domain witness (`t:badcontr` & `c:polycontr` lower bound)**:
on `L²((0, 1), Leb)` (with Borel σ-algebra `borel`) and `cosineBasis1D`, $d = 1$,
$\alpha = \beta = 1$, and $m_n = \lfloor n^{1/4} \rfloor$ ($r = 1/4 < 1/3$), both
`theorem_badcontr` and `corollary_polycontr_lower` are non-vacuously inhabited. -/
theorem witness_poly_lower_bound :
    let _ : MeasurableSpace (Lp ℝ 2 unitCubeMeasure) := borel (Lp ℝ 2 unitCubeMeasure)
    have _ : BorelSpace (Lp ℝ 2 unitCubeMeasure) := ⟨rfl⟩
    let lam : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ)) ^ (-(3 : ℝ))
    let m : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ (1 / 4 : ℝ))
    ∃ (f₀_fun : EuclideanSpace ℝ (Fin 1) → ℝ) (f₀_L2 : Lp ℝ 2 unitCubeMeasure) (p_rate : ℝ),
      Measurable f₀_fun ∧ (∃ M₀, ∀ x, |f₀_fun x| ≤ M₀) ∧
      (f₀_L2 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[unitCubeMeasure] f₀_fun ∧
      InSobolevSpace cosineBasis1D 1 1 f₀_L2 ∧
      0 < p_rate ∧ p_rate < 1 / 3 ∧
      (∃ c > 0, ∀ᶠ n : ℕ in atTop,
        c * (n : ℝ) ^ (-2 * p_rate) ≤
          ∫ ω, ‖varPostMean cosineBasis1D lam 1 cosineRep1D (m n) ω.1 ω.2 - f₀_L2‖ ^ 2
            ∂(obsMeasure unitCubeMeasure 1 f₀_fun n)) ∧
      (∃ φ_sub : ℕ → ℕ, StrictMono φ_sub ∧ ∀ M > 0,
        Tendsto
          (fun k ↦ ∫ ω,
            (varPostMeasure cosineBasis1D lam 1 cosineRep1D (m (φ_sub k)) ω.1 ω.2).real
              {f | ‖f - f₀_L2‖ ≤ M * ((φ_sub k : ℝ) ^ (-p_rate))}
            ∂(obsMeasure unitCubeMeasure 1 f₀_fun (φ_sub k)))
          atTop (𝓝 0)) := by
  intro _ _ lam m
  obtain ⟨_, _, _, _, hlam_poly⟩ := lamPoly_props (α := 1) zero_lt_one
  have hlam_eq : (fun j : ℕ ↦ ((j + 1 : ℝ)) ^ (-(1 + 2 * (1 : ℝ)))) = lam := by
    ext j; dsimp only [lam]; norm_num
  rw [hlam_eq] at hlam_poly
  obtain ⟨f₀_fun, f₀_L2, p_rate, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    corollary_polycontr_lower cosineBasis1D measurable_cosineRep1D
      cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le 1 (d := 1) Nat.zero_lt_one
      (α := 1) (r := 1 / 4) zero_lt_one (by norm_num) (by norm_num) hlam_poly
      (floor_rpow_asymp (r := 1 / 4) (by norm_num))
  exact ⟨f₀_fun, f₀_L2, p_rate, h1, h2, h3, h4, h5, by norm_num at h6; exact h6, h7, h8⟩

/-- **Intended-domain witness (exponential spectrum `c:expcontr` & `c:expuq`)**:
on `L²((0, 1), Leb)` (with Borel σ-algebra `borel`) and `cosineBasis1D`, $d = 1$, $\alpha = 1$,
rescaled exponential eigenvalues $\lambda_{n,j} = \exp(-\tau_n (j + 1))$ ($n \ge 2$), $\sigma = 1$,
$\gamma = 1/20$, $m_n = \lceil n^{1/3} \rceil$, and $m_n' = \lfloor n^{1/4} \rfloor$, all
hypotheses of `corollary_expcontr_upper`, `corollary_expcontr_lower`, `corollary_expuq_part1`,
`corollary_expuq_part2`, `corollary_expuq_part3`, and `corollary_expuq_radius` are jointly
satisfied. -/
theorem witness_exp_contraction_and_uq :
    let _ : MeasurableSpace (Lp ℝ 2 unitCubeMeasure) := borel (Lp ℝ 2 unitCubeMeasure)
    have _ : BorelSpace (Lp ℝ 2 unitCubeMeasure) := ⟨rfl⟩
    let lam : ℕ → ℕ → ℝ := fun n j ↦
      if n < 2 then Real.exp (-((j + 1 : ℝ))) else
        Real.exp (-expRescaling 1 1 n * ((j + 1 : ℝ) ^ (1 / ((1 : ℕ) : ℝ))))
    let m : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (1 / 3 : ℝ))
    let mLow : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ (1 / 4 : ℝ))
    let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := cosineRep1D 0
    let f₀_L2 : Lp ℝ 2 unitCubeMeasure := cosineBasis1D 0
    let M : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let σ : ℝ := 1
    let γ : ℝ := 1 / 20
    Tendsto
      (fun n : ℕ ↦ ∫ ω, (varPostMeasure cosineBasis1D (lam n) σ cosineRep1D (m n) ω.1 ω.2).real
        {f | M n * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ ‖f - f₀_L2‖}
        ∂(obsMeasure unitCubeMeasure σ f₀ n))
      atTop (𝓝 0) ∧
    (∃ (g_fun : EuclideanSpace ℝ (Fin 1) → ℝ) (g_L2 : Lp ℝ 2 unitCubeMeasure) (p_rate : ℝ),
      Measurable g_fun ∧ (∃ M₀, ∀ x, |g_fun x| ≤ M₀) ∧
      (g_L2 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[unitCubeMeasure] g_fun ∧
      InSobolevSpace cosineBasis1D 1 1 g_L2 ∧ 0 < p_rate ∧ p_rate < 1 / 3 ∧
      (∃ c > 0, ∀ᶠ n : ℕ in atTop,
        c * (n : ℝ) ^ (-2 * p_rate) ≤
          ∫ ω, ‖varPostMean cosineBasis1D (lam n) σ cosineRep1D (mLow n) ω.1 ω.2 - g_L2‖ ^ 2
            ∂(obsMeasure unitCubeMeasure σ g_fun n)) ∧
      (∃ φ_sub : ℕ → ℕ, StrictMono φ_sub ∧ ∀ K > 0,
        Tendsto
          (fun k ↦ ∫ ω,
            (varPostMeasure cosineBasis1D (lam (φ_sub k)) σ cosineRep1D
              (mLow (φ_sub k)) ω.1 ω.2).real
              {f | ‖f - g_L2‖ ≤ K * ((φ_sub k : ℝ) ^ (-p_rate))}
            ∂(obsMeasure unitCubeMeasure σ g_fun (φ_sub k)))
          atTop (𝓝 0))) ∧
    Tendsto
      (fun n : ℕ ↦ (obsMeasure unitCubeMeasure σ f₀ n).real
        {ω | ‖varPostMean cosineBasis1D (lam n) σ cosineRep1D (m n) ω.1 ω.2 - f₀_L2‖ ≤
          M n * credibleRadius cosineBasis1D (lam n) σ cosineRep1D (m n) ω.1 ω.2 γ})
      atTop (𝓝 1) ∧
    Tendsto
      (fun n : ℕ ↦ (obsMeasure unitCubeMeasure σ f₀ n).real
        {ω | ‖varPostMean cosineBasis1D (lam n) σ cosineRep1D (mLow n) ω.1 ω.2 - f₀_L2‖ ≤
          credibleRadius cosineBasis1D (lam n) σ cosineRep1D (mLow n) ω.1 ω.2 γ})
      atTop (𝓝 1) ∧
    (∃ (h_fun : EuclideanSpace ℝ (Fin 1) → ℝ) (h_L2 : Lp ℝ 2 unitCubeMeasure),
      Measurable h_fun ∧ (∃ M₀, ∀ x, |h_fun x| ≤ M₀) ∧
      (h_L2 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[unitCubeMeasure] h_fun ∧
      InSobolevSpace cosineBasis1D 1 (1 / 2) h_L2 ∧
      ∀ K > 0, Tendsto
        (fun n : ℕ ↦ (obsMeasure unitCubeMeasure σ h_fun n).real
          {ω | ‖varPostMean cosineBasis1D (lam n) σ cosineRep1D (m n) ω.1 ω.2 - h_L2‖ ≤
            K * credibleRadius cosineBasis1D (lam n) σ cosineRep1D (m n) ω.1 ω.2 γ})
        atTop (𝓝 0)) ∧
    (∃ C > 0, Tendsto
      (fun n : ℕ ↦ (obsMeasure unitCubeMeasure σ f₀ n).real
        {ω | credibleRadius cosineBasis1D (lam n) σ cosineRep1D (m n) ω.1 ω.2 γ ≤
          C * (n : ℝ) ^ (-(1 : ℝ) / 3)})
      atTop (𝓝 1)) := by
  intro _ _ lam m mLow f₀ f₀_L2 M σ γ
  have hCφ : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hlam_anti, hlam_nn, hlam_sum, hlam_exp⟩ := lamExp_props 1
  have hm_asymp := ceil_rpow_asymp (r := 1 / 3) (by norm_num)
  have hmLow_asymp := floor_rpow_asymp (r := 1 / 4) (by norm_num)
  have hm_tendsto := poly_tendsto_sq_mul_log_div_of_rpow (r := 1 / 3) (by norm_num) hm_asymp
  have hm_ge : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 2 * (1 : ℝ))) ≤ (m n : ℝ) := by
    filter_upwards with n
    have : ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 2 * 1) = 1 / 3 := by norm_num
    rw [this]; exact Nat.le_ceil _
  have hM : Tendsto M atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  obtain ⟨C_er, hC_er, her_f⟩ := corollary_expuq_radius cosineBasis1D hCφ measurable_cosineRep1D
    cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le (d := 1) Nat.zero_lt_one (α := 1) zero_lt_one
    hlam_nn hlam_sum hlam_exp (σ := σ) (by norm_num) (γ := γ) (by norm_num) hm_ge hm_tendsto
  have her_goal : Tendsto
      (fun n : ℕ ↦ (obsMeasure unitCubeMeasure σ f₀ n).real
        {ω | credibleRadius cosineBasis1D (lam n) σ cosineRep1D (m n) ω.1 ω.2 γ ≤
          C_er * (n : ℝ) ^ (-(1 : ℝ) / 3)})
      atTop (𝓝 1) := by
    have hexp : -(1 : ℝ) / (((1 : ℕ) : ℝ) + 2 * 1) = -(1 : ℝ) / 3 := by norm_num
    simpa only [hexp] using her_f f₀ (measurable_cosineRep1D 0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨C_er, hC_er, her_goal⟩⟩
  · have hexp : -(min (1 : ℝ) 1) / (((1 : ℕ) : ℝ) + 2 * 1) = -(1 : ℝ) / 3 := by norm_num
    simpa only [hexp] using
      corollary_expcontr_upper cosineBasis1D hCφ measurable_cosineRep1D
        cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le (d := 1) Nat.zero_lt_one
        (α := 1) (β := 1) zero_lt_one zero_lt_one (measurable_cosineRep1D 0) (abs_cosineRep1D_le 0)
        f₀_L2 (cosineBasis1D_ae_eq_cosineRep1D 0) (inSobolevSpace_cosineBasis1D_zero 1 1)
        hlam_anti hlam_nn hlam_sum hlam_exp (σ := σ) (by norm_num) hm_ge hm_tendsto hM
  · obtain ⟨g_fun, g_L2, p_rate, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      corollary_expcontr_lower cosineBasis1D measurable_cosineRep1D
        cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le σ (d := 1) Nat.zero_lt_one
        (α := 1) (r := 1 / 4) zero_lt_one (by norm_num) (by norm_num) hmLow_asymp hlam_exp
    exact ⟨g_fun, g_L2, p_rate, h1, h2, h3, h4, h5, by norm_num at h6; exact h6, h7, h8⟩
  · exact corollary_expuq_part1 cosineBasis1D hCφ measurable_cosineRep1D
      cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le (d := 1) Nat.zero_lt_one
      (α := 1) (β := 1) (r := 1 / 3) zero_lt_one le_rfl (by norm_num) (by norm_num)
      (measurable_cosineRep1D 0) (abs_cosineRep1D_le 0) f₀_L2 (cosineBasis1D_ae_eq_cosineRep1D 0)
      (inSobolevSpace_cosineBasis1D_zero 1 1) hm_asymp hlam_anti hlam_nn hlam_sum hlam_exp
      (σ := σ) (by norm_num) (γ := γ) (by norm_num) (by norm_num) hM
  · exact corollary_expuq_part2 cosineBasis1D hCφ measurable_cosineRep1D
      cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le (d := 1) Nat.zero_lt_one
      (α := 1) (r := 1 / 4) zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      (measurable_cosineRep1D 0) (abs_cosineRep1D_le 0) f₀_L2 (cosineBasis1D_ae_eq_cosineRep1D 0)
      hmLow_asymp hlam_anti hlam_nn hlam_sum hlam_exp (σ := σ) (by norm_num) (γ := γ)
      (by norm_num) (by norm_num)
  · exact corollary_expuq_part3 cosineBasis1D hCφ measurable_cosineRep1D
      cosineBasis1D_ae_eq_cosineRep1D abs_cosineRep1D_le (d := 1) Nat.zero_lt_one
      (α := 1) (β := 1 / 2) (r := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
      hm_asymp hm_ge hlam_anti hlam_nn hlam_sum hlam_exp (σ := σ) (by norm_num) (γ := γ)
      (by norm_num)

end ConcreteCosineSetup

end Papers.arxiv_2212_11031

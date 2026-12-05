module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02628.Defs
public import Papers.arxiv_2209_02628.ItoWeakForm
public import Papers.arxiv_2209_02628.FokkerPlanckIBP
import Papers.arxiv_2209_02628.ItoTaylorBridge
import Papers.arxiv_2209_02628.ItoTaylorRemainder
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fokker-Planck Weak Form and Strong PDE

Formalization of Lemma 1 (`lemma.fp`) and the weak and strong forms of the Fokker-Planck equation
(`eq.integral`, `eq.fp`, and Section 2.1) from Lu, Zeng, Jiang, Zhu, and Hu (`arXiv:2209.02628`),
under standard Lean axioms. Spatial integration by parts, `fokkerPlanckRHS`,
`weak_form_expectation_eq`, and $C^2$/Schwartz test-function regularity are re-exported via
`Papers.arxiv_2209_02628.FokkerPlanckIBP`.

## Main declarations

- `Papers.arxiv_2209_02628.lemma_fp_ito_integral_eq`,
  `Papers.arxiv_2209_02628.lemma_fp_ito_weak_form`,
  `Papers.arxiv_2209_02628.lemma_fp_density_weak_form`,
  `Papers.arxiv_2209_02628.lemma_fp_strong_pde`, and
  `Papers.arxiv_2209_02628.lemma_fp_strong_pde_fokkerPlanckOperator`: Itô/Dynkin weak form
  proved directly from the Itô SDE via second-order Taylor expansion, martingale vanishing,
  Itô isometry, cross-Brownian orthogonality, and dominated convergence, together with the
  differentiated density weak form and pointwise strong Fokker-Planck PDE (Lemma 1).
-/

public section

namespace Papers.arxiv_2209_02628

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter Set
open scoped BigOperators NNReal ENNReal Matrix Topology

/-- Integral Itô/Dynkin formula for expectations of bounded $C^2$ observables with uniformly
continuous second derivatives along a $d$-dimensional Itô SDE solution, proved directly from
`hX_sde` via second-order Taylor expansion, predictable $L^2$ orthogonality, and dominated
convergence. -/
theorem lemma_fp_ito_integral_eq {d w : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : Fin w → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin w, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      iIndepFun (fun k ω ↦ W k t ω - W k s ω) P ∧
      Indep (MeasurableSpace.comap (fun ω k ↦ W k t ω - W k s ω) inferInstance) (ℱ s) P)
    {X : Fin d → ℝ≥0 → Ω → ℝ}
    {μ : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ}
    {ψ : (Fin d → ℝ) → ℝ}
    (hX_adapt : ∀ i : Fin d, Adapted ℱ (X i))
    (hX_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X i t ω))
    (hμ_l2 : ∀ u : ℝ≥0, ∀ i : Fin d,
      MemLp (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ μ (fun r ↦ X r s.toNNReal ω) s i) 2
        ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P))
    (hσ_int : ∀ i : Fin d, ∀ k : Fin w,
      BrownianIntegrable ℱ P (fun s ω ↦ σ (fun r ↦ X r s ω) (s : ℝ) i k))
    (hX_sde : ∀ u : ℝ≥0, ∀ i : Fin d, ∀ᵐ ω ∂P,
      X i u ω - X i 0 ω =
        (∫ s in (0 : ℝ)..(u : ℝ), μ (fun r ↦ X r s.toNNReal ω) s i) +
        ∑ k : Fin w, ((hW k).l2Integral u (itoIntegrandLp (hσ_int i k) u)) ω)
    (hψ : ContDiff ℝ 2 ψ)
    (hψ_bdd : ∃ C₀, ∀ x, |ψ x| ≤ C₀)
    (hψ1_bdd : ∀ i : Fin d, ∃ C₁, ∀ x, |coordPartial i ψ x| ≤ C₁)
    (hψ2_bdd : ∀ i j : Fin d, ∃ C₂, ∀ x, |coordPartial i (coordPartial j ψ) x| ≤ C₂)
    (hψ2_uc : ∀ i j : Fin d, UniformContinuous (coordPartial i (coordPartial j ψ)))
    (u : ℝ≥0) :
    (∫ ω, ψ (fun i ↦ X i u ω) ∂P) - (∫ ω, ψ (fun i ↦ X i 0 ω) ∂P) =
      ∫ s in (0 : ℝ)..(u : ℝ),
        ∫ ω, generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s.toNNReal ω) s ∂P := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with h0 | hu
  · rw [← h0]; simp
  let τ : ℕ → ℕ → ℝ≥0 := fun N m ↦ ⟨((m : ℝ) / (N : ℝ)) * (u : ℝ), by positivity⟩
  have hτ0 : ∀ N, τ N 0 = 0 := fun N ↦ Subtype.ext (by
    change ((0 : ℕ) : ℝ) / (N : ℝ) * (u : ℝ) = 0; simp)
  have hτ_mono : ∀ N, Monotone (τ N) := fun N a b hab ↦ by
    change ((a : ℝ) / (N : ℝ)) * (u : ℝ) ≤ ((b : ℝ) / (N : ℝ)) * (u : ℝ)
    gcongr
  have hτN : ∀ N ≥ 1, τ N N = u := fun N hN ↦ Subtype.ext (by
    change ((N : ℝ) / (N : ℝ)) * (u : ℝ) = u
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp)
  have hτ_step : ∀ N ≥ 1, ∀ m < N, (τ N (m + 1) : ℝ) - (τ N m : ℝ) = (u : ℝ) / (N : ℝ) :=
    fun N hN m _ ↦ by
      change (((m + 1 : ℕ) : ℝ) / (N : ℝ)) * (u : ℝ) - ((m : ℝ) / (N : ℝ)) * (u : ℝ) =
        (u : ℝ) / (N : ℝ)
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp; ring
  obtain ⟨C₀, hC₀⟩ := hψ_bdd
  have hψ_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ ψ (fun i ↦ X i t ω)) P := fun t ↦
    Integrable.of_bound
      (hψ.continuous.measurable.comp (measurable_coord hX_adapt t)).aestronglyMeasurable
      (max C₀ 0) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hC₀ _).trans (le_max_left _ _))
  have hC₁_ex := hψ1_bdd
  have hC₂_ex := hψ2_bdd
  choose C₁ hC₁ using hC₁_ex
  choose C₂ hC₂ using hC₂_ex
  let M₂ : ℝ := ∑ i : Fin d, ∑ j : Fin d, max (C₂ i j) 0
  have hM₂0 : 0 ≤ M₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hC₂_le : ∀ i j x, |coordPartial i (coordPartial j ψ) x| ≤ M₂ := fun i j x ↦
    (hC₂ i j x).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
          (Finset.mem_univ i))))
  have hψ1_sm : ∀ s i, StronglyMeasurable[ℱ s]
      (fun ω ↦ coordPartial i ψ (fun a ↦ X a s ω)) := fun s i ↦
    ((contDiff_coordPartial_of_le (m := 1) i hψ (by norm_num)).continuous.measurable.comp
      (measurable_coord_filtration hX_adapt s)).stronglyMeasurable
  have hψ2_sm : ∀ s i j, StronglyMeasurable[ℱ s]
      (fun ω ↦ coordPartial i (coordPartial j ψ) (fun a ↦ X a s ω)) := fun s i j ↦
    ((contDiff_coordPartial_of_le (m := 0) i
      (contDiff_coordPartial_of_le (m := 1) j hψ (by norm_num))
      (by simp)).continuous.measurable.comp
      (measurable_coord_filtration hX_adapt s)).stronglyMeasurable
  let ν := (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P
  let Eμ : Fin d → ℝ := fun i ↦ ∫ q, (μ (fun a ↦ X a q.1.toNNReal q.2) q.1 i) ^ 2 ∂ν
  let Eσ : Fin d → ℝ := fun i ↦ ∑ k : Fin w, ‖itoIntegrandLp (hσ_int i k) u‖ ^ 2
  let D : ℕ → ℕ → Fin d → Ω → ℝ := fun N m i ω ↦
    ∫ r in (τ N m : ℝ)..(τ N (m + 1) : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i
  let S : ℕ → ℕ → Fin d → Ω → ℝ := fun N m i ω ↦
    ∑ k : Fin w, ((hW k).l2Integral u (itoIocPred (hσ_int i k) (τ N m) (τ N (m + 1)) u)) ω
  let Tgen : ℕ → ℝ := fun N ↦ ∑ m ∈ Finset.range N,
    ((∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ), ∫ ω, ∑ i : Fin d,
      coordPartial i ψ (fun a ↦ X a (τ N m) ω) * μ (fun a ↦ X a r.toNNReal ω) r i ∂P) +
    ∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ), ∫ ω, ∑ i : Fin d, ∑ j : Fin d,
      coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
        diffusionOfSigma σ (fun a ↦ X a r.toNNReal ω) r j i ∂P)
  let TDD : ℕ → ℝ := fun N ↦ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) * ∫ ω, ∑ i : Fin d, ∑ j : Fin d,
    coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) * (D N m i ω * D N m j ω) ∂P
  let TDS1 : ℕ → ℝ := fun N ↦ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) * ∫ ω, ∑ i : Fin d, ∑ j : Fin d,
    coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) * (D N m i ω * S N m j ω) ∂P
  let TDS2 : ℕ → ℝ := fun N ↦ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) * ∫ ω, ∑ i : Fin d, ∑ j : Fin d,
    coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) * (S N m i ω * D N m j ω) ∂P
  let Trem : ℕ → ℝ := fun N ↦ ∑ m ∈ Finset.range N,
    ∫ ω, taylorRem2 ψ (fun i ↦ X i (τ N m) ω) (fun i ↦ X i (τ N (m + 1)) ω) ∂P
  have heq_sum : ∀ N ≥ 1,
      (∫ ω, ψ (fun i ↦ X i u ω) ∂P) - (∫ ω, ψ (fun i ↦ X i 0 ω) ∂P) =
        Tgen N + TDD N + TDS1 N + TDS2 N + Trem N := fun N hN ↦ by
    have htel : (∫ ω, ψ (fun i ↦ X i u ω) ∂P) - (∫ ω, ψ (fun i ↦ X i 0 ω) ∂P) =
        ∑ m ∈ Finset.range N, ∫ ω,
          (ψ (fun i ↦ X i (τ N (m + 1)) ω) - ψ (fun i ↦ X i (τ N m) ω)) ∂P := by
      have hm_eq : ∀ m ∈ Finset.range N, (∫ ω,
            (ψ (fun i ↦ X i (τ N (m + 1)) ω) - ψ (fun i ↦ X i (τ N m) ω)) ∂P) =
          (∫ ω, ψ (fun i ↦ X i (τ N (m + 1)) ω) ∂P) -
            (∫ ω, ψ (fun i ↦ X i (τ N m) ω) ∂P) := fun m _ ↦
        integral_sub (hψ_int _) (hψ_int _)
      rw [Finset.sum_congr rfl hm_eq,
        Finset.sum_range_sub (fun m ↦ ∫ ω, ψ (fun i ↦ X i (τ N m) ω) ∂P) N, hτN N hN, hτ0 N]
    have hm_decomp : ∀ m ∈ Finset.range N,
        (∫ ω, (ψ (fun i ↦ X i (τ N (m + 1)) ω) - ψ (fun i ↦ X i (τ N m) ω)) ∂P) =
          ((∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ), ∫ ω, ∑ i : Fin d,
            coordPartial i ψ (fun a ↦ X a (τ N m) ω) * μ (fun a ↦ X a r.toNNReal ω) r i ∂P) +
          ∫ r in Set.Ioc (τ N m : ℝ) (τ N (m + 1) : ℝ), ∫ ω, ∑ i : Fin d, ∑ j : Fin d,
            coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
              diffusionOfSigma σ (fun a ↦ X a r.toNNReal ω) r j i ∂P) +
          (1 / 2 : ℝ) * (∫ ω, ∑ i : Fin d, ∑ j : Fin d,
            coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
              (D N m i ω * D N m j ω) ∂P) +
          (1 / 2 : ℝ) * (∫ ω, ∑ i : Fin d, ∑ j : Fin d,
            coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
              (D N m i ω * S N m j ω) ∂P) +
          (1 / 2 : ℝ) * (∫ ω, ∑ i : Fin d, ∑ j : Fin d,
            coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
              (S N m i ω * D N m j ω) ∂P) +
          ∫ ω, taylorRem2 ψ (fun i ↦ X i (τ N m) ω) (fun i ↦ X i (τ N (m + 1)) ω) ∂P :=
      fun m hm ↦ by
        have hst : τ N m ≤ τ N (m + 1) := hτ_mono N (Nat.le_succ m)
        have htu : τ N (m + 1) ≤ u := by
          rw [← hτN N hN]; exact hτ_mono N (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
        have hD_mem : ∀ i, MemLp (D N m i) 2 P := fun i ↦
          (memLp_driftIncrement hst htu (hμ_l2 u i)).1
        have hS_mem : ∀ i, MemLp (S N m i) 2 P := fun i ↦
          memLp_finsetSum Finset.univ fun k _ ↦ Lp.memLp _
        have hlin1 : ∀ (f : Fin d → Ω → ℝ), (∀ i, MemLp (f i) 2 P) →
            Integrable (fun ω ↦ ∑ i : Fin d,
              coordPartial i ψ (fun a ↦ X a (τ N m) ω) * f i ω) P := fun f hf ↦
          integrable_finsetSum _ fun i _ ↦ by
            have hi := (hf i).integrable one_le_two
            exact (hi.const_mul (max (C₁ i) 0)).mono
              (((hψ1_sm (τ N m) i).mono (ℱ.le _)).aestronglyMeasurable.mul hi.aestronglyMeasurable)
              (ae_of_all P fun ω ↦ by
                simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (C₁ i) 0)]
                exact mul_le_mul_of_nonneg_right ((hC₁ i _).trans (le_max_left _ _))
                  (by positivity))
        have hquad2 : ∀ (f g : Fin d → Ω → ℝ), (∀ i, MemLp (f i) 2 P) → (∀ j, MemLp (g j) 2 P) →
            Integrable (fun ω ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
              coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) * (f i ω * g j ω)) P :=
          fun f g hf hg ↦ (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ by
            have hp := (hf i).integrable_mul (hg j)
            exact (hp.const_mul (max (C₂ i j) 0)).mono
              (((hψ2_sm (τ N m) i j).mono (ℱ.le _)).aestronglyMeasurable.mul
                hp.aestronglyMeasurable)
              (ae_of_all P fun ω ↦ by
                simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul,
                  abs_of_nonneg (le_max_right (C₂ i j) 0)]
                exact mul_le_mul_of_nonneg_right ((hC₂ i j _).trans (le_max_left _ _))
                  (by positivity))).const_mul _
        let fLD : Ω → ℝ := fun ω ↦
          ∑ i : Fin d, coordPartial i ψ (fun a ↦ X a (τ N m) ω) * D N m i ω
        let fLS : Ω → ℝ := fun ω ↦
          ∑ i : Fin d, coordPartial i ψ (fun a ↦ X a (τ N m) ω) * S N m i ω
        let fSS : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) * (S N m i ω * S N m j ω)
        let fDD : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) * (D N m i ω * D N m j ω)
        let fDS : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) * (D N m i ω * S N m j ω)
        let fSD : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) * (S N m i ω * D N m j ω)
        have hiLD : Integrable fLD P := hlin1 (D N m) hD_mem
        have hiLS : Integrable fLS P := hlin1 (S N m) hS_mem
        have hiSS : Integrable fSS P := hquad2 (S N m) (S N m) hS_mem hS_mem
        have hiDD : Integrable fDD P := hquad2 (D N m) (D N m) hD_mem hD_mem
        have hiDS : Integrable fDS P := hquad2 (D N m) (S N m) hD_mem hS_mem
        have hiSD : Integrable fSD P := hquad2 (S N m) (D N m) hS_mem hD_mem
        have hi12 : Integrable (fun ω ↦ fLD ω + fLS ω) P := hiLD.add hiLS
        have hi13 : Integrable (fun ω ↦ fLD ω + fLS ω + fSS ω) P := hi12.add hiSS
        have hi14 : Integrable (fun ω ↦ fLD ω + fLS ω + fSS ω + fDD ω) P := hi13.add hiDD
        have hi15 : Integrable (fun ω ↦ fLD ω + fLS ω + fSS ω + fDD ω + fDS ω) P :=
          hi14.add hiDS
        have hi16 : Integrable (fun ω ↦ fLD ω + fLS ω + fSS ω + fDD ω + fDS ω + fSD ω) P :=
          hi15.add hiSD
        have hae_sde : ∀ᵐ ω ∂P, ∀ i : Fin d,
            X i (τ N (m + 1)) ω - X i (τ N m) ω = D N m i ω + S N m i ω :=
          ae_all_iff.mpr fun i ↦ ae_sub_eq_drift_add_stoch hW hμ_l2 hσ_int hX_sde hst htu i
        have hae_id :
            (fun ω ↦ ψ (fun i ↦ X i (τ N (m + 1)) ω) - ψ (fun i ↦ X i (τ N m) ω)) =ᵐ[P]
            fun ω ↦ fLD ω + fLS ω + fSS ω + fDD ω + fDS ω + fSD ω +
              taylorRem2 ψ (fun i ↦ X i (τ N m) ω) (fun i ↦ X i (τ N (m + 1)) ω) :=
          hae_sde.mono fun ω hω ↦ by
            simp only [taylorRem2_apply]
            have h1 : (∑ i : Fin d, coordPartial i ψ (fun a ↦ X a (τ N m) ω) *
                (X i (τ N (m + 1)) ω - X i (τ N m) ω)) = fLD ω + fLS ω := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i, mul_add]
            have h2 : (∑ i : Fin d, ∑ j : Fin d,
                coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
                  ((X i (τ N (m + 1)) ω - X i (τ N m) ω) *
                    (X j (τ N (m + 1)) ω - X j (τ N m) ω))) =
                (∑ i : Fin d, ∑ j : Fin d,
                  coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
                    (S N m i ω * S N m j ω)) +
                (∑ i : Fin d, ∑ j : Fin d,
                  coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
                    (D N m i ω * D N m j ω)) +
                (∑ i : Fin d, ∑ j : Fin d,
                  coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
                    (D N m i ω * S N m j ω)) +
                (∑ i : Fin d, ∑ j : Fin d,
                  coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
                    (S N m i ω * D N m j ω)) := by
              simp_rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hω i, hω j]; ring
            dsimp only [fSS, fDD, fDS, fSD]
            linarith
        have hrem_int : Integrable (fun ω ↦
            taylorRem2 ψ (fun i ↦ X i (τ N m) ω) (fun i ↦ X i (τ N (m + 1)) ω)) P := by
          refine (((hψ_int (τ N (m + 1))).sub (hψ_int (τ N m))).sub hi16).congr
            (hae_id.mono fun ω hω ↦ ?_)
          simp only [Pi.sub_apply] at hω ⊢
          linarith
        have hLS_zero : ∫ ω, fLS ω ∂P = 0 := by
          have hint_ik : ∀ i k, Integrable (fun ω ↦ coordPartial i ψ (fun a ↦ X a (τ N m) ω) *
              ((hW k).l2Integral u (itoIocPred (hσ_int i k) (τ N m) (τ N (m + 1)) u)) ω) P :=
            fun i k ↦ ((Lp.memLp _).integrable one_le_two |>.const_mul (max (C₁ i) 0)).mono
              (((hψ1_sm (τ N m) i).mono (ℱ.le _)).aestronglyMeasurable.mul
                (Lp.memLp _).aestronglyMeasurable)
              (ae_of_all P fun ω ↦ by
                simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (C₁ i) 0)]
                exact mul_le_mul_of_nonneg_right ((hC₁ i _).trans (le_max_left _ _))
                  (by positivity))
          have hEq : fLS =
              fun ω ↦ ∑ i : Fin d, ∑ k : Fin w, coordPartial i ψ (fun a ↦ X a (τ N m) ω) *
                ((hW k).l2Integral u (itoIocPred (hσ_int i k) (τ N m) (τ N (m + 1)) u)) ω :=
            funext fun ω ↦ Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
          rw [hEq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint_ik i k]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [integral_finsetSum _ fun k _ ↦ hint_ik i k]
          exact Finset.sum_eq_zero fun k _ ↦ integral_mul_l2Integral_itoIocPred_eq_zero (hW k)
            (hσ_int i k) htu (hψ1_sm (τ N m) i) (fun ω ↦ hC₁ i _)
        rw [integral_congr_ae hae_id]
        rw [integral_add hi16 hrem_int, integral_add hi15 hiSD, integral_add hi14 hiDS,
          integral_add hi13 hiDD, integral_add hi12 hiSS, integral_add hiLD hiLS,
          hLS_zero, add_zero]
        dsimp only [fLD, fSS, fDD, fDS, fSD]
        rw [integral_linear_drift_eq hX_adapt hμ_l2 hψ hψ1_bdd hst htu,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_quad_stochastic_eq hW hW_indep hX_adapt hσ_int hψ hψ2_bdd htu]
    rw [htel, Finset.sum_congr rfl hm_decomp]
    dsimp only [Tgen, TDD, TDS1, TDS2, Trem]
    simp only [Finset.sum_add_distrib]
  have hTgen : Tendsto Tgen atTop (𝓝 (∫ s in (0 : ℝ)..(u : ℝ),
      ∫ ω, generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s.toNNReal ω) s ∂P)) :=
    tendsto_generator_riemann_sum hX_adapt hX_cont hμ_l2 hσ_int hψ hψ1_bdd hψ2_bdd τ hτ0
      hτ_mono hτN hτ_step
  have hEμ_le : ∀ N ≥ 1, ∀ i, ∑ m ∈ Finset.range N, ∫ ω, D N m i ω ^ 2 ∂P ≤
      ((u : ℝ) / (N : ℝ)) * Eμ i := fun N hN i ↦
    sum_integral_sq_driftIncrement_le hμ_l2 τ hτ0 hτ_mono hτN hτ_step i hN
  have hEσ_le : ∀ N, ∀ i, ∑ m ∈ Finset.range N, ∫ ω, S N m i ω ^ 2 ∂P ≤ (w : ℝ) * Eσ i :=
    fun N i ↦ sum_integral_sq_stochIncrement_le hW hσ_int u N (hτ_mono N) i
  have hTDD : Tendsto TDD atTop (𝓝 0) := by
    let Bnd : ℕ → ℝ := fun N ↦ (1 / 2 : ℝ) *
      (M₂ * (∑ i : Fin d, Real.sqrt (((u : ℝ) / (N : ℝ)) * Eμ i)) *
        (∑ j : Fin d, Real.sqrt (((u : ℝ) / (N : ℝ)) * Eμ j)))
    have hBnd_tend : Tendsto Bnd atTop (𝓝 0) := by
      have ht : ∀ i : Fin d, Tendsto (fun N : ℕ ↦ Real.sqrt (((u : ℝ) / (N : ℝ)) * Eμ i))
          atTop (𝓝 0) := fun i ↦ by
        simpa only [zero_mul, Real.sqrt_zero] using
          ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul_const (Eμ i)).sqrt
      simpa only [Finset.sum_const_zero, mul_zero] using tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ ht i)).mul
          (tendsto_finsetSum Finset.univ fun j _ ↦ ht j))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hBnd_tend)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hbd := abs_sum_integral_bilinear_le N
      (fun m i j ω ↦ coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω))
      (fun m _ i j ↦ ((hψ2_sm (τ N m) i j).mono (ℱ.le _)).aestronglyMeasurable)
      hM₂0 (fun _ _ i j _ ↦ hC₂_le i j _) (D N) (D N)
      (fun m hm i ↦ (memLp_driftIncrement (hτ_mono N (Nat.le_succ m))
        (by rw [← hτN N hN]; exact hτ_mono N (Nat.succ_le_of_lt (Finset.mem_range.mp hm)))
        (hμ_l2 u i)).1)
      (fun m hm i ↦ (memLp_driftIncrement (hτ_mono N (Nat.le_succ m))
        (by rw [← hτN N hN]; exact hτ_mono N (Nat.succ_le_of_lt (Finset.mem_range.mp hm)))
        (hμ_l2 u i)).1)
      (hEμ_le N hN) (hEμ_le N hN)
    rw [Real.norm_eq_abs, show TDD N = (1 / 2 : ℝ) * ∑ m ∈ Finset.range N, ∫ ω, ∑ i : Fin d,
        ∑ j : Fin d, coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
          (D N m i ω * D N m j ω) ∂P by dsimp [TDD]; rw [Finset.mul_sum], abs_mul,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hbd (by positivity)
  have hTDS1 : Tendsto TDS1 atTop (𝓝 0) := by
    let Bnd : ℕ → ℝ := fun N ↦ (1 / 2 : ℝ) *
      (M₂ * (∑ i : Fin d, Real.sqrt (((u : ℝ) / (N : ℝ)) * Eμ i)) *
        (∑ j : Fin d, Real.sqrt ((w : ℝ) * Eσ j)))
    have hBnd_tend : Tendsto Bnd atTop (𝓝 0) := by
      have ht : ∀ i : Fin d, Tendsto (fun N : ℕ ↦ Real.sqrt (((u : ℝ) / (N : ℝ)) * Eμ i))
          atTop (𝓝 0) := fun i ↦ by
        simpa only [zero_mul, Real.sqrt_zero] using
          ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul_const (Eμ i)).sqrt
      simpa only [Finset.sum_const_zero, mul_zero, zero_mul] using tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ ht i)).mul_const _)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hBnd_tend)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hbd := abs_sum_integral_bilinear_le N
      (fun m i j ω ↦ coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω))
      (fun m _ i j ↦ ((hψ2_sm (τ N m) i j).mono (ℱ.le _)).aestronglyMeasurable)
      hM₂0 (fun _ _ i j _ ↦ hC₂_le i j _) (D N) (S N)
      (fun m hm i ↦ (memLp_driftIncrement (hτ_mono N (Nat.le_succ m))
        (by rw [← hτN N hN]; exact hτ_mono N (Nat.succ_le_of_lt (Finset.mem_range.mp hm)))
        (hμ_l2 u i)).1)
      (fun _ _ j ↦ memLp_finsetSum Finset.univ fun k _ ↦ Lp.memLp _)
      (hEμ_le N hN) (hEσ_le N)
    rw [Real.norm_eq_abs, show TDS1 N = (1 / 2 : ℝ) * ∑ m ∈ Finset.range N, ∫ ω, ∑ i : Fin d,
        ∑ j : Fin d, coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
          (D N m i ω * S N m j ω) ∂P by dsimp [TDS1]; rw [Finset.mul_sum], abs_mul,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hbd (by positivity)
  have hTDS2 : Tendsto TDS2 atTop (𝓝 0) := by
    let Bnd : ℕ → ℝ := fun N ↦ (1 / 2 : ℝ) *
      (M₂ * (∑ i : Fin d, Real.sqrt ((w : ℝ) * Eσ i)) *
        (∑ j : Fin d, Real.sqrt (((u : ℝ) / (N : ℝ)) * Eμ j)))
    have hBnd_tend : Tendsto Bnd atTop (𝓝 0) := by
      have ht : ∀ j : Fin d, Tendsto (fun N : ℕ ↦ Real.sqrt (((u : ℝ) / (N : ℝ)) * Eμ j))
          atTop (𝓝 0) := fun j ↦ by
        simpa only [zero_mul, Real.sqrt_zero] using
          ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul_const (Eμ j)).sqrt
      simpa only [Finset.sum_const_zero, mul_zero] using tendsto_const_nhds.mul
        (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦ ht j))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hBnd_tend)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hbd := abs_sum_integral_bilinear_le N
      (fun m i j ω ↦ coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω))
      (fun m _ i j ↦ ((hψ2_sm (τ N m) i j).mono (ℱ.le _)).aestronglyMeasurable)
      hM₂0 (fun _ _ i j _ ↦ hC₂_le i j _) (S N) (D N)
      (fun _ _ i ↦ memLp_finsetSum Finset.univ fun k _ ↦ Lp.memLp _)
      (fun m hm j ↦ (memLp_driftIncrement (hτ_mono N (Nat.le_succ m))
        (by rw [← hτN N hN]; exact hτ_mono N (Nat.succ_le_of_lt (Finset.mem_range.mp hm)))
        (hμ_l2 u j)).1)
      (hEσ_le N) (hEμ_le N hN)
    rw [Real.norm_eq_abs, show TDS2 N = (1 / 2 : ℝ) * ∑ m ∈ Finset.range N, ∫ ω, ∑ i : Fin d,
        ∑ j : Fin d, coordPartial i (coordPartial j ψ) (fun a ↦ X a (τ N m) ω) *
          (S N m i ω * D N m j ω) ∂P by dsimp [TDS2]; rw [Finset.mul_sum], abs_mul,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hbd (by positivity)
  have hTrem : Tendsto Trem atTop (𝓝 0) :=
    tendsto_taylorRem2_zero hW hX_adapt hX_cont hμ_l2 hσ_int hX_sde hψ hψ2_bdd hψ2_uc τ hτ0
      hτ_mono hτN hτ_step
  have hsum_tend : Tendsto (fun N ↦ Tgen N + TDD N + TDS1 N + TDS2 N + Trem N) atTop
      (𝓝 (∫ s in (0 : ℝ)..(u : ℝ),
        ∫ ω, generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s.toNNReal ω) s ∂P)) := by
    simpa only [add_zero] using (((hTgen.add hTDD).add hTDS1).add hTDS2).add hTrem
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with N hN; exact heq_sum N hN))
    hsum_tend

/-- Differentiated Itô/Dynkin weak form of the Fokker-Planck equation (Lemma 1):
over a general filtered probability space `(Ω, ℱ, P)` with `IsFilteredPreBrownianReal` drivers
`W : Fin w → ℝ≥0 → Ω → ℝ` and no bounded-path assumption on `X`, the expectation curve
$s \mapsto \mathbb{E}[\psi(X_s)]$ has derivative $\mathbb{E}[(\mathcal{L}^*\psi)(X_t, t)]$
for every $t > 0$. -/
theorem lemma_fp_ito_weak_form {d w : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : Fin w → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin w, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      iIndepFun (fun k ω ↦ W k t ω - W k s ω) P ∧
      Indep (MeasurableSpace.comap (fun ω k ↦ W k t ω - W k s ω) inferInstance) (ℱ s) P)
    {X : Fin d → ℝ≥0 → Ω → ℝ}
    {μ : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ}
    {ψ : (Fin d → ℝ) → ℝ}
    (hX_adapt : ∀ i : Fin d, Adapted ℱ (X i))
    (hX_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X i t ω))
    (hμ_l2 : ∀ u : ℝ≥0, ∀ i : Fin d,
      MemLp (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ μ (fun r ↦ X r s.toNNReal ω) s i) 2
        ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P))
    (hσ_int : ∀ i : Fin d, ∀ k : Fin w,
      BrownianIntegrable ℱ P (fun s ω ↦ σ (fun r ↦ X r s ω) (s : ℝ) i k))
    (hX_sde : ∀ u : ℝ≥0, ∀ i : Fin d, ∀ᵐ ω ∂P,
      X i u ω - X i 0 ω =
        (∫ s in (0 : ℝ)..(u : ℝ), μ (fun r ↦ X r s.toNNReal ω) s i) +
        ∑ k : Fin w, ((hW k).l2Integral u (itoIntegrandLp (hσ_int i k) u)) ω)
    (hψ : ContDiff ℝ 2 ψ)
    (hψ_bdd : ∃ C₀, ∀ x, |ψ x| ≤ C₀)
    (hψ1_bdd : ∀ i : Fin d, ∃ C₁, ∀ x, |coordPartial i ψ x| ≤ C₁)
    (hψ2_bdd : ∀ i j : Fin d, ∃ C₂, ∀ x, |coordPartial i (coordPartial j ψ) x| ≤ C₂)
    (hψ2_uc : ∀ i j : Fin d, UniformContinuous (coordPartial i (coordPartial j ψ)))
    (hcont : ContinuousOn
      (fun s : ℝ ↦
        ∫ ω, generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s.toNNReal ω) s ∂P)
      (Set.Ici 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ∫ ω, ψ (fun i ↦ X i s.toNNReal ω) ∂P)
      (∫ ω, generatorAction μ (diffusionOfSigma σ) ψ (fun i ↦ X i t.toNNReal ω) t ∂P) t := by
  let F : ℝ → ℝ := fun s ↦
    ∫ ω, generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s.toNNReal ω) s ∂P
  let c₀ : ℝ := ∫ ω, ψ (fun i ↦ X i 0 ω) ∂P
  have hev : (fun s : ℝ ↦ ∫ ω, ψ (fun i ↦ X i s.toNNReal ω) ∂P) =ᶠ[𝓝 t]
      fun u ↦ c₀ + ∫ s in (0 : ℝ)..u, F s := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hu_eq : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu.le
    have hweak := lemma_fp_ito_integral_eq hW hW_indep hX_adapt hX_cont hμ_l2 hσ_int hX_sde
      hψ hψ_bdd hψ1_bdd hψ2_bdd hψ2_uc u.toNNReal
    rw [hu_eq] at hweak
    linarith
  have hIoi_mem : Set.Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
  have hIci_mem : Set.Ici (0 : ℝ) ∈ 𝓝 t :=
    Filter.mem_of_superset hIoi_mem Set.Ioi_subset_Ici_self
  have hInt : IntervalIntegrable F volume 0 t :=
    (hcont.mono (by rw [Set.uIcc_of_le ht.le]; exact fun x hx ↦ hx.1)).intervalIntegrable
  have hContAt : ContinuousAt F t := hcont.continuousAt hIci_mem
  have hMeas : StronglyMeasurableAtFilter F (𝓝 t) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      ((hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable isOpen_Ioi.measurableSet)
      hIoi_mem
  have hFTC : HasDerivAt (fun u ↦ c₀ + ∫ s in (0 : ℝ)..u, F s) (F t) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right hInt hMeas hContAt).const_add c₀
  exact hFTC.congr_of_eventuallyEq hev

private lemma measurable_generatorAction {d w : ℕ}
    {μ : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ}
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (s : ℝ)
    (hμ_meas : Measurable (fun x ↦ μ x s))
    (hσ_meas : Measurable (fun x ↦ σ x s)) :
    Measurable (fun x : Fin d → ℝ ↦ generatorAction μ (diffusionOfSigma σ) ψ x s) := by
  have hψ1 : ∀ r : Fin d, Measurable (coordPartial r ψ) := fun r ↦
    (contDiff_coordPartial_of_le (m := 1) r hψ (by norm_num)).continuous.measurable
  have hψ2 : ∀ r u : Fin d, Measurable (coordPartial r (coordPartial u ψ)) := fun r u ↦
    (contDiff_coordPartial_of_le (m := 0) r
      (contDiff_coordPartial_of_le (m := 1) u hψ (by norm_num)) (by simp)).continuous.measurable
  simp_rw [generatorAction_apply, diffusionOfSigma_apply]
  refine (Finset.measurable_sum _ fun r _ ↦
    ((measurable_pi_apply r).comp hμ_meas).mul (hψ1 r)).add
      (Finset.measurable_sum _ fun r _ ↦ Finset.measurable_sum _ fun u _ ↦ ?_)
  have hD : Measurable (fun x ↦ (1 / 2 : ℝ) * ∑ k : Fin w, σ x s u k * σ x s r k) :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      ((measurable_pi_apply k).comp ((measurable_pi_apply u).comp hσ_meas)).mul
        ((measurable_pi_apply k).comp ((measurable_pi_apply r).comp hσ_meas)))
  exact hD.mul (hψ2 r u)

/-- Differentiated weak form of the Fokker-Planck equation for an SDE with probability density
$p(\cdot, t)$: from the genuine PDF law `hlaw` and SDE `hX_sde`, `weakResidual` vanishes. -/
theorem lemma_fp_density_weak_form {d w : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : Fin w → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin w, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      iIndepFun (fun k ω ↦ W k t ω - W k s ω) P ∧
      Indep (MeasurableSpace.comap (fun ω k ↦ W k t ω - W k s ω) inferInstance) (ℱ s) P)
    {X : Fin d → ℝ≥0 → Ω → ℝ}
    {μ : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ}
    {p : (Fin d → ℝ) → ℝ → ℝ}
    {ψ : (Fin d → ℝ) → ℝ}
    (hX_adapt : ∀ i : Fin d, Adapted ℱ (X i))
    (hX_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X i t ω))
    (hμ_l2 : ∀ u : ℝ≥0, ∀ i : Fin d,
      MemLp (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ μ (fun r ↦ X r s.toNNReal ω) s i) 2
        ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P))
    (hσ_int : ∀ i : Fin d, ∀ k : Fin w,
      BrownianIntegrable ℱ P (fun s ω ↦ σ (fun r ↦ X r s ω) (s : ℝ) i k))
    (hX_sde : ∀ u : ℝ≥0, ∀ i : Fin d, ∀ᵐ ω ∂P,
      X i u ω - X i 0 ω =
        (∫ s in (0 : ℝ)..(u : ℝ), μ (fun r ↦ X r s.toNNReal ω) s i) +
        ∑ k : Fin w, ((hW k).l2Integral u (itoIntegrandLp (hσ_int i k) u)) ω)
    (hψ : ContDiff ℝ 2 ψ)
    (hψ_bdd : ∃ C₀, ∀ x, |ψ x| ≤ C₀)
    (hψ1_bdd : ∀ i : Fin d, ∃ C₁, ∀ x, |coordPartial i ψ x| ≤ C₁)
    (hψ2_bdd : ∀ i j : Fin d, ∃ C₂, ∀ x, |coordPartial i (coordPartial j ψ) x| ≤ C₂)
    (hψ2_uc : ∀ i j : Fin d, UniformContinuous (coordPartial i (coordPartial j ψ)))
    (hp_nonneg : ∀ x : Fin d → ℝ, ∀ s : ℝ, 0 ≤ s → 0 ≤ p x s)
    (hp_meas : ∀ s : ℝ, 0 ≤ s → Measurable (fun x ↦ p x s))
    (hlaw : ∀ s : ℝ≥0,
      Measure.map (fun ω i ↦ X i s ω) P = volume.withDensity fun x ↦ ENNReal.ofReal (p x (s : ℝ)))
    (hμ_meas : ∀ s : ℝ, 0 ≤ s → Measurable (fun x ↦ μ x s))
    (hσ_meas : ∀ s : ℝ, 0 ≤ s → Measurable (fun x ↦ σ x s))
    (hcont : ContinuousOn
      (fun s : ℝ ↦ ∫ x : Fin d → ℝ, p x s * generatorAction μ (diffusionOfSigma σ) ψ x s)
      (Set.Ici 0))
    {t : ℝ} (ht : 0 < t) :
    weakResidual μ (diffusionOfSigma σ) p ψ t = 0 := by
  have hX_meas : ∀ s : ℝ≥0, AEMeasurable (fun ω i ↦ X i s ω) P := fun s ↦
    (measurable_coord hX_adapt s).aemeasurable
  have hden_ψ : ∀ s : ℝ≥0, densityExpectation p ψ (s : ℝ) =
      ∫ ω, ψ (fun i ↦ X i s ω) ∂P := fun s ↦ by
    rw [weak_form_expectation_eq p ψ (s : ℝ) (hp_meas s s.coe_nonneg)
        (fun x ↦ hp_nonneg x s s.coe_nonneg),
      ← hlaw s,
      integral_map (hX_meas s) hψ.continuous.aestronglyMeasurable]
  have hden_L : ∀ s : ℝ, 0 ≤ s →
      (∫ ω, generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s.toNNReal ω) s ∂P) =
        ∫ x : Fin d → ℝ, p x s * generatorAction μ (diffusionOfSigma σ) ψ x s := fun s hs ↦ by
    let s' : ℝ≥0 := ⟨s, hs⟩
    have hs'_coe : (s' : ℝ) = s := rfl
    have hnn_eq : s.toNNReal = s' := Real.toNNReal_of_nonneg hs
    have hmeas_g := measurable_generatorAction hψ s (hμ_meas s hs) (hσ_meas s hs)
    calc
      (∫ ω, generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s.toNNReal ω) s ∂P)
        = ∫ ω, generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s' ω) s ∂P := by
            simp only [hnn_eq]
      _ = ∫ x : Fin d → ℝ, generatorAction μ (diffusionOfSigma σ) ψ x s
            ∂(Measure.map (fun ω i ↦ X i s' ω) P) :=
            (integral_map (hX_meas s') hmeas_g.stronglyMeasurable.aestronglyMeasurable).symm
      _ = ∫ x : Fin d → ℝ, generatorAction μ (diffusionOfSigma σ) ψ x s
            ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x s)) := by
            rw [hlaw s', hs'_coe]
      _ = ∫ x : Fin d → ℝ, p x s * generatorAction μ (diffusionOfSigma σ) ψ x s := by
            rw [← densityExpectation_apply,
              weak_form_expectation_eq p _ s (hp_meas s hs) (fun x ↦ hp_nonneg x s hs)]
  have hcont_ito : ContinuousOn
      (fun s : ℝ ↦
        ∫ ω, generatorAction μ (diffusionOfSigma σ) ψ (fun r ↦ X r s.toNNReal ω) s ∂P)
      (Set.Ici 0) :=
    hcont.congr fun s hs ↦ hden_L s hs
  have hderiv_ito := lemma_fp_ito_weak_form hW hW_indep hX_adapt hX_cont hμ_l2 hσ_int hX_sde
    hψ hψ_bdd hψ1_bdd hψ2_bdd hψ2_uc hcont_ito ht
  have hev : densityExpectation p ψ =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∫ ω, ψ (fun i ↦ X i s.toNNReal ω) ∂P := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs_eq : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.le
    simpa only [hs_eq] using hden_ψ s.toNNReal
  have hderiv_den : HasDerivAt (densityExpectation p ψ)
      (∫ x : Fin d → ℝ, p x t * generatorAction μ (diffusionOfSigma σ) ψ x t) t := by
    rw [← hden_L t ht.le]
    exact hderiv_ito.congr_of_eventuallyEq hev
  rw [weakResidual_apply, hderiv_den.deriv, sub_self]

private lemma integrable_mul_of_continuous_hasCompactSupport {d : ℕ} {G H : (Fin d → ℝ) → ℝ}
    (hG : Continuous G) (hH : Continuous H) (hsupp : HasCompactSupport H) :
    Integrable (fun y ↦ G y * H y) volume :=
  (hG.mul hH).integrable_of_hasCompactSupport hsupp.mul_left

private lemma hasDerivAt_densityExpectation_of_compactSupport {d : ℕ}
    {p : (Fin d → ℝ) → ℝ → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hp_cont : ∀ u ∈ s, Continuous (fun x ↦ p x u))
    (hp_diff : ∀ x : Fin d → ℝ, ∀ u ∈ s, DifferentiableAt ℝ (fun v ↦ p x v) u)
    (hp_deriv_cont : ContinuousOn
      (fun q : (Fin d → ℝ) × ℝ ↦ deriv (fun v ↦ p q.1 v) q.2) (Set.univ ×ˢ s))
    {ψ : (Fin d → ℝ) → ℝ} (hψ_cont : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    HasDerivAt (densityExpectation p ψ)
      (∫ x : Fin d → ℝ, deriv (fun v ↦ p x v) t * ψ x) t := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let B : Set ℝ := Metric.closedBall t (ε / 2)
  have hB_sub : B ⊆ s :=
    Set.Subset.trans (Metric.closedBall_subset_ball (half_lt_self hε)) hball
  have hB_mem : B ∈ 𝓝 t := Metric.closedBall_mem_nhds t (half_pos hε)
  have ht_s : t ∈ s := hB_sub (Metric.mem_closedBall_self (half_pos hε).le)
  obtain ⟨M, hM⟩ := (hsupp.prod (isCompact_closedBall t (ε / 2))).exists_bound_of_continuousOn
    (hp_deriv_cont.mono (Set.prod_mono (Set.subset_univ _) hB_sub))
  let C : ℝ := max M 0
  have hF_meas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (fun x ↦ p x u * ψ x) volume :=
    Filter.Eventually.mono hB_mem fun u hu ↦
      ((hp_cont u (hB_sub hu)).mul hψ_cont).aestronglyMeasurable
  have hF_int : Integrable (fun x ↦ p x t * ψ x) volume :=
    integrable_mul_of_continuous_hasCompactSupport (hp_cont t ht_s) hψ_cont hsupp
  have hp_deriv_t_cont : Continuous (fun x : Fin d → ℝ ↦ deriv (fun v ↦ p x v) t) :=
    hp_deriv_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun x ↦ ⟨Set.mem_univ x, ht_s⟩
  have hbound : ∀ᵐ x ∂volume, ∀ u ∈ B, ‖deriv (fun v ↦ p x v) u * ψ x‖ ≤ C * |ψ x| :=
    Filter.Eventually.of_forall fun x u hu ↦ by
      by_cases hx : x ∈ tsupport ψ
      · rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((hM (x, u) ⟨hx, hu⟩).trans (le_max_left M 0)) (abs_nonneg _)
      · have hψx : ψ x = 0 := Function.notMem_support.mp fun h ↦ hx (subset_tsupport ψ h)
        simp [hψx]
  have hbound_int : Integrable (fun x ↦ C * |ψ x|) volume :=
    (hψ_cont.abs.const_mul C).integrable_of_hasCompactSupport
      (hsupp.comp_left (g := fun r : ℝ ↦ C * |r|) (by simp))
  have hderiv : ∀ᵐ x ∂volume, ∀ u ∈ B,
      HasDerivAt (fun v ↦ p x v * ψ x) (deriv (fun v ↦ p x v) u * ψ x) u :=
    Filter.Eventually.of_forall fun x u hu ↦
      (hp_diff x u (hB_sub hu)).hasDerivAt.mul_const (ψ x)
  rw [densityExpectation_def]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hB_mem hF_meas hF_int
    (hp_deriv_t_cont.mul hψ_cont).aestronglyMeasurable hbound hbound_int hderiv).2

private lemma continuousOn_generatorAction_of_contDiff {d w : ℕ}
    {μ : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ}
    (hμ_cont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ ↦ μ q.1 q.2) (Set.univ ×ˢ Set.Ici 0))
    (hσ_cont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ ↦ σ q.1 q.2) (Set.univ ×ˢ Set.Ici 0))
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContinuousOn
      (fun q : (Fin d → ℝ) × ℝ ↦ generatorAction μ (diffusionOfSigma σ) ψ q.1 q.2)
      (Set.univ ×ˢ Set.Ici 0) := by
  have hψ1 : ∀ r : Fin d, Continuous (coordPartial r ψ) := fun r ↦
    (contDiff_coordPartial_of_le (m := 1) r hψ (by norm_num)).continuous
  have hψ2 : ∀ r u : Fin d, Continuous (coordPartial r (coordPartial u ψ)) := fun r u ↦
    (contDiff_coordPartial_of_le (m := 0) r
      (contDiff_coordPartial_of_le (m := 1) u hψ (by norm_num)) (by simp)).continuous
  simp_rw [generatorAction_apply, diffusionOfSigma_apply]
  refine (continuousOn_finsetSum Finset.univ fun r _ ↦ ?_).add
    (continuousOn_finsetSum Finset.univ fun r _ ↦
      continuousOn_finsetSum Finset.univ fun u _ ↦ ?_)
  · exact ((continuous_apply r).comp_continuousOn hμ_cont).mul
      ((hψ1 r).continuousOn.comp continuousOn_fst (fun _ _ ↦ Set.mem_univ _))
  · have hD : ContinuousOn
        (fun q : (Fin d → ℝ) × ℝ ↦ (1 / 2 : ℝ) * ∑ k : Fin w, σ q.1 q.2 u k * σ q.1 q.2 r k)
        (Set.univ ×ˢ Set.Ici 0) :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ ↦
        ((continuous_apply k).comp_continuousOn
          ((continuous_apply u).comp_continuousOn hσ_cont)).mul
          ((continuous_apply k).comp_continuousOn
            ((continuous_apply r).comp_continuousOn hσ_cont)))
    exact hD.mul ((hψ2 r u).continuousOn.comp continuousOn_fst (fun _ _ ↦ Set.mem_univ _))

private lemma hasCompactSupport_generatorAction_slice {d w : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ)
    {ψ : (Fin d → ℝ) → ℝ} (s : ℝ) :
    tsupport (fun x : Fin d → ℝ ↦ generatorAction μ (diffusionOfSigma σ) ψ x s) ⊆ tsupport ψ := by
  have hsub1 : ∀ r : Fin d, tsupport (coordPartial r ψ) ⊆ tsupport ψ := fun r x hx ↦ by
    by_contra hnot
    have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport _).isOpen_compl
    have hz : coordPartial r ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with y hy
      have h0 : ψ =ᶠ[𝓝 y] 0 := Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz ↦
        Function.notMem_support.mp fun h ↦ hz (subset_tsupport ψ h)
      rw [coordPartial_congr_of_eventuallyEq r h0, coordPartial_zero]; rfl
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx
  have hsub2 : ∀ r u : Fin d, tsupport (coordPartial r (coordPartial u ψ)) ⊆ tsupport ψ :=
    fun r u x hx ↦ by
      by_contra hnot
      have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport _).isOpen_compl
      have hz : coordPartial r (coordPartial u ψ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hnot] with y hy
        have h0 : coordPartial u ψ =ᶠ[𝓝 y] 0 := Filter.eventually_of_mem (hopen.mem_nhds hy)
          fun z hz ↦ notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hz (hsub1 u h)) |>.eq_of_nhds
        rw [coordPartial_congr_of_eventuallyEq r h0, coordPartial_zero]; rfl
      exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx
  intro x hx
  by_contra hnot
  have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport _).isOpen_compl
  have hz : (fun y ↦ generatorAction μ (diffusionOfSigma σ) ψ y s) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hnot] with y hy
    have h1 : ∀ r : Fin d, coordPartial r ψ y = 0 := fun r ↦
      Function.notMem_support.mp fun h ↦ hy (hsub1 r (subset_tsupport _ h))
    have h2 : ∀ r u : Fin d, coordPartial r (coordPartial u ψ) y = 0 := fun r u ↦
      Function.notMem_support.mp fun h ↦ hy (hsub2 r u (subset_tsupport _ h))
    simp [generatorAction_apply, h1, h2]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx

private lemma continuousOn_integral_density_generatorAction_of_compactSupport {d w : ℕ}
    {μ : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ}
    {p : (Fin d → ℝ) → ℝ → ℝ}
    (hp_cont_joint : ContinuousOn (fun q : (Fin d → ℝ) × ℝ ↦ p q.1 q.2) (Set.univ ×ˢ Set.Ici 0))
    (hμ_cont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ ↦ μ q.1 q.2) (Set.univ ×ˢ Set.Ici 0))
    (hσ_cont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ ↦ σ q.1 q.2) (Set.univ ×ˢ Set.Ici 0))
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    ContinuousOn
      (fun s : ℝ ↦ ∫ x : Fin d → ℝ, p x s * generatorAction μ (diffusionOfSigma σ) ψ x s)
      (Set.Ici 0) := by
  have hprod_cont : ContinuousOn
      (fun q : (Fin d → ℝ) × ℝ ↦ p q.1 q.2 * generatorAction μ (diffusionOfSigma σ) ψ q.1 q.2)
      (Set.univ ×ˢ Set.Ici 0) :=
    hp_cont_joint.mul (continuousOn_generatorAction_of_contDiff hμ_cont hσ_cont hψ)
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun s₀ ↦ ?_
  let T : ℝ := (s₀ : ℝ) + 1
  obtain ⟨M, hM⟩ := (hsupp.prod isCompact_Icc).exists_bound_of_continuousOn
    (hprod_cont.mono (Set.prod_mono (Set.subset_univ _) Set.Icc_subset_Ici_self))
  let bound : (Fin d → ℝ) → ℝ := (tsupport ψ).indicator (fun _ ↦ max M 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const hsupp.measure_lt_top.ne).integrable_indicator hsupp.isClosed.measurableSet
  have hmeas : ∀ s : Set.Ici (0 : ℝ),
      AEStronglyMeasurable
        (fun x : Fin d → ℝ ↦ p x s * generatorAction μ (diffusionOfSigma σ) ψ x s) volume :=
    fun s ↦ (hprod_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun x ↦ ⟨Set.mem_univ x, s.2⟩).aestronglyMeasurable
  have hbound : ∀ᶠ (s : Set.Ici (0 : ℝ)) in 𝓝 s₀, ∀ᵐ x ∂volume,
      ‖p x s * generatorAction μ (diffusionOfSigma σ) ψ x s‖ ≤ bound x := by
    filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds (lt_add_one (s₀ : ℝ))]
      with s hs
    refine ae_of_all volume fun x ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport ψ
    · simp only [bound, Set.indicator_of_mem hx]
      exact (hM (x, (s : ℝ)) ⟨hx, ⟨s.2, hs.le⟩⟩).trans (le_max_left M 0)
    · have hnot : x ∉ tsupport (fun y ↦ generatorAction μ (diffusionOfSigma σ) ψ y (s : ℝ)) :=
        fun h ↦ hx (hasCompactSupport_generatorAction_slice μ σ (s : ℝ) h)
      have hz : generatorAction μ (diffusionOfSigma σ) ψ x (s : ℝ) = 0 :=
        Function.notMem_support.mp fun h ↦ hnot (subset_tsupport _ h)
      simp only [bound, Set.indicator_of_notMem hx, hz, mul_zero, abs_zero, le_rfl]
  have hlim : ∀ᵐ x ∂volume, Tendsto
      (fun s : Set.Ici (0 : ℝ) ↦ p x s * generatorAction μ (diffusionOfSigma σ) ψ x s)
      (𝓝 s₀) (𝓝 (p x s₀ * generatorAction μ (diffusionOfSigma σ) ψ x s₀)) :=
    ae_of_all volume fun x ↦
      (hprod_cont.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun s ↦ ⟨Set.mem_univ x, s.2⟩).tendsto s₀
  exact continuousAt_of_dominated (Filter.Eventually.of_forall hmeas) hbound hbound_int hlim

private lemma false_of_pos_of_integral_mul_compactSupport_eq_zero {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (x₀ : Fin d → ℝ) (hpos : 0 < f x₀)
    (hint : ∀ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      ∫ x : Fin d → ℝ, f x * ψ x = 0) :
    False := by
  have hU_nhds : {x | 0 < f x} ∈ 𝓝 x₀ := (isOpen_lt continuous_const hf).mem_nhds hpos
  obtain ⟨ψ, htsupp, hsupp, hψ, hrange, hψ_x₀⟩ :=
    exists_contDiff_tsupport_subset (n := (2 : ℕ∞)) hU_nhds
  let g : (Fin d → ℝ) → ℝ := fun x ↦ f x * ψ x
  have hg_cont : Continuous g := hf.mul hψ.continuous
  have hg_nonneg : 0 ≤ g := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · exact mul_nonneg (htsupp hx).le (hrange ⟨x, rfl⟩).1
    · have hψx : ψ x = 0 := Function.notMem_support.mp fun h ↦ hx (subset_tsupport ψ h)
      simp [g, hψx]
  have hg_int : Integrable g volume :=
    integrable_mul_of_continuous_hasCompactSupport hf hψ.continuous hsupp
  have hg_x₀ : 0 < g x₀ := by simp only [g, hψ_x₀, mul_one]; exact hpos
  have hsupp_pos : 0 < volume (Function.support g) :=
    lt_of_lt_of_le ((isOpen_lt continuous_const hg_cont).measure_pos volume ⟨x₀, hg_x₀⟩)
      (measure_mono fun x hx ↦ ne_of_gt hx)
  have hint_pos : 0 < ∫ x : Fin d → ℝ, g x :=
    (integral_pos_iff_support_of_nonneg hg_nonneg hg_int).mpr hsupp_pos
  have hint_zero : ∫ x : Fin d → ℝ, g x = 0 := hint ψ hψ hsupp
  linarith

/-- Pointwise strong Fokker-Planck PDE (Lemma 1, `eq.fp`): if a $d$-dimensional Itô SDE
with jointly continuous drift $\boldsymbol{\mu}$ and diffusion $\boldsymbol{\sigma}$ has a
classical probability density $p(\mathbf{x}, t)$ satisfying the PDF law `hlaw` and SDE `hX_sde`,
then $\partial_t p(\mathbf{x}_0, t) = -\nabla \cdot (\boldsymbol{\mu} p)(\mathbf{x}_0, t) +
\sum_{i,j=1}^d \partial_{x_i}\partial_{x_j}(D_{ij} p)(\mathbf{x}_0, t)$ for every
$\mathbf{x}_0 \in \mathbb{R}^d$. -/
theorem lemma_fp_strong_pde {d w : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : Fin w → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin w, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      iIndepFun (fun k ω ↦ W k t ω - W k s ω) P ∧
      Indep (MeasurableSpace.comap (fun ω k ↦ W k t ω - W k s ω) inferInstance) (ℱ s) P)
    {X : Fin d → ℝ≥0 → Ω → ℝ}
    {μ : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ}
    {p : (Fin d → ℝ) → ℝ → ℝ}
    (hX_adapt : ∀ i : Fin d, Adapted ℱ (X i))
    (hX_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X i t ω))
    (hμ_l2 : ∀ u : ℝ≥0, ∀ i : Fin d,
      MemLp (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ μ (fun r ↦ X r s.toNNReal ω) s i) 2
        ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P))
    (hσ_int : ∀ i : Fin d, ∀ k : Fin w,
      BrownianIntegrable ℱ P (fun s ω ↦ σ (fun r ↦ X r s ω) (s : ℝ) i k))
    (hX_sde : ∀ u : ℝ≥0, ∀ i : Fin d, ∀ᵐ ω ∂P,
      X i u ω - X i 0 ω =
        (∫ s in (0 : ℝ)..(u : ℝ), μ (fun r ↦ X r s.toNNReal ω) s i) +
        ∑ k : Fin w, ((hW k).l2Integral u (itoIntegrandLp (hσ_int i k) u)) ω)
    (hp_nonneg : ∀ x : Fin d → ℝ, ∀ s : ℝ, 0 ≤ s → 0 ≤ p x s)
    (hp_cont_joint : ContinuousOn (fun q : (Fin d → ℝ) × ℝ ↦ p q.1 q.2) (Set.univ ×ˢ Set.Ici 0))
    (hμ_cont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ ↦ μ q.1 q.2) (Set.univ ×ˢ Set.Ici 0))
    (hσ_cont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ ↦ σ q.1 q.2) (Set.univ ×ˢ Set.Ici 0))
    (hlaw : ∀ s : ℝ≥0,
      Measure.map (fun ω i ↦ X i s ω) P = volume.withDensity fun x ↦ ENNReal.ofReal (p x (s : ℝ)))
    {t : ℝ} (ht : 0 < t)
    {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hp_diff : ∀ x : Fin d → ℝ, ∀ u ∈ s, DifferentiableAt ℝ (fun v ↦ p x v) u)
    (hp_deriv_cont : ContinuousOn
      (fun q : (Fin d → ℝ) × ℝ ↦ deriv (fun v ↦ p q.1 v) q.2) (Set.univ ×ˢ s))
    (hμp : ∀ i : Fin d, ContDiff ℝ 1 (fun y ↦ μ y t i * p y t))
    (hDp : ∀ i j : Fin d, ContDiff ℝ 2 (fun y ↦ diffusionOfSigma σ y t i j * p y t))
    (x₀ : Fin d → ℝ) :
    deriv (fun v ↦ p x₀ v) t = fokkerPlanckRHS μ (diffusionOfSigma σ) p x₀ t := by
  let D := diffusionOfSigma σ
  let s' : Set ℝ := s ∩ Set.Ioi 0
  have hs' : s' ∈ 𝓝 t := Filter.inter_mem hs (Ioi_mem_nhds ht)
  have ht_s' : t ∈ s' := mem_of_mem_nhds hs'
  have hp_cont_s' : ∀ u ∈ s', Continuous (fun x ↦ p x u) := fun u hu ↦
    hp_cont_joint.comp_continuous (continuous_id.prodMk continuous_const)
      fun x ↦ ⟨Set.mem_univ x, hu.2.le⟩
  have hdμp_cont : ∀ i : Fin d, Continuous (coordPartial i (fun y ↦ μ y t i * p y t)) := fun i ↦
    (contDiff_coordPartial_of_le (m := 0) i (hμp i) (by simp)).continuous
  have hdDp_c1 : ∀ i j : Fin d,
      ContDiff ℝ 1 (coordPartial j (fun y ↦ D y t i j * p y t)) := fun i j ↦
    contDiff_coordPartial_of_le (m := 1) j (hDp i j) (by norm_num)
  have hddDp_cont : ∀ i j : Fin d,
      Continuous (coordPartial i (coordPartial j (fun y ↦ D y t i j * p y t))) := fun i j ↦
    (contDiff_coordPartial_of_le (m := 0) i (hdDp_c1 i j) (by simp)).continuous
  have hp_deriv_t_cont : Continuous (fun x : Fin d → ℝ ↦ deriv (fun v ↦ p x v) t) :=
    hp_deriv_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun x ↦ ⟨Set.mem_univ x, ht_s'.1⟩
  have hrhs_cont : Continuous (fun x : Fin d → ℝ ↦ fokkerPlanckRHS μ D p x t) := by
    have hEq : (fun x : Fin d → ℝ ↦ fokkerPlanckRHS μ D p x t) = fun x ↦
        -(∑ i : Fin d, coordPartial i (fun y ↦ μ y t i * p y t) x) +
          ∑ i : Fin d, ∑ j : Fin d,
            coordPartial i (coordPartial j (fun y ↦ D y t i j * p y t)) x :=
      funext fun x ↦ fokkerPlanckRHS_apply μ D p x t
    rw [hEq]
    exact (continuous_finsetSum Finset.univ fun i _ ↦ hdμp_cont i).neg.add
      (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ hddDp_cont i j)
  have hp_meas : ∀ u : ℝ, 0 ≤ u → Measurable (fun x ↦ p x u) := fun u hu ↦
    (hp_cont_joint.comp_continuous (continuous_id.prodMk continuous_const)
      fun x ↦ ⟨Set.mem_univ x, hu⟩).measurable
  have hμ_meas : ∀ u : ℝ, 0 ≤ u → Measurable (fun x ↦ μ x u) := fun u hu ↦
    (hμ_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun x ↦ ⟨Set.mem_univ x, hu⟩).measurable
  have hσ_meas : ∀ u : ℝ, 0 ≤ u → Measurable (fun x ↦ σ x u) := fun u hu ↦
    (hσ_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun x ↦ ⟨Set.mem_univ x, hu⟩).measurable
  let f : (Fin d → ℝ) → ℝ := fun x ↦ deriv (fun v ↦ p x v) t - fokkerPlanckRHS μ D p x t
  have hf_cont : Continuous f := hp_deriv_t_cont.sub hrhs_cont
  have hf_int_zero : ∀ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      ∫ x : Fin d → ℝ, f x * ψ x = 0 := by
    intro ψ hψ hsupp
    obtain ⟨hψ_bdd, hψ1_bdd, hψ2_bdd, hψ2_uc⟩ := c2_bounded_uc_of_compactSupport hψ hsupp
    have hcont := continuousOn_integral_density_generatorAction_of_compactSupport
      hp_cont_joint hμ_cont hσ_cont hψ hsupp
    have hweak : weakResidual μ D p ψ t = 0 :=
      lemma_fp_density_weak_form hW hW_indep hX_adapt hX_cont hμ_l2 hσ_int hX_sde
        hψ hψ_bdd hψ1_bdd hψ2_bdd hψ2_uc hp_nonneg hp_meas hlaw hμ_meas hσ_meas hcont ht
    have hderiv_exp : deriv (densityExpectation p ψ) t =
        ∫ x : Fin d → ℝ, deriv (fun v ↦ p x v) t * ψ x :=
      (hasDerivAt_densityExpectation_of_compactSupport hs' hp_cont_s'
        (fun x u hu ↦ hp_diff x u hu.1)
        (hp_deriv_cont.mono (Set.prod_mono (Set.subset_univ _) Set.inter_subset_left))
        hψ.continuous hsupp).deriv
    have hψ_diff : Differentiable ℝ ψ := (hψ.of_le (by norm_num)).differentiable one_ne_zero
    have hψ_cp_c1 : ∀ i : Fin d, ContDiff ℝ 1 (coordPartial i ψ) := fun i ↦
      contDiff_coordPartial_of_le (m := 1) i hψ (by norm_num)
    have hψ_cp_diff : ∀ i : Fin d, Differentiable ℝ (coordPartial i ψ) := fun i ↦
      (hψ_cp_c1 i).differentiable one_ne_zero
    have hψ_cp_supp : ∀ i : Fin d, HasCompactSupport (coordPartial i ψ) := fun i ↦
      hasCompactSupport_coordPartial i hψ_diff hsupp
    have hψ_cp2_cont : ∀ i j : Fin d, Continuous (coordPartial j (coordPartial i ψ)) := fun i j ↦
      (contDiff_coordPartial_of_le (m := 0) j (hψ_cp_c1 i) (by simp)).continuous
    have hψ_cp2_supp : ∀ i j : Fin d, HasCompactSupport (coordPartial j (coordPartial i ψ)) :=
      fun i j ↦ hasCompactSupport_coordPartial j (hψ_cp_diff i) (hψ_cp_supp i)
    have hibp : ∫ x : Fin d → ℝ, fokkerPlanckRHS μ D p x t * ψ x =
        ∫ x : Fin d → ℝ, p x t * generatorAction μ D ψ x t :=
      integral_fokkerPlanckRHS_mul_eq μ D p ψ t hψ_diff hψ_cp_diff
        (fun i ↦ (hμp i).differentiable one_ne_zero)
        (fun i j ↦ ((hDp i j).of_le (by norm_num)).differentiable one_ne_zero)
        (fun i j ↦ (hdDp_c1 i j).differentiable one_ne_zero)
        (fun i ↦ integrable_mul_of_continuous_hasCompactSupport
          (hμp i).continuous hψ.continuous hsupp)
        (fun i ↦ integrable_mul_of_continuous_hasCompactSupport (hdμp_cont i) hψ.continuous hsupp)
        (fun i ↦ integrable_mul_of_continuous_hasCompactSupport (hμp i).continuous
          (hψ_cp_c1 i).continuous (hψ_cp_supp i))
        (fun i j ↦ integrable_mul_of_continuous_hasCompactSupport (hDp i j).continuous
          (hψ_cp_c1 i).continuous (hψ_cp_supp i))
        (fun i j ↦ integrable_mul_of_continuous_hasCompactSupport (hdDp_c1 i j).continuous
          hψ.continuous hsupp)
        (fun i j ↦ integrable_mul_of_continuous_hasCompactSupport (hddDp_cont i j)
          hψ.continuous hsupp)
        (fun i j ↦ integrable_mul_of_continuous_hasCompactSupport (hdDp_c1 i j).continuous
          (hψ_cp_c1 i).continuous (hψ_cp_supp i))
        (fun i j ↦ integrable_mul_of_continuous_hasCompactSupport (hDp i j).continuous
          (hψ_cp2_cont i j) (hψ_cp2_supp i j))
    have heq_int : (∫ x : Fin d → ℝ, deriv (fun v ↦ p x v) t * ψ x) =
        ∫ x : Fin d → ℝ, fokkerPlanckRHS μ D p x t * ψ x := by
      rw [weakResidual_apply, hderiv_exp, ← hibp] at hweak; linarith
    have hint1 := integrable_mul_of_continuous_hasCompactSupport hp_deriv_t_cont hψ.continuous hsupp
    have hint2 := integrable_mul_of_continuous_hasCompactSupport hrhs_cont hψ.continuous hsupp
    rw [show (fun x : Fin d → ℝ ↦ f x * ψ x) =
        fun x ↦ deriv (fun v ↦ p x v) t * ψ x - fokkerPlanckRHS μ D p x t * ψ x by
        funext x; exact sub_mul _ _ _,
      integral_sub hint1 hint2, heq_int, sub_self]
  by_contra hne
  have hf_ne : f x₀ ≠ 0 := sub_ne_zero.mpr hne
  rcases lt_or_gt_of_ne hf_ne with hneg | hpos
  · refine false_of_pos_of_integral_mul_compactSupport_eq_zero hf_cont.neg x₀ (neg_pos.mpr hneg) ?_
    intro ψ hψ hsupp
    rw [show (fun x : Fin d → ℝ ↦ (-f) x * ψ x) = fun x ↦ -(f x * ψ x) by
        funext x; simp [Pi.neg_apply, neg_mul],
      integral_neg, hf_int_zero ψ hψ hsupp, neg_zero]
  · exact false_of_pos_of_integral_mul_compactSupport_eq_zero hf_cont x₀ hpos hf_int_zero

/-- Strong Fokker-Planck PDE expressed directly in terms of canonical
`ProbabilityTheory.fokkerPlanckOperator` at covariance $B = 2 D^T =
  \boldsymbol{\sigma}\boldsymbol{\sigma}^T$. -/
theorem lemma_fp_strong_pde_fokkerPlanckOperator {d w : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : Fin w → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin w, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      iIndepFun (fun k ω ↦ W k t ω - W k s ω) P ∧
      Indep (MeasurableSpace.comap (fun ω k ↦ W k t ω - W k s ω) inferInstance) (ℱ s) P)
    {X : Fin d → ℝ≥0 → Ω → ℝ}
    {μ : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ}
    {p : (Fin d → ℝ) → ℝ → ℝ}
    (hX_adapt : ∀ i : Fin d, Adapted ℱ (X i))
    (hX_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X i t ω))
    (hμ_l2 : ∀ u : ℝ≥0, ∀ i : Fin d,
      MemLp (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ μ (fun r ↦ X r s.toNNReal ω) s i) 2
        ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P))
    (hσ_int : ∀ i : Fin d, ∀ k : Fin w,
      BrownianIntegrable ℱ P (fun s ω ↦ σ (fun r ↦ X r s ω) (s : ℝ) i k))
    (hX_sde : ∀ u : ℝ≥0, ∀ i : Fin d, ∀ᵐ ω ∂P,
      X i u ω - X i 0 ω =
        (∫ s in (0 : ℝ)..(u : ℝ), μ (fun r ↦ X r s.toNNReal ω) s i) +
        ∑ k : Fin w, ((hW k).l2Integral u (itoIntegrandLp (hσ_int i k) u)) ω)
    (hp_nonneg : ∀ x : Fin d → ℝ, ∀ s : ℝ, 0 ≤ s → 0 ≤ p x s)
    (hp_cont_joint : ContinuousOn (fun q : (Fin d → ℝ) × ℝ ↦ p q.1 q.2) (Set.univ ×ˢ Set.Ici 0))
    (hμ_cont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ ↦ μ q.1 q.2) (Set.univ ×ˢ Set.Ici 0))
    (hσ_cont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ ↦ σ q.1 q.2) (Set.univ ×ˢ Set.Ici 0))
    (hlaw : ∀ s : ℝ≥0,
      Measure.map (fun ω i ↦ X i s ω) P = volume.withDensity fun x ↦ ENNReal.ofReal (p x (s : ℝ)))
    {t : ℝ} (ht : 0 < t)
    {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hp_diff : ∀ x : Fin d → ℝ, ∀ u ∈ s, DifferentiableAt ℝ (fun v ↦ p x v) u)
    (hp_deriv_cont : ContinuousOn
      (fun q : (Fin d → ℝ) × ℝ ↦ deriv (fun v ↦ p q.1 v) q.2) (Set.univ ×ˢ s))
    (hμp : ∀ i : Fin d, ContDiff ℝ 1 (fun y ↦ μ y t i * p y t))
    (hDp : ∀ i j : Fin d, ContDiff ℝ 2 (fun y ↦ diffusionOfSigma σ y t i j * p y t))
    (x₀ : Fin d → ℝ) :
    deriv (fun v ↦ p x₀ v) t =
      fokkerPlanckOperator (fun y ↦ μ y t) (fun y ↦ (2 : ℝ) • (diffusionOfSigma σ y t)ᵀ)
        (fun y ↦ p y t) x₀ := by
  rw [← fokkerPlanckRHS_diffusionOfSigma_eq_fokkerPlanckOperator]
  exact lemma_fp_strong_pde hW hW_indep hX_adapt hX_cont hμ_l2 hσ_int hX_sde hp_nonneg
    hp_cont_joint hμ_cont hσ_cont hlaw ht hs hp_diff hp_deriv_cont hμp hDp x₀

end Papers.arxiv_2209_02628

module
/- Source paper attribution (adapted work):
   Adapted from A. Chertock et al. (https://arxiv.org/abs/2202.00327v1); copyright (c) 2022 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md. -/
public import Papers.arxiv_2202_00327.ChapmanEnskogCellProblem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Taylor
/-!
# Chapman–Enskog Homogenization and Closure to `HM2` (`arXiv:2202.00327`)
Complete, `sorry`-free, standard Lean axioms Lean 4 formalization of Section 2.3 of
Chertock–Degond–Dimarco–Lukáčová-Medviďová–Ruhi, *On a hybrid continuum-kinetic model for complex
fluids* (`Hybrid_complex_fluids_submitted.tex`, lines 550–656), deriving the second-order Taylor
closure `\eqref{ru2}`, quadratic leading stress `\eqref{P_0_quadratic}`, cell-averaged first-order
stresses `-(1/2^d) ∫_{[-1,1]^d} T^{(1,1)}` and `-(1/2^d) ∫_{[-1,1]^d} T^{(1,2)}`, the `ε = √α`
closure to `\eqref{HM2_vector_form}`, the `O(α^(1/2))` remainder convergence rate, the `α → 0⁺`
Euler limit, and a jointly non-vacuous `C^∞` witness in `d = 2`.
## Main declarations

- **Taylor jets & bounds**: `Papers.arxiv_2202_00327.spaceLaplacian` (`_def`),
  `Papers.arxiv_2202_00327.taylorLinPart` (`_def`), `Papers.arxiv_2202_00327.taylorQuadPart`
  (`_def`), `Papers.arxiv_2202_00327.taylor2Field` (`_def`),
  `Papers.arxiv_2202_00327.taylor2Density` (`_def`),
  `Papers.arxiv_2202_00327.taylor2Velocity` (`_def`),
  `Papers.arxiv_2202_00327.taylor2_remainder_cubic_bound`.
- **Cell-averaged stresses & remainders**: `Papers.arxiv_2202_00327.neg_unitCell_avg_T0_eq`,
  `Papers.arxiv_2202_00327.ceT11QuadraticRemainder` (`_def`),
  `Papers.arxiv_2202_00327.ceT12QuadraticRemainder` (`_def`),
  `Papers.arxiv_2202_00327.ceT12QuarticRemainder` (`_def`),
  `Papers.arxiv_2202_00327.neg_unitCell_avg_T11_eq`,
  `Papers.arxiv_2202_00327.neg_unitCell_avg_T12_eq`.
- **Closed stress, `HM2` limit & witness**: `Papers.arxiv_2202_00327.ceClosedStress` (`_def`,
  `_zero`), `Papers.arxiv_2202_00327.ceClosedStress_eq_hm2_add_remainder`,
  `Papers.arxiv_2202_00327.tendsto_ceClosedStress_sub_hm2Stress_div_rpow`,
  `Papers.arxiv_2202_00327.tendsto_ceClosedStress_euler`,
  `Papers.arxiv_2202_00327.witness_chapmanEnskog_dim2`.

## Source correspondence

Covers `Hybrid_complex_fluids_submitted.tex`, Section 2.3 (`lines 550–656`): `\eqref{ru2}`,
`\eqref{P_0_quadratic}`, and the `ε = √α` closure to `\eqref{HM2_vector_form}`.

## Formalization notes

- **Line 555 note**: Prints `ρ(y, t), u(y, t)` for cell fields `\tilde{ρ}, \tilde{u}`.
- **Guards**: Explicitly tracks `0 < R`, `0 < T`, `0 ≤ α` (`0 < α` in limits), `ρ p ≠ 0`, and
  non-vanishing Taylor density `taylor2Density ρ α p y ≠ 0` on `unitCell d`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2202_00327
open MeasureTheory Filter Topology
open scoped Matrix Pointwise

/-! ### 1. Spatial Laplacian, Second-Order Taylor Fields, and Cubic Remainder Bound -/
section HomogenizationAndHM2Closure

private lemma continuous_sum {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).fun_add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum {X : Type*} [TopologicalSpace X] {U : Set X} {ι : Type*}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).fun_add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_sum {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set X}
    {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) U μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) U μ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).fun_add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_taylorLinSum {d : ℕ} (c : Fin d → ℝ) :
    Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, y i * c i :=
  continuous_sum _ fun i _ ↦ (PiLp.continuous_apply 2 _ i).mul continuous_const

private lemma continuous_taylorQuadSum {d : ℕ} (c : Fin d → Fin d → ℝ) :
    Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, ∑ j : Fin d, y i * y j * c i j :=
  continuous_sum _ fun i _ ↦ continuous_sum _ fun j _ ↦
    ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).mul continuous_const

/-- Spatial Laplacian `Δ_x f(t, x) = ∑ i, ∂_{x_i}^2 f(t, x)` (`line 573`). -/
def spaceLaplacian {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × EuclideanSpace ℝ (Fin d) → E) (p : ℝ × EuclideanSpace ℝ (Fin d)) : E :=
  ∑ i : Fin d, spacePartial i (spacePartial i f) p

/-- Unfolding lemma for `spaceLaplacian`. -/
theorem spaceLaplacian_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × EuclideanSpace ℝ (Fin d) → E) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    spaceLaplacian f p = ∑ i : Fin d, spacePartial i (spacePartial i f) p := rfl

/-- First-order directional spatial Taylor jet `(y · ∇_x) g(p)`. -/
def taylorLinPart {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × EuclideanSpace ℝ (Fin d) → E) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : E := ∑ i : Fin d, y i • spacePartial i g p

/-- Unfolding lemma for `taylorLinPart`. -/
theorem taylorLinPart_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × EuclideanSpace ℝ (Fin d) → E) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : taylorLinPart g p y = ∑ i : Fin d, y i • spacePartial i g p :=
  rfl

/-- Second-order directional spatial Taylor jet `(1 / 2) (y · ∇_x)^2 g(p)`. -/
def taylorQuadPart {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × EuclideanSpace ℝ (Fin d) → E) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : E :=
  (1 / 2 : ℝ) • ∑ i : Fin d, ∑ j : Fin d, (y i * y j) • spacePartial i (spacePartial j g) p

/-- Unfolding lemma for `taylorQuadPart`. -/
theorem taylorQuadPart_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × EuclideanSpace ℝ (Fin d) → E) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : taylorQuadPart g p y = (1 / 2 : ℝ) •
      ∑ i : Fin d, ∑ j : Fin d, (y i * y j) • spacePartial i (spacePartial j g) p := rfl

/-- Second-order spatial Taylor polynomial
`g(p) + α (y · ∇_x) g(p) + (α^2 / 2) (y · ∇_x)^2 g(p)`. -/
def taylor2Field {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × EuclideanSpace ℝ (Fin d) → E) (α : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) : E :=
  g p + α • taylorLinPart g p y + α ^ 2 • taylorQuadPart g p y

/-- Unfolding lemma for `taylor2Field`. -/
theorem taylor2Field_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × EuclideanSpace ℝ (Fin d) → E) (α : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    taylor2Field g α p y = g p + α • ∑ i : Fin d, y i • spacePartial i g p + (α ^ 2 / 2) •
      ∑ i : Fin d, ∑ j : Fin d, (y i * y j) • spacePartial i (spacePartial j g) p := by
  simp only [taylor2Field, taylorLinPart_def, taylorQuadPart_def, smul_smul, div_eq_mul_inv,
    one_mul]

/-- Second-order Taylor density approximation `\tilde{ρ}(x, y, t)` (`\eqref{ru2}`, line 558). -/
def taylor2Density {d : ℕ} (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) : ℝ := taylor2Field ρ α p y

/-- Unfolding lemma for `taylor2Density`. -/
theorem taylor2Density_def {d : ℕ} (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    taylor2Density ρ α p y = ρ p + α * ∑ i : Fin d, y i * spacePartial i ρ p + (α ^ 2 / 2) *
      ∑ i : Fin d, ∑ j : Fin d, y i * y j * spacePartial i (spacePartial j ρ) p := by
  simp [taylor2Density, taylor2Field_def, mul_assoc]

/-- Second-order Taylor velocity approximation `\tilde{u}(x, y, t)` (`\eqref{ru2}`, line 560). -/
def taylor2Velocity {d : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := taylor2Field u α p y

/-- Unfolding lemma for `taylor2Velocity`. -/
theorem taylor2Velocity_def {d : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    taylor2Velocity u α p y = u p + α • ∑ i : Fin d, y i • spacePartial i u p + (α ^ 2 / 2) •
      ∑ i : Fin d, ∑ j : Fin d, (y i * y j) • spacePartial i (spacePartial j u) p :=
  taylor2Field_def u α p y

private lemma continuous_taylorLinPart {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ × EuclideanSpace ℝ (Fin d) → E) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    Continuous (taylorLinPart g p) := by unfold taylorLinPart; fun_prop

private lemma continuous_taylorQuadPart {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ × EuclideanSpace ℝ (Fin d) → E) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    Continuous (taylorQuadPart g p) := by unfold taylorQuadPart; fun_prop

private lemma continuous_taylor2Field {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ × EuclideanSpace ℝ (Fin d) → E) (α : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Continuous (taylor2Field g α p) :=
  (continuous_const.add (continuous_const.smul (continuous_taylorLinPart g p))).add
    (continuous_const.smul (continuous_taylorQuadPart g p))

private lemma taylorLinPart_neg {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × EuclideanSpace ℝ (Fin d) → E) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : taylorLinPart g p (-y) = -taylorLinPart g p y := by
  simp [taylorLinPart_def, Finset.sum_neg_distrib]

private lemma taylorQuadPart_neg {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × EuclideanSpace ℝ (Fin d) → E) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : taylorQuadPart g p (-y) = taylorQuadPart g p y := by
  simp [taylorQuadPart_def]

private lemma piLp_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (m : Fin d) : (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
  change (WithLp.ofLp (∑ i ∈ s, f i)) m = _; rw [WithLp.ofLp_sum, Finset.sum_apply]

private lemma spacePartial_eq_fderiv_of_diff {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × EuclideanSpace ℝ (Fin d) → E} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f p) (j : Fin d) :
    spacePartial j f p = fderiv ℝ f p ((0 : ℝ), EuclideanSpace.single j 1) := by
  have hmap : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (p.1, y))
      ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hc := (hf.hasFDerivAt : HasFDerivAt f _ (p.1, p.2)).comp p.2 hmap
  rw [spacePartial_def, show (fun y ↦ f (p.1, y)) = f ∘ fun y ↦ (p.1, y) from rfl, hc.fderiv]; rfl

private lemma contDiffAt_spacePartial {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → E}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ (n + 1 : ℕ) f p) (j : Fin d) :
    ContDiffAt ℝ n (spacePartial j f) p := by
  have hev : spacePartial j f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q ((0 : ℝ), EuclideanSpace.single j 1) :=
    ((hf.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by simp)).mono fun q hq ↦
      spacePartial_eq_fderiv_of_diff hq j
  exact (((ContinuousLinearMap.apply ℝ E ((0 : ℝ), EuclideanSpace.single j
    (1 : ℝ))).contDiff.contDiffAt (x := fderiv ℝ f p)).comp p
    (hf.fderiv_right (m := n) le_rfl)).congr_of_eventuallyEq hev

private lemma spacePartial_snd_fderiv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ × EuclideanSpace ℝ (Fin d) → E}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 (fun z ↦ g (p.1, z)) p.2)
    (i j : Fin d) : spacePartial i (spacePartial j g) p =
      fderiv ℝ (fderiv ℝ (fun z ↦ g (p.1, z))) p.2
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hc := ((ContinuousLinearMap.apply ℝ E
    (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt).comp p.2
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [spacePartial_def, show (fun y ↦ spacePartial j g (p.1, y)) = (ContinuousLinearMap.apply ℝ E
    (EuclideanSpace.single j (1 : ℝ))) ∘ (fderiv ℝ (fun z ↦ g (p.1, z))) from rfl, hc.fderiv]; rfl

private lemma spacePartial_comm {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × EuclideanSpace ℝ (Fin d) → E} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffAt ℝ 2 (fun z ↦ g (p.1, z)) p.2) (i j : Fin d) :
    spacePartial i (spacePartial j g) p = spacePartial j (spacePartial i g) p := by
  rw [spacePartial_snd_fderiv hg i j, spacePartial_snd_fderiv hg j i]
  exact (hg.isSymmSndFDerivAt (by simp)).eq _ _

/-- Second-order Taylor remainder bound `O(|α|^3)` uniformly on `unitCell d` (`\eqref{ru2}`,
`lines 558–562`) via `Mathlib.Analysis.Calculus.Taylor.taylor_mean_remainder_bound`. -/
theorem taylor2_remainder_cubic_bound {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ × EuclideanSpace ℝ (Fin d) → E)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (α M₃ : ℝ) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hball : Metric.closedBall p.2 (|α| * Real.sqrt d) ⊆ U)
    (hg : ContDiffOn ℝ 3 (fun z ↦ g (p.1, z)) U)
    (hM₃ : ∀ z ∈ Metric.closedBall p.2 (|α| * Real.sqrt d),
      ‖iteratedFDeriv ℝ 3 (fun w ↦ g (p.1, w)) z‖ ≤ M₃)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ unitCell d) :
    ‖g (p.1, p.2 + α • y) - taylor2Field g α p y‖ ≤ (M₃ * (Real.sqrt d) ^ 3 / 2) * |α| ^ 3 := by
  let h : EuclideanSpace ℝ (Fin d) → E := fun z ↦ g (p.1, z); let w := α • y
  let γk : ℕ → ℝ → E := fun k s ↦ iteratedFDeriv ℝ k h (p.2 + s • w) (fun _ ↦ w)
  have hw_norm : ‖w‖ ≤ |α| * Real.sqrt d := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_sqrt_dim_of_mem_unitCell hy) (abs_nonneg α)
  have hmemB : ∀ s ∈ Set.Icc (0 : ℝ) 1, p.2 + s • w ∈ Metric.closedBall p.2 (|α| * Real.sqrt d) :=
    fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    calc s * ‖w‖ ≤ 1 * (|α| * Real.sqrt d) := mul_le_mul hs.2 hw_norm (norm_nonneg _) zero_le_one
      _ = |α| * Real.sqrt d := one_mul _
  have hmemU : ∀ s ∈ Set.Icc (0 : ℝ) 1, p.2 + s • w ∈ U := fun s hs ↦ hball (hmemB s hs)
  have hγ_cd : ContDiffOn ℝ (2 + 1) (γk 0) (Set.Icc (0 : ℝ) 1) := by
    have hline : ContDiff ℝ (2 + 1) (fun s : ℝ ↦ p.2 + s • w) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hg' : ContDiffOn ℝ (2 + 1) h U := by convert hg; norm_num
    exact (hg'.comp hline.contDiffOn fun s hs ↦ hmemU s hs).congr
      (fun s _ ↦ by simp [γk, iteratedFDeriv_zero_apply])
  have h_step : ∀ k ≤ 2, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (γk k) (γk (k + 1) s) s := by
    intro k hk s hs
    have hd_k : DifferentiableAt ℝ (iteratedFDeriv ℝ k h) (p.2 + s • w) :=
      ((hg.contDiffAt (hU.mem_nhds (hmemU s hs))).iteratedFDeriv_right
        (by norm_cast; omega)).differentiableAt one_ne_zero
    have hL : HasDerivAt (fun t : ℝ ↦ p.2 + t • w) w s := by
      simpa using (hasDerivAt_const s p.2).fun_add ((hasDerivAt_id s).smul_const w)
    have hc := (hd_k.continuousMultilinear_apply_const
      (fun _ : Fin k ↦ w)).hasFDerivAt.comp_hasDerivAt s hL
    exact hc.congr_deriv
      (hd_k.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin (k + 1) ↦ w)).symm
  have hu := uniqueDiffOn_Icc zero_lt_one
  have hit1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin 1 (γk 0) (Set.Icc 0 1) s = γk 1 s :=
    fun s hs ↦ by
      rw [iteratedDerivWithin_one]
      exact (h_step 0 (by omega) s hs).hasDerivWithinAt.derivWithin (hu s hs)
  have hit2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin 2 (γk 0) (Set.Icc 0 1) s = γk 2 s :=
    fun s hs ↦ by
      rw [iteratedDerivWithin_succ, derivWithin_congr (fun t ht ↦ hit1 t ht) (hit1 s hs)]
      exact (h_step 1 (by omega) s hs).hasDerivWithinAt.derivWithin (hu s hs)
  have hit3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin 3 (γk 0) (Set.Icc 0 1) s = γk 3 s :=
    fun s hs ↦ by
      rw [iteratedDerivWithin_succ, derivWithin_congr (fun t ht ↦ hit2 t ht) (hit2 s hs)]
      exact (h_step 2 (by omega) s hs).hasDerivWithinAt.derivWithin (hu s hs)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hp2U : p.2 ∈ U := by simpa using hmemU 0 h0
  have hp2_cd2 : ContDiffAt ℝ 2 h p.2 :=
    (hg.contDiffAt (hU.mem_nhds hp2U)).of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
  have hT_eq : taylorWithinEval (γk 0) 2 (Set.Icc 0 1) 0 1 = taylor2Field g α p y := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, inv_one, sub_zero, pow_zero, pow_one, mul_one, one_pow]
    rw [iteratedDerivWithin_zero, hit1 0 h0, hit2 0 h0]
    have hγ0 : γk 0 0 = g p := by simp [γk, h, iteratedFDeriv_zero_apply]
    have hγ1 : γk 1 0 = α • ∑ i : Fin d, y i • spacePartial i g p := by
      simp only [γk, zero_smul, add_zero, iteratedFDeriv_one_apply, w, map_smul,
        fderiv_apply_eq_sum_single _ y]; rfl
    have hγ2 : γk 2 0 =
        α ^ 2 • ∑ i : Fin d, ∑ j : Fin d, (y i * y j) • spacePartial i (spacePartial j g) p := by
      have hd1 := hp2_cd2.differentiableAt_iteratedFDeriv (by decide : (1 : WithTop ℕ∞) < 2)
      have hd_f := (hp2_cd2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hsucc := hd1.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin 2 ↦ w)
      have happ := ((ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp p.2 hd_f.hasFDerivAt).fderiv
      have hev : γk 2 0 = fderiv ℝ (fderiv ℝ h) p.2 w w := by
        have hfun : (fun z ↦ iteratedFDeriv ℝ 1 h z (Fin.tail fun _ : Fin 2 ↦ w)) =
            (ContinuousLinearMap.apply ℝ E w) ∘ (fderiv ℝ h) := funext fun z ↦ by
          simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, iteratedFDeriv_one_apply]
          rfl
        rw [hfun, happ] at hsucc; simpa [γk, zero_smul, add_zero] using hsucc
      have hbil : fderiv ℝ (fderiv ℝ h) p.2 (α • y) (α • y) = α ^ 2 • ∑ i : Fin d, ∑ j : Fin d,
          (y i * y j) • fderiv ℝ (fderiv ℝ h) p.2 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) := by
        simp only [map_smul, smul_apply, smul_smul, ← sq]; congr 1
        rw [fderiv_apply_eq_sum_single (fderiv ℝ (fderiv ℝ h) p.2) y,
          FunLike.coe_sum, Finset.sum_apply]
        simp_rw [smul_apply, fderiv_apply_eq_sum_single _ y, Finset.smul_sum, smul_smul]
      rw [hev, hbil]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        by rw [spacePartial_snd_fderiv hp2_cd2 i j]
    rw [hγ0, hγ1, hγ2, taylor2Field_def]
    simp only [one_smul, ← smul_smul, div_eq_inv_mul, add_assoc]
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (2 + 1) (γk 0) (Set.Icc 0 1) s‖ ≤ M₃ * (|α| * Real.sqrt d) ^ 3 :=
    fun s hs ↦ by
      rw [hit3 s hs]
      have hle := (iteratedFDeriv ℝ 3 h (p.2 + s • w)).le_opNorm (fun _ ↦ w)
      simp only [Finset.prod_const, Finset.card_fin] at hle
      have hM := hM₃ _ (hmemB s hs); have hM0 : 0 ≤ M₃ := (norm_nonneg _).trans hM
      calc ‖γk 3 s‖ ≤ ‖iteratedFDeriv ℝ 3 h (p.2 + s • w)‖ * ‖w‖ ^ 3 := hle
        _ ≤ M₃ * (|α| * Real.sqrt d) ^ 3 := by gcongr
  have hrem := taylor_mean_remainder_bound hγ_cd
    (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) hbound
  rw [show γk 0 1 = g (p.1, p.2 + α • y) by simp [γk, h, w, iteratedFDeriv_zero_apply], hT_eq]
    at hrem
  refine hrem.trans_eq ?_; norm_num [Nat.factorial]; ring

/-! ### 2. Cell-Averaged Stress Tensors `T^(0)`, `T^(1,1)}`, `T^{(1,2)}` and Closure to `HM2` -/

/-- Quadratic cell-averaged leading stress (`\eqref{P_0_quadratic}`, `lines 569–575`):
`-(1 / 2^d) ∫_{[-1,1]^d} T^(0) dy = -((ρ + (α^2 / 6) Δ_x ρ) R T) 1`. -/
theorem neg_unitCell_avg_T0_eq {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    -(1 / (2 : ℝ) ^ d) • Matrix.of (fun a b ↦ ∫ y in unitCell d,
        leadingStressTensor d R T (taylor2Density ρ α p y) (taylor2Velocity u α p y) a b) =
      -((ρ p + (α ^ 2 / 6) * spaceLaplacian ρ p) * R * T) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext a b; simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  have hint_fn : ∫ y in unitCell d,
      leadingStressTensor d R T (taylor2Density ρ α p y) (taylor2Velocity u α p y) a b =
      (if a = b then 1 else 0) * (R * T) * ((2 : ℝ) ^ d * ρ p +
        (α ^ 2 / 2) * (((2 : ℝ) ^ d / 3) * spaceLaplacian ρ p)) := by
    have hcongr : ∫ y in unitCell d,
        leadingStressTensor d R T (taylor2Density ρ α p y) (taylor2Velocity u α p y) a b =
        ∫ y in unitCell d, (if a = b then 1 else 0) * (R * T) *
          ((ρ p + α * ∑ i : Fin d, y i * spacePartial i ρ p) + (α ^ 2 / 2) *
            ∑ i : Fin d, ∑ j : Fin d, y i * y j * spacePartial i (spacePartial j ρ) p) := by
      refine setIntegral_congr_fun (measurableSet_unitCell d) fun y _ ↦ ?_
      rw [leadingStressTensor_eq hR hT, taylor2Density_def]; ring
    rw [hcongr, integral_const_mul]; congr 1
    have h1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ ρ p) (unitCell d) volume :=
      integrableOn_unitCell_of_continuousOn continuousOn_const
    have h2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        α * ∑ i : Fin d, y i * spacePartial i ρ p) (unitCell d) volume :=
      integrableOn_unitCell_of_continuousOn (by fun_prop)
    have h3 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ (α ^ 2 / 2) *
        ∑ i : Fin d, ∑ j : Fin d, y i * y j * spacePartial i (spacePartial j ρ) p)
        (unitCell d) volume := integrableOn_unitCell_of_continuousOn (by fun_prop)
    rw [integral_add (h1.fun_add h2) h3, integral_add h1 h2, integral_unitCell_const, smul_eq_mul,
      integral_unitCell_odd (fun y ↦ by simp [Finset.mul_sum]), add_zero, integral_const_mul]
    congr 2
    have hterm : ∀ i j : Fin d, IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        y i * y j * spacePartial i (spacePartial j ρ) p) (unitCell d) volume :=
      fun _ _ ↦ integrableOn_unitCell_of_continuousOn (by fun_prop)
    rw [integral_finsetSum _ fun i _ ↦ integrableOn_sum _ fun j _ ↦ hterm i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hterm _ j, integral_mul_const,
      integral_unitCell_coord_mul]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, spaceLaplacian_def]
  rw [hint_fn]; have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  split_ifs <;> field_simp [h2d] <;> ring

private lemma fderiv_coord_eq {d : ℕ} {u_fn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x δx : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u_fn x) (m : Fin d) :
    fderiv ℝ u_fn x δx m = fderiv ℝ (fun z ↦ u_fn z m) x δx :=
  congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L δx)
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (u_fn x) m).comp x hu.hasFDerivAt).fderiv.symm

private lemma taylor2Velocity_coord_eventually {d : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u p) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    (fun q ↦ taylor2Velocity u α q y m) =ᶠ[𝓝 p] fun q ↦ taylor2Density (fun r ↦ u r m) α q y := by
  filter_upwards [hu.eventually (by simp)] with q hq
  have hq_sp : ContDiffAt ℝ 2 (fun z ↦ u (q.1, z)) q.2 :=
    hq.comp q.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hsp1 : ∀ i, (spacePartial i u q) m = spacePartial i (fun r ↦ u r m) q := fun i ↦ by
    rw [spacePartial_def, spacePartial_def]
    exact fderiv_coord_eq (hq_sp.differentiableAt (by norm_num)) m
  have hsp2 : ∀ i j, (spacePartial i (spacePartial j u) q) m =
      spacePartial i (spacePartial j (fun r ↦ u r m)) q := fun i j ↦ by
    have hev : (fun z ↦ spacePartial j u (q.1, z) m) =ᶠ[𝓝 q.2]
        fun z ↦ spacePartial j (fun r ↦ u r m) (q.1, z) :=
      ((hq_sp.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)).mono
        fun z hz ↦ by
          dsimp only; rw [spacePartial_def, spacePartial_def]; exact fderiv_coord_eq hz m
    have hd_j : DifferentiableAt ℝ (fun z ↦ spacePartial j u (q.1, z)) q.2 :=
      ((contDiffAt_spacePartial (n := 1) hq j).differentiableAt one_ne_zero).comp
        (f := fun z ↦ (q.1, z)) q.2 ((differentiableAt_const q.1).prodMk differentiableAt_id)
    rw [spacePartial_def, fderiv_coord_eq hd_j m, spacePartial_def]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
      hev.fderiv_eq
  simp only [taylor2Velocity_def, taylor2Density_def, PiLp.add_apply, PiLp.smul_apply,
    piLp_sum_apply, smul_eq_mul, ← hsp1, ← hsp2, mul_assoc]

private lemma taylor2Density_time_eq {d : ℕ} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : ContDiffAt ℝ 3 ρ p) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ taylor2Density ρ α (s, p.2) y) p.1 =
      timeDeriv ρ p + α * ∑ i, y i * timeDeriv (spacePartial i ρ) p + α ^ 2 * ((1 / 2 : ℝ) *
        ∑ i, ∑ j, y i * y j * timeDeriv (spacePartial i (spacePartial j ρ)) p) := by
  have hd0 : DifferentiableAt ℝ (fun s ↦ ρ (s, p.2)) p.1 :=
    (hρ.differentiableAt (by norm_num)).comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hd1 : ∀ i : Fin d, DifferentiableAt ℝ (fun s ↦ spacePartial i ρ (s, p.2)) p.1 := fun i ↦
    ((contDiffAt_spacePartial (n := 2) hρ i).differentiableAt (by norm_num)).comp
      (f := fun s ↦ (s, p.2)) p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hd2 : ∀ i j : Fin d,
      DifferentiableAt ℝ (fun s ↦ spacePartial i (spacePartial j ρ) (s, p.2)) p.1 := fun i j ↦
    ((contDiffAt_spacePartial (n := 1) (contDiffAt_spacePartial (n := 2) hρ j)
      i).differentiableAt one_ne_zero).comp (f := fun s ↦ (s, p.2)) p.1
      (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have h1 : HasDerivAt (fun s ↦ ∑ i : Fin d, y i * spacePartial i ρ (s, p.2))
      (∑ i : Fin d, y i * timeDeriv (spacePartial i ρ) p) p.1 :=
    HasDerivAt.fun_sum fun i _ ↦ (hd1 i).hasDerivAt.const_mul (y i)
  have h2 : HasDerivAt (fun s ↦ ∑ i : Fin d, ∑ j : Fin d,
        y i * y j * spacePartial i (spacePartial j ρ) (s, p.2))
      (∑ i : Fin d, ∑ j : Fin d, y i * y j * timeDeriv (spacePartial i (spacePartial j ρ)) p) p.1 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hd2 i j).hasDerivAt.const_mul (y i * y j)
  have htot := ((hd0.hasDerivAt.fun_add (h1.const_mul α)).fun_add
    ((h2.const_mul (1 / 2 : ℝ)).const_mul (α ^ 2))).deriv
  rw [show (fun s ↦ taylor2Density ρ α (s, p.2) y) = fun s ↦ ρ (s, p.2) + α * ∑ i,
      y i * spacePartial i ρ (s, p.2) + α ^ 2 * ((1 / 2 : ℝ) * ∑ i, ∑ j,
      y i * y j * spacePartial i (spacePartial j ρ) (s, p.2)) from by
      ext s; rw [taylor2Density_def]; ring, htot]; rfl

private lemma taylor2Density_spaceX_eq {d : ℕ} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : ContDiffAt ℝ 3 ρ p) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    fderiv ℝ (fun z ↦ taylor2Density ρ α (p.1, z) y) p.2 (EuclideanSpace.single l 1) =
      spacePartial l ρ p + α * ∑ i, y i * spacePartial l (spacePartial i ρ) p + α ^ 2 * ((1 / 2 :
        ℝ) * ∑ i, ∑ j, y i * y j * spacePartial l (spacePartial i (spacePartial j ρ)) p) := by
  have hd0 : DifferentiableAt ℝ (fun z ↦ ρ (p.1, z)) p.2 :=
    (hρ.differentiableAt (by norm_num)).comp p.2
      ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have hd1 : ∀ i : Fin d, DifferentiableAt ℝ (fun z ↦ spacePartial i ρ (p.1, z)) p.2 := fun i ↦
    ((contDiffAt_spacePartial (n := 2) hρ i).differentiableAt (by norm_num)).comp
      (f := fun z ↦ (p.1, z)) p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have hd2 : ∀ i j : Fin d,
      DifferentiableAt ℝ (fun z ↦ spacePartial i (spacePartial j ρ) (p.1, z)) p.2 := fun i j ↦
    ((contDiffAt_spacePartial (n := 1) (contDiffAt_spacePartial (n := 2) hρ j)
      i).differentiableAt one_ne_zero).comp (f := fun z ↦ (p.1, z)) p.2
      ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have h1 : HasFDerivAt (fun z ↦ ∑ i : Fin d, y i * spacePartial i ρ (p.1, z))
      (∑ i : Fin d, y i • fderiv ℝ (fun z ↦ spacePartial i ρ (p.1, z)) p.2) p.2 :=
    HasFDerivAt.fun_sum fun i _ ↦ (hd1 i).hasFDerivAt.const_mul (y i)
  have h2 : HasFDerivAt (fun z ↦ ∑ i : Fin d, ∑ j : Fin d,
        y i * y j * spacePartial i (spacePartial j ρ) (p.1, z))
      (∑ i : Fin d, ∑ j : Fin d,
        (y i * y j) • fderiv ℝ (fun z ↦ spacePartial i (spacePartial j ρ) (p.1, z)) p.2) p.2 :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      (hd2 i j).hasFDerivAt.const_mul (y i * y j)
  have htot := ((hd0.hasFDerivAt.fun_add (h1.const_mul α)).fun_add
    ((h2.const_mul (1 / 2 : ℝ)).const_mul (α ^ 2))).fderiv
  rw [show (fun z ↦ taylor2Density ρ α (p.1, z) y) = fun z ↦ ρ (p.1, z) +
      α * ∑ i, y i * spacePartial i ρ (p.1, z) + α ^ 2 * ((1 / 2 : ℝ) * ∑ i, ∑ j,
      y i * y j * spacePartial i (spacePartial j ρ) (p.1, z)) from by
      ext z; rw [taylor2Density_def]; ring, htot]
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, spacePartial_def,
    smul_eq_mul]

private lemma taylor2Velocity_spaceX_eq {d : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 3 u p) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (m l : Fin d) :
    fderiv ℝ (fun z ↦ taylor2Velocity u α (p.1, z) y m) p.2 (EuclideanSpace.single l 1) =
      velJac u p m l + α * ∑ i, y i * spacePartial l (spacePartial i (fun q ↦ u q m)) p +
        α ^ 2 * ((1 / 2 : ℝ) * ∑ i, ∑ j,
          y i * y j * spacePartial l (spacePartial i (spacePartial j (fun q ↦ u q m))) p) := by
  have hev : (fun z ↦ taylor2Velocity u α (p.1, z) y m) =ᶠ[𝓝 p.2]
      fun z ↦ taylor2Density (fun r ↦ u r m) α (p.1, z) y :=
    (continuousAt_const.prodMk continuousAt_id).eventually
      (taylor2Velocity_coord_eventually (hu.of_le (by norm_num)) α y m)
  rw [hev.fderiv_eq, taylor2Density_spaceX_eq ((contDiffAt_piLp 2).mp hu m) α y l, velJac_apply]

private lemma taylor2Density_spaceY_eq {d : ℕ} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : ContDiffAt ℝ 2 (fun z ↦ ρ (p.1, z)) p.2) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    fderiv ℝ (fun z ↦ taylor2Density ρ α p z) y (EuclideanSpace.single l 1) =
      α * (spacePartial l ρ p + α * taylorLinPart (spacePartial l ρ) p y) := by
  have h1 : ∀ i : Fin d, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * spacePartial i ρ p)
      ((spacePartial i ρ p) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) y := fun i ↦
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).mul_const _).congr_fderiv
      (by ext v; simp [PiLp.proj_apply])
  have h2 : ∀ i j : Fin d, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦
        z i * z j * spacePartial i (spacePartial j ρ) p)
      ((spacePartial i (spacePartial j ρ) p) • (y i • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j +
          y j • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i)) y := fun i j ↦
    (((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).mul (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y j)).mul_const
      _).congr_fderiv (by ext v; simp [PiLp.proj_apply])
  have hs1 : HasFDerivAt (fun z ↦ ∑ i, z i * spacePartial i ρ p)
      (∑ i, (spacePartial i ρ p) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) y :=
    HasFDerivAt.fun_sum fun i _ ↦ h1 i
  have hs2 : HasFDerivAt (fun z ↦ ∑ i, ∑ j, z i * z j * spacePartial i (spacePartial j ρ) p)
      (∑ i, ∑ j, (spacePartial i (spacePartial j ρ) p) •
        (y i • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j +
          y j • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i)) y :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ h2 i j
  have htot := ((hasFDerivAt_const (ρ p) y).fun_add (hs1.const_mul α)).fun_add
    ((hs2.const_mul (α ^ 2 / 2)))
  rw [show (fun z ↦ taylor2Density ρ α p z) = fun z ↦ ρ p + α * ∑ i, z i * spacePartial i ρ p +
      (α ^ 2 / 2) * ∑ i, ∑ j, z i * z j * spacePartial i (spacePartial j ρ) p from by
      ext z; exact taylor2Density_def ρ α p z, htot.fderiv]
  simp only [add_apply, zero_add, smul_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply,
    PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hs_a : (∑ x, ∑ x_1, spacePartial x (spacePartial x_1 ρ) p *
        if x_1 = l then y x else 0) =
      ∑ x, y x * spacePartial x (spacePartial l ρ) p :=
    Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]
  have hs_b : (∑ x, ∑ x_1, spacePartial x (spacePartial x_1 ρ) p *
        if x = l then y x_1 else 0) =
      ∑ x_1, y x_1 * spacePartial x_1 (spacePartial l ρ) p := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun x_1 _ ↦ by rw [spacePartial_comm hρ l x_1, mul_comm]
  have hs_c : (∑ x, if x = l then spacePartial x ρ p else 0) = spacePartial l ρ p := by
    simp
  rw [hs_a, hs_b, hs_c, taylorLinPart_def]; simp only [smul_eq_mul]; ring

private lemma taylor2Velocity_spaceY_eq {d : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u p) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (m l : Fin d) :
    fderiv ℝ (fun z ↦ taylor2Velocity u α p z m) y (EuclideanSpace.single l 1) =
      α * (velJac u p m l + α * taylorLinPart (spacePartial l (fun q ↦ u q m)) p y) := by
  have hu_sp : ContDiffAt ℝ 2 (fun z ↦ u (p.1, z)) p.2 :=
    hu.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  rw [show (fun z ↦ taylor2Velocity u α p z m) = fun z ↦ taylor2Density (fun q ↦ u q m) α p z
    from funext fun z ↦ (taylor2Velocity_coord_eventually hu α z m).self_of_nhds]
  simpa [velJac_apply] using taylor2Density_spaceY_eq ((contDiffAt_piLp 2).mp hu_sp m) α y l

/-- Explicit `O(α^3)` quadratic-in-`y` cell-averaged remainder from `T^{(1,1)}`. -/
def ceT11QuadraticRemainder {d : ℕ} (tauHat R T : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (tauHat * R * T / (2 : ℝ) ^ d) • Matrix.of fun a b ↦ ∫ y in unitCell d,
    (let gρ₁ := fun l ↦ taylorLinPart (spacePartial l ρ) p y
     let Ju₁ := Matrix.of fun m l ↦ taylorLinPart (spacePartial l (fun q ↦ u q m)) p y;
     (taylorLinPart ρ p y • ceSymmGrad Ju₁ + taylorQuadPart ρ p y • ceSymmGrad (velJac u p) +
       (∑ l, (taylorLinPart u p y l * gρ₁ l + taylorQuadPart u p y l * spacePartial l ρ p)) •
         (1 : Matrix (Fin d) (Fin d) ℝ)) a b)

/-- Unfolding lemma for `ceT11QuadraticRemainder`. -/
theorem ceT11QuadraticRemainder_def {d : ℕ} (tauHat R T : ℝ)
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    ceT11QuadraticRemainder tauHat R T ρ u p a b = (tauHat * R * T / (2 : ℝ) ^ d) *
      ∫ y in unitCell d, (let gρ₁ := fun l ↦ taylorLinPart (spacePartial l ρ) p y
        let Ju₁ := Matrix.of fun m l ↦ taylorLinPart (spacePartial l (fun q ↦ u q m)) p y;
        (taylorLinPart ρ p y • ceSymmGrad Ju₁ + taylorQuadPart ρ p y • ceSymmGrad (velJac u p) +
          (∑ l, (taylorLinPart u p y l * gρ₁ l + taylorQuadPart u p y l * spacePartial l ρ p)) •
            (1 : Matrix (Fin d) (Fin d) ℝ)) a b) := rfl

/-- Explicit `O(α^3)` quadratic-in-`y` cell-averaged remainder from `T^{(1,2)}`. -/
def ceT12QuadraticRemainder {d : ℕ} (tauHat R T : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (tauHat * R * T / (2 : ℝ) ^ d) • Matrix.of fun a b ↦ ∫ y in unitCell d,
    (let dtρ₂ := (1 / 2 : ℝ) * ∑ i, ∑ j, y i * y j * timeDeriv (spacePartial i (spacePartial j ρ)) p
     let gxρ₁ := fun l ↦ ∑ i, y i * spacePartial l (spacePartial i ρ) p
     let gxρ₂ := fun l ↦ (1 / 2 : ℝ) * ∑ i, ∑ j,
       y i * y j * spacePartial l (spacePartial i (spacePartial j ρ)) p
     let Jx₁ := Matrix.of fun m l ↦ ∑ i, y i * spacePartial l (spacePartial i (fun q ↦ u q m)) p
     let Jx₂ := Matrix.of fun m l ↦ (1 / 2 : ℝ) * ∑ i, ∑ j,
       y i * y j * spacePartial l (spacePartial i (spacePartial j (fun q ↦ u q m))) p;
     (dtρ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) + ρ p • ceSymmGrad Jx₂ +
       taylorLinPart ρ p y • ceSymmGrad Jx₁ + taylorQuadPart ρ p y • ceSymmGrad (velJac u p) +
       (∑ l, (u p l * gxρ₂ l + taylorLinPart u p y l * gxρ₁ l +
         taylorQuadPart u p y l * spacePartial l ρ p)) • (1 : Matrix (Fin d) (Fin d) ℝ)) a b)

/-- Unfolding lemma for `ceT12QuadraticRemainder`. -/
theorem ceT12QuadraticRemainder_def {d : ℕ} (tauHat R T : ℝ)
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    ceT12QuadraticRemainder tauHat R T ρ u p a b = (tauHat * R * T / (2 : ℝ) ^ d) *
      ∫ y in unitCell d,
        (let dtρ₂ := (1 / 2 : ℝ) * ∑ i, ∑ j,
           y i * y j * timeDeriv (spacePartial i (spacePartial j ρ)) p
         let gxρ₁ := fun l ↦ ∑ i, y i * spacePartial l (spacePartial i ρ) p
         let gxρ₂ := fun l ↦ (1 / 2 : ℝ) * ∑ i, ∑ j,
           y i * y j * spacePartial l (spacePartial i (spacePartial j ρ)) p
         let Jx₁ := Matrix.of fun m l ↦ ∑ i, y i * spacePartial l (spacePartial i (fun q ↦ u q m)) p
         let Jx₂ := Matrix.of fun m l ↦ (1 / 2 : ℝ) * ∑ i, ∑ j,
           y i * y j * spacePartial l (spacePartial i (spacePartial j (fun q ↦ u q m))) p;
         (dtρ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) + ρ p • ceSymmGrad Jx₂ +
           taylorLinPart ρ p y • ceSymmGrad Jx₁ + taylorQuadPart ρ p y • ceSymmGrad (velJac u p) +
           (∑ l, (u p l * gxρ₂ l + taylorLinPart u p y l * gxρ₁ l +
             taylorQuadPart u p y l * spacePartial l ρ p)) • (1 : Matrix (Fin d) (Fin d) ℝ)) a b) :=
  rfl

/-- Explicit `O(α^5)` quartic-in-`y` cell-averaged remainder from `T^{(1,2)}`. -/
def ceT12QuarticRemainder {d : ℕ} (tauHat R T : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (tauHat * R * T / (2 : ℝ) ^ d) • Matrix.of fun a b ↦ ∫ y in unitCell d,
    (let gxρ₂ := fun l ↦ (1 / 2 : ℝ) * ∑ i, ∑ j,
       y i * y j * spacePartial l (spacePartial i (spacePartial j ρ)) p
     let Jx₂ := Matrix.of fun m l ↦ (1 / 2 : ℝ) * ∑ i, ∑ j,
       y i * y j * spacePartial l (spacePartial i (spacePartial j (fun q ↦ u q m))) p;
     (taylorQuadPart ρ p y • ceSymmGrad Jx₂ +
       (∑ l, taylorQuadPart u p y l * gxρ₂ l) • (1 : Matrix (Fin d) (Fin d) ℝ)) a b)

/-- Unfolding lemma for `ceT12QuarticRemainder`. -/
theorem ceT12QuarticRemainder_def {d : ℕ} (tauHat R T : ℝ)
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    ceT12QuarticRemainder tauHat R T ρ u p a b = (tauHat * R * T / (2 : ℝ) ^ d) *
      ∫ y in unitCell d,
        (let gxρ₂ := fun l ↦ (1 / 2 : ℝ) * ∑ i, ∑ j,
           y i * y j * spacePartial l (spacePartial i (spacePartial j ρ)) p
         let Jx₂ := Matrix.of fun m l ↦ (1 / 2 : ℝ) * ∑ i, ∑ j,
           y i * y j * spacePartial l (spacePartial i (spacePartial j (fun q ↦ u q m))) p;
         (taylorQuadPart ρ p y • ceSymmGrad Jx₂ +
           (∑ l, taylorQuadPart u p y l * gxρ₂ l) • (1 : Matrix (Fin d) (Fin d) ℝ)) a b) := rfl

private lemma unitCell_avg_poly_odd_cancel {d : ℕ} (c₀ : ℝ)
    {g_odd g_even : EuclideanSpace ℝ (Fin d) → ℝ}
    (hodd_c : Continuous g_odd) (heven_c : Continuous g_even) (hodd : Function.Odd g_odd) :
    ∫ y in unitCell d, (c₀ + g_odd y + g_even y) =
      (2 : ℝ) ^ d * c₀ + ∫ y in unitCell d, g_even y := by
  have h1 := integrableOn_unitCell_of_continuousOn
    (continuousOn_const : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ c₀) (unitCell d))
  have h2 := integrableOn_unitCell_of_continuousOn hodd_c.continuousOn
  have h3 := integrableOn_unitCell_of_continuousOn heven_c.continuousOn
  rw [integral_add (h1.fun_add h2) h3, integral_add h1 h2, integral_unitCell_const, smul_eq_mul,
    integral_unitCell_odd hodd, add_zero]

private lemma odd_ceSymmGrad_sum {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B = -A) : ceSymmGrad B = -ceSymmGrad A := by
  subst hB; ext a b
  simp only [ceSymmGrad_def, Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Matrix.diag, Finset.sum_neg_distrib,
    smul_eq_mul]
  ring

private lemma continuous_ceSymmGrad {d : ℕ}
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, Continuous fun y ↦ M y i j) (a b : Fin d) :
    Continuous fun y ↦ ceSymmGrad (M y) a b := by
  simp only [ceSymmGrad_def, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.one_apply, Matrix.trace, Matrix.diag, smul_eq_mul]
  exact ((hM a b).add (hM b a)).add
    ((continuous_sum Finset.univ fun m _ ↦ hM m m).mul continuous_const)

/-- Cell-averaged microscopic first-order stress `-(1 / 2^d) ∫_{[-1,1]^d} T^{(1,1)} dy`
isolating odd-in-`y` cancellation and the explicit `O(α^3)` quadratic remainder
(`lines 587–603`). -/
theorem neg_unitCell_avg_T11_eq {d : ℕ} (R T eps tauHat α : ℝ)
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : ContDiffAt ℝ 2 ρ p) (hu : ContDiffAt ℝ 2 u p)
    (hρ_ne : ∀ y ∈ unitCell d, taylor2Density ρ α p y ≠ 0) :
    -(1 / (2 : ℝ) ^ d) • Matrix.of (fun a b ↦ ∫ y in unitCell d,
        firstOrderStressTensorMicro d R T eps tauHat (taylor2Density ρ α p y)
          (taylor2Velocity u α p y)
          (fun l ↦ fderiv ℝ (fun z ↦ taylor2Density ρ α p z) y (EuclideanSpace.single l 1))
          (Matrix.of fun m l ↦ fderiv ℝ (fun z ↦ taylor2Velocity u α p z m) y
            (EuclideanSpace.single l 1)) a b) =
      (eps * tauHat * R * T * α) • (ρ p • (velJac u p + (velJac u p)ᵀ) +
          spaceDiv (fun q ↦ ρ q • u q) p • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (eps * α ^ 3) • ceT11QuadraticRemainder tauHat R T ρ u p := by
  have hρ_sp : ContDiffAt ℝ 2 (fun z ↦ ρ (p.1, z)) p.2 :=
    hρ.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hdiv : spaceDiv (fun q ↦ ρ q • u q) p =
      ρ p * spaceDiv u p + ∑ l : Fin d, u p l * spacePartial l ρ p := by
    rw [spaceDiv_smul (hρ.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num))]
    simp only [PiLp.inner_apply, spaceGrad_apply, RCLike.inner_apply, conj_trivial]
    exact congrArg (ρ p * spaceDiv u p + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  ext a b
  let gρ₁ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun y l ↦ taylorLinPart (spacePartial l ρ) p y
  let Ju₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun y ↦ Matrix.of fun m l ↦ taylorLinPart (spacePartial l (fun q ↦ u q m)) p y
  let C₀ : Matrix (Fin d) (Fin d) ℝ :=
    ρ p • (velJac u p + (velJac u p)ᵀ) + spaceDiv (fun q ↦ ρ q • u q) p • 1
  let M_odd : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦
    α • (ρ p • ceSymmGrad (Ju₁ y) + taylorLinPart ρ p y • ceSymmGrad (velJac u p) +
      (∑ l, (u p l * gρ₁ y l + taylorLinPart u p y l * spacePartial l ρ p)) • 1) +
    α ^ 3 • (taylorQuadPart ρ p y • ceSymmGrad (Ju₁ y) +
      (∑ l, taylorQuadPart u p y l * gρ₁ y l) • 1)
  let M_quad : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦
    taylorLinPart ρ p y • ceSymmGrad (Ju₁ y) + taylorQuadPart ρ p y • ceSymmGrad (velJac u p) +
      (∑ l, (taylorLinPart u p y l * gρ₁ y l + taylorQuadPart u p y l * spacePartial l ρ p)) • 1
  have hcongr : ∫ y in unitCell d, firstOrderStressTensorMicro d R T eps tauHat
      (taylor2Density ρ α p y) (taylor2Velocity u α p y)
      (fun l ↦ fderiv ℝ (fun z ↦ taylor2Density ρ α p z) y (EuclideanSpace.single l 1))
      (Matrix.of fun m l ↦ fderiv ℝ (fun z ↦ taylor2Velocity u α p z m) y
        (EuclideanSpace.single l 1)) a b = -(eps * tauHat * R * T * α) *
      ∫ y in unitCell d, (C₀ a b + M_odd y a b + α ^ 2 * M_quad y a b) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun (measurableSet_unitCell d) fun y hy ↦ ?_
    have hdiv_sum : (∑ l, (taylor2Velocity u α p y l / taylor2Density ρ α p y) *
        fderiv ℝ (fun z ↦ taylor2Density ρ α p z) y (EuclideanSpace.single l 1)) =
        (∑ l, taylor2Velocity u α p y l *
          fderiv ℝ (fun z ↦ taylor2Density ρ α p z) y (EuclideanSpace.single l 1)) /
          taylor2Density ρ α p y := by simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    have hdiv_jac : spaceDiv u p = ∑ m : Fin d, velJac u p m m := by
      simp [spaceDiv_def, velJac_apply]
    dsimp only [C₀, M_odd, M_quad, gρ₁, Ju₁]
    simp only [firstOrderStressTensorMicro_def, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Matrix.trace, Matrix.diag,
      smul_eq_mul]
    rw [hdiv_sum]; have hy0 := hρ_ne y hy
    have hcancel : -(eps * tauHat * R * T * taylor2Density ρ α p y) *
        ((∑ m, fderiv ℝ (fun z ↦ taylor2Velocity u α p z m) y (EuclideanSpace.single m 1) +
          (∑ l, taylor2Velocity u α p y l * fderiv ℝ (fun z ↦ taylor2Density ρ α p z) y
            (EuclideanSpace.single l 1)) / taylor2Density ρ α p y) *
          (if a = b then 1 else 0)) =
        -(eps * tauHat * R * T * taylor2Density ρ α p y) *
          (∑ m, fderiv ℝ (fun z ↦ taylor2Velocity u α p z m) y (EuclideanSpace.single m 1)) *
            (if a = b then 1 else 0) -
          (eps * tauHat * R * T) *
            (∑ l, taylor2Velocity u α p y l * fderiv ℝ (fun z ↦ taylor2Density ρ α p z) y
              (EuclideanSpace.single l 1)) * (if a = b then 1 else 0) := by
      field_simp [hy0]; ring
    rw [mul_add, hcancel]
    simp_rw [taylor2Density_spaceY_eq hρ_sp α y, taylor2Velocity_spaceY_eq hu α y]
    simp only [taylor2Density, taylor2Velocity, taylor2Field, ceSymmGrad_apply, velJac_apply,
      Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdiv, hdiv_jac]
    by_cases hab : a = b
    · have hsum_ug1 : (∑ l, (u p l + α * taylorLinPart u p y l + α ^ 2 * taylorQuadPart u p y l) *
          (α * (spacePartial l ρ p + α * taylorLinPart (spacePartial l ρ) p y))) =
          α * (∑ l, u p l * spacePartial l ρ p) +
            α ^ 2 * (∑ l, u p l * taylorLinPart (spacePartial l ρ) p y +
              ∑ l, taylorLinPart u p y l * spacePartial l ρ p) +
            α ^ 3 * (∑ l, taylorLinPart u p y l * taylorLinPart (spacePartial l ρ) p y +
              ∑ l, taylorQuadPart u p y l * spacePartial l ρ p) +
            α ^ 4 * (∑ l, taylorQuadPart u p y l * taylorLinPart (spacePartial l ρ) p y) := by
        have hc : (∑ l, (u p l + α * taylorLinPart u p y l + α ^ 2 * taylorQuadPart u p y l) *
            (α * (spacePartial l ρ p + α * taylorLinPart (spacePartial l ρ) p y))) =
            ∑ l, (α * (u p l * spacePartial l ρ p) +
              (α ^ 2 * (u p l * taylorLinPart (spacePartial l ρ) p y) +
                α ^ 2 * (taylorLinPart u p y l * spacePartial l ρ p)) +
              (α ^ 3 * (taylorLinPart u p y l * taylorLinPart (spacePartial l ρ) p y) +
                α ^ 3 * (taylorQuadPart u p y l * spacePartial l ρ p)) +
              α ^ 4 * (taylorQuadPart u p y l * taylorLinPart (spacePartial l ρ) p y)) :=
          Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hc]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have hsum_J1 : (∑ m, α * (spacePartial m (fun q ↦ u q m) p +
          α * taylorLinPart (spacePartial m fun q ↦ u q m) p y)) =
          α * (∑ m, spacePartial m (fun q ↦ u q m) p) +
            α ^ 2 * (∑ m, taylorLinPart (spacePartial m fun q ↦ u q m) p y) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← mul_assoc, ← sq]
      simp only [hab, ↓reduceIte, mul_one, hsum_ug1, hsum_J1, Finset.sum_add_distrib]; ring
    · simp only [hab, ↓reduceIte, mul_zero]; ring
  have hodd_M : Function.Odd (fun y ↦ M_odd y a b) := fun y ↦ by
    have hSJ := odd_ceSymmGrad_sum
      (show Ju₁ (-y) = -Ju₁ y by ext m l; simp [Ju₁, taylorLinPart_neg])
    have hg1 : ∀ l, gρ₁ (-y) l = -gρ₁ y l := fun l ↦ by simp [gρ₁, taylorLinPart_neg]
    dsimp only [M_odd]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, taylorLinPart_neg, taylorQuadPart_neg, hSJ, Matrix.neg_apply]
    rw [show (∑ l, (u p l * gρ₁ (-y) l + (-taylorLinPart u p y) l * spacePartial l ρ p)) =
        -(∑ l, (u p l * gρ₁ y l + taylorLinPart u p y l * spacePartial l ρ p)) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by
          simp only [hg1, PiLp.neg_apply]; ring,
      show (∑ l, taylorQuadPart u p y l * gρ₁ (-y) l) = -(∑ l, taylorQuadPart u p y l * gρ₁ y l) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hg1]; ring]
    split_ifs <;> ring
  have hcJu : ∀ m l, Continuous fun y ↦ Ju₁ y m l := fun _ _ ↦ continuous_taylorLinPart _ p
  have hcg : ∀ l, Continuous fun y ↦ gρ₁ y l := fun _ ↦ continuous_taylorLinPart _ p
  have hcu1 : ∀ l, Continuous fun y ↦ taylorLinPart u p y l := fun l ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) l).continuous.comp (continuous_taylorLinPart u p)
  have hcu2 : ∀ l, Continuous fun y ↦ taylorQuadPart u p y l := fun l ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) l).continuous.comp (continuous_taylorQuadPart u p)
  have hodd_c : Continuous (fun y ↦ M_odd y a b) := by
    dsimp only [M_odd]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    exact (continuous_const.mul (((continuous_const.mul (continuous_ceSymmGrad hcJu a b)).add
      ((continuous_taylorLinPart ρ p).mul continuous_const)).add ((continuous_sum Finset.univ
        fun l _ ↦ (continuous_const.mul (hcg l)).add ((hcu1 l).mul continuous_const)).mul
        continuous_const))).add (continuous_const.mul (((continuous_taylorQuadPart ρ p).mul
      (continuous_ceSymmGrad hcJu a b)).add ((continuous_sum Finset.univ fun l _ ↦
        (hcu2 l).mul (hcg l)).mul continuous_const)))
  have heven_c : Continuous (fun y ↦ α ^ 2 * M_quad y a b) := by
    dsimp only [M_quad]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    exact continuous_const.mul ((((continuous_taylorLinPart ρ p).mul
      (continuous_ceSymmGrad hcJu a b)).add ((continuous_taylorQuadPart ρ p).mul
      continuous_const)).add ((continuous_sum Finset.univ fun l _ ↦
        ((hcu1 l).mul (hcg l)).add ((hcu2 l).mul continuous_const)).mul continuous_const))
  have hQ : (tauHat * R * T / (2 : ℝ) ^ d) * ∫ y in unitCell d, M_quad y a b =
      ceT11QuadraticRemainder tauHat R T ρ u p a b := rfl
  have hC0 : C₀ a b = ρ p * (velJac u p a b + velJac u p b a) +
      (if a = b then spaceDiv (fun q ↦ ρ q • u q) p else 0) := by
    simp only [C₀, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply,
      smul_eq_mul]; split_ifs <;> ring
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [hcongr, unitCell_avg_poly_odd_cancel (C₀ a b) hodd_c heven_c hodd_M, integral_const_mul,
    hC0, ← hQ]
  have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte]; field_simp [h2d]
  · simp only [hab, ↓reduceIte, mul_zero, add_zero]; field_simp [h2d]

private lemma t12_pointwise_integrand_eq {d : ℕ} (R T eps tauHat α : ℝ)
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : ContDiffAt ℝ 3 ρ p) (hu : ContDiffAt ℝ 3 u p)
    {y : EuclideanSpace ℝ (Fin d)} (hy0 : taylor2Density ρ α p y ≠ 0) (a b : Fin d) :
    let dtρ₁ := ∑ i, y i * timeDeriv (spacePartial i ρ) p
    let dtρ₂ := (1 / 2 : ℝ) * ∑ i, ∑ j, y i * y j * timeDeriv (spacePartial i (spacePartial j ρ)) p
    let gxρ₁ := fun l ↦ ∑ i, y i * spacePartial l (spacePartial i ρ) p
    let gxρ₂ := fun l ↦
      (1 / 2 : ℝ) * ∑ i, ∑ j, y i * y j * spacePartial l (spacePartial i (spacePartial j ρ)) p
    let Jx₁ := Matrix.of fun m l ↦ ∑ i, y i * spacePartial l (spacePartial i (fun q ↦ u q m)) p
    let Jx₂ := Matrix.of fun m l ↦ (1 / 2 : ℝ) * ∑ i, ∑ j, y i * y j *
      spacePartial l (spacePartial i (spacePartial j (fun q ↦ u q m))) p
    let C₀ : Matrix (Fin d) (Fin d) ℝ :=
      timeDeriv ρ p • 1 + ρ p • (velJac u p + (velJac u p)ᵀ) + spaceDiv (fun q ↦ ρ q • u q) p • 1
    let M_odd : Matrix (Fin d) (Fin d) ℝ :=
      α • (dtρ₁ • 1 + ρ p • ceSymmGrad Jx₁ + taylorLinPart ρ p y • ceSymmGrad (velJac u p) +
        (∑ l, (u p l * gxρ₁ l + taylorLinPart u p y l * spacePartial l ρ p)) • 1) +
      α ^ 3 • (taylorLinPart ρ p y • ceSymmGrad Jx₂ + taylorQuadPart ρ p y • ceSymmGrad Jx₁ +
        (∑ l, (taylorLinPart u p y l * gxρ₂ l + taylorQuadPart u p y l * gxρ₁ l)) • 1)
    let M_quad : Matrix (Fin d) (Fin d) ℝ :=
      dtρ₂ • 1 + ρ p • ceSymmGrad Jx₂ + taylorLinPart ρ p y • ceSymmGrad Jx₁ +
        taylorQuadPart ρ p y • ceSymmGrad (velJac u p) +
        (∑ l, (u p l * gxρ₂ l + taylorLinPart u p y l * gxρ₁ l +
          taylorQuadPart u p y l * spacePartial l ρ p)) • 1
    let M_quart : Matrix (Fin d) (Fin d) ℝ :=
      taylorQuadPart ρ p y • ceSymmGrad Jx₂ + (∑ l, taylorQuadPart u p y l * gxρ₂ l) • 1
    firstOrderStressTensorMacro d R T eps tauHat α
      (taylor2Density ρ α p y) (taylor2Velocity u α p y)
      (deriv (fun s ↦ taylor2Density ρ α (s, p.2) y) p.1)
      (fun l ↦ fderiv ℝ (fun z ↦ taylor2Density ρ α (p.1, z) y) p.2 (EuclideanSpace.single l 1))
      (Matrix.of fun m l ↦ fderiv ℝ (fun z ↦ taylor2Velocity u α (p.1, z) y m) p.2
        (EuclideanSpace.single l 1)) a b =
      -(eps * tauHat * R * T * α) *
        (C₀ a b + M_odd a b + (α ^ 2 * M_quad a b + α ^ 4 * M_quart a b)) := by
  intro dtρ₁ dtρ₂ gxρ₁ gxρ₂ Jx₁ Jx₂ C₀ M_odd M_quad M_quart
  have hdiv : spaceDiv (fun q ↦ ρ q • u q) p =
      ρ p * spaceDiv u p + ∑ l : Fin d, u p l * spacePartial l ρ p := by
    rw [spaceDiv_smul (hρ.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num))]
    simp only [PiLp.inner_apply, spaceGrad_apply, RCLike.inner_apply, conj_trivial]
    exact congrArg (ρ p * spaceDiv u p + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hdiv_sum : (∑ l, (taylor2Velocity u α p y l / taylor2Density ρ α p y) *
      fderiv ℝ (fun z ↦ taylor2Density ρ α (p.1, z) y) p.2 (EuclideanSpace.single l 1)) =
      (∑ l, taylor2Velocity u α p y l *
        fderiv ℝ (fun z ↦ taylor2Density ρ α (p.1, z) y) p.2 (EuclideanSpace.single l 1)) /
        taylor2Density ρ α p y := by simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have hdiv_jac : spaceDiv u p = ∑ m : Fin d, velJac u p m m := by
    simp [spaceDiv_def, velJac_apply]
  have hdt_eq : deriv (fun s ↦ taylor2Density ρ α (s, p.2) y) p.1 =
      timeDeriv ρ p + α * dtρ₁ + α ^ 2 * dtρ₂ := by
    simpa [dtρ₁, dtρ₂] using taylor2Density_time_eq hρ α y
  have hgx_eq : ∀ l, fderiv ℝ (fun z ↦ taylor2Density ρ α (p.1, z) y) p.2
      (EuclideanSpace.single l 1) = spacePartial l ρ p + α * gxρ₁ l + α ^ 2 * gxρ₂ l :=
    fun l ↦ by simpa [gxρ₁, gxρ₂] using taylor2Density_spaceX_eq hρ α y l
  have hJx_eq : ∀ m l, fderiv ℝ (fun z ↦ taylor2Velocity u α (p.1, z) y m) p.2
      (EuclideanSpace.single l 1) = velJac u p m l + α * Jx₁ m l + α ^ 2 * Jx₂ m l :=
    fun m l ↦ by simpa [Jx₁, Jx₂] using taylor2Velocity_spaceX_eq hu α y m l
  dsimp only [C₀, M_odd, M_quad, M_quart]
  simp only [firstOrderStressTensorMacro_def, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Matrix.trace, Matrix.diag,
    smul_eq_mul]
  rw [hdiv_sum]
  have hcancel : (R * T * taylor2Density ρ α p y) *
      ((∑ m, fderiv ℝ (fun z ↦ taylor2Velocity u α (p.1, z) y m) p.2
          (EuclideanSpace.single m 1) +
        (∑ l, taylor2Velocity u α p y l * fderiv ℝ (fun z ↦ taylor2Density ρ α (p.1, z) y) p.2
          (EuclideanSpace.single l 1)) / taylor2Density ρ α p y) *
        (if a = b then 1 else 0)) =
      (R * T * taylor2Density ρ α p y) *
        (∑ m, fderiv ℝ (fun z ↦ taylor2Velocity u α (p.1, z) y m) p.2
          (EuclideanSpace.single m 1)) * (if a = b then 1 else 0) +
        (R * T) *
          (∑ l, taylor2Velocity u α p y l * fderiv ℝ (fun z ↦ taylor2Density ρ α (p.1, z) y) p.2
            (EuclideanSpace.single l 1)) * (if a = b then 1 else 0) := by
    field_simp [hy0]
  rw [mul_add (R * T * taylor2Density ρ α p y), hcancel]
  simp_rw [hdt_eq, hgx_eq, hJx_eq]
  simp only [taylor2Density, taylor2Velocity, taylor2Field, ceSymmGrad_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdiv, hdiv_jac]
  have hsum_ug : (∑ l, (u p l + α * taylorLinPart u p y l + α ^ 2 * taylorQuadPart u p y l) *
      (spacePartial l ρ p + α * gxρ₁ l + α ^ 2 * gxρ₂ l)) =
      (∑ l, u p l * spacePartial l ρ p) +
        α * (∑ l, u p l * gxρ₁ l + ∑ l, taylorLinPart u p y l * spacePartial l ρ p) +
        α ^ 2 * (∑ l, u p l * gxρ₂ l + ∑ l, taylorLinPart u p y l * gxρ₁ l +
          ∑ l, taylorQuadPart u p y l * spacePartial l ρ p) +
        α ^ 3 * (∑ l, taylorLinPart u p y l * gxρ₂ l + ∑ l, taylorQuadPart u p y l * gxρ₁ l) +
        α ^ 4 * (∑ l, taylorQuadPart u p y l * gxρ₂ l) := by
    have hc : (∑ l, (u p l + α * taylorLinPart u p y l + α ^ 2 * taylorQuadPart u p y l) *
        (spacePartial l ρ p + α * gxρ₁ l + α ^ 2 * gxρ₂ l)) =
        ∑ l, (u p l * spacePartial l ρ p + (α * (u p l * gxρ₁ l) +
          α * (taylorLinPart u p y l * spacePartial l ρ p)) + (α ^ 2 * (u p l * gxρ₂ l) +
          α ^ 2 * (taylorLinPart u p y l * gxρ₁ l) +
          α ^ 2 * (taylorQuadPart u p y l * spacePartial l ρ p)) +
          (α ^ 3 * (taylorLinPart u p y l * gxρ₂ l) +
          α ^ 3 * (taylorQuadPart u p y l * gxρ₁ l)) +
          α ^ 4 * (taylorQuadPart u p y l * gxρ₂ l)) :=
      Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hc]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hsum_J : (∑ x, (velJac u p x x + α * Jx₁ x x + α ^ 2 * Jx₂ x x)) =
      (∑ x, velJac u p x x) + α * (∑ x, Jx₁ x x) + α ^ 2 * (∑ x, Jx₂ x x) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte, hsum_ug, hsum_J]
    simp_rw [add_mul, mul_add, Finset.sum_add_distrib]; ring
  · simp only [hab, ↓reduceIte]; ring

/-- Cell-averaged macroscopic first-order stress `-(1 / 2^d) ∫_{[-1,1]^d} T^{(1,2)} dy`
isolating odd-in-`y` cancellation and explicit `O(α^3)` quadratic and `O(α^5)` quartic remainders
(`lines 608–624`). -/
theorem neg_unitCell_avg_T12_eq {d : ℕ} (R T eps tauHat α : ℝ)
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : ContDiffAt ℝ 3 ρ p) (hu : ContDiffAt ℝ 3 u p)
    (hρ_ne : ∀ y ∈ unitCell d, taylor2Density ρ α p y ≠ 0) :
    -(1 / (2 : ℝ) ^ d) • Matrix.of (fun a b ↦ ∫ y in unitCell d,
        firstOrderStressTensorMacro d R T eps tauHat α (taylor2Density ρ α p y)
          (taylor2Velocity u α p y) (deriv (fun s ↦ taylor2Density ρ α (s, p.2) y) p.1)
          (fun l ↦ fderiv ℝ (fun z ↦ taylor2Density ρ α (p.1, z) y) p.2
            (EuclideanSpace.single l 1))
          (Matrix.of fun m l ↦ fderiv ℝ (fun z ↦ taylor2Velocity u α (p.1, z) y m) p.2
            (EuclideanSpace.single l 1)) a b) =
      (eps * tauHat * R * T * α) • (timeDeriv ρ p • (1 : Matrix (Fin d) (Fin d) ℝ) +
          ρ p • (velJac u p + (velJac u p)ᵀ) +
          spaceDiv (fun q ↦ ρ q • u q) p • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (eps * α ^ 3) • ceT12QuadraticRemainder tauHat R T ρ u p +
        (eps * α ^ 5) • ceT12QuarticRemainder tauHat R T ρ u p := by
  ext a b
  let dtρ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ i, y i * timeDeriv (spacePartial i ρ) p
  let dtρ₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ (1 / 2 : ℝ) * ∑ i, ∑ j, y i * y j * timeDeriv (spacePartial i (spacePartial j ρ)) p
  let gxρ₁ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ :=
    fun y l ↦ ∑ i, y i * spacePartial l (spacePartial i ρ) p
  let gxρ₂ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun y l ↦
    (1 / 2 : ℝ) * ∑ i, ∑ j, y i * y j * spacePartial l (spacePartial i (spacePartial j ρ)) p
  let Jx₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun y ↦ Matrix.of fun m l ↦ ∑ i, y i * spacePartial l (spacePartial i (fun q ↦ u q m)) p
  let Jx₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦ Matrix.of fun m l ↦
    (1 / 2 : ℝ) * ∑ i, ∑ j, y i * y j *
      spacePartial l (spacePartial i (spacePartial j (fun q ↦ u q m))) p
  let C₀ : Matrix (Fin d) (Fin d) ℝ :=
    timeDeriv ρ p • 1 + ρ p • (velJac u p + (velJac u p)ᵀ) + spaceDiv (fun q ↦ ρ q • u q) p • 1
  let M_odd : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦
    α • (dtρ₁ y • 1 + ρ p • ceSymmGrad (Jx₁ y) + taylorLinPart ρ p y • ceSymmGrad (velJac u p) +
      (∑ l, (u p l * gxρ₁ y l + taylorLinPart u p y l * spacePartial l ρ p)) • 1) +
    α ^ 3 • (taylorLinPart ρ p y • ceSymmGrad (Jx₂ y) + taylorQuadPart ρ p y • ceSymmGrad (Jx₁ y) +
      (∑ l, (taylorLinPart u p y l * gxρ₂ y l + taylorQuadPart u p y l * gxρ₁ y l)) • 1)
  let M_quad : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦
    dtρ₂ y • 1 + ρ p • ceSymmGrad (Jx₂ y) + taylorLinPart ρ p y • ceSymmGrad (Jx₁ y) +
      taylorQuadPart ρ p y • ceSymmGrad (velJac u p) +
      (∑ l, (u p l * gxρ₂ y l + taylorLinPart u p y l * gxρ₁ y l +
        taylorQuadPart u p y l * spacePartial l ρ p)) • 1
  let M_quart : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦
    taylorQuadPart ρ p y • ceSymmGrad (Jx₂ y) + (∑ l, taylorQuadPart u p y l * gxρ₂ y l) • 1
  have hcongr : ∫ y in unitCell d, firstOrderStressTensorMacro d R T eps tauHat α
      (taylor2Density ρ α p y) (taylor2Velocity u α p y)
      (deriv (fun s ↦ taylor2Density ρ α (s, p.2) y) p.1)
      (fun l ↦ fderiv ℝ (fun z ↦ taylor2Density ρ α (p.1, z) y) p.2 (EuclideanSpace.single l 1))
      (Matrix.of fun m l ↦ fderiv ℝ (fun z ↦ taylor2Velocity u α (p.1, z) y m) p.2
        (EuclideanSpace.single l 1)) a b = -(eps * tauHat * R * T * α) *
      ∫ y in unitCell d,
        (C₀ a b + M_odd y a b + (α ^ 2 * M_quad y a b + α ^ 4 * M_quart y a b)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun (measurableSet_unitCell d) fun y hy ↦ ?_
    exact t12_pointwise_integrand_eq R T eps tauHat α hρ hu (hρ_ne y hy) a b
  have hodd_M : Function.Odd (fun y ↦ M_odd y a b) := fun y ↦ by
    have hdt1 : dtρ₁ (-y) = -dtρ₁ y := by simp [dtρ₁]
    have hg1 : ∀ l, gxρ₁ (-y) l = -gxρ₁ y l := fun l ↦ by simp [gxρ₁]
    have hg2 : ∀ l, gxρ₂ (-y) l = gxρ₂ y l := fun l ↦ by simp [gxρ₂]
    have hJ2 : Jx₂ (-y) = Jx₂ y := by ext m l; simp [Jx₂]
    have hSJ1 := odd_ceSymmGrad_sum (show Jx₁ (-y) = -Jx₁ y by ext m l; simp [Jx₁])
    dsimp only [M_odd]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, taylorLinPart_neg, taylorQuadPart_neg, hdt1, hJ2, hSJ1, Matrix.neg_apply]
    rw [show (∑ l, (u p l * gxρ₁ (-y) l + (-taylorLinPart u p y) l * spacePartial l ρ p)) =
        -(∑ l, (u p l * gxρ₁ y l + taylorLinPart u p y l * spacePartial l ρ p)) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by
          simp only [hg1, PiLp.neg_apply]; ring,
      show (∑ l, ((-taylorLinPart u p y) l * gxρ₂ (-y) l + taylorQuadPart u p y l * gxρ₁ (-y) l)) =
        -(∑ l, (taylorLinPart u p y l * gxρ₂ y l + taylorQuadPart u p y l * gxρ₁ y l)) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by
          simp only [hg1, hg2, PiLp.neg_apply]; ring]
    split_ifs <;> ring
  have hcu1 : ∀ l, Continuous fun y ↦ taylorLinPart u p y l := fun l ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) l).continuous.comp (continuous_taylorLinPart u p)
  have hcu2 : ∀ l, Continuous fun y ↦ taylorQuadPart u p y l := fun l ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) l).continuous.comp (continuous_taylorQuadPart u p)
  have hc_dt1 : Continuous dtρ₁ := continuous_taylorLinSum _
  have hc_dt2 : Continuous dtρ₂ := continuous_const.mul (continuous_taylorQuadSum _)
  have hc_gx1 : ∀ l, Continuous fun y ↦ gxρ₁ y l := fun _ ↦ continuous_taylorLinSum _
  have hc_gx2 : ∀ l, Continuous fun y ↦ gxρ₂ y l := fun _ ↦
    continuous_const.mul (continuous_taylorQuadSum _)
  have hc_Jx1 : ∀ m l, Continuous fun y ↦ Jx₁ y m l := fun _ _ ↦ continuous_taylorLinSum _
  have hc_Jx2 : ∀ m l, Continuous fun y ↦ Jx₂ y m l := fun _ _ ↦
    continuous_const.mul (continuous_taylorQuadSum _)
  have hodd_c : Continuous (fun y ↦ M_odd y a b) := by
    dsimp only [M_odd]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    exact (continuous_const.mul ((((hc_dt1.mul continuous_const).add (continuous_const.mul
      (continuous_ceSymmGrad hc_Jx1 a b))).add ((continuous_taylorLinPart ρ p).mul
      continuous_const)).add ((continuous_sum _ fun l _ ↦ (continuous_const.mul (hc_gx1 l)).add
      ((hcu1 l).mul continuous_const)).mul continuous_const))).add (continuous_const.mul
      ((((continuous_taylorLinPart ρ p).mul (continuous_ceSymmGrad hc_Jx2 a b)).add
        ((continuous_taylorQuadPart ρ p).mul (continuous_ceSymmGrad hc_Jx1 a b))).add
        ((continuous_sum _ fun l _ ↦ ((hcu1 l).mul (hc_gx2 l)).add ((hcu2 l).mul (hc_gx1 l))).mul
          continuous_const)))
  have hquad_c : Continuous (fun y ↦ M_quad y a b) := by
    dsimp only [M_quad]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    exact ((((hc_dt2.mul continuous_const).add (continuous_const.mul
      (continuous_ceSymmGrad hc_Jx2 a b))).add ((continuous_taylorLinPart ρ p).mul
      (continuous_ceSymmGrad hc_Jx1 a b))).add ((continuous_taylorQuadPart ρ p).mul
      continuous_const)).add ((continuous_sum _ fun l _ ↦ ((continuous_const.mul (hc_gx2 l)).add
      ((hcu1 l).mul (hc_gx1 l))).add ((hcu2 l).mul continuous_const)).mul continuous_const)
  have hquart_c : Continuous (fun y ↦ M_quart y a b) := by
    dsimp only [M_quart]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    exact ((continuous_taylorQuadPart ρ p).mul (continuous_ceSymmGrad hc_Jx2 a b)).add
      ((continuous_sum _ fun l _ ↦ (hcu2 l).mul (hc_gx2 l)).mul continuous_const)
  have heven_c : Continuous fun y ↦ α ^ 2 * M_quad y a b + α ^ 4 * M_quart y a b :=
    (hquad_c.const_smul (α ^ 2)).fun_add (hquart_c.const_smul (α ^ 4))
  have hQ : (tauHat * R * T / (2 : ℝ) ^ d) * ∫ y in unitCell d, M_quad y a b =
      ceT12QuadraticRemainder tauHat R T ρ u p a b := rfl
  have hQ4 : (tauHat * R * T / (2 : ℝ) ^ d) * ∫ y in unitCell d, M_quart y a b =
      ceT12QuarticRemainder tauHat R T ρ u p a b := rfl
  have hC0 : C₀ a b = (if a = b then timeDeriv ρ p else 0) +
      ρ p * (velJac u p a b + velJac u p b a) +
      (if a = b then spaceDiv (fun q ↦ ρ q • u q) p else 0) := by
    simp only [C₀, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply,
      smul_eq_mul]; split_ifs <;> ring
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [hcongr, unitCell_avg_poly_odd_cancel (C₀ a b) hodd_c heven_c hodd_M,
    integral_add ((integrableOn_unitCell_of_continuousOn hquad_c.continuousOn).const_mul (α ^ 2))
      ((integrableOn_unitCell_of_continuousOn hquart_c.continuousOn).const_mul (α ^ 4)),
    integral_const_mul, integral_const_mul, hC0, ← hQ, ← hQ4]
  have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  by_cases hab : a = b <;> simp only [hab, ↓reduceIte] <;> field_simp [h2d] <;> ring

/-- Closed homogenized Cauchy stress obtained by substituting `\eqref{ru2}` and `ε = √α` into
`ceTruncatedStressMatrix` (`lines 551–639`). -/
def ceClosedStress {d : ℕ} (R T tauHat alpha : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ceTruncatedStressMatrix R T (Real.sqrt alpha) tauHat alpha
    (fun q ↦ taylor2Density ρ alpha (q.1, q.2.1) q.2.2)
    (fun q ↦ taylor2Velocity u alpha (q.1, q.2.1) q.2.2) p

theorem ceClosedStress_def {d : ℕ} (R T tauHat alpha : ℝ)
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    ceClosedStress R T tauHat alpha ρ u p =
      ceTruncatedStressMatrix R T (Real.sqrt alpha) tauHat alpha
        (fun q ↦ taylor2Density ρ alpha (q.1, q.2.1) q.2.2)
        (fun q ↦ taylor2Velocity u alpha (q.1, q.2.1) q.2.2) p := rfl

/-- At `α = 0`, `ceClosedStress` reduces identically to the inviscid Euler stress
`-idealGasPressure R T (ρ p) • 1` (`line 639`). -/
theorem ceClosedStress_zero {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (tauHat : ℝ)
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    ceClosedStress R T tauHat 0 ρ u p = eulerStressTensor (idealGasPressure R T (ρ p)) := by
  ext a b; rw [ceClosedStress_def, ceTruncatedStressMatrix_apply, eulerStressTensor_apply]
  let dtρ := fun y ↦ deriv (fun s ↦ taylor2Density ρ 0 (s, p.2) y) p.1
  let dtu := fun y m ↦ deriv (fun s ↦ taylor2Velocity u 0 (s, p.2) y m) p.1
  let gxρ := fun y l ↦
    fderiv ℝ (fun z ↦ taylor2Density ρ 0 (p.1, z) y) p.2 (EuclideanSpace.single l 1)
  let gyρ := fun y l ↦
    fderiv ℝ (fun z ↦ taylor2Density ρ 0 (p.1, p.2) z) y (EuclideanSpace.single l 1)
  let Jx := fun y ↦ Matrix.of fun m l ↦
    fderiv ℝ (fun z ↦ taylor2Velocity u 0 (p.1, z) y m) p.2 (EuclideanSpace.single l 1)
  let Jy := fun y ↦ Matrix.of fun m l ↦
    fderiv ℝ (fun z ↦ taylor2Velocity u 0 (p.1, p.2) z m) y (EuclideanSpace.single l 1)
  have hcongr : ∫ y in unitCell d, (leadingStressTensor d R T (taylor2Density ρ 0 p y)
        (taylor2Velocity u 0 p y) a b + firstOrderStressTensor d R T (Real.sqrt 0) tauHat 0
        (taylor2Density ρ 0 p y) (taylor2Velocity u 0 p y) (dtρ y) (dtu y) (gxρ y) (gyρ y)
        (Jx y) (Jy y) a b) = ∫ _y in unitCell d, (ρ p * R * T) * (if a = b then 1 else 0) := by
    refine setIntegral_congr_fun (measurableSet_unitCell d) fun y _ ↦ ?_
    have hρ0 : taylor2Density ρ 0 p y = ρ p := by simp [taylor2Density_def]
    rw [Real.sqrt_zero, firstOrderStressTensor_def]; simp [hρ0, leadingStressTensor_eq hR hT]
  rw [hcongr, integral_unitCell_const, smul_eq_mul, idealGasPressure_def]
  have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte, mul_one]; field_simp [h2d]
  · simp [hab]

private lemma integrableOn_taylor2_micro {d : ℕ} (R T eps tauHat α : ℝ)
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : ContDiffAt ℝ 2 ρ p) (hu : ContDiffAt ℝ 2 u p)
    (hρ_ne : ∀ y ∈ unitCell d, taylor2Density ρ α p y ≠ 0) (a b : Fin d) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
      firstOrderStressTensorMicro d R T eps tauHat (taylor2Density ρ α p y)
        (taylor2Velocity u α p y)
        (fun l ↦ fderiv ℝ (fun z ↦ taylor2Density ρ α p z) y (EuclideanSpace.single l 1))
        (Matrix.of fun m l ↦ fderiv ℝ (fun z ↦ taylor2Velocity u α p z m) y
          (EuclideanSpace.single l 1)) a b) (unitCell d) volume := by
  have hρ_c := continuous_taylor2Field ρ α p
  have hρ_sp := hρ.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hdiv_c : ∀ l : Fin d, ContinuousOn
      (fun y ↦ taylor2Velocity u α p y l / taylor2Density ρ α p y) (unitCell d) := fun l ↦
    ContinuousOn.div ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) l).continuous.comp
      (continuous_taylor2Field u α p)).continuousOn hρ_c.continuousOn hρ_ne
  have hgY_c : ∀ l : Fin d, Continuous fun y ↦
      fderiv ℝ (fun z ↦ taylor2Density ρ α p z) y (EuclideanSpace.single l 1) := fun l ↦ by
    simp_rw [taylor2Density_spaceY_eq hρ_sp α]
    exact continuous_const.mul (continuous_const.add (continuous_const.mul
      (continuous_taylorLinPart (spacePartial l ρ) p)))
  have hJu_c : ∀ m l : Fin d, Continuous fun y ↦
      fderiv ℝ (fun z ↦ taylor2Velocity u α p z m) y (EuclideanSpace.single l 1) := fun m l ↦ by
    simp_rw [taylor2Velocity_spaceY_eq hu α]
    exact continuous_const.mul (continuous_const.add (continuous_const.mul
      (continuous_taylorLinPart (spacePartial l (fun q ↦ u q m)) p)))
  refine integrableOn_unitCell_of_continuousOn ?_
  simp only [firstOrderStressTensorMicro_def, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Matrix.trace, Matrix.diag,
    smul_eq_mul]
  exact (continuousOn_const.mul hρ_c.continuousOn).neg.mul (((hJu_c a b).continuousOn.add
    (hJu_c b a).continuousOn).add (((continuousOn_sum _ fun m _ ↦ (hJu_c m m).continuousOn).add
      (continuousOn_sum _ fun l _ ↦ (hdiv_c l).mul (hgY_c l).continuousOn)).mul
      continuousOn_const))

private lemma integrableOn_taylor2_macro {d : ℕ} (R T eps tauHat α : ℝ)
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : ContDiffAt ℝ 3 ρ p) (hu : ContDiffAt ℝ 3 u p)
    (hρ_ne : ∀ y ∈ unitCell d, taylor2Density ρ α p y ≠ 0) (a b : Fin d) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
      firstOrderStressTensorMacro d R T eps tauHat α (taylor2Density ρ α p y)
        (taylor2Velocity u α p y) (deriv (fun s ↦ taylor2Density ρ α (s, p.2) y) p.1)
        (fun l ↦ fderiv ℝ (fun z ↦ taylor2Density ρ α (p.1, z) y) p.2 (EuclideanSpace.single l 1))
        (Matrix.of fun m l ↦ fderiv ℝ (fun z ↦ taylor2Velocity u α (p.1, z) y m) p.2
          (EuclideanSpace.single l 1)) a b) (unitCell d) volume := by
  have hρ_c := continuous_taylor2Field ρ α p
  have hdiv_c : ∀ l : Fin d, ContinuousOn
      (fun y ↦ taylor2Velocity u α p y l / taylor2Density ρ α p y) (unitCell d) := fun l ↦
    ContinuousOn.div ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) l).continuous.comp
      (continuous_taylor2Field u α p)).continuousOn hρ_c.continuousOn hρ_ne
  have hdt_c : Continuous fun y ↦ deriv (fun s ↦ taylor2Density ρ α (s, p.2) y) p.1 := by
    simp_rw [taylor2Density_time_eq hρ α]
    exact (continuous_const.add (continuous_const.mul (continuous_taylorLinSum _))).add
      (continuous_const.mul (continuous_const.mul (continuous_taylorQuadSum _)))
  have hgx_c : ∀ l : Fin d, Continuous fun y ↦
      fderiv ℝ (fun z ↦ taylor2Density ρ α (p.1, z) y) p.2 (EuclideanSpace.single l 1) :=
    fun l ↦ by
      simp_rw [taylor2Density_spaceX_eq hρ α]
      exact (continuous_const.add (continuous_const.mul (continuous_taylorLinSum _))).add
        (continuous_const.mul (continuous_const.mul (continuous_taylorQuadSum _)))
  have hJx_c : ∀ m l : Fin d, Continuous fun y ↦
      fderiv ℝ (fun z ↦ taylor2Velocity u α (p.1, z) y m) p.2 (EuclideanSpace.single l 1) :=
    fun m l ↦ by
      simp_rw [taylor2Velocity_spaceX_eq hu α]
      exact (continuous_const.add (continuous_const.mul (continuous_taylorLinSum _))).add
        (continuous_const.mul (continuous_const.mul (continuous_taylorQuadSum _)))
  refine integrableOn_unitCell_of_continuousOn ?_
  simp only [firstOrderStressTensorMacro_def, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Matrix.trace, Matrix.diag,
    smul_eq_mul]
  exact continuousOn_const.neg.mul (((continuousOn_const.mul hdt_c.continuousOn).mul
    continuousOn_const).add ((continuousOn_const.mul hρ_c.continuousOn).mul
      (((hJx_c a b).continuousOn.add (hJx_c b a).continuousOn).add
        (((continuousOn_sum _ fun m _ ↦ (hJx_c m m).continuousOn).add
          (continuousOn_sum _ fun l _ ↦ (hdiv_c l).mul (hgx_c l).continuousOn)).mul
          continuousOn_const))))

/-- Exact `HM2` closure identity (`\eqref{HM2_vector_form}`, `lines 625–639`). -/
theorem ceClosedStress_eq_hm2_add_remainder {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (tauHat : ℝ) {α : ℝ} (hα : 0 ≤ α) {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : ContDiffAt ℝ 3 ρ p) (hu : ContDiffAt ℝ 3 u p)
    (hρ_ne : ∀ y ∈ unitCell d, taylor2Density ρ α p y ≠ 0) (hmass : hm2MassResidual ρ u p = 0) :
    ceClosedStress R T tauHat α ρ u p =
      cauchyTotalStress (idealGasPressure R T (ρ p))
        (hmmViscousStress (hmmTau α tauHat) R T ρ u p) -
        ((α ^ 2 / 6) * R * T * spaceLaplacian ρ p) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (Real.sqrt α * α ^ 3) •
          (ceT11QuadraticRemainder tauHat R T ρ u p + ceT12QuadraticRemainder tauHat R T ρ u p) +
        (Real.sqrt α * α ^ 5) • ceT12QuarticRemainder tauHat R T ρ u p := by
  have hT0 := neg_unitCell_avg_T0_eq hR hT ρ u α p
  have hT11 := neg_unitCell_avg_T11_eq R T (Real.sqrt α) tauHat α
    (hρ.of_le (by norm_num)) (hu.of_le (by norm_num)) hρ_ne
  have hT12 := neg_unitCell_avg_T12_eq R T (Real.sqrt α) tauHat α hρ hu hρ_ne
  have hsqrt_mul : Real.sqrt α * α = α ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, mul_comm, show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_one_add' hα (by norm_num)]
  ext a b
  let ρt := taylor2Density ρ α p; let ut := taylor2Velocity u α p
  let dtρt := fun y ↦ deriv (fun s ↦ taylor2Density ρ α (s, p.2) y) p.1
  let dtut := fun y m ↦ deriv (fun s ↦ taylor2Velocity u α (s, p.2) y m) p.1
  let gxρt := fun y l ↦
    fderiv ℝ (fun z ↦ taylor2Density ρ α (p.1, z) y) p.2 (EuclideanSpace.single l 1)
  let gyρt := fun y l ↦ fderiv ℝ (fun z ↦ taylor2Density ρ α p z) y (EuclideanSpace.single l 1)
  let Jxt := fun y ↦ Matrix.of fun m l ↦
    fderiv ℝ (fun z ↦ taylor2Velocity u α (p.1, z) y m) p.2 (EuclideanSpace.single l 1)
  let Jyt := fun y ↦ Matrix.of fun m l ↦
    fderiv ℝ (fun z ↦ taylor2Velocity u α p z m) y (EuclideanSpace.single l 1)
  have hcT0 : IntegrableOn (fun y ↦ leadingStressTensor d R T (ρt y) (ut y) a b)
      (unitCell d) volume := integrableOn_unitCell_of_continuousOn (by
    simp_rw [leadingStressTensor_eq hR hT]
    exact ((((continuous_taylor2Field ρ α p).mul continuous_const).mul continuous_const).mul
      continuous_const).continuousOn)
  have hcT11 := integrableOn_taylor2_micro R T (Real.sqrt α) tauHat α
    (hρ.of_le (by norm_num)) (hu.of_le (by norm_num)) hρ_ne a b
  have hcT12 := integrableOn_taylor2_macro R T (Real.sqrt α) tauHat α hρ hu hρ_ne a b
  have hsplit : ∫ y in unitCell d, (leadingStressTensor d R T (ρt y) (ut y) a b +
        firstOrderStressTensor d R T (Real.sqrt α) tauHat α (ρt y) (ut y) (dtρt y) (dtut y)
          (gxρt y) (gyρt y) (Jxt y) (Jyt y) a b) =
      (∫ y in unitCell d, leadingStressTensor d R T (ρt y) (ut y) a b) +
        ((∫ y in unitCell d, firstOrderStressTensorMicro d R T (Real.sqrt α) tauHat (ρt y) (ut y)
            (gyρt y) (Jyt y) a b) +
          (∫ y in unitCell d, firstOrderStressTensorMacro d R T (Real.sqrt α) tauHat α (ρt y) (ut y)
            (dtρt y) (gxρt y) (Jxt y) a b)) := by
    rw [← integral_add hcT11 hcT12, ← integral_add hcT0 (hcT11.fun_add hcT12)]
    refine setIntegral_congr_fun (measurableSet_unitCell d) fun y hy ↦ ?_
    have hM := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a b)
      (firstOrderStressTensor_matrix_eq hR hT (hρ_ne y hy) (Real.sqrt α) tauHat α (ut y)
        (dtρt y) (dtut y) (gxρt y) (gyρt y) (Jxt y) (Jyt y))
    simp only [Matrix.of_apply, Matrix.add_apply] at hM; rw [hM]
  have hT0_ab := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a b) hT0
  have hT11_ab := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a b) hT11
  have hT12_ab := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a b) hT12
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.one_apply, smul_eq_mul] at hT0_ab hT11_ab hT12_ab
  rw [ceClosedStress_def, ceTruncatedStressMatrix_apply, hsplit, mul_add, mul_add, hT0_ab, hT11_ab,
    hT12_ab]
  have hdt_cancel : timeDeriv ρ p = -spaceDiv (fun q ↦ ρ q • u q) p := by
    rw [hm2MassResidual_def] at hmass; linarith
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    cauchyTotalStress_apply, idealGasPressure_def, hmmViscousStress_apply, hmmTau_def,
    velJac_apply, hdt_cancel]
  rw [← hsqrt_mul]; split_ifs <;> ring

private lemma eventually_taylor2Density_ne_zero {d : ℕ}
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (hρ0 : ρ p ≠ 0) : ∀ᶠ α in 𝓝[>] 0, ∀ y ∈ unitCell d, taylor2Density ρ α p y ≠ 0 := by
  let B₁ : ℝ := ∑ i : Fin d, |spacePartial i ρ p|
  let B₂ : ℝ := (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, |spacePartial i (spacePartial j ρ) p|
  have hlim : Tendsto (fun α : ℝ ↦ |α| * B₁ + α ^ 2 * B₂) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun α : ℝ ↦ |α| * B₁ + α ^ 2 * B₂ := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [hlim.eventually (gt_mem_nhds (abs_pos.mpr hρ0))] with α hα y hy
  have hbound : |taylor2Density ρ α p y - ρ p| ≤ |α| * B₁ + α ^ 2 * B₂ := by
    rw [taylor2Density_def]
    have hdiff : ρ p + α * ∑ i, y i * spacePartial i ρ p +
        α ^ 2 / 2 * ∑ i, ∑ j, y i * y j * spacePartial i (spacePartial j ρ) p - ρ p =
        α * ∑ i, y i * spacePartial i ρ p + α ^ 2 * ((1 / 2 : ℝ) * ∑ i, ∑ j,
          y i * y j * spacePartial i (spacePartial j ρ) p) := by ring
    rw [hdiff]; have hy1 : ∀ i : Fin d, |y i| ≤ 1 := fun i ↦ abs_le.mpr (mem_unitCell_iff.mp hy i)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)) (abs_nonneg α)
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hy1 i)
    · rw [abs_mul, abs_sq]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ ?_))) (by norm_num)
      rw [abs_mul, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
        (by simpa using mul_le_mul (hy1 i) (hy1 j) (abs_nonneg _) zero_le_one)
  intro hzero; rw [hzero, zero_sub, abs_neg] at hbound; linarith

/-- Convergence of the scaled Chapman–Enskog remainder `(ceClosedStress - hm2Stress) / α^(3/2) → 0`
as `α → 0⁺` (`lines 625–639`). -/
theorem tendsto_ceClosedStress_sub_hm2Stress_div_rpow {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (tauHat : ℝ) {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : ContDiffAt ℝ 3 ρ p) (hu : ContDiffAt ℝ 3 u p)
    (hρ0 : ρ p ≠ 0) (hmass : hm2MassResidual ρ u p = 0) (a b : Fin d) :
    Tendsto (fun α : ℝ ↦ (ceClosedStress R T tauHat α ρ u p a b -
        cauchyTotalStress (idealGasPressure R T (ρ p))
          (hmmViscousStress (hmmTau α tauHat) R T ρ u p) a b) / α ^ (3 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  let L₀ : ℝ := -((1 / 6 : ℝ) * R * T * spaceLaplacian ρ p) * (if a = b then 1 else 0)
  let Q₁ : ℝ := ceT11QuadraticRemainder tauHat R T ρ u p a b +
    ceT12QuadraticRemainder tauHat R T ρ u p a b
  let Q₂ : ℝ := ceT12QuarticRemainder tauHat R T ρ u p a b
  have hev : ∀ᶠ α in 𝓝[>] 0, (ceClosedStress R T tauHat α ρ u p a b -
      cauchyTotalStress (idealGasPressure R T (ρ p))
        (hmmViscousStress (hmmTau α tauHat) R T ρ u p) a b) / α ^ (3 / 2 : ℝ) =
      α ^ (1 / 2 : ℝ) * L₀ + α ^ 2 * Q₁ + α ^ 4 * Q₂ := by
    filter_upwards [eventually_taylor2Density_ne_zero ρ p hρ0, self_mem_nhdsWithin] with α hne hα
    have hα_pos : 0 < α := hα
    have hce := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a b)
      (ceClosedStress_eq_hm2_add_remainder hR hT tauHat hα_pos.le hρ hu hne hmass)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hce
    have hsub : ceClosedStress R T tauHat α ρ u p a b -
        cauchyTotalStress (idealGasPressure R T (ρ p))
          (hmmViscousStress (hmmTau α tauHat) R T ρ u p) a b =
        α ^ 2 * L₀ + (Real.sqrt α * α ^ 3) * Q₁ + (Real.sqrt α * α ^ 5) * Q₂ := by
      rw [hce]; simp only [L₀, Q₁, Q₂]; ring
    have hne0 : α ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
    have hr1 : α ^ 2 / α ^ (3 / 2 : ℝ) = α ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast α 2, show ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) + (3 / 2 : ℝ) by norm_num,
        Real.rpow_add hα_pos]; field_simp [hne0]
    have hr2 : Real.sqrt α * α ^ 3 / α ^ (3 / 2 : ℝ) = α ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast α 3, ← Real.rpow_natCast α 2,
        ← Real.rpow_add hα_pos, show (1 / 2 : ℝ) + ((3 : ℕ) : ℝ) =
          ((2 : ℕ) : ℝ) + (3 / 2 : ℝ) by norm_num, Real.rpow_add hα_pos]; field_simp [hne0]
    have hr3 : Real.sqrt α * α ^ 5 / α ^ (3 / 2 : ℝ) = α ^ 4 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast α 5, ← Real.rpow_natCast α 4,
        ← Real.rpow_add hα_pos, show (1 / 2 : ℝ) + ((5 : ℕ) : ℝ) =
          ((4 : ℕ) : ℝ) + (3 / 2 : ℝ) by norm_num, Real.rpow_add hα_pos]; field_simp [hne0]
    rw [hsub, add_div, add_div,
      show α ^ 2 * L₀ / α ^ (3 / 2 : ℝ) = (α ^ 2 / α ^ (3 / 2 : ℝ)) * L₀ by ring,
      show (Real.sqrt α * α ^ 3) * Q₁ / α ^ (3 / 2 : ℝ) =
        (Real.sqrt α * α ^ 3 / α ^ (3 / 2 : ℝ)) * Q₁ by ring,
      show (Real.sqrt α * α ^ 5) * Q₂ / α ^ (3 / 2 : ℝ) =
        (Real.sqrt α * α ^ 5 / α ^ (3 / 2 : ℝ)) * Q₂ by ring, hr1, hr2, hr3]
  have ht1 : Tendsto (fun α : ℝ ↦ α ^ (1 / 2 : ℝ) * L₀) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun α : ℝ ↦ α ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        ((Real.continuous_rpow_const (q := (1 / 2 : ℝ)) (by norm_num)).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h0.mul tendsto_const_nhds
  have ht2 : Tendsto (fun α : ℝ ↦ α ^ 2 * Q₁) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun α : ℝ ↦ α ^ 2 * Q₁ := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht3 : Tendsto (fun α : ℝ ↦ α ^ 4 * Q₂) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun α : ℝ ↦ α ^ 4 * Q₂ := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using ((ht1.add ht2).add ht3).congr' (hev.mono fun _ h ↦ h.symm)

/-- Euler limit (`line 639`): as `α → 0⁺`, `ceClosedStress` converges entrywise to the inviscid
Euler stress `eulerStressTensor (idealGasPressure R T (ρ p))`. -/
theorem tendsto_ceClosedStress_euler {d : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (tauHat : ℝ)
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : ContDiffAt ℝ 3 ρ p) (hu : ContDiffAt ℝ 3 u p)
    (hρ0 : ρ p ≠ 0) (hmass : hm2MassResidual ρ u p = 0) (a b : Fin d) :
    Tendsto (fun α : ℝ ↦ ceClosedStress R T tauHat α ρ u p a b) (𝓝[>] 0)
      (𝓝 (eulerStressTensor (idealGasPressure R T (ρ p)) a b)) := by
  have hrem := tendsto_ceClosedStress_sub_hm2Stress_div_rpow hR hT tauHat hρ hu hρ0 hmass a b
  have hrpow : Tendsto (fun α : ℝ ↦ α ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using
      ((Real.continuous_rpow_const (q := (3 / 2 : ℝ)) (by norm_num)).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hdiff : Tendsto (fun α : ℝ ↦ ceClosedStress R T tauHat α ρ u p a b -
      cauchyTotalStress (idealGasPressure R T (ρ p))
        (hmmViscousStress (hmmTau α tauHat) R T ρ u p) a b) (𝓝[>] 0) (𝓝 0) := by
    have hmul := hrem.mul hrpow; simp only [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hα _).ne'
  have hhm : Tendsto (fun α : ℝ ↦ cauchyTotalStress (idealGasPressure R T (ρ p))
      (hmmViscousStress (hmmTau α tauHat) R T ρ u p) a b)
      (𝓝[>] 0) (𝓝 (eulerStressTensor (idealGasPressure R T (ρ p)) a b)) := by
    simp only [cauchyTotalStress_apply, hmmViscousStress_apply, hmmTau_def, eulerStressTensor_apply]
    have hzero : Tendsto (fun α : ℝ ↦ (α ^ (3 / 2 : ℝ) * tauHat * R * T) *
        (2 * ρ p * (spacePartial b (fun q ↦ u q a) p + spacePartial a (fun q ↦ u q b) p) +
          if a = b then spaceDiv (fun q ↦ ρ q • u q) p else 0)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((hrpow.mul tendsto_const_nhds).mul tendsto_const_nhds).mul
        tendsto_const_nhds).mul tendsto_const_nhds
    simpa using tendsto_const_nhds.add hzero
  simpa using hdiff.add hhm

end HomogenizationAndHM2Closure

/-! ### 3. Non-Vacuous `d = 2` `C^∞` Witness -/
section Witness

/-- Jointly non-vacuous `C^∞` witness in `d = 2` with nonzero `spaceLaplacian ρ`, nonzero
`hmmViscousStress`, satisfied continuity `hm2MassResidual ρ u p = 0`, quadratic leading stress
`\eqref{P_0_quadratic}`, and the exact `HM2` closure identity (`lines 569–639`). -/
theorem witness_chapmanEnskog_dim2 (α : ℝ) (hα : 0 < α) :
    let ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
      4 + q.2 0 ^ 2 + q.2 1 ^ 2 - 2 * q.1 * (q.2 0 ^ 2 - q.2 1 ^ 2)
    let u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q ↦
      WithLp.toLp 2 ![q.2 0, -q.2 1]
    let p : ℝ × EuclideanSpace ℝ (Fin 2) := (0, WithLp.toLp 2 ![1, 0])
    ContDiff ℝ ⊤ ρ ∧ ContDiff ℝ ⊤ u ∧ spaceLaplacian ρ p = 4 ∧ hm2MassResidual ρ u p = 0 ∧
      hmmViscousStress (hmmTau α 1) 1 1 ρ u p 0 0 = 22 * α ^ (3 / 2 : ℝ) ∧
      -(1 / (2 : ℝ) ^ 2) • Matrix.of (fun a b ↦ ∫ y in unitCell 2,
          leadingStressTensor 2 1 1 (taylor2Density ρ α p y) (taylor2Velocity u α p y) a b) =
        -((5 + (2 : ℝ) * α ^ 2 / 3) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ceClosedStress 1 1 1 α ρ u p =
        cauchyTotalStress (idealGasPressure 1 1 (ρ p))
          (hmmViscousStress (hmmTau α 1) 1 1 ρ u p) -
          ((α ^ 2 / 6) * 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Real.sqrt α * α ^ 3) •
            (ceT11QuadraticRemainder 1 1 1 ρ u p + ceT12QuadraticRemainder 1 1 1 ρ u p) +
          (Real.sqrt α * α ^ 5) • ceT12QuarticRemainder 1 1 1 ρ u p := by
  intro ρ u p
  have hc0 : ContDiff ℝ ⊤ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 0) :=
    (contDiff_piLp_apply (𝕜 := ℝ) (n := ⊤) 2 (i := (0 : Fin 2))).comp contDiff_snd
  have hc1 : ContDiff ℝ ⊤ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 1) :=
    (contDiff_piLp_apply (𝕜 := ℝ) (n := ⊤) 2 (i := (1 : Fin 2))).comp contDiff_snd
  have hρ_cd : ContDiff ℝ ⊤ ρ := by
    have h1 : ContDiff ℝ ⊤ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        4 + q.2 0 ^ 2 + q.2 1 ^ 2 - 2 * q.1 * (q.2 0 ^ 2 - q.2 1 ^ 2)) := by fun_prop
    exact h1
  have hu_cd : ContDiff ℝ ⊤ u := (contDiff_piLp 2).2 fun i ↦ by
    match i with | 0 => simpa [u] using hc0 | 1 => simpa [u] using hc1.neg
  have hρ_grad : ∀ (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (j : Fin 2),
      spacePartial j ρ (t, z) = if j = 0 then (2 - 4 * t) * z 0 else (2 + 4 * t) * z 1 := by
    intro t z j
    have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ρ (t, w))
        (((2 - 4 * t) * z 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
          ((2 + 4 * t) * z 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) z := by
      have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 0
      have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 1
      refine (((((hasFDerivAt_const 4 z).add (hp0.pow 2)).add (hp1.pow 2)).sub
        (((hp0.pow 2).sub (hp1.pow 2)).const_mul (2 * t)))).congr_fderiv ?_
      ext v
      simp only [add_apply, sub_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, zero_add]
      ring
    rw [spacePartial_def, h0.fderiv]
    match j with | 0 => simp [PiLp.proj_apply] | 1 => simp [PiLp.proj_apply]
  have hρ_hess : ∀ j : Fin 2, spacePartial j (spacePartial j ρ) p = 2 := fun j ↦ by
    have hev : (fun z : EuclideanSpace ℝ (Fin 2) ↦ spacePartial j ρ (0, z)) = fun z ↦ 2 * z j :=
      funext fun z ↦ by rw [hρ_grad 0 z j]; match j with | 0 => simp | 1 => simp
    rw [spacePartial_def, hev, ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p.2 j).const_mul 2).fderiv]
    simp [PiLp.proj_apply]
  have hlap : spaceLaplacian ρ p = 4 := by
    rw [spaceLaplacian_def, Fin.sum_univ_two, hρ_hess 0, hρ_hess 1]; norm_num
  have hdt : timeDeriv ρ p = -2 := by
    have heq : (fun s : ℝ ↦ ρ (s, p.2)) = fun s ↦ 5 - 2 * s := funext fun s ↦ by
      dsimp only [ρ, p]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [timeDeriv_def, heq]; dsimp only [p]
    have hd : HasDerivAt (fun s : ℝ ↦ 5 - 2 * s) (-2) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) 5).fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    exact hd.deriv
  have hu_sp : ∀ i j : Fin 2, spacePartial j (fun q ↦ u q i) p =
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := fun i j ↦ by
    match i with
    | 0 =>
      rw [spacePartial_def, (by simpa [u] using PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p.2 0 :
        HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ u (0, w) 0) _ p.2).fderiv]
      match j with | 0 => simp [PiLp.proj_apply] | 1 => simp [PiLp.proj_apply]
    | 1 =>
      rw [spacePartial_def, (by simpa [u] using (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p.2 1).fun_neg :
        HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ u (0, w) 1) _ p.2).fderiv]
      match j with | 0 => simp [PiLp.proj_apply] | 1 => simp [PiLp.proj_apply]
  have hg0 : spacePartial 0 ρ p = 2 := by rw [hρ_grad 0 p.2 0]; simp [p]
  have hg1 : spacePartial 1 ρ p = 0 := by rw [hρ_grad 0 p.2 1]; simp [p]
  have hdiv_ru : spaceDiv (fun q ↦ ρ q • u q) p = 2 := by
    rw [spaceDiv_smul (hρ_cd.differentiable (by simp) p) (hu_cd.differentiable (by simp) p),
      spaceDiv_def, Fin.sum_univ_two, hu_sp 0 0, hu_sp 1 1]
    simp only [PiLp.inner_apply, spaceGrad_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, hg0, hg1]
    simp [ρ, u, p]
  have hmass : hm2MassResidual ρ u p = 0 := by rw [hm2MassResidual_def, hdt, hdiv_ru]; norm_num
  have hρp : ρ p = 5 := by
    dsimp only [ρ, p]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hvisc : hmmViscousStress (hmmTau α 1) 1 1 ρ u p 0 0 = 22 * α ^ (3 / 2 : ℝ) := by
    rw [hmmViscousStress_apply, hmmTau_def, hu_sp 0 0, hdiv_ru, hρp]
    simp only [and_self, ↓reduceIte, mul_one]
    ring
  have hP0 : -(1 / (2 : ℝ) ^ 2) • Matrix.of (fun a b ↦ ∫ y in unitCell 2,
      leadingStressTensor 2 1 1 (taylor2Density ρ α p y) (taylor2Velocity u α p y) a b) =
      -((5 + (2 : ℝ) * α ^ 2 / 3) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [neg_unitCell_avg_T0_eq (d := 2) zero_lt_one zero_lt_one ρ u α p, hρp, hlap]; congr 1; ring
  have hρ_ne : ∀ y ∈ unitCell 2, taylor2Density ρ α p y ≠ 0 := fun y _ ↦ by
    have hmixed : ∀ i j : Fin 2, i ≠ j → spacePartial i (spacePartial j ρ) p = 0 := by
      intro i j hij; match i, j with
      | 0, 1 =>
        rw [spacePartial_def, show (fun z ↦ spacePartial 1 ρ (0, z)) = fun z ↦ 2 * z 1 from
            funext fun z ↦ by rw [hρ_grad 0 z 1]; simp,
          ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p.2 1).const_mul 2).fderiv]; simp [PiLp.proj_apply]
      | 1, 0 =>
        rw [spacePartial_def, show (fun z ↦ spacePartial 0 ρ (0, z)) = fun z ↦ 2 * z 0 from
            funext fun z ↦ by rw [hρ_grad 0 z 0]; simp,
          ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p.2 0).const_mul 2).fderiv]; simp [PiLp.proj_apply]
      | 0, 0 => exact False.elim (hij rfl) | 1, 1 => exact False.elim (hij rfl)
    have hval : taylor2Density ρ α p y = 4 + (1 + α * y 0) ^ 2 + (α * y 1) ^ 2 := by
      rw [taylor2Density_def, hρp, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two, hg0, hg1, hρ_hess 0, hρ_hess 1, hmixed 0 1 (by decide),
        hmixed 1 0 (by decide)]; ring
    rw [hval]; positivity
  have hcl := ceClosedStress_eq_hm2_add_remainder (d := 2) zero_lt_one zero_lt_one (1 : ℝ)
    hα.le (hρ_cd.contDiffAt.of_le (by simp)) (hu_cd.contDiffAt.of_le (by simp)) hρ_ne hmass
  rw [hlap] at hcl; simp only [mul_one] at hcl
  exact ⟨hρ_cd, hu_cd, hlap, hmass, hvisc, hP0, hcl⟩

end Witness
end Papers.arxiv_2202_00327

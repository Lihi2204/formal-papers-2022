module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darryl D. Holm, Ruiao Hu, Oliver D. Street,
   "Coupling of waves to sea surface currents via horizontal density gradients",
   arXiv:2202.04446 (v1), https://arxiv.org/abs/2202.04446, DOI:
   https://doi.org/10.1007/978-3-031-18988-3_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04446.ThermalPVHamiltonian
public import Papers.arxiv_2202_04446.KelvinNoether

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Box Integration by Parts, Block-Diagonal Poisson Matrix, and Printed TPV Hamiltonian

Formalizes the spatial integration-by-parts identities on $[0, 1]^2$, the block-diagonal
matrix equivalence `\eqref{FS-diag-brkt-tau-B}`, and the exact first variation of the printed
Hamiltonian `\eqref{QPV-sys-erg}` from Section 2.3 (, lines 613–664) of
Holm–Hu–Street (`arXiv:2202.04446v1`). See `Papers.arxiv_2202_04446.HamiltonianEnergy` for the
counterexample and repaired Legendre-transform Hamiltonian, and
`Papers.arxiv_2202_04446.CasimirInvariants` for Theorem 4.

## Main declarations

* `boxIntegral`, `IsZonalPeriodic`, `IsMeridionalPeriodic`, `IsBiperiodic`,
  `VanishesOnChannelWalls`, `ConstOnChannelWalls`, `boxIntegral_pointwiseDiv_eq_zero`,
  `boxIntegral_divRhoGrad_mul`, `boxIntegral_neg_divRhoGrad_mul_self`,
  `boxIntegral_jacobian2D_eq_zero`, `boxIntegral_mul_jacobian2D_eq_cyclic`,
  `boxIntegral_mul_jacobian2D_eq_neg_swap`, `boxIntegral_mul_jacobian2D_eq`.
* `tpvPoissonOpPaper`, `tpvPoissonOpRepaired`, `tpvPaperRhsColumn`,
  `jacobian2D_waveTpv_evolution`, `tpv_matrix_eq_iff_tpvSystem`.
* `printedTpvHamiltonian`, `printedTpvHamiltonian_neg_kinetic_energy`,
  `printedTpvHamiltonian_firstVariation`.

## Source correspondence

* Section 2.3 (, lines 613–664) of `main.tex`
  (`arXiv:2202.04446v1`).

## Formalization Notes

* In `\eqref{QPV-sys-erg}` (`main.tex` lines 653–655), the stream-function term has `+ (1 / 2)`
  in front of `(Q - J(σ² w̃, ζ)) (div ρ ∇)⁻¹ (Q - J(σ² w̃, ζ))`, yielding negative fluid
  kinetic energy `-(1 / 2) ∫ ρ |∇ψ|²` (`printedTpvHamiltonian_neg_kinetic_energy`) and failing
  three of four variational derivatives in `\eqref{FS-diag-brkt-tau-B}`
  (`printedTpvHamiltonian_firstVariation`). See `HamiltonianEnergy` for the formal counterexample
  and the `-1 / 2` Legendre-transform repair.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04446

open ContinuousAlternatingMap MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Gradient InnerProductSpace Interval Topology

/-! ### Section 1: Spatial Integration, Boundary Conditions, and Integration by Parts -/

/-- Planar box integral $\int_0^1 \int_0^1 f(x, y)\,dy\,dx$ on $[0, 1]^2$. -/
def boxIntegral (f : PlanarVec → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (WithLp.toLp 2 ![x, y])

lemma boxIntegral_def (f : PlanarVec → ℝ) :
    boxIntegral f = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (WithLp.toLp 2 ![x, y]) := (rfl)

@[simp, grind =] lemma boxIntegral_apply (f : PlanarVec → ℝ) :
    boxIntegral f = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (WithLp.toLp 2 ![x, y]) := (rfl)

/-- $1$-periodicity in the zonal coordinate $x$ across $x = 0$ and $x = 1$. -/
def IsZonalPeriodic (f : PlanarVec → ℝ) : Prop :=
  ∀ y : ℝ, f (WithLp.toLp 2 ![1, y]) = f (WithLp.toLp 2 ![0, y])

theorem isZonalPeriodic_iff {f : PlanarVec → ℝ} :
    IsZonalPeriodic f ↔ ∀ y : ℝ, f (WithLp.toLp 2 ![1, y]) = f (WithLp.toLp 2 ![0, y]) :=
  Iff.rfl

/-- $1$-periodicity in the meridional coordinate $y$ across $y = 0$ and $y = 1$. -/
def IsMeridionalPeriodic (f : PlanarVec → ℝ) : Prop :=
  ∀ x : ℝ, f (WithLp.toLp 2 ![x, 1]) = f (WithLp.toLp 2 ![x, 0])

theorem isMeridionalPeriodic_iff {f : PlanarVec → ℝ} :
    IsMeridionalPeriodic f ↔ ∀ x : ℝ, f (WithLp.toLp 2 ![x, 1]) = f (WithLp.toLp 2 ![x, 0]) :=
  Iff.rfl

/-- Biperiodicity on the $[0, 1]^2$ boundary: both zonal and meridional $1$-periodicity. -/
def IsBiperiodic (f : PlanarVec → ℝ) : Prop :=
  IsZonalPeriodic f ∧ IsMeridionalPeriodic f

theorem isBiperiodic_iff {f : PlanarVec → ℝ} :
    IsBiperiodic f ↔ IsZonalPeriodic f ∧ IsMeridionalPeriodic f := Iff.rfl

/-- Homogeneous Dirichlet channel boundary condition $\psi(x, 0) = \psi(x, 1) = 0$. -/
def VanishesOnChannelWalls (ψ : PlanarVec → ℝ) : Prop :=
  ∀ x : ℝ, ψ (WithLp.toLp 2 ![x, 0]) = 0 ∧ ψ (WithLp.toLp 2 ![x, 1]) = 0

theorem vanishesOnChannelWalls_iff {ψ : PlanarVec → ℝ} :
    VanishesOnChannelWalls ψ ↔
      ∀ x : ℝ, ψ (WithLp.toLp 2 ![x, 0]) = 0 ∧ ψ (WithLp.toLp 2 ![x, 1]) = 0 := Iff.rfl

/-- Constant-buoyancy channel wall condition along $y = 0$ and $y = 1$. -/
def ConstOnChannelWalls (ρ : PlanarVec → ℝ) : Prop :=
  (∀ x : ℝ, ρ (WithLp.toLp 2 ![x, 0]) = ρ (WithLp.toLp 2 ![0, 0])) ∧
    (∀ x : ℝ, ρ (WithLp.toLp 2 ![x, 1]) = ρ (WithLp.toLp 2 ![0, 1]))

theorem constOnChannelWalls_iff {ρ : PlanarVec → ℝ} :
    ConstOnChannelWalls ρ ↔
      (∀ x : ℝ, ρ (WithLp.toLp 2 ![x, 0]) = ρ (WithLp.toLp 2 ![0, 0])) ∧
        (∀ x : ℝ, ρ (WithLp.toLp 2 ![x, 1]) = ρ (WithLp.toLp 2 ![0, 1])) := Iff.rfl

private def boxPt : ℝ × ℝ →L[ℝ] PlanarVec :=
  { toFun := fun q ↦ WithLp.toLp 2 ![q.1, q.2]
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    cont := by fun_prop }

private lemma boxPt_apply (x y : ℝ) : boxPt (x, y) = WithLp.toLp 2 ![x, y] := rfl

private lemma boxPt_one_zero : boxPt (1, 0) = planarBasis 0 := by
  ext i; fin_cases i <;> simp [boxPt, planarBasis_def]

private lemma boxPt_zero_one : boxPt (0, 1) = planarBasis 1 := by
  ext i; fin_cases i <;> simp [boxPt, planarBasis_def]

lemma boxIntegral_congr {f g : PlanarVec → ℝ} (h : ∀ r, f r = g r) :
    boxIntegral f = boxIntegral g := by simp only [boxIntegral_apply, h]

lemma boxIntegral_neg (f : PlanarVec → ℝ) :
    boxIntegral (fun r ↦ -f r) = -boxIntegral f := by
  simp only [boxIntegral_apply, intervalIntegral.integral_neg]

lemma boxIntegral_const_mul (c : ℝ) (f : PlanarVec → ℝ) :
    boxIntegral (fun r ↦ c * f r) = c * boxIntegral f := by
  simp only [boxIntegral_apply, intervalIntegral.integral_const_mul]

private lemma continuous_boxSlice {f : PlanarVec → ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ ∫ y in (0 : ℝ)..1, f (boxPt (x, y))) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun x y ↦ f (boxPt (x, y)))
    (show Continuous (Function.uncurry fun x y ↦ f (boxPt (x, y))) from
      hf.comp boxPt.continuous) 0 1

private lemma integrable_boxY {f : PlanarVec → ℝ} (hf : Continuous f) (x : ℝ) :
    IntervalIntegrable (fun y ↦ f (boxPt (x, y))) volume 0 1 :=
  (hf.comp (boxPt.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1

lemma boxIntegral_add {f g : PlanarVec → ℝ} (hf : Continuous f) (hg : Continuous g) :
    boxIntegral (fun r ↦ f r + g r) = boxIntegral f + boxIntegral g := by
  simp only [boxIntegral_apply]
  change ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (boxPt (x, y)) + g (boxPt (x, y)) =
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (boxPt (x, y))) +
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g (boxPt (x, y))
  have hsum : (fun x ↦ ∫ y in (0 : ℝ)..1, f (boxPt (x, y)) + g (boxPt (x, y))) = fun x ↦
      (∫ y in (0 : ℝ)..1, f (boxPt (x, y))) + ∫ y in (0 : ℝ)..1, g (boxPt (x, y)) :=
    funext fun x ↦ intervalIntegral.integral_add (integrable_boxY hf x) (integrable_boxY hg x)
  rw [hsum, intervalIntegral.integral_add ((continuous_boxSlice hf).intervalIntegrable 0 1)
    ((continuous_boxSlice hg).intervalIntegrable 0 1)]

lemma boxIntegral_sub {f g : PlanarVec → ℝ} (hf : Continuous f) (hg : Continuous g) :
    boxIntegral (fun r ↦ f r - g r) = boxIntegral f - boxIntegral g := by
  simpa [sub_eq_add_neg, boxIntegral_neg] using boxIntegral_add hf (Continuous.neg hg)

lemma boxIntegral_nonneg {f : PlanarVec → ℝ}
    (hnonneg : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f (WithLp.toLp 2 ![x, y])) :
    0 ≤ boxIntegral f := by
  rw [boxIntegral_apply]
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
    intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ hnonneg x hx y hy

lemma boxIntegral_pos_of_nonneg_of_pos {f : PlanarVec → ℝ} (hf : Continuous f)
    (hnonneg : ∀ r : PlanarVec, 0 ≤ f r) {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hy₀ : y₀ ∈ Icc (0 : ℝ) 1) (hpos : 0 < f (WithLp.toLp 2 ![x₀, y₀])) :
    0 < boxIntegral f := by
  have hH_pos : 0 < ∫ y in (0 : ℝ)..1, f (boxPt (x₀, y)) := intervalIntegral.integral_pos
    zero_lt_one (hf.comp (boxPt.continuous.comp (continuous_const.prodMk
      continuous_id))).continuousOn (fun y _ ↦ hnonneg _) ⟨y₀, hy₀, hpos⟩
  rw [boxIntegral_apply]
  exact intervalIntegral.integral_pos zero_lt_one (continuous_boxSlice hf).continuousOn
    (fun x _ ↦ intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ hnonneg _) ⟨x₀, hx₀, hH_pos⟩

lemma boxIntegral_hasDerivAt {F : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ : ℝ}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ univ)) :
    HasDerivAt (fun t ↦ boxIntegral (F t)) (boxIntegral (partialTime F t₀)) t₀ := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht₀)
  let δ : ℝ := r₀ / 2
  have hδ_pos : 0 < δ := half_pos hr₀_pos
  have hclosed : Metric.closedBall t₀ δ ⊆ I :=
    fun s hs ↦ hr₀_sub (Metric.closedBall_subset_ball (half_lt_self hr₀_pos) hs)
  let G : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ F p.1 (boxPt p.2)
  let G' : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ partialTime F p.1 (boxPt p.2)
  have hU : IsOpen (I ×ˢ (univ : Set PlanarVec)) := hI.prod isOpen_univ
  have hpt : ∀ s ∈ I, ∀ r : PlanarVec, HasDerivAt (fun u ↦ F u r) (partialTime F s r) s ∧
      partialTime F s r = fderiv ℝ (Function.uncurry F) (s, r) (1, 0) := fun s hs r ↦ by
    have hd := (hF.contDiffAt (hU.mem_nhds (x := (s, r)) ⟨hs, mem_univ r⟩)).differentiableAt
      one_ne_zero
    have h1 := hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s r))
    have heq : partialTime F s r = fderiv ℝ (Function.uncurry F) (s, r) (1, 0) := by
      rw [partialTime_apply]; exact h1.deriv
    exact ⟨heq ▸ h1, heq⟩
  let c10 : ℝ × PlanarVec := (1, 0)
  have hfd_cont : ContinuousOn (fun p : ℝ × PlanarVec ↦ fderiv ℝ (Function.uncurry F) p c10)
      (I ×ˢ univ) := (hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hG'_comp : ContinuousOn
      (fun p : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (Function.uncurry F) (p.1, boxPt p.2) c10)
      (I ×ˢ (univ : Set (ℝ × ℝ))) :=
    hfd_cont.comp (continuous_fst.prodMk (boxPt.continuous.comp continuous_snd)).continuousOn
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hG'_cont : ContinuousOn G' (I ×ˢ (univ : Set (ℝ × ℝ))) :=
    hG'_comp.congr fun p hp ↦ (hpt p.1 hp.1 (boxPt p.2)).2
  let K : Set (ℝ × (ℝ × ℝ)) := Metric.closedBall t₀ δ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ δ).prod
    (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
      (hG'_cont.mono fun p hp ↦ ⟨hclosed hp.1, mem_univ _⟩)
  let H : ℝ → ℝ → ℝ := fun s x ↦ ∫ y in (0 : ℝ)..1, G (s, (x, y))
  let H' : ℝ → ℝ → ℝ := fun s x ↦ ∫ y in (0 : ℝ)..1, G' (s, (x, y))
  have hF_cont : ∀ s ∈ I, Continuous (F s) := fun s hs ↦ continuous_iff_continuousAt.mpr fun r ↦
    (hF.contDiffAt (hU.mem_nhds (x := (s, r)) ⟨hs, mem_univ r⟩)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  have hG'_slice : Continuous (partialTime F t₀) := by
    rw [show partialTime F t₀ = fun r ↦ fderiv ℝ (Function.uncurry F) (t₀, r) c10 from
      funext fun r ↦ (hpt t₀ ht₀ r).2]
    exact continuousOn_univ.mp (hfd_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun r _ ↦ ⟨ht₀, mem_univ r⟩)
  have hG's : ∀ s ∈ Metric.ball t₀ δ, ∀ x : ℝ, ContinuousOn (fun y ↦ G' (s, (x, y))) (Icc 0 1) :=
    fun s hs x ↦ hG'_cont.comp (continuous_const.prodMk (continuous_const.prodMk
      continuous_id)).continuousOn fun y _ ↦ ⟨hclosed (Metric.ball_subset_closedBall hs),
        mem_univ _⟩
  have huIoc : ∀ {y : ℝ}, y ∈ Ι (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 := fun hy ↦ by
    simpa only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using Set.uIoc_subset_uIcc hy
  have hH_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Metric.ball t₀ δ,
      HasDerivAt (fun u ↦ H u x) (H' s x) s := fun x hx s hs ↦ by
    obtain ⟨δs, hδs_pos, hδs_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hs)
    have hsub : Metric.ball s δs ⊆ Metric.closedBall t₀ δ :=
      fun u hu ↦ Metric.ball_subset_closedBall (hδs_sub hu)
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun u y ↦ G (u, (x, y))) (F' := fun u y ↦ G' (u, (x, y))) (bound := fun _ ↦ C)
      (Metric.ball_mem_nhds s hδs_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [Metric.ball_mem_nhds s hδs_pos] with u hu
      exact ((hF_cont u (hclosed (hsub hu))).comp
        (boxPt.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · exact integrable_boxY (hF_cont s (hclosed (Metric.ball_subset_closedBall hs))) x
    · exact ((hG's s hs x).mono fun _ hy ↦ huIoc hy).aestronglyMeasurable measurableSet_uIoc
    · exact Filter.Eventually.of_forall fun y hy u hu ↦ hC (u, (x, y)) ⟨hsub hu, ⟨hx, huIoc hy⟩⟩
    · exact Filter.Eventually.of_forall fun y _ u hu ↦
        (hpt u (hclosed (hsub hu)) (boxPt (x, y))).1
  have hH'_bound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Metric.ball t₀ δ, ‖H' s x‖ ≤ C :=
    fun x hx s hs ↦ (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <| by
      have hi : IntervalIntegrable (fun y ↦ ‖G' (s, (x, y))‖) volume 0 1 :=
        ((hG's s hs x).norm.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      simpa using intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
        fun y hy ↦ hC (s, (x, y)) ⟨Metric.ball_subset_closedBall hs, ⟨hx, hy⟩⟩
  have houter := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (F := H) (F' := H') (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds t₀ hδ_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · dsimp only [H, H', G, G'] at houter; simpa only [boxIntegral_apply, boxPt_apply] using houter
  · filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos] with s hs
    exact (continuous_boxSlice
      (hF_cont s (hclosed (Metric.ball_subset_closedBall hs)))).aestronglyMeasurable
  · exact (continuous_boxSlice (hF_cont t₀ ht₀)).intervalIntegrable 0 1
  · exact (continuous_boxSlice hG'_slice).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x hx s hs ↦ hH'_bound x (huIoc hx) s hs
  · exact Filter.Eventually.of_forall fun x hx s hs ↦ hH_deriv x (huIoc hx) s hs

/-- Planar divergence theorem on $[0, 1]^2$: for any $C^1$ vector field $F$ whose normal flux
matches on $x = 0, 1$ and $y = 0, 1$, the box integral of $\nabla \cdot F$ vanishes. -/
theorem boxIntegral_pointwiseDiv_eq_zero {F : PlanarVec → PlanarVec} (hF : ContDiff ℝ 1 F)
    (hx_per : ∀ y : ℝ, F (WithLp.toLp 2 ![1, y]) 0 = F (WithLp.toLp 2 ![0, y]) 0)
    (hy_per : ∀ x : ℝ, F (WithLp.toLp 2 ![x, 1]) 1 = F (WithLp.toLp 2 ![x, 0]) 1) :
    boxIntegral (pointwiseDiv F) = 0 := by
  let p0 : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let f : ℝ × ℝ → ℝ := fun q ↦ F (boxPt q) 0
  let g : ℝ × ℝ → ℝ := fun q ↦ F (boxPt q) 1
  have hf_cd : ContDiff ℝ 1 f := p0.contDiff.comp (hF.comp boxPt.contDiff)
  have hg_cd : ContDiff ℝ 1 g := p1.contDiff.comp (hF.comp boxPt.contDiff)
  have hdivF : ∀ q : ℝ × ℝ, fderiv ℝ f q (1, 0) + fderiv ℝ g q (0, 1) =
      pointwiseDiv F (boxPt q) := fun q ↦ by
    have hdf := (p0.hasFDerivAt.comp (boxPt q)
      (hF.differentiable one_ne_zero (boxPt q)).hasFDerivAt).comp q boxPt.hasFDerivAt
    have hdg := (p1.hasFDerivAt.comp (boxPt q)
      (hF.differentiable one_ne_zero (boxPt q)).hasFDerivAt).comp q boxPt.hasFDerivAt
    rw [show f = (p0 ∘ F) ∘ boxPt from rfl, show g = (p1 ∘ F) ∘ boxPt from rfl,
      hdf.fderiv, hdg.fderiv, pointwiseDiv_euclideanFinTwo_eq]
    simp only [ContinuousLinearMap.comp_apply, boxPt_one_zero, boxPt_zero_one, p0, p1,
      EuclideanSpace.proj, PiLp.proj_apply, planarBasis_def]
  have hi : IntegrableOn (fun q ↦ fderiv ℝ f q (1, 0) + fderiv ℝ g q (0, 1))
      (uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1) :=
    (((hf_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hg_cd.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have hdiv_thm := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g) 0 0 1 1
    hf_cd.continuous.continuousOn hg_cd.continuous.continuousOn
    (fun q _ ↦ (hf_cd.differentiable one_ne_zero q).hasFDerivAt)
    (fun q _ ↦ (hg_cd.differentiable one_ne_zero q).hasFDerivAt) hi
  have hbdry_0 : (∫ y in (0 : ℝ)..1, f (1, y)) - ∫ y in (0 : ℝ)..1, f (0, y) = 0 := by
    have heq : ∀ y : ℝ, f (1, y) = f (0, y) := hx_per; simp_rw [heq, sub_self]
  have hbdry_1 : (∫ x in (0 : ℝ)..1, g (x, 1)) - ∫ x in (0 : ℝ)..1, g (x, 0) = 0 := by
    have heq : ∀ x : ℝ, g (x, 1) = g (x, 0) := hy_per; simp_rw [heq, sub_self]
  rw [boxIntegral_apply]
  change (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pointwiseDiv F (boxPt (x, y))) = 0
  simp_rw [← hdivF, hdiv_thm, hbdry_1, zero_add, hbdry_0]

private lemma pointwiseDiv_smul_hc {φ : PlanarVec → ℝ} {u : PlanarVec → PlanarVec} {r : PlanarVec}
    (hφ : DifferentiableAt ℝ φ r) (hu : DifferentiableAt ℝ u r) :
    pointwiseDiv (fun y ↦ φ y • u y) r = ⟪gradient φ r, u r⟫_ℝ + φ r * pointwiseDiv u r := by
  rw [pointwiseDiv_euclideanFinTwo_eq, pointwiseDiv_euclideanFinTwo_eq,
    (hφ.hasFDerivAt.fun_smul hu.hasFDerivAt).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_planarVec_eq, gradient_coord, partialSpace_def,
    planarBasis_def]; ring

private lemma partialSpace_boxLine_y {f : PlanarVec → ℝ} (hf : ContDiff ℝ 1 f) (x₀ y : ℝ) :
    HasDerivAt (fun s ↦ f (WithLp.toLp 2 ![x₀, s]))
      (partialSpace 1 f (WithLp.toLp 2 ![x₀, y])) y := by
  have heq : (fun s : ℝ ↦ WithLp.toLp 2 ![x₀, s]) = fun s ↦ boxPt (x₀, 0) + s • planarBasis 1 :=
    funext fun s ↦ planarVec_ext (by simp [boxPt, planarBasis_def])
      (by simp [boxPt, planarBasis_def])
  have hl : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![x₀, s]) (planarBasis 1) y := by
    rw [heq]; simpa using ((hasDerivAt_id y).smul_const (planarBasis 1)).const_add (boxPt (x₀, 0))
  have hd := (hf.differentiable one_ne_zero (WithLp.toLp 2 ![x₀, y])).hasFDerivAt.comp_hasDerivAt
    y hl
  rw [partialSpace_def]; exact hd

private lemma partialSpace_boxLine_x {f : PlanarVec → ℝ} (hf : ContDiff ℝ 1 f) (x y₀ : ℝ) :
    HasDerivAt (fun s ↦ f (WithLp.toLp 2 ![s, y₀]))
      (partialSpace 0 f (WithLp.toLp 2 ![x, y₀])) x := by
  have heq : (fun s : ℝ ↦ WithLp.toLp 2 ![s, y₀]) = fun s ↦ boxPt (0, y₀) + s • planarBasis 0 :=
    funext fun s ↦ planarVec_ext (by simp [boxPt, planarBasis_def])
      (by simp [boxPt, planarBasis_def])
  have hl : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![s, y₀]) (planarBasis 0) x := by
    rw [heq]; simpa using ((hasDerivAt_id x).smul_const (planarBasis 0)).const_add (boxPt (0, y₀))
  have hd := (hf.differentiable one_ne_zero (WithLp.toLp 2 ![x, y₀])).hasFDerivAt.comp_hasDerivAt
    x hl
  rw [partialSpace_def]; exact hd

lemma isZonalPeriodic_partialSpace_one {f : PlanarVec → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_z : IsZonalPeriodic f) : IsZonalPeriodic (partialSpace 1 f) := fun y ↦ by
  rw [← (partialSpace_boxLine_y hf 1 y).deriv, ← (partialSpace_boxLine_y hf 0 y).deriv,
    show (fun s ↦ f (WithLp.toLp 2 ![1, s])) = fun s ↦ f (WithLp.toLp 2 ![0, s]) from funext hf_z]

lemma isMeridionalPeriodic_partialSpace_zero {f : PlanarVec → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_m : IsMeridionalPeriodic f) : IsMeridionalPeriodic (partialSpace 0 f) := fun x ↦ by
  rw [← (partialSpace_boxLine_x hf x 1).deriv, ← (partialSpace_boxLine_x hf x 0).deriv,
    show (fun s ↦ f (WithLp.toLp 2 ![s, 1])) = fun s ↦ f (WithLp.toLp 2 ![s, 0]) from funext hf_m]

lemma vanishesOnChannelWalls_partialSpace_zero_of_const {f : PlanarVec → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_c : ConstOnChannelWalls f) :
    VanishesOnChannelWalls (partialSpace 0 f) := fun x ↦ by
  rw [← (partialSpace_boxLine_x hf x 0).deriv, ← (partialSpace_boxLine_x hf x 1).deriv,
    show (fun s ↦ f (WithLp.toLp 2 ![s, 0])) = fun _ ↦ f (WithLp.toLp 2 ![0, 0]) from
      funext hf_c.1,
    show (fun s ↦ f (WithLp.toLp 2 ![s, 1])) = fun _ ↦ f (WithLp.toLp 2 ![0, 1]) from
      funext hf_c.2, deriv_const, deriv_const]
  exact ⟨rfl, rfl⟩

lemma constOnChannelWalls_of_vanishes {f : PlanarVec → ℝ}
    (hf : VanishesOnChannelWalls f) : ConstOnChannelWalls f :=
  ⟨fun x ↦ by rw [(hf x).1, (hf 0).1], fun x ↦ by rw [(hf x).2, (hf 0).2]⟩

lemma isZonalPeriodic_partialTime {f : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ : ℝ}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hz : ∀ s ∈ I, IsZonalPeriodic (f s)) :
    IsZonalPeriodic (partialTime f t₀) := fun y ↦ by
  have hev : (fun s ↦ f s (WithLp.toLp 2 ![1, y])) =ᶠ[𝓝 t₀]
      fun s ↦ f s (WithLp.toLp 2 ![0, y]) :=
    Filter.eventually_of_mem (hI.mem_nhds ht₀) fun s hs ↦ hz s hs y
  simp only [partialTime_apply, hev.deriv_eq]

lemma isMeridionalPeriodic_partialTime {f : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ : ℝ}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hm : ∀ s ∈ I, IsMeridionalPeriodic (f s)) :
    IsMeridionalPeriodic (partialTime f t₀) := fun x ↦ by
  have hev : (fun s ↦ f s (WithLp.toLp 2 ![x, 1])) =ᶠ[𝓝 t₀]
      fun s ↦ f s (WithLp.toLp 2 ![x, 0]) :=
    Filter.eventually_of_mem (hI.mem_nhds ht₀) fun s hs ↦ hm s hs x
  simp only [partialTime_apply, hev.deriv_eq]

lemma isZonalPeriodic_partialSpace_zero_partialTime {f : ℝ → PlanarVec → ℝ}
    {I : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (I ×ˢ univ))
    (hz : ∀ s ∈ I, IsZonalPeriodic (partialSpace 0 (f s))) :
    IsZonalPeriodic (partialSpace 0 (partialTime f t₀)) := fun y ↦ by
  have hU : IsOpen (I ×ˢ (univ : Set PlanarVec)) := hI.prod isOpen_univ
  rw [← (partialTime_partialSpace_eq (r := WithLp.toLp 2 ![1, y]) 0
      (hf.contDiffAt (hU.mem_nhds ⟨ht₀, mem_univ _⟩))).2,
    ← (partialTime_partialSpace_eq (r := WithLp.toLp 2 ![0, y]) 0
      (hf.contDiffAt (hU.mem_nhds ⟨ht₀, mem_univ _⟩))).2]
  exact isZonalPeriodic_partialTime hI ht₀ hz y

lemma isMeridionalPeriodic_partialSpace_one_partialTime {f : ℝ → PlanarVec → ℝ}
    {I : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (I ×ˢ univ))
    (hm : ∀ s ∈ I, IsMeridionalPeriodic (partialSpace 1 (f s))) :
    IsMeridionalPeriodic (partialSpace 1 (partialTime f t₀)) := fun x ↦ by
  have hU : IsOpen (I ×ˢ (univ : Set PlanarVec)) := hI.prod isOpen_univ
  rw [← (partialTime_partialSpace_eq (r := WithLp.toLp 2 ![x, 1]) 1
      (hf.contDiffAt (hU.mem_nhds ⟨ht₀, mem_univ _⟩))).2,
    ← (partialTime_partialSpace_eq (r := WithLp.toLp 2 ![x, 0]) 1
      (hf.contDiffAt (hU.mem_nhds ⟨ht₀, mem_univ _⟩))).2]
  exact isMeridionalPeriodic_partialTime hI ht₀ hm x

lemma contDiffOn_spatial_fderiv_hc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → PlanarVec → G} {I : Set ℝ} {m : WithTop ℕ∞} (hI : IsOpen I)
    (hF : ContDiffOn ℝ (m + 1) (Function.uncurry F) (I ×ˢ univ)) :
    ContDiffOn ℝ m (fun q : ℝ × PlanarVec ↦ fderiv ℝ (F q.1) q.2) (I ×ˢ univ) := by
  let Φ : PlanarVec × ℝ → G := fun p ↦ F p.2 p.1
  have hΦ : ContDiffOn ℝ (m + 1) Φ (univ ×ˢ I) := by
    rw [show Φ = Function.uncurry F ∘ ContinuousLinearEquiv.prodComm ℝ PlanarVec ℝ from rfl]
    exact hF.comp (ContinuousLinearEquiv.prodComm ℝ PlanarVec ℝ).contDiff.contDiffOn
      fun _ hp ↦ ⟨hp.2, mem_univ _⟩
  exact (hΦ.fderiv_partial_of_isOpen (isOpen_univ.prod hI)).comp
    (ContinuousLinearEquiv.prodComm ℝ ℝ PlanarVec).contDiff.contDiffOn
    fun q hq ↦ ⟨mem_univ _, hq.1⟩

lemma contDiffOn_partialSpace_hc {f : ℝ → PlanarVec → ℝ} {I : Set ℝ} {m : WithTop ℕ∞}
    (hI : IsOpen I) (hf : ContDiffOn ℝ (m + 1) (Function.uncurry f) (I ×ˢ univ)) (i : Fin 2) :
    ContDiffOn ℝ m (Function.uncurry (fun s y ↦ partialSpace i (f s) y)) (I ×ˢ univ) := by
  rw [show Function.uncurry (fun s y ↦ partialSpace i (f s) y) =
      fun q : ℝ × PlanarVec ↦ fderiv ℝ (f q.1) q.2 (planarBasis i) from
    funext fun q ↦ partialSpace_def i (f q.1) q.2]
  exact (ContinuousLinearMap.apply ℝ ℝ (planarBasis i)).contDiff.comp_contDiffOn
    (contDiffOn_spatial_fderiv_hc hI hf)

lemma contDiffOn_gradient_hc {f : ℝ → PlanarVec → ℝ} {I : Set ℝ} {m : WithTop ℕ∞}
    (hI : IsOpen I) (hf : ContDiffOn ℝ (m + 1) (Function.uncurry f) (I ×ˢ univ)) :
    ContDiffOn ℝ m (Function.uncurry (fun s y ↦ gradient (f s) y)) (I ×ˢ univ) :=
  (InnerProductSpace.toDual ℝ PlanarVec).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_spatial_fderiv_hc hI hf)

lemma contDiffOn_jacobian2D_hc {f g : ℝ → PlanarVec → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (I ×ˢ univ))
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (I ×ˢ univ)) :
    ContDiffOn ℝ 1 (Function.uncurry (fun s y ↦ jacobian2D (f s) (g s) y)) (I ×ˢ univ) := by
  rw [show Function.uncurry (fun s y ↦ jacobian2D (f s) (g s) y) = fun q : ℝ × PlanarVec ↦
      partialSpace 0 (f q.1) q.2 * partialSpace 1 (g q.1) q.2 -
        partialSpace 1 (f q.1) q.2 * partialSpace 0 (g q.1) q.2 from
    funext fun q ↦ jacobian2D_eq_partials (f q.1) (g q.1) q.2]
  exact ((contDiffOn_partialSpace_hc hI (m := 1) hf 0).mul
      (contDiffOn_partialSpace_hc hI (m := 1) hg 1)).sub
    ((contDiffOn_partialSpace_hc hI (m := 1) hf 1).mul
      (contDiffOn_partialSpace_hc hI (m := 1) hg 0))

lemma contDiffOn_divRhoGrad_hc {ρ ψ : ℝ → PlanarVec → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hρ : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hψ : ContDiffOn ℝ 3 (Function.uncurry ψ) (I ×ˢ univ)) :
    ContDiffOn ℝ 1 (Function.uncurry (fun s y ↦ divRhoGrad (ρ s) (ψ s) y)) (I ×ˢ univ) := by
  let F : ℝ → PlanarVec → PlanarVec := fun s y ↦ ρ s y • gradient (ψ s) y
  have hF_cd : ContDiffOn ℝ 2 (Function.uncurry F) (I ×ˢ univ) :=
    hρ.smul (contDiffOn_gradient_hc hI (m := 2) hψ)
  have hfd := contDiffOn_spatial_fderiv_hc hI (m := 1) hF_cd
  rw [show Function.uncurry (fun s y ↦ divRhoGrad (ρ s) (ψ s) y) = fun q : ℝ × PlanarVec ↦
      fderiv ℝ (F q.1) q.2 (planarBasis 0) 0 + fderiv ℝ (F q.1) q.2 (planarBasis 1) 1 from
    funext fun q ↦ by
      simp only [Function.uncurry, divRhoGrad_apply, pointwiseDiv_euclideanFinTwo_eq,
        planarBasis_def, F] ]
  let e (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ PlanarVec (planarBasis i))
  exact ((e 0).contDiff.comp_contDiffOn hfd).add ((e 1).contDiff.comp_contDiffOn hfd)

lemma contDiff_slice_hc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → PlanarVec → G} {I : Set ℝ} {t₀ : ℝ} {m : ℕ} (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hF : ContDiffOn ℝ (m : WithTop ℕ∞) (Function.uncurry F) (I ×ˢ univ)) :
    ContDiff ℝ m (F t₀) :=
  contDiff_iff_contDiffAt.mpr fun r ↦ contDiffAt_slice
    (hF.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ r⟩))

lemma hasDerivAt_timeSlice_hc {F : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ : ℝ}
    {r : PlanarVec} (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ univ)) :
    HasDerivAt (fun s ↦ F s r) (partialTime F t₀ r) t₀ := by
  have hU : IsOpen (I ×ˢ (univ : Set PlanarVec)) := hI.prod isOpen_univ
  have hd := (hF.contDiffAt (hU.mem_nhds (x := (t₀, r)) ⟨ht₀, mem_univ r⟩)).differentiableAt
    one_ne_zero
  have h1 := hd.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ r))
  change HasDerivAt (fun s ↦ F s r) _ t₀ at h1; rwa [partialTime_apply, h1.deriv]

lemma differentiableAt_spaceSlice_hc {F : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ : ℝ}
    {r : PlanarVec} (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ univ)) :
    DifferentiableAt ℝ (F t₀) r :=
  ((contDiff_slice_hc (m := 1) hI ht₀ hF).differentiable one_ne_zero) r

lemma contDiff_partialTime_hc {F : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ : ℝ} {m : ℕ}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hF : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry F) (I ×ˢ univ)) :
    ContDiff ℝ m (partialTime F t₀) :=
  contDiff_iff_contDiffAt.mpr fun r ↦
    contDiffAt_partialTime (hF.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ r⟩))

lemma contDiff_partialSpace_hc {f : PlanarVec → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) (i : Fin 2) : ContDiff ℝ m (partialSpace i f) := by
  rw [show partialSpace i f = (ContinuousLinearMap.apply ℝ ℝ (planarBasis i)) ∘ fderiv ℝ f from
    funext fun r ↦ partialSpace_def i f r]
  exact (ContinuousLinearMap.apply ℝ ℝ (planarBasis i)).contDiff.comp
    (hf.fderiv_right (by exact_mod_cast le_rfl))

lemma continuous_partialSpace_hc {f : PlanarVec → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 2) :
    Continuous (partialSpace i f) := (contDiff_partialSpace_hc (m := 0) hf i).continuous

lemma continuous_jacobian2D_hc {f g : PlanarVec → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) : Continuous (jacobian2D f g) := by
  rw [show jacobian2D f g = fun r ↦
      partialSpace 0 f r * partialSpace 1 g r - partialSpace 1 f r * partialSpace 0 g r from
    funext fun r ↦ jacobian2D_eq_partials f g r]
  exact ((continuous_partialSpace_hc hf 0).mul (continuous_partialSpace_hc hg 1)).sub
    ((continuous_partialSpace_hc hf 1).mul (continuous_partialSpace_hc hg 0))

lemma continuous_divRhoGrad_hc {ρ ψ : PlanarVec → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hψ : ContDiff ℝ 2 ψ) : Continuous (divRhoGrad ρ ψ) := by
  rw [show divRhoGrad ρ ψ = fun r ↦ fderiv ℝ (fun y ↦ ρ y • gradient ψ y) r (planarBasis 0) 0 +
      fderiv ℝ (fun y ↦ ρ y • gradient ψ y) r (planarBasis 1) 1 from funext fun r ↦ by
    simp only [divRhoGrad_apply, pointwiseDiv_euclideanFinTwo_eq, planarBasis_def] ]
  have hfd := (hρ.smul (hψ.gradient_right le_rfl)).continuous_fderiv one_ne_zero
  let e (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ PlanarVec (planarBasis i))
  exact ((e 0).continuous.comp hfd).add ((e 1).continuous.comp hfd)

/-- Weighted elliptic integration by parts on $[0, 1]^2$:
$\int_{[0,1]^2} \nabla \cdot (\rho \nabla u)\, v\, d^2 r =
-\int_{[0,1]^2} \rho \langle \nabla u, \nabla v \rangle\, d^2 r$. -/
theorem boxIntegral_divRhoGrad_mul {ρ u v : PlanarVec → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hρ_z : IsZonalPeriodic ρ) (hu0_z : IsZonalPeriodic (partialSpace 0 u))
    (hv_z : IsZonalPeriodic v)
    (hbc : VanishesOnChannelWalls v ∨
      (IsMeridionalPeriodic ρ ∧ IsMeridionalPeriodic (partialSpace 1 u) ∧
        IsMeridionalPeriodic v)) :
    boxIntegral (fun r ↦ divRhoGrad ρ u r * v r) =
      -boxIntegral (fun r ↦ ρ r * ⟪gradient u r, gradient v r⟫_ℝ) := by
  let F : PlanarVec → PlanarVec := fun y ↦ v y • (ρ y • gradient u y)
  have hgrad_u : ContDiff ℝ 1 (gradient u) := hu.gradient_right le_rfl
  have hdiv_pt : ∀ r, pointwiseDiv F r = divRhoGrad ρ u r * v r +
      ρ r * ⟪gradient u r, gradient v r⟫_ℝ := fun r ↦ by
    have hd := pointwiseDiv_smul_hc (hv.differentiable one_ne_zero r)
      ((hρ.differentiable one_ne_zero r).fun_smul (hgrad_u.differentiable one_ne_zero r))
    change pointwiseDiv F r = _ at hd
    rw [hd, ← divRhoGrad_apply, inner_smul_right, real_inner_comm (gradient v r) (gradient u r)]
    ring
  have hx_per : ∀ y : ℝ, F (WithLp.toLp 2 ![1, y]) 0 = F (WithLp.toLp 2 ![0, y]) 0 := fun y ↦ by
    simp only [F, PiLp.smul_apply, smul_eq_mul, gradient_coord, hv_z y, hρ_z y, hu0_z y]
  have hy_per : ∀ x : ℝ, F (WithLp.toLp 2 ![x, 1]) 1 = F (WithLp.toLp 2 ![x, 0]) 1 := fun x ↦ by
    rcases hbc with hv_w | ⟨hρ_m, hu1_m, hv_m⟩
    · simp only [F, PiLp.smul_apply, smul_eq_mul, (hv_w x).1, (hv_w x).2, zero_mul]
    · simp only [F, PiLp.smul_apply, smul_eq_mul, gradient_coord, hρ_m x, hu1_m x, hv_m x]
  have hz := boxIntegral_pointwiseDiv_eq_zero (hv.fun_smul (hρ.fun_smul hgrad_u)) hx_per hy_per
  have hc1 : Continuous (fun r ↦ divRhoGrad ρ u r * v r) :=
    (continuous_divRhoGrad_hc hρ hu).mul hv.continuous
  have hc2 : Continuous (fun r ↦ ρ r * ⟪gradient u r, gradient v r⟫_ℝ) :=
    hρ.continuous.mul (hgrad_u.continuous.inner (hv.continuous_gradient one_ne_zero))
  rw [boxIntegral_congr hdiv_pt, boxIntegral_add hc1 hc2] at hz; linarith

/-- Energy-form specialization of `boxIntegral_divRhoGrad_mul` with $v = u$:
$-\int_{[0,1]^2} \nabla \cdot (\rho \nabla u)\, u\, d^2 r =
\int_{[0,1]^2} \rho |\nabla u|^2\, d^2 r$. -/
theorem boxIntegral_neg_divRhoGrad_mul_self {ρ u : PlanarVec → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hu : ContDiff ℝ 2 u) (hρ_z : IsZonalPeriodic ρ)
    (hu0_z : IsZonalPeriodic (partialSpace 0 u)) (hu_z : IsZonalPeriodic u)
    (hbc : VanishesOnChannelWalls u ∨
      (IsMeridionalPeriodic ρ ∧ IsMeridionalPeriodic (partialSpace 1 u) ∧
        IsMeridionalPeriodic u)) :
    -boxIntegral (fun r ↦ divRhoGrad ρ u r * u r) =
      boxIntegral (fun r ↦ ρ r * ‖gradient u r‖ ^ 2) := by
  have hibp := boxIntegral_divRhoGrad_mul hρ hu (hu.of_le one_le_two) hρ_z hu0_z hu_z hbc
  rw [show (fun r ↦ ρ r * ‖gradient u r‖ ^ 2) = fun r ↦ ρ r * ⟪gradient u r, gradient u r⟫_ℝ from
    funext fun r ↦ by rw [real_inner_self_eq_norm_sq], hibp, neg_neg]

/-- Vanishing of the box integral $\int_{[0,1]^2} J(f, g)\,d^2r$ under biperiodic or channel
boundary conditions. -/
theorem boxIntegral_jacobian2D_eq_zero {f g : PlanarVec → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_z : IsZonalPeriodic f) (hg_z : IsZonalPeriodic g)
    (hbc : VanishesOnChannelWalls f ∨ VanishesOnChannelWalls g ∨ ConstOnChannelWalls f ∨
      (IsMeridionalPeriodic f ∧ IsMeridionalPeriodic g) ∨
      (IsMeridionalPeriodic (partialSpace 0 f) ∧ IsMeridionalPeriodic g)) :
    boxIntegral (jacobian2D f g) = 0 := by
  let f0 := partialSpace 0 f; let f1 := partialSpace 1 f
  have hf0_cd := contDiff_partialSpace_hc (m := 1) hf 0
  have hf1_cd := contDiff_partialSpace_hc (m := 1) hf 1
  let F : PlanarVec → PlanarVec := fun r ↦ (-(g r * f1 r)) • planarBasis 0 +
    (g r * f0 r) • planarBasis 1
  have hF_cd : ContDiff ℝ 1 F :=
    ((hg.mul hf1_cd).neg.smul contDiff_const).add ((hg.mul hf0_cd).smul contDiff_const)
  have hdiv_pt : ∀ r : PlanarVec, pointwiseDiv F r = jacobian2D f g r := fun r ↦ by
    have hf_fd := (hf.fderiv_right le_rfl).differentiable one_ne_zero r
    have hsymm : partialSpace 0 f1 r = partialSpace 1 f0 r := by
      let e (i : Fin 2) := ContinuousLinearMap.apply ℝ ℝ (planarBasis i)
      have h (i j : Fin 2) : partialSpace i (partialSpace j f) r =
          fderiv ℝ (fderiv ℝ f) r (planarBasis i) (planarBasis j) := by
        have hc : partialSpace j f = e j ∘ fderiv ℝ f := funext fun y ↦ partialSpace_def j f y
        rw [partialSpace_def, hc, ((e j).hasFDerivAt.comp r hf_fd.hasFDerivAt).fderiv]; rfl
      rw [h 0 1, h 1 0]
      exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (planarBasis 0) (planarBasis 1)
    have hcoord (i : Fin 2) :
        fderiv ℝ F r (planarBasis i) i = fderiv ℝ (fun y ↦ F y i) r (planarBasis i) := by
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp r
        (hF_cd.differentiable one_ne_zero r).hasFDerivAt).fderiv
      change fderiv ℝ (fun y ↦ F y i) r = EuclideanSpace.proj (𝕜 := ℝ) i ∘L fderiv ℝ F r at hc
      rw [hc]; rfl
    have hg_d := hg.differentiable one_ne_zero r
    have h0_eq : (fun y ↦ F y 0) = fun y ↦ -(g y * f1 y) := funext fun y ↦ by simp [F]
    have h1_eq : (fun y ↦ F y 1) = fun y ↦ g y * f0 y := funext fun y ↦ by simp [F]
    have hfd0 : fderiv ℝ F r (planarBasis 0) 0 =
        -(partialSpace 0 g r * f1 r + g r * partialSpace 0 f1 r) := by
      rw [hcoord 0, h0_eq, partialSpace_def, fderiv_fun_neg, _root_.neg_apply,
        fderiv_fun_mul hg_d (hf1_cd.differentiable one_ne_zero r)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ← partialSpace_def]; ring
    have hfd1 : fderiv ℝ F r (planarBasis 1) 1 =
        partialSpace 1 g r * f0 r + g r * partialSpace 1 f0 r := by
      rw [hcoord 1, h1_eq, partialSpace_def,
        fderiv_fun_mul hg_d (hf0_cd.differentiable one_ne_zero r)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ← partialSpace_def]; ring
    rw [pointwiseDiv_euclideanFinTwo_eq, ← planarBasis_def, ← planarBasis_def, hfd0, hfd1, hsymm,
      jacobian2D_eq_partials]
    change -(partialSpace 0 g r * f1 r + g r * partialSpace 1 f0 r) +
        (partialSpace 1 g r * f0 r + g r * partialSpace 1 f0 r) =
      f0 r * partialSpace 1 g r - f1 r * partialSpace 0 g r; ring
  have hf1_z := isZonalPeriodic_partialSpace_one (hf.of_le one_le_two) hf_z
  have hx_per : ∀ y : ℝ, F (WithLp.toLp 2 ![1, y]) 0 = F (WithLp.toLp 2 ![0, y]) 0 := fun y ↦ by
    simp only [F, f1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarBasis_apply_same,
      planarBasis_apply_ne Fin.zero_ne_one.symm, mul_one, mul_zero, add_zero, hg_z y, hf1_z y]
  have hy_per : ∀ x : ℝ, F (WithLp.toLp 2 ![x, 1]) 1 = F (WithLp.toLp 2 ![x, 0]) 1 := fun x ↦ by
    simp only [F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarBasis_apply_same,
      planarBasis_apply_ne Fin.zero_ne_one, mul_one, mul_zero, zero_add]
    rcases hbc with hf_w | hg_w | hf_c | ⟨hf_m, hg_m⟩ | ⟨hf0_m, hg_m⟩
    · have hw := vanishesOnChannelWalls_partialSpace_zero_of_const (hf.of_le one_le_two)
        (constOnChannelWalls_of_vanishes hf_w) x
      simp only [f0, hw.1, hw.2, mul_zero]
    · simp only [(hg_w x).1, (hg_w x).2, zero_mul]
    · have hw := vanishesOnChannelWalls_partialSpace_zero_of_const (hf.of_le one_le_two) hf_c x
      simp only [f0, hw.1, hw.2, mul_zero]
    · simp only [f0, isMeridionalPeriodic_partialSpace_zero (hf.of_le one_le_two) hf_m x, hg_m x]
    · simp only [f0, hf0_m x, hg_m x]
  rw [← boxIntegral_congr hdiv_pt]; exact boxIntegral_pointwiseDiv_eq_zero hF_cd hx_per hy_per

private lemma boxIntegral_jacobian2D_eq_zero_swap {f g : PlanarVec → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (hf_z : IsZonalPeriodic f) (hg_z : IsZonalPeriodic g)
    (hbc : VanishesOnChannelWalls f ∨ VanishesOnChannelWalls g ∨ ConstOnChannelWalls g ∨
      (IsMeridionalPeriodic f ∧ IsMeridionalPeriodic g)) :
    boxIntegral (jacobian2D f g) = 0 := by
  have hsw : boxIntegral (jacobian2D f g) = -boxIntegral (jacobian2D g f) := by
    rw [← boxIntegral_neg]; exact boxIntegral_congr fun r ↦ jacobian2D_swap f g r
  have h0 : boxIntegral (jacobian2D g f) = 0 :=
    boxIntegral_jacobian2D_eq_zero hg hf hg_z hf_z
      (by rcases hbc with h | h | h | ⟨h1, h2⟩ <;> tauto)
  rw [hsw, h0, neg_zero]

/-- Integration-by-parts identity $\int_{[0,1]^2} \psi\, J(f, g)\,d^2r =
\int_{[0,1]^2} f\, J(g, \psi)\,d^2r$. -/
theorem boxIntegral_mul_jacobian2D_eq_cyclic {ψ f g : PlanarVec → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (hψ_z : IsZonalPeriodic ψ) (hf_z : IsZonalPeriodic f) (hg_z : IsZonalPeriodic g)
    (hbc : VanishesOnChannelWalls ψ ∨ VanishesOnChannelWalls f ∨ VanishesOnChannelWalls g ∨
      ConstOnChannelWalls g ∨
      (IsMeridionalPeriodic ψ ∧ IsMeridionalPeriodic f ∧ IsMeridionalPeriodic g)) :
    boxIntegral (fun r ↦ ψ r * jacobian2D f g r) =
      boxIntegral (fun r ↦ f r * jacobian2D g ψ r) := by
  have hpt : ∀ r : PlanarVec,
      ψ r * jacobian2D f g r - f r * jacobian2D g ψ r = jacobian2D (fun y ↦ ψ y * f y) g r :=
    fun r ↦ by
      rw [jacobian2D_mul_left (hψ.differentiable one_ne_zero r) (hf.differentiable one_ne_zero r),
        jacobian2D_swap ψ g r]; ring
  have h0 : boxIntegral (jacobian2D (fun y ↦ ψ y * f y) g) = 0 := by
    refine boxIntegral_jacobian2D_eq_zero_swap (hψ.mul hf) hg
      (fun y ↦ by simp [hψ_z y, hf_z y]) hg_z ?_
    rcases hbc with h | h | h | h | ⟨h1, h2, h3⟩
    · exact Or.inl fun x ↦ by simp [(h x).1, (h x).2]
    · exact Or.inl fun x ↦ by simp [(h x).1, (h x).2]
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨fun x ↦ by simp [h1 x, h2 x], h3⟩))
  have hc1 : Continuous (fun r ↦ ψ r * jacobian2D f g r) :=
    hψ.continuous.mul (continuous_jacobian2D_hc hf (hg.of_le one_le_two))
  have hc2 : Continuous (fun r ↦ f r * jacobian2D g ψ r) :=
    hf.continuous.mul (continuous_jacobian2D_hc (hg.of_le one_le_two) hψ)
  have hsub := boxIntegral_sub hc1 hc2; rw [boxIntegral_congr hpt, h0] at hsub; linarith

/-- Integration-by-parts identity $\int_{[0,1]^2} \psi\, J(f, g)\,d^2r =
-\int_{[0,1]^2} g\, J(f, \psi)\,d^2r$. -/
theorem boxIntegral_mul_jacobian2D_eq_neg_swap {ψ f g : PlanarVec → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hψ_z : IsZonalPeriodic ψ) (hf_z : IsZonalPeriodic f) (hg_z : IsZonalPeriodic g)
    (hbc : VanishesOnChannelWalls ψ ∨ VanishesOnChannelWalls g ∨ VanishesOnChannelWalls f ∨
      ConstOnChannelWalls f ∨
      (IsMeridionalPeriodic ψ ∧ IsMeridionalPeriodic f ∧ IsMeridionalPeriodic g)) :
    boxIntegral (fun r ↦ ψ r * jacobian2D f g r) =
      -boxIntegral (fun r ↦ g r * jacobian2D f ψ r) := by
  have hpt : ∀ r : PlanarVec,
      ψ r * jacobian2D f g r + g r * jacobian2D f ψ r = jacobian2D f (fun y ↦ ψ y * g y) r :=
    fun r ↦ by
      rw [jacobian2D_mul_right (hψ.differentiable one_ne_zero r) (hg.differentiable one_ne_zero r)]
  have h0 : boxIntegral (jacobian2D f (fun y ↦ ψ y * g y)) = 0 := by
    refine boxIntegral_jacobian2D_eq_zero hf (hψ.mul hg) hf_z
      (fun y ↦ by simp [hψ_z y, hg_z y]) ?_
    rcases hbc with h | h | h | h | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl fun x ↦ by simp [(h x).1, (h x).2])
    · exact Or.inr (Or.inl fun x ↦ by simp [(h x).1, (h x).2])
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, fun x ↦ by simp [h1 x, h3 x]⟩)))
  have hc1 : Continuous (fun r ↦ ψ r * jacobian2D f g r) :=
    hψ.continuous.mul (continuous_jacobian2D_hc (hf.of_le one_le_two) hg)
  have hc2 : Continuous (fun r ↦ g r * jacobian2D f ψ r) :=
    hg.continuous.mul (continuous_jacobian2D_hc (hf.of_le one_le_two) hψ)
  have hadd := boxIntegral_add hc1 hc2; rw [boxIntegral_congr hpt, h0] at hadd; linarith

/-- Combined cyclic and skew-symmetric integration-by-parts identities for `jacobian2D` on
$[0, 1]^2$. -/
theorem boxIntegral_mul_jacobian2D_eq {ψ f g : PlanarVec → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hψ_z : IsZonalPeriodic ψ) (hf_z : IsZonalPeriodic f) (hg_z : IsZonalPeriodic g)
    (hbc : VanishesOnChannelWalls ψ ∨ VanishesOnChannelWalls f ∨ VanishesOnChannelWalls g ∨
      (ConstOnChannelWalls f ∧ ConstOnChannelWalls g) ∨
      (IsMeridionalPeriodic ψ ∧ IsMeridionalPeriodic f ∧ IsMeridionalPeriodic g)) :
    boxIntegral (fun r ↦ ψ r * jacobian2D f g r) =
        boxIntegral (fun r ↦ f r * jacobian2D g ψ r) ∧
      boxIntegral (fun r ↦ ψ r * jacobian2D f g r) =
        -boxIntegral (fun r ↦ g r * jacobian2D f ψ r) :=
  ⟨boxIntegral_mul_jacobian2D_eq_cyclic hψ (hf.of_le one_le_two) hg hψ_z hf_z hg_z
      (by rcases hbc with h | h | h | ⟨_, h⟩ | h <;> tauto),
    boxIntegral_mul_jacobian2D_eq_neg_swap hψ hf (hg.of_le one_le_two) hψ_z hf_z hg_z
      (by rcases hbc with h | h | h | ⟨h, _⟩ | h <;> tauto)⟩

/-! ### Section 2: Block-Diagonal Poisson Matrix, Printed vs. Repaired Hamiltonian, Energy -/

/-- Block-diagonal Poisson operator printed in `\eqref{FS-diag-brkt-tau-B}` acting on a
variational derivative 4-tuple `(dQ, dρ, dM, dζ)` at state `(Q, ρ)`. -/
def tpvPoissonOpPaper (Q ρ dQ dρ dM dζ : PlanarVec → ℝ) (r : PlanarVec) : ℝ × ℝ × ℝ × ℝ :=
  (jacobian2D Q dQ r + jacobian2D ρ dρ r, jacobian2D ρ dQ r, -dζ r, dM r)

lemma tpvPoissonOpPaper_def (Q ρ dQ dρ dM dζ : PlanarVec → ℝ) :
    tpvPoissonOpPaper Q ρ dQ dρ dM dζ =
      fun r ↦ (jacobian2D Q dQ r + jacobian2D ρ dρ r, jacobian2D ρ dQ r, -dζ r, dM r) := (rfl)

@[simp, grind =] lemma tpvPoissonOpPaper_apply (Q ρ dQ dρ dM dζ : PlanarVec → ℝ)
    (r : PlanarVec) :
    tpvPoissonOpPaper Q ρ dQ dρ dM dζ r =
      (jacobian2D Q dQ r + jacobian2D ρ dρ r, jacobian2D ρ dQ r, -dζ r, dM r) := (rfl)

/-- Standard Lie–Poisson block-diagonal operator with `-` signs on the top-left `Diff` block,
pairing with the exact variational derivatives of `repairedTpvHamiltonian`. -/
def tpvPoissonOpRepaired (Q ρ dQ dρ dM dζ : PlanarVec → ℝ) (r : PlanarVec) : ℝ × ℝ × ℝ × ℝ :=
  (-jacobian2D Q dQ r - jacobian2D ρ dρ r, -jacobian2D ρ dQ r, -dζ r, dM r)

lemma tpvPoissonOpRepaired_def (Q ρ dQ dρ dM dζ : PlanarVec → ℝ) :
    tpvPoissonOpRepaired Q ρ dQ dρ dM dζ =
      fun r ↦ (-jacobian2D Q dQ r - jacobian2D ρ dρ r, -jacobian2D ρ dQ r, -dζ r, dM r) := (rfl)

@[simp, grind =] lemma tpvPoissonOpRepaired_apply (Q ρ dQ dρ dM dζ : PlanarVec → ℝ)
    (r : PlanarVec) :
    tpvPoissonOpRepaired Q ρ dQ dρ dM dζ r =
      (-jacobian2D Q dQ r - jacobian2D ρ dρ r, -jacobian2D ρ dQ r, -dζ r, dM r) := (rfl)

/-- Right-hand column printed in `\eqref{FS-diag-brkt-tau-B}`:
$(\psi, \widetilde{\varpi}, \widetilde{w}/\rho + J(\zeta, \psi),
-J(\sigma^2 \widetilde{w}, \psi) + \rho_{\mathrm{ref}}\zeta/Fr^2)$. -/
def tpvPaperRhsColumn (P : ComParams) (ψ ρ wTilde ζ : PlanarVec → ℝ) (r : PlanarVec) :
    ℝ × ℝ × ℝ × ℝ :=
  (ψ r, specificKineticEnergyTpv P (fun _ ↦ ψ) (fun _ ↦ wTilde) (fun _ ↦ ρ) 0 r,
    wTilde r / ρ r + jacobian2D ζ ψ r,
    -jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ψ r + P.rhoRef * ζ r / P.froude ^ 2)

lemma tpvPaperRhsColumn_def (P : ComParams) (ψ ρ wTilde ζ : PlanarVec → ℝ) :
    tpvPaperRhsColumn P ψ ρ wTilde ζ = fun r ↦
      (ψ r, specificKineticEnergyTpv P (fun _ ↦ ψ) (fun _ ↦ wTilde) (fun _ ↦ ρ) 0 r,
        wTilde r / ρ r + jacobian2D ζ ψ r,
        -jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ψ r + P.rhoRef * ζ r / P.froude ^ 2) := (rfl)

@[simp, grind =] lemma tpvPaperRhsColumn_apply (P : ComParams) (ψ ρ wTilde ζ : PlanarVec → ℝ)
    (r : PlanarVec) :
    tpvPaperRhsColumn P ψ ρ wTilde ζ r =
      (ψ r, specificKineticEnergyTpv P (fun _ ↦ ψ) (fun _ ↦ wTilde) (fun _ ↦ ρ) 0 r,
        wTilde r / ρ r + jacobian2D ζ ψ r,
        -jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ψ r + P.rhoRef * ζ r / P.froude ^ 2) := (rfl)

/-- Evolution of wave potential vorticity $Q_W = J(\sigma^2 \widetilde{w}, \zeta)$ implied by the
$\zeta$ and $\sigma^2 \widetilde{w}$ equations via the 2D Jacobi identity. -/
theorem jacobian2D_waveTpv_evolution (P : ComParams) {ψ ρ ζ wTilde qW : ℝ → PlanarVec → ℝ}
    {I : Set ℝ} {t : ℝ} {r : PlanarVec} (hI : IsOpen I) (ht : t ∈ I)
    (hψ_reg : ContDiffOn ℝ 2 (Function.uncurry ψ) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 1 (Function.uncurry ρ) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 2 (Function.uncurry wTilde) (I ×ˢ univ))
    (hρ_ne : ∀ y : PlanarVec, ρ t y ≠ 0)
    (hqW : ∀ s ∈ I, ∀ y, qW s y = waveTpv P (wTilde s) (ζ s) y)
    (hζ_eq : ∀ y, partialTime ζ t y + jacobian2D (ψ t) (ζ t) y = wTilde t y / ρ t y)
    (hw_eq : ∀ y, partialTime (fun s z ↦ P.sigma ^ 2 * wTilde s z) t y +
        jacobian2D (ψ t) (fun z ↦ P.sigma ^ 2 * wTilde t z) y =
      -(P.rhoRef * ζ t y / P.froude ^ 2)) :
    partialTime qW t r + jacobian2D (ψ t) (qW t) r =
      jacobian2D (ρ t) (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) r := by
  have hU : IsOpen (I ×ˢ (univ : Set PlanarVec)) := hI.prod isOpen_univ
  have htr : (t, r) ∈ I ×ˢ (univ : Set PlanarVec) := ⟨ht, mem_univ r⟩
  let M : ℝ → PlanarVec → ℝ := fun s y ↦ P.sigma ^ 2 * wTilde s y
  have hM_reg : ContDiffOn ℝ 2 (Function.uncurry M) (I ×ˢ univ) :=
    (contDiffOn_const (c := P.sigma ^ 2)).mul hw_reg
  have hpt_qW : partialTime qW t r = partialTime (fun s y ↦ jacobian2D (M s) (ζ s) y) t r := by
    have hev : (fun s ↦ qW s r) =ᶠ[𝓝 t] fun s ↦ jacobian2D (M s) (ζ s) r :=
      Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ by
        dsimp only; rw [hqW s hs r, waveTpv_apply]
    simp only [partialTime_apply, hev.deriv_eq]
  have hqWt : qW t = jacobian2D (M t) (ζ t) := funext fun y ↦ by rw [hqW t ht y, waveTpv_apply]
  have hpt_M : partialTime M t = fun y ↦
      -jacobian2D (ψ t) (M t) y - (P.rhoRef / P.froude ^ 2) * ζ t y := funext fun y ↦ by
    have : P.rhoRef * ζ t y / P.froude ^ 2 = (P.rhoRef / P.froude ^ 2) * ζ t y := by ring
    linarith [hw_eq y]
  have hpt_ζ : partialTime ζ t = fun y ↦ -jacobian2D (ψ t) (ζ t) y + wTilde t y / ρ t y :=
    funext fun y ↦ by linarith [hζ_eq y]
  have hJψM_d := differentiableAt_spaceSlice_hc hI ht (r := r) (contDiffOn_jacobian2D_hc hI hψ_reg
    hM_reg)
  have hJψζ_d := differentiableAt_spaceSlice_hc hI ht (r := r) (contDiffOn_jacobian2D_hc hI hψ_reg
    hζ_reg)
  have hζ_d := differentiableAt_spaceSlice_hc hI ht (r := r) (hζ_reg.of_le one_le_two)
  have hw_d := differentiableAt_spaceSlice_hc hI ht (r := r) (hw_reg.of_le one_le_two)
  have hρ_d := differentiableAt_spaceSlice_hc hI ht (r := r) hρ_reg
  have hw_div_d : DifferentiableAt ℝ (fun y ↦ wTilde t y / ρ t y) r := by
    rw [show (fun y ↦ wTilde t y / ρ t y) = fun y ↦ wTilde t y * (ρ t y)⁻¹ from
      funext fun y ↦ div_eq_mul_inv _ _]
    exact hw_d.fun_mul (hρ_d.fun_inv (hρ_ne r))
  have hjac_lhs : partialTime qW t r + jacobian2D (ψ t) (qW t) r =
      jacobian2D (M t) (fun y ↦ wTilde t y / ρ t y) r := by
    rw [hpt_qW, hqWt, partialTime_jacobian2D (hM_reg.contDiffAt (hU.mem_nhds htr))
        (hζ_reg.contDiffAt (hU.mem_nhds htr)), hpt_M, hpt_ζ,
      jacobian2D_sub_left hJψM_d.fun_neg (hζ_d.const_mul _), jacobian2D_neg_left,
      jacobian2D_const_mul_left _ hζ_d, jacobian2D_self, mul_zero, sub_zero,
      jacobian2D_add_right hJψζ_d.fun_neg hw_div_d, jacobian2D_neg_right,
      jacobian2D_jacobi (contDiffAt_slice (hψ_reg.contDiffAt (hU.mem_nhds htr)))
        (contDiffAt_slice (hM_reg.contDiffAt (hU.mem_nhds htr)))
        (contDiffAt_slice (hζ_reg.contDiffAt (hU.mem_nhds htr)))]; ring
  have hLHS : jacobian2D (M t) (fun y ↦ wTilde t y / ρ t y) r =
      (P.sigma ^ 2 * wTilde t r / ρ t r ^ 2) * jacobian2D (ρ t) (wTilde t) r := by
    have hps (i : Fin 2) : partialSpace i (fun y ↦ wTilde t y / ρ t y) r =
        (partialSpace i (wTilde t) r * ρ t r - wTilde t r * partialSpace i (ρ t) r) /
          ρ t r ^ 2 := partialSpace_div hw_d hρ_d (hρ_ne r)
    rw [show M t = fun y ↦ P.sigma ^ 2 * wTilde t y from rfl, jacobian2D_const_mul_left _ hw_d,
      jacobian2D_eq_partials, jacobian2D_eq_partials, hps 0, hps 1]; field_simp [hρ_ne r]; ring
  have hRHS : jacobian2D (ρ t) (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) r =
      (P.sigma ^ 2 * wTilde t r / ρ t r ^ 2) * jacobian2D (ρ t) (wTilde t) r := by
    have hps (i : Fin 2) :
        partialSpace i (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) r =
          (P.sigma ^ 2 * wTilde t r / ρ t r ^ 2) * partialSpace i (wTilde t) r -
            (P.sigma ^ 2 * wTilde t r ^ 2 / ρ t r ^ 3) * partialSpace i (ρ t) r := by
      rw [partialSpace_div ((hw_d.fun_pow 2).const_mul _) ((hρ_d.fun_pow 2).const_mul 2)
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hρ_ne r))),
        partialSpace_const_mul _ (hw_d.fun_pow 2), partialSpace_sq hw_d,
        partialSpace_const_mul 2 (hρ_d.fun_pow 2), partialSpace_sq hρ_d]; field_simp [hρ_ne r]
    rw [jacobian2D_eq_partials, jacobian2D_eq_partials, hps 0, hps 1]; ring
  rw [hjac_lhs, hLHS, hRHS]

/-- Equivalence between `SatisfiesTpvSystem` (`\eqref{PV-sys-Bdyn}`) and the block-diagonal
matrix equation `\eqref{FS-diag-brkt-tau-B}` (`tpvPoissonOpPaper`). -/
theorem tpv_matrix_eq_iff_tpvSystem (P : ComParams)
    {ψ ρ ζ wTilde qF qW Q : ℝ → PlanarVec → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hψ_reg : ContDiffOn ℝ 3 (Function.uncurry ψ) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 2 (Function.uncurry wTilde) (I ×ˢ univ))
    (hρ_ne : ∀ t ∈ I, ∀ r, ρ t r ≠ 0)
    (hqF : ∀ t ∈ I, ∀ r, qF t r = fluidTpv (ρ t) (ψ t) r)
    (hqW : ∀ t ∈ I, ∀ r, qW t r = waveTpv P (wTilde t) (ζ t) r)
    (hQ : ∀ t ∈ I, ∀ r, Q t r = qF t r + qW t r) :
    SatisfiesTpvSystem P ψ ρ ζ wTilde qF qW I ↔
      ∀ t ∈ I, ∀ r : PlanarVec,
        let col := tpvPaperRhsColumn P (ψ t) (ρ t) (wTilde t) (ζ t)
        (partialTime Q t r, partialTime ρ t r,
            partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t r, partialTime ζ t r) =
          tpvPoissonOpPaper (Q t) (ρ t)
            (fun y ↦ (col y).1) (fun y ↦ (col y).2.1)
            (fun y ↦ (col y).2.2.1) (fun y ↦ (col y).2.2.2) r := by
  have hM_reg : ContDiffOn ℝ 2
      (Function.uncurry (fun s y ↦ P.sigma ^ 2 * wTilde s y)) (I ×ˢ univ) :=
    (contDiffOn_const (c := P.sigma ^ 2)).mul hw_reg
  have hqF_reg := contDiffOn_divRhoGrad_hc hI hρ_reg hψ_reg
  have hqW_reg := contDiffOn_jacobian2D_hc hI hM_reg hζ_reg
  have hpt_Q : ∀ t ∈ I, ∀ r, partialTime Q t r = partialTime qF t r + partialTime qW t r :=
    fun t ht r ↦ by
      have hqFd :=
        (hasDerivAt_timeSlice_hc hI ht hqF_reg (r := r)).differentiableAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦
            (hqF s hs r).trans (fluidTpv_apply _ _ _))
      have hqWd :=
        (hasDerivAt_timeSlice_hc hI ht hqW_reg (r := r)).differentiableAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦
            (hqW s hs r).trans (waveTpv_apply _ _ _ _))
      have hev : (fun s ↦ Q s r) =ᶠ[𝓝 t] fun s ↦ qF s r + qW s r :=
        Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ hQ s hs r
      rw [partialTime_apply, partialTime_apply, partialTime_apply, hev.deriv_eq,
        deriv_fun_add hqFd hqWd]
  have hcol1 (t : ℝ) :
      (fun y ↦ (tpvPaperRhsColumn P (ψ t) (ρ t) (wTilde t) (ζ t) y).1) = ψ t := rfl
  have hJ_split : ∀ t ∈ I, ∀ r : PlanarVec,
      jacobian2D (Q t) (ψ t) r +
        jacobian2D (ρ t) (fun y ↦ (tpvPaperRhsColumn P (ψ t) (ρ t) (wTilde t) (ζ t) y).2.1) r =
        -jacobian2D (ψ t) (qF t) r - jacobian2D (ψ t) (qW t) r +
          jacobian2D (ρ t) (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r +
          jacobian2D (ρ t) (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) r :=
    fun t ht r ↦ by
      have hρ_d := differentiableAt_spaceSlice_hc hI ht (hρ_reg.of_le one_le_two) (r := r)
      have hw_d := differentiableAt_spaceSlice_hc hI ht (hw_reg.of_le one_le_two) (r := r)
      have hgradψ_d : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r := by
        have hg := (contDiff_slice_hc (m := 2) hI ht
          (contDiffOn_gradient_hc hI (m := 2) hψ_reg)).differentiable (by norm_num) r
        rw [show (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) = fun y ↦
            (1 / 2 : ℝ) * ⟪gradient (ψ t) y, gradient (ψ t) y⟫_ℝ from
          funext fun y ↦ by rw [real_inner_self_eq_norm_sq] ]
        exact (hg.inner ℝ hg).const_mul (1 / 2 : ℝ)
      have hwsq_d :
          DifferentiableAt ℝ (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) r := by
        rw [show (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) = fun y ↦
            (P.sigma ^ 2 * wTilde t y ^ 2) * (2 * ρ t y ^ 2)⁻¹ from
          funext fun y ↦ div_eq_mul_inv _ _]
        exact ((hw_d.fun_pow 2).const_mul (P.sigma ^ 2)).fun_mul
          (((hρ_d.fun_pow 2).const_mul 2).fun_inv
            (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hρ_ne t ht r))))
      have hqF_d := (differentiableAt_spaceSlice_hc hI ht hqF_reg (r := r)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (hqF t ht y).trans (fluidTpv_apply (ρ t) (ψ t) y))
      have hqW_d := (differentiableAt_spaceSlice_hc hI ht hqW_reg (r := r)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦
          (hqW t ht y).trans (waveTpv_apply P (wTilde t) (ζ t) y))
      have hke : (fun y ↦ (tpvPaperRhsColumn P (ψ t) (ρ t) (wTilde t) (ζ t) y).2.1) = fun y ↦
          (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2 + P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2) :=
        funext fun y ↦ by simp [tpvPaperRhsColumn_apply, specificKineticEnergyTpv_apply]; ring
      rw [show Q t = fun y ↦ qF t y + qW t y from funext fun y ↦ hQ t ht y, hke,
        jacobian2D_add_left hqF_d hqW_d, jacobian2D_swap (qF t) (ψ t) r,
        jacobian2D_swap (qW t) (ψ t) r, jacobian2D_add_right hgradψ_d hwsq_d]; ring
  constructor
  · intro htpv t ht r
    have hs := (satisfiesTpvSystem_iff.mp htpv) t ht r
    simp only [tpvPoissonOpPaper_apply, Prod.mk.injEq, hcol1 t]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpt_Q t ht r, hJ_split t ht r]; linarith [hs.2.2.2.1, hs.2.2.2.2.1]
    · rw [jacobian2D_swap (ρ t) (ψ t) r]; linarith [hs.2.2.2.2.2.1]
    · simp only [tpvPaperRhsColumn_apply]
      rw [jacobian2D_swap (fun y ↦ P.sigma ^ 2 * wTilde t y) (ψ t) r]; linarith [hs.2.2.2.2.2.2.2]
    · simp only [tpvPaperRhsColumn_apply]
      rw [jacobian2D_swap (ζ t) (ψ t) r]; linarith [hs.2.2.2.2.2.2.1]
  · intro hmat
    rw [satisfiesTpvSystem_iff]; intro t ht r
    have hm := fun y ↦ hmat t ht y
    simp only [tpvPoissonOpPaper_apply, Prod.mk.injEq, hcol1 t] at hm
    have hρ_adv : partialTime ρ t r + jacobian2D (ψ t) (ρ t) r = 0 := by
      have h2 := (hm r).2.1; rw [jacobian2D_swap (ρ t) (ψ t) r] at h2; linarith
    have hζ_adv : ∀ y, partialTime ζ t y + jacobian2D (ψ t) (ζ t) y = wTilde t y / ρ t y :=
      fun y ↦ by
        have h4 := (hm y).2.2.2; simp only [tpvPaperRhsColumn_apply] at h4
        rw [jacobian2D_swap (ζ t) (ψ t) y] at h4; linarith
    have hw_adv : ∀ y, partialTime (fun s z ↦ P.sigma ^ 2 * wTilde s z) t y +
        jacobian2D (ψ t) (fun z ↦ P.sigma ^ 2 * wTilde t z) y =
        -(P.rhoRef * ζ t y / P.froude ^ 2) := fun y ↦ by
      have h3 := (hm y).2.2.1; simp only [tpvPaperRhsColumn_apply] at h3
      rw [jacobian2D_swap (fun z ↦ P.sigma ^ 2 * wTilde t z) (ψ t) y] at h3; linarith
    have hqW_ev := jacobian2D_waveTpv_evolution P hI ht (hψ_reg.of_le (by norm_num))
      (hρ_reg.of_le one_le_two) hζ_reg hw_reg (hρ_ne t ht) hqW hζ_adv hw_adv (r := r)
    have hqF_ev : partialTime qF t r + jacobian2D (ψ t) (qF t) r =
        jacobian2D (ρ t) (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r := by
      have h1 := (hm r).1; rw [hpt_Q t ht r, hJ_split t ht r] at h1; linarith
    exact ⟨hρ_ne t ht r, hqF t ht r, hqW t ht r, hqF_ev, hqW_ev, hρ_adv, hζ_adv r, hw_adv r⟩

/-- The energy functional literally printed in `\eqref{QPV-sys-erg}`, with `+ (1 / 2)` on the
stream-function term. -/
def printedTpvHamiltonian (P : ComParams) (ψ ρ wTilde ζ Q : PlanarVec → ℝ) : ℝ :=
  boxIntegral (fun r ↦
    (1 / 2 : ℝ) * (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r +
      ((P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r ^ 2) +
        (P.rhoRef / ρ r) * (ζ r ^ 2 / (2 * P.froude ^ 2))) * ρ r))

lemma printedTpvHamiltonian_def (P : ComParams) (ψ ρ wTilde ζ Q : PlanarVec → ℝ) :
    printedTpvHamiltonian P ψ ρ wTilde ζ Q = boxIntegral (fun r ↦
      (1 / 2 : ℝ) * (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r +
        ((P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r ^ 2) +
          (P.rhoRef / ρ r) * (ζ r ^ 2 / (2 * P.froude ^ 2))) * ρ r)) := (rfl)

@[simp, grind =] lemma printedTpvHamiltonian_apply (P : ComParams)
    (ψ ρ wTilde ζ Q : PlanarVec → ℝ) :
    printedTpvHamiltonian P ψ ρ wTilde ζ Q = boxIntegral (fun r ↦
      (1 / 2 : ℝ) * (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r +
        ((P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r ^ 2) +
          (P.rhoRef / ρ r) * (ζ r ^ 2 / (2 * P.froude ^ 2))) * ρ r)) := (rfl)

lemma potTerm_simpl_eq (P : ComParams) (wTilde ζ ρ : PlanarVec → ℝ) (hρ : ∀ r, ρ r ≠ 0) :
    (fun r ↦ (P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r ^ 2) +
        (P.rhoRef / ρ r) * (ζ r ^ 2 / (2 * P.froude ^ 2))) * ρ r) =
      fun r ↦ P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r) +
        P.rhoRef * ζ r ^ 2 / (2 * P.froude ^ 2) := funext fun r ↦ by field_simp [hρ r]

lemma continuous_halfFluidTerm (P : ComParams) {ψ ρ wTilde ζ Q : PlanarVec → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hψ : ContDiff ℝ 2 ψ)
    (hell : ∀ r, divRhoGrad ρ ψ r = Q r - waveTpv P wTilde ζ r) :
    Continuous (fun r ↦ (1 / 2 : ℝ) *
      (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r) := by
  rw [show (fun r ↦ (1 / 2 : ℝ) * (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r) =
      fun r ↦ (1 / 2 : ℝ) * (divRhoGrad ρ ψ r * ψ r) from
    funext fun r ↦ by rw [← waveTpv_apply, ← hell r]; ring]
  exact continuous_const.mul ((continuous_divRhoGrad_hc hρ hψ).mul hψ.continuous)

lemma continuous_wavePotEnergy (P : ComParams) {ρ wTilde ζ : PlanarVec → ℝ}
    (hρ : Continuous ρ) (hw : Continuous wTilde) (hζ : Continuous ζ) (hρ_ne : ∀ r, ρ r ≠ 0) :
    Continuous (fun r ↦ P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r) +
      P.rhoRef * ζ r ^ 2 / (2 * P.froude ^ 2)) :=
  ((continuous_const.mul (hw.pow 2)).div (continuous_const.mul hρ)
    fun r ↦ mul_ne_zero two_ne_zero (hρ_ne r)).add ((continuous_const.mul (hζ.pow 2)).div_const _)

lemma boxIntegral_half_fluidEnergy_eq (P : ComParams) {ψ ρ wTilde ζ Q : PlanarVec → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hψ : ContDiff ℝ 2 ψ)
    (hell : ∀ r, divRhoGrad ρ ψ r = Q r - waveTpv P wTilde ζ r)
    (hz_ρ : IsZonalPeriodic ρ) (hz_ψ0 : IsZonalPeriodic (partialSpace 0 ψ))
    (hz_ψ : IsZonalPeriodic ψ)
    (hbc : VanishesOnChannelWalls ψ ∨
      (IsMeridionalPeriodic ρ ∧ IsMeridionalPeriodic (partialSpace 1 ψ) ∧
        IsMeridionalPeriodic ψ)) :
    boxIntegral (fun r ↦ (1 / 2 : ℝ) *
        (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r) =
      boxIntegral (fun r ↦ -(1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2) := by
  have hibp := boxIntegral_neg_divRhoGrad_mul_self hρ hψ hz_ρ hz_ψ0 hz_ψ hbc
  have heq1 : (fun r ↦ (1 / 2 : ℝ) * (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) *
      ψ r) = fun r ↦ (1 / 2 : ℝ) * (divRhoGrad ρ ψ r * ψ r) :=
    funext fun r ↦ by rw [← waveTpv_apply, ← hell r]; ring
  have heq2 : (fun r ↦ -(1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2) =
      fun r ↦ (1 / 2 : ℝ) * -(ρ r * ‖gradient ψ r‖ ^ 2) := funext fun r ↦ by ring
  rw [heq1, heq2, boxIntegral_const_mul, boxIntegral_const_mul, boxIntegral_neg, ← hibp]; ring

/-- Because $\nabla \cdot (\rho \nabla)$ is negative-definite on $[0, 1]^2$, the printed
`\eqref{QPV-sys-erg}` formula yields negative fluid kinetic energy
$-\frac{1}{2}\int_{[0,1]^2} \rho |\nabla\psi|^2\, d^2r$. -/
theorem printedTpvHamiltonian_neg_kinetic_energy (P : ComParams)
    {ψ ρ wTilde ζ Q : PlanarVec → ℝ} (hρ : ContDiff ℝ 1 ρ) (hψ : ContDiff ℝ 2 ψ)
    (hw : Continuous wTilde) (hζ : Continuous ζ) (hρ_ne : ∀ r, ρ r ≠ 0)
    (hell : ∀ r, divRhoGrad ρ ψ r = Q r - waveTpv P wTilde ζ r)
    (hz_ρ : IsZonalPeriodic ρ) (hz_ψ0 : IsZonalPeriodic (partialSpace 0 ψ))
    (hz_ψ : IsZonalPeriodic ψ)
    (hbc : VanishesOnChannelWalls ψ ∨
      (IsMeridionalPeriodic ρ ∧ IsMeridionalPeriodic (partialSpace 1 ψ) ∧
        IsMeridionalPeriodic ψ)) :
    printedTpvHamiltonian P ψ ρ wTilde ζ Q =
      boxIntegral (fun r ↦
        -(1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2 +
          P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r) + P.rhoRef * ζ r ^ 2 / (2 * P.froude ^ 2)) := by
  have h1 := boxIntegral_half_fluidEnergy_eq P hρ hψ hell hz_ρ hz_ψ0 hz_ψ hbc
  have h2 := potTerm_simpl_eq P wTilde ζ ρ hρ_ne
  have hc1 := continuous_halfFluidTerm P hρ hψ hell
  have hkin_c : Continuous (fun r ↦ -(1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2) :=
    (continuous_const.mul hρ.continuous).mul ((hψ.continuous_gradient (by norm_num)).norm.pow 2)
  have hpot_c := continuous_wavePotEnergy P hρ.continuous hw hζ hρ_ne
  rw [printedTpvHamiltonian_apply, boxIntegral_add hc1 (by simpa [h2] using hpot_c), h1, h2,
    show (fun r ↦ -(1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2 + P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r) +
        P.rhoRef * ζ r ^ 2 / (2 * P.froude ^ 2)) =
      fun r ↦ -(1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2 +
        (P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r) + P.rhoRef * ζ r ^ 2 / (2 * P.froude ^ 2)) from
      funext fun _ ↦ by ring, boxIntegral_add hkin_c hpot_c]

lemma boxIntegral_half_fluidEnergy_hasDerivAt (P : ComParams)
    {ψ ρ wTilde ζ Q : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hψ_reg : ContDiffOn ℝ 3 (Function.uncurry ψ) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 2 (Function.uncurry wTilde) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hQ_reg : ContDiffOn ℝ 1 (Function.uncurry Q) (I ×ˢ univ))
    (hell : ∀ s ∈ I, ∀ r, divRhoGrad (ρ s) (ψ s) r = Q s r - waveTpv P (wTilde s) (ζ s) r)
    (hz_ρ : ∀ s ∈ I, IsZonalPeriodic (ρ s))
    (hz_ψ0 : ∀ s ∈ I, IsZonalPeriodic (partialSpace 0 (ψ s)))
    (hz_ψ : ∀ s ∈ I, IsZonalPeriodic (ψ s))
    (hz_w : ∀ s ∈ I, IsZonalPeriodic (wTilde s))
    (hz_ζ : ∀ s ∈ I, IsZonalPeriodic (ζ s))
    (hbc : (∀ s ∈ I, VanishesOnChannelWalls (ψ s)) ∨
      (∀ s ∈ I, IsMeridionalPeriodic (ρ s) ∧ IsMeridionalPeriodic (partialSpace 1 (ψ s)) ∧
        IsMeridionalPeriodic (ψ s) ∧ IsMeridionalPeriodic (wTilde s) ∧
        IsMeridionalPeriodic (ζ s))) :
    HasDerivAt (fun s ↦ boxIntegral (fun r ↦
        (1 / 2 : ℝ) * (Q s r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde s y) (ζ s) r) * ψ s r))
      (boxIntegral (fun r ↦
        ψ t₀ r * partialTime Q t₀ r +
        ((1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2) * partialTime ρ t₀ r -
        jacobian2D (ζ t₀) (ψ t₀) r * partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r +
        jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde t₀ y) (ψ t₀) r * partialTime ζ t₀ r)) t₀ := by
  have hU : IsOpen (I ×ˢ (univ : Set PlanarVec)) := hI.prod isOpen_univ
  let K : ℝ → PlanarVec → ℝ := fun s r ↦ -(1 / 2 : ℝ) * ρ s r * ‖gradient (ψ s) r‖ ^ 2
  have hK_eq : (fun s ↦ boxIntegral (fun r ↦ (1 / 2 : ℝ) *
      (Q s r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde s y) (ζ s) r) * ψ s r)) =ᶠ[𝓝 t₀]
      fun s ↦ boxIntegral (K s) := Filter.eventually_of_mem (hI.mem_nhds ht₀) fun s hs ↦
    boxIntegral_half_fluidEnergy_eq P ((contDiff_slice_hc (m := 2) hI hs hρ_reg).of_le one_le_two)
      ((contDiff_slice_hc (m := 3) hI hs hψ_reg).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
      (hell s hs) (hz_ρ s hs) (hz_ψ0 s hs) (hz_ψ s hs) (by
        rcases hbc with hv | hm
        · exact Or.inl (hv s hs)
        · exact Or.inr ⟨(hm s hs).1, (hm s hs).2.1, (hm s hs).2.2.1⟩)
  have hgrad_cd := contDiffOn_gradient_hc hI (m := 2) hψ_reg
  have hK_cd : ContDiffOn ℝ 1 (Function.uncurry K) (I ×ˢ univ) := by
    rw [show Function.uncurry K = fun q : ℝ × PlanarVec ↦
        -(1 / 2 : ℝ) * ρ q.1 q.2 * ⟪gradient (ψ q.1) q.2, gradient (ψ q.1) q.2⟫_ℝ from
      funext fun q ↦ by dsimp only [Function.uncurry, K]; rw [real_inner_self_eq_norm_sq] ]
    exact ((contDiffOn_const (c := -(1 / 2 : ℝ))).mul (hρ_reg.of_le one_le_two)).mul
      ((hgrad_cd.of_le one_le_two).inner ℝ (hgrad_cd.of_le one_le_two))
  have hK_deriv := boxIntegral_hasDerivAt hI ht₀ hK_cd
  let δρ := partialTime ρ t₀; let δψ := partialTime ψ t₀; let δQ := partialTime Q t₀
  let M : ℝ → PlanarVec → ℝ := fun s y ↦ P.sigma ^ 2 * wTilde s y
  let δM := partialTime M t₀; let δζ := partialTime ζ t₀
  have hM_reg : ContDiffOn ℝ 2 (Function.uncurry M) (I ×ˢ univ) :=
    (contDiffOn_const (c := P.sigma ^ 2)).mul hw_reg
  have hδρ_cd := contDiff_partialTime_hc hI ht₀ hρ_reg
  have hδψ_cd := contDiff_partialTime_hc hI ht₀ hψ_reg
  have hδM_cd := contDiff_partialTime_hc (m := 1) hI ht₀ hM_reg
  have hδζ_cd := contDiff_partialTime_hc hI ht₀ hζ_reg
  have hδQ_c := (contDiff_partialTime_hc (m := 0) hI ht₀ hQ_reg).continuous
  have hρ_cd := (contDiff_slice_hc (m := 2) hI ht₀ hρ_reg).of_le one_le_two
  have hψ_cd :=
    (contDiff_slice_hc (m := 3) hI ht₀ hψ_reg).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hM_cd := contDiff_slice_hc (m := 2) hI ht₀ hM_reg
  have hζ_cd := contDiff_slice_hc (m := 2) hI ht₀ hζ_reg
  have hK_pt : ∀ r, partialTime K t₀ r = -(1 / 2 : ℝ) * δρ r * ‖gradient (ψ t₀) r‖ ^ 2 -
      ρ t₀ r * ⟪gradient (ψ t₀) r, gradient δψ r⟫_ℝ := fun r ↦ by
    have hρt := hasDerivAt_timeSlice_hc hI ht₀ (hρ_reg.of_le one_le_two) (r := r)
    have hgr := partialTime_gradient_eq
      ((hψ_reg.contDiffAt (hU.mem_nhds (x := (t₀, r)) ⟨ht₀, mem_univ r⟩)).of_le (by norm_num))
    have hnsq : HasDerivAt (fun s ↦ ‖gradient (ψ s) r‖ ^ 2)
        (2 * ⟪gradient (ψ t₀) r, gradient δψ r⟫_ℝ) t₀ := by
      have hi := (hgr.1.hasDerivAt.inner ℝ hgr.1.hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq _).symm)
      refine hi.congr_deriv ?_
      rw [← partialTime_apply, hgr.2, real_inner_comm (gradient δψ r) (gradient (ψ t₀) r)]
      dsimp only [δψ]; ring
    have hc := ((hρt.const_mul (-(1 / 2 : ℝ))).fun_mul hnsq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp only [K])
    rw [partialTime_apply, hc.deriv]; dsimp only [δρ]; ring
  have hell_pt : ∀ r, divRhoGrad δρ (ψ t₀) r + divRhoGrad (ρ t₀) δψ r =
      δQ r - jacobian2D δM (ζ t₀) r - jacobian2D (M t₀) δζ r := fun r ↦ by
    have htr : (t₀, r) ∈ I ×ˢ (univ : Set PlanarVec) := ⟨ht₀, mem_univ r⟩
    have hev : (fun s ↦ divRhoGrad (ρ s) (ψ s) r) =ᶠ[𝓝 t₀]
        fun s ↦ Q s r - jacobian2D (M s) (ζ s) r :=
      Filter.eventually_of_mem (hI.mem_nhds ht₀) fun s hs ↦ by
        dsimp only; rw [hell s hs r, waveTpv_apply]
    have hQ_t := (hasDerivAt_timeSlice_hc hI ht₀ hQ_reg (r := r)).differentiableAt
    have hJ_t := (hasDerivAt_timeSlice_hc hI ht₀
      (contDiffOn_jacobian2D_hc hI hM_reg hζ_reg) (r := r)).differentiableAt
    have hpt_ell : partialTime (fun s y ↦ divRhoGrad (ρ s) (ψ s) y) t₀ r =
        partialTime (fun s y ↦ Q s y - jacobian2D (M s) (ζ s) y) t₀ r := by
      simp only [partialTime_apply, hev.deriv_eq]
    rw [partialTime_divRhoGrad_eq (hρ_reg.contDiffAt (hU.mem_nhds htr))
        (hψ_reg.contDiffAt (hU.mem_nhds htr))] at hpt_ell
    have hpj := partialTime_jacobian2D (hM_reg.contDiffAt (hU.mem_nhds htr))
      (hζ_reg.contDiffAt (hU.mem_nhds htr))
    have hsub_d : partialTime (fun s y ↦ Q s y - jacobian2D (M s) (ζ s) y) t₀ r =
        δQ r - (jacobian2D δM (ζ t₀) r + jacobian2D (M t₀) δζ r) := by
      rw [partialTime_apply, deriv_fun_sub hQ_t hJ_t, ← partialTime_apply, ← partialTime_apply, hpj]
    linarith
  have hdiv1 := boxIntegral_divRhoGrad_mul hδρ_cd hψ_cd (hψ_cd.of_le one_le_two)
    (isZonalPeriodic_partialTime hI ht₀ hz_ρ) (hz_ψ0 t₀ ht₀) (hz_ψ t₀ ht₀) (by
      rcases hbc with hv | hm
      · exact Or.inl (hv t₀ ht₀)
      · exact Or.inr ⟨isMeridionalPeriodic_partialTime hI ht₀ fun s hs ↦ (hm s hs).1,
          (hm t₀ ht₀).2.1, (hm t₀ ht₀).2.2.1⟩)
  have hdiv2 := boxIntegral_divRhoGrad_mul hρ_cd hδψ_cd (hψ_cd.of_le one_le_two) (hz_ρ t₀ ht₀)
    (isZonalPeriodic_partialSpace_zero_partialTime hI ht₀ (hψ_reg.of_le (by norm_num)) hz_ψ0)
    (hz_ψ t₀ ht₀) (by
      rcases hbc with hv | hm
      · exact Or.inl (hv t₀ ht₀)
      · exact Or.inr ⟨(hm t₀ ht₀).1, isMeridionalPeriodic_partialSpace_one_partialTime hI ht₀
          (hψ_reg.of_le (by norm_num)) fun s hs ↦ (hm s hs).2.1, (hm t₀ ht₀).2.2.1⟩)
  have hz_M : ∀ s ∈ I, IsZonalPeriodic (M s) := fun s hs y ↦ by simp [M, hz_w s hs y]
  have hcyc := boxIntegral_mul_jacobian2D_eq_cyclic (hψ_cd.of_le one_le_two) hδM_cd hζ_cd
    (hz_ψ t₀ ht₀) (isZonalPeriodic_partialTime hI ht₀ hz_M) (hz_ζ t₀ ht₀) (by
      rcases hbc with hv | hm
      · exact Or.inl (hv t₀ ht₀)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(hm t₀ ht₀).2.2.1,
          isMeridionalPeriodic_partialTime hI ht₀ fun s hs y ↦ by simp [M, (hm s hs).2.2.2.1 y],
          (hm t₀ ht₀).2.2.2.2⟩))))
  have hnegsw := boxIntegral_mul_jacobian2D_eq_neg_swap (hψ_cd.of_le one_le_two) hM_cd hδζ_cd
    (hz_ψ t₀ ht₀) (hz_M t₀ ht₀) (isZonalPeriodic_partialTime hI ht₀ hz_ζ) (by
      rcases hbc with hv | hm
      · exact Or.inl (hv t₀ ht₀)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(hm t₀ ht₀).2.2.1,
          fun y ↦ by simp [M, (hm t₀ ht₀).2.2.2.1 y],
          isMeridionalPeriodic_partialTime hI ht₀ fun s hs ↦ (hm s hs).2.2.2.2⟩))))
  have hc_div1 : Continuous (fun r ↦ divRhoGrad δρ (ψ t₀) r * ψ t₀ r) :=
    (continuous_divRhoGrad_hc hδρ_cd hψ_cd).mul hψ_cd.continuous
  have hc_div2 : Continuous (fun r ↦ divRhoGrad (ρ t₀) δψ r * ψ t₀ r) :=
    (continuous_divRhoGrad_hc hρ_cd hδψ_cd).mul hψ_cd.continuous
  have hc_j1 : Continuous (fun r ↦ ψ t₀ r * jacobian2D δM (ζ t₀) r) :=
    hψ_cd.continuous.mul (continuous_jacobian2D_hc hδM_cd (hζ_cd.of_le one_le_two))
  have hc_j2 : Continuous (fun r ↦ ψ t₀ r * jacobian2D (M t₀) δζ r) :=
    hψ_cd.continuous.mul (continuous_jacobian2D_hc (hM_cd.of_le one_le_two) hδζ_cd)
  have hc_Q : Continuous (fun r ↦ ψ t₀ r * δQ r) := hψ_cd.continuous.mul hδQ_c
  have hgradψ_c := hψ_cd.continuous_gradient (by norm_num)
  have hc_ρg : Continuous (fun r ↦ δρ r * ‖gradient (ψ t₀) r‖ ^ 2) :=
    hδρ_cd.continuous.mul (hgradψ_c.norm.pow 2)
  have hc_ρin : Continuous (fun r ↦ ρ t₀ r * ⟪gradient (ψ t₀) r, gradient δψ r⟫_ℝ) :=
    hρ_cd.continuous.mul (hgradψ_c.inner (hδψ_cd.continuous_gradient (by norm_num)))
  have hc_t3 : Continuous (fun r ↦ jacobian2D (ζ t₀) (ψ t₀) r * δM r) :=
    (continuous_jacobian2D_hc (hζ_cd.of_le one_le_two)
      (hψ_cd.of_le one_le_two)).mul hδM_cd.continuous
  have hc_t4 : Continuous (fun r ↦ jacobian2D (M t₀) (ψ t₀) r * δζ r) :=
    (continuous_jacobian2D_hc (hM_cd.of_le one_le_two)
      (hψ_cd.of_le one_le_two)).mul hδζ_cd.continuous
  have hpt_add := boxIntegral_add hc_div1 hc_div2
  have heq_lhs : ∀ r, divRhoGrad δρ (ψ t₀) r * ψ t₀ r + divRhoGrad (ρ t₀) δψ r * ψ t₀ r =
      (ψ t₀ r * δQ r - ψ t₀ r * jacobian2D δM (ζ t₀) r) - ψ t₀ r * jacobian2D (M t₀) δζ r :=
    fun r ↦ by rw [← add_mul, hell_pt r]; ring
  have hc_Q_sub : Continuous (fun r ↦ ψ t₀ r * δQ r - ψ t₀ r * jacobian2D δM (ζ t₀) r) :=
    hc_Q.sub hc_j1
  rw [boxIntegral_congr heq_lhs, boxIntegral_sub hc_Q_sub hc_j2,
    boxIntegral_sub hc_Q hc_j1] at hpt_add
  rw [boxIntegral_congr fun r ↦ show ρ t₀ r * ⟪gradient δψ r, gradient (ψ t₀) r⟫_ℝ =
      ρ t₀ r * ⟪gradient (ψ t₀) r, gradient δψ r⟫_ℝ by rw [real_inner_comm] ] at hdiv2
  rw [boxIntegral_congr fun r ↦ show δρ r * ⟪gradient (ψ t₀) r, gradient (ψ t₀) r⟫_ℝ =
      δρ r * ‖gradient (ψ t₀) r‖ ^ 2 by rw [real_inner_self_eq_norm_sq] ] at hdiv1
  have hc_neg : Continuous (fun r ↦ -(1 / 2 : ℝ) * (δρ r * ‖gradient (ψ t₀) r‖ ^ 2)) :=
    continuous_const.mul hc_ρg
  have heqK : boxIntegral (partialTime K t₀) =
      -(1 / 2 : ℝ) * boxIntegral (fun r ↦ δρ r * ‖gradient (ψ t₀) r‖ ^ 2) -
        boxIntegral (fun r ↦ ρ t₀ r * ⟪gradient (ψ t₀) r, gradient δψ r⟫_ℝ) := by
    rw [boxIntegral_congr hK_pt, boxIntegral_congr fun r ↦ show
        -(1 / 2 : ℝ) * δρ r * ‖gradient (ψ t₀) r‖ ^ 2 -
          ρ t₀ r * ⟪gradient (ψ t₀) r, gradient δψ r⟫_ℝ =
        -(1 / 2 : ℝ) * (δρ r * ‖gradient (ψ t₀) r‖ ^ 2) -
          ρ t₀ r * ⟪gradient (ψ t₀) r, gradient δψ r⟫_ℝ by ring,
      boxIntegral_sub hc_neg hc_ρin, boxIntegral_const_mul]
  have hc_half : Continuous (fun r ↦ ((1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2) * δρ r) :=
    (continuous_const.mul (hgradψ_c.norm.pow 2)).mul hδρ_cd.continuous
  have hc_A1 : Continuous (fun r ↦ ψ t₀ r * δQ r +
      ((1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2) * δρ r) := hc_Q.add hc_half
  have hc_A2 : Continuous (fun r ↦ ψ t₀ r * δQ r +
      ((1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2) * δρ r - jacobian2D (ζ t₀) (ψ t₀) r * δM r) :=
    hc_A1.sub hc_t3
  have hfinal : boxIntegral (partialTime K t₀) = boxIntegral (fun r ↦
      ψ t₀ r * δQ r + ((1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2) * δρ r -
      jacobian2D (ζ t₀) (ψ t₀) r * δM r + jacobian2D (M t₀) (ψ t₀) r * δζ r) := by
    rw [boxIntegral_add hc_A2 hc_t4, boxIntegral_sub hc_A1 hc_t3, boxIntegral_add hc_Q hc_half,
      boxIntegral_congr fun r ↦ mul_comm _ (δM r), boxIntegral_congr fun r ↦ mul_comm _ (δζ r),
      boxIntegral_congr fun r ↦ show ((1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2) * δρ r =
        (1 / 2 : ℝ) * (δρ r * ‖gradient (ψ t₀) r‖ ^ 2) by ring, boxIntegral_const_mul, heqK]
    linarith [hdiv1, hdiv2, hcyc, hnegsw, hpt_add]
  exact (hK_deriv.congr_of_eventuallyEq hK_eq).congr_deriv hfinal

lemma boxIntegral_wavePotEnergy_hasDerivAt (P : ComParams)
    {ρ wTilde ζ : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 2 (Function.uncurry wTilde) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hρ_ne : ∀ s ∈ I, ∀ r, ρ s r ≠ 0) :
    HasDerivAt (fun s ↦ boxIntegral (fun r ↦
        P.sigma ^ 2 * wTilde s r ^ 2 / (2 * ρ s r) + P.rhoRef * ζ s r ^ 2 / (2 * P.froude ^ 2)))
      (boxIntegral (fun r ↦
        -(P.sigma ^ 2 * wTilde t₀ r ^ 2 / (2 * ρ t₀ r ^ 2)) * partialTime ρ t₀ r +
        (wTilde t₀ r / ρ t₀ r) * partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r +
        (P.rhoRef * ζ t₀ r / P.froude ^ 2) * partialTime ζ t₀ r)) t₀ := by
  let V : ℝ → PlanarVec → ℝ := fun s r ↦
    P.sigma ^ 2 * wTilde s r ^ 2 / (2 * ρ s r) + P.rhoRef * ζ s r ^ 2 / (2 * P.froude ^ 2)
  have hV_cd : ContDiffOn ℝ 1 (Function.uncurry V) (I ×ˢ univ) :=
    (((contDiffOn_const (c := P.sigma ^ 2)).mul ((hw_reg.of_le one_le_two).pow 2)).div
      ((contDiffOn_const (c := (2 : ℝ))).mul (hρ_reg.of_le one_le_two))
      fun q hq ↦ mul_ne_zero two_ne_zero (hρ_ne q.1 hq.1 q.2)).add
      (((contDiffOn_const (c := P.rhoRef)).mul ((hζ_reg.of_le one_le_two).pow 2)).div_const _)
  have hV_pt : ∀ r, partialTime V t₀ r =
      -(P.sigma ^ 2 * wTilde t₀ r ^ 2 / (2 * ρ t₀ r ^ 2)) * partialTime ρ t₀ r +
      (wTilde t₀ r / ρ t₀ r) * partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r +
      (P.rhoRef * ζ t₀ r / P.froude ^ 2) * partialTime ζ t₀ r := fun r ↦ by
    have hd_ρ := hasDerivAt_timeSlice_hc hI ht₀ (hρ_reg.of_le one_le_two) (r := r)
    have hd_w := hasDerivAt_timeSlice_hc hI ht₀ (hw_reg.of_le one_le_two) (r := r)
    have hd_ζ := hasDerivAt_timeSlice_hc hI ht₀ (hζ_reg.of_le one_le_two) (r := r)
    have hd_M : partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r =
        P.sigma ^ 2 * partialTime wTilde t₀ r := by
      simp only [partialTime_apply, deriv_const_mul _ hd_w.differentiableAt]
    have h1 := ((hd_w.fun_pow 2).const_mul (P.sigma ^ 2)).fun_div (hd_ρ.const_mul 2)
      (mul_ne_zero two_ne_zero (hρ_ne t₀ ht₀ r))
    have h2 := ((hd_ζ.fun_pow 2).const_mul P.rhoRef).div_const (2 * P.froude ^ 2)
    rw [partialTime_apply, (h1.fun_add h2).deriv, hd_M]; field_simp [hρ_ne t₀ ht₀ r]; ring
  exact (boxIntegral_hasDerivAt hI ht₀ hV_cd).congr_deriv (boxIntegral_congr hV_pt)

/-- Exact first variation of `printedTpvHamiltonian` (`\eqref{QPV-sys-erg}`): along any smooth
elliptic variation family solving $\nabla \cdot (\rho_\varepsilon \nabla \psi_\varepsilon) =
Q_\varepsilon - J(\sigma^2 \widetilde{w}_\varepsilon, \zeta_\varepsilon)$, the variational
derivatives are $(\psi, \frac{1}{2}|\nabla\psi|^2 - \frac{\sigma^2\widetilde{w}^2}{2\rho^2},
\frac{\widetilde{w}}{\rho} - J(\zeta, \psi), J(\sigma^2\widetilde{w}, \psi) +
\frac{\rho_{\mathrm{ref}}\zeta}{Fr^2})$. -/
theorem printedTpvHamiltonian_firstVariation (P : ComParams)
    {ψ ρ wTilde ζ Q : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hψ_reg : ContDiffOn ℝ 3 (Function.uncurry ψ) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 2 (Function.uncurry wTilde) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hQ_reg : ContDiffOn ℝ 1 (Function.uncurry Q) (I ×ˢ univ))
    (hρ_ne : ∀ s ∈ I, ∀ r, ρ s r ≠ 0)
    (hell : ∀ s ∈ I, ∀ r, divRhoGrad (ρ s) (ψ s) r = Q s r - waveTpv P (wTilde s) (ζ s) r)
    (hz_ρ : ∀ s ∈ I, IsZonalPeriodic (ρ s))
    (hz_ψ0 : ∀ s ∈ I, IsZonalPeriodic (partialSpace 0 (ψ s)))
    (hz_ψ : ∀ s ∈ I, IsZonalPeriodic (ψ s))
    (hz_w : ∀ s ∈ I, IsZonalPeriodic (wTilde s))
    (hz_ζ : ∀ s ∈ I, IsZonalPeriodic (ζ s))
    (hbc : (∀ s ∈ I, VanishesOnChannelWalls (ψ s)) ∨
      (∀ s ∈ I, IsMeridionalPeriodic (ρ s) ∧ IsMeridionalPeriodic (partialSpace 1 (ψ s)) ∧
        IsMeridionalPeriodic (ψ s) ∧ IsMeridionalPeriodic (wTilde s) ∧
        IsMeridionalPeriodic (ζ s))) :
    HasDerivAt (fun s ↦ printedTpvHamiltonian P (ψ s) (ρ s) (wTilde s) (ζ s) (Q s))
      (boxIntegral (fun r ↦
        ψ t₀ r * partialTime Q t₀ r +
        ((1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2 -
          P.sigma ^ 2 * wTilde t₀ r ^ 2 / (2 * ρ t₀ r ^ 2)) * partialTime ρ t₀ r +
        (wTilde t₀ r / ρ t₀ r - jacobian2D (ζ t₀) (ψ t₀) r) *
          partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r +
        (jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde t₀ y) (ψ t₀) r +
          P.rhoRef * ζ t₀ r / P.froude ^ 2) * partialTime ζ t₀ r)) t₀ := by
  have hM_reg : ContDiffOn ℝ 2
      (Function.uncurry (fun s y ↦ P.sigma ^ 2 * wTilde s y)) (I ×ˢ univ) :=
    (contDiffOn_const (c := P.sigma ^ 2)).mul hw_reg
  have hf := boxIntegral_half_fluidEnergy_hasDerivAt P hI ht₀ hψ_reg hρ_reg hw_reg hζ_reg hQ_reg
    hell hz_ρ hz_ψ0 hz_ψ hz_w hz_ζ hbc
  have hv := boxIntegral_wavePotEnergy_hasDerivAt P hI ht₀ hρ_reg hw_reg hζ_reg hρ_ne
  have h_eq : (fun s ↦ printedTpvHamiltonian P (ψ s) (ρ s) (wTilde s) (ζ s) (Q s)) =ᶠ[𝓝 t₀]
      fun s ↦ boxIntegral (fun r ↦ (1 / 2 : ℝ) *
        (Q s r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde s y) (ζ s) r) * ψ s r) +
      boxIntegral (fun r ↦ P.sigma ^ 2 * wTilde s r ^ 2 / (2 * ρ s r) +
        P.rhoRef * ζ s r ^ 2 / (2 * P.froude ^ 2)) :=
    Filter.eventually_of_mem (hI.mem_nhds ht₀) fun s hs ↦ by
      have hρs := (contDiff_slice_hc (m := 2) hI hs hρ_reg).of_le one_le_two
      have hψs := (contDiff_slice_hc (m := 3) hI hs hψ_reg).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
      have hws := (contDiff_slice_hc (m := 2) hI hs hw_reg).of_le one_le_two
      have hζs := (contDiff_slice_hc (m := 2) hI hs hζ_reg).of_le one_le_two
      have hc1 := continuous_halfFluidTerm P hρs hψs (hell s hs)
      have h2 := potTerm_simpl_eq P (wTilde s) (ζ s) (ρ s) (hρ_ne s hs)
      have hc2 := continuous_wavePotEnergy P hρs.continuous hws.continuous hζs.continuous
        (hρ_ne s hs)
      dsimp only
      rw [printedTpvHamiltonian_apply, boxIntegral_add hc1 (by simpa [h2] using hc2), h2]
  have hρ_cd := (contDiff_slice_hc (m := 2) hI ht₀ hρ_reg).of_le one_le_two
  have hψ_cd := (contDiff_slice_hc (m := 3) hI ht₀ hψ_reg).of_le
    (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hw_cd := (contDiff_slice_hc (m := 2) hI ht₀ hw_reg).of_le one_le_two
  have hζ_cd := (contDiff_slice_hc (m := 2) hI ht₀ hζ_reg).of_le one_le_two
  have hδρ_c := (contDiff_partialTime_hc hI ht₀ hρ_reg).continuous
  have hδM_c := (contDiff_partialTime_hc (m := 1) hI ht₀ hM_reg).continuous
  have hδζ_c := (contDiff_partialTime_hc hI ht₀ hζ_reg).continuous
  have hδQ_c := (contDiff_partialTime_hc (m := 0) hI ht₀ hQ_reg).continuous
  have hcA : Continuous (fun r ↦ ψ t₀ r * partialTime Q t₀ r +
      ((1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2) * partialTime ρ t₀ r -
      jacobian2D (ζ t₀) (ψ t₀) r * partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r +
      jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde t₀ y) (ψ t₀) r * partialTime ζ t₀ r) :=
    (((hψ_cd.continuous.mul hδQ_c).add
      ((continuous_const.mul ((hψ_cd.continuous_gradient (by norm_num)).norm.pow 2)).mul
        hδρ_c)).sub
      ((continuous_jacobian2D_hc hζ_cd (hψ_cd.of_le one_le_two)).mul hδM_c)).add
      ((continuous_jacobian2D_hc (contDiff_const.mul hw_cd) (hψ_cd.of_le one_le_two)).mul hδζ_c)
  have hcB : Continuous (fun r ↦
      -(P.sigma ^ 2 * wTilde t₀ r ^ 2 / (2 * ρ t₀ r ^ 2)) * partialTime ρ t₀ r +
      (wTilde t₀ r / ρ t₀ r) * partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r +
      (P.rhoRef * ζ t₀ r / P.froude ^ 2) * partialTime ζ t₀ r) :=
    ((((continuous_const.mul (hw_cd.continuous.pow 2)).div
        (continuous_const.mul (hρ_cd.continuous.pow 2))
        fun r ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hρ_ne t₀ ht₀ r))).neg.mul hδρ_c).add
      ((hw_cd.continuous.div hρ_cd.continuous (hρ_ne t₀ ht₀)).mul hδM_c)).add
      (((continuous_const.mul hζ_cd.continuous).div_const _).mul hδζ_c)
  refine ((hf.add hv).congr_of_eventuallyEq h_eq).congr_deriv ?_
  rw [← boxIntegral_add hcA hcB]; exact boxIntegral_congr fun r ↦ by ring

end Papers.arxiv_2202_04446

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, Nguyen Dat Thuc, Ajith
   Gunaratne, "Analysis and simulation of a variational stabilization for the Helmholtz equation
   with noisy Cauchy data", arXiv:2206.11323 (v2), https://arxiv.org/abs/2206.11323, DOI:
   https://doi.org/10.1007/s10543-023-00978-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11323.WeakSolutionUniqueness

/-!
# Iterative Linearization Scheme Definitions (`arXiv:2206.11323v2`, Section 4)

This module defines the Banach space `UpsilonSpace xbar := C([0, x̄]; L²(0, 1))`, continuous
restriction and observation maps, and the weak-solution predicates `IsIterativeStep` and
`IsIterativeSequence` for the iterative linearization scheme `\eqref{iterative}` in Section 4
(`elsarticle-template.tex:L794--814`) of `arXiv:2206.11323v2`.

## Main definitions

* `UpsilonSpace xbar`: canonical Banach space `C([0, x̄]; L²(0, 1))` (`\Upsilon_{\overline{x}}`).
* `restrictUpsilon`: restriction of `C([0, 1]; L²(0, 1))` to `UpsilonSpace xbar` for `x̄ ≤ 1`.
* `h01ValCont`, `h01GradCont`, `operatorPCont`: continuous `L²(0, 1)`-valued trajectories
  associated with `u ∈ C([0, 1]; H¹₀(0, 1))`.
* `IsIterativeStep`: single weak wave-equation step `\eqref{iterative}` computing `u^{ε, q+1}`
  from `u^{ε, q}`.
* `IsIterativeSequence`: full iterative sequence `{u^{ε, q}}_{q ∈ ℕ}` starting from
  `u^{ε, 0}(x, ·) = u₀^ε`.
* `iterBeta`: modal right-hand-side coefficient `k² - p_j` of `k² I - P_ε` on `dirichletSineL2 j`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11323

open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- The Banach space `\Upsilon_{\overline{x}} = C([0, \overline{x}]; L^2(0, 1))` from Section 4
(`elsarticle-template.tex:L806`). -/
abbrev UpsilonSpace (xbar : ℝ) : Type :=
  C(Set.Icc (0 : ℝ) xbar, UnitIntervalL2)

/-- Continuous restriction from `C([0, 1]; L²(0, 1))` to `UpsilonSpace xbar` for `xbar ≤ 1`. -/
def restrictUpsilon {xbar : ℝ} (hxbar : xbar ≤ 1)
    (f : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)) : UpsilonSpace xbar :=
  ⟨fun x ↦ f ⟨x.1, x.2.1, x.2.2.trans hxbar⟩,
    f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩

/-- Pointwise evaluation of `restrictUpsilon`. -/
@[simp]
theorem restrictUpsilon_apply {xbar : ℝ} (hxbar : xbar ≤ 1)
    (f : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)) (x : Set.Icc (0 : ℝ) xbar) :
    restrictUpsilon hxbar f x = f ⟨x.1, x.2.1, x.2.2.trans hxbar⟩ := by rfl

/-- Linearity of `restrictUpsilon` under subtraction. -/
theorem restrictUpsilon_sub {xbar : ℝ} (hxbar : xbar ≤ 1)
    (f g : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)) :
    restrictUpsilon hxbar (f - g) = restrictUpsilon hxbar f - restrictUpsilon hxbar g := by
  ext x; rfl

/-- Pointwise norm control by the `UpsilonSpace` supremum norm. -/
theorem norm_eval_le_norm_restrictUpsilon {xbar : ℝ} (hxbar : xbar ≤ 1)
    (f : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)) (x : Set.Icc (0 : ℝ) xbar) :
    ‖f ⟨x.1, x.2.1, x.2.2.trans hxbar⟩‖ ≤ ‖restrictUpsilon hxbar f‖ :=
  ContinuousMap.norm_coe_le_norm (restrictUpsilon hxbar f) x

/-- Supremum norm characterization for `restrictUpsilon`. -/
theorem norm_restrictUpsilon_le_iff {xbar : ℝ} (hxbar : xbar ≤ 1)
    (f : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)) {C : ℝ} (hC : 0 ≤ C) :
    ‖restrictUpsilon hxbar f‖ ≤ C ↔
      ∀ x : Set.Icc (0 : ℝ) xbar, ‖f ⟨x.1, x.2.1, x.2.2.trans hxbar⟩‖ ≤ C :=
  ContinuousMap.norm_le (restrictUpsilon hxbar f) hC

/-- Continuous `L²(0, 1)`-valued trajectory `x ↦ u(x, ·)` for `u ∈ C([0, 1]; H¹₀(0, 1))`. -/
def h01ValCont (u : C(Set.Icc (0 : ℝ) 1, H01Unit)) : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2) :=
  ⟨fun x ↦ h01ValL (u x), h01ValL.continuous.comp u.continuous⟩

/-- Evaluation of `h01ValCont`. -/
@[simp]
theorem h01ValCont_apply (u : C(Set.Icc (0 : ℝ) 1, H01Unit)) (x : Set.Icc (0 : ℝ) 1) :
    h01ValCont u x = h01ValL (u x) := by rfl

/-- Continuous `y`-derivative trajectory `x ↦ u_y(x, ·)` in `L²(0, 1)` for
`u ∈ C([0, 1]; H¹₀(0, 1))`. -/
def h01GradCont (u : C(Set.Icc (0 : ℝ) 1, H01Unit)) : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2) :=
  ⟨fun x ↦ h01GradL (u x), h01GradL.continuous.comp u.continuous⟩

/-- Evaluation of `h01GradCont`. -/
@[simp]
theorem h01GradCont_apply (u : C(Set.Icc (0 : ℝ) 1, H01Unit)) (x : Set.Icc (0 : ℝ) 1) :
    h01GradCont u x = h01GradL (u x) := by rfl

/-- Continuous `P_ε`-image trajectory `x ↦ P_ε u(x, ·)` in `L²(0, 1)` for
`u ∈ C([0, 1]; H¹₀(0, 1))`. -/
def operatorPCont (k γ : ℝ) (u : C(Set.Icc (0 : ℝ) 1, H01Unit)) :
    C(Set.Icc (0 : ℝ) 1, UnitIntervalL2) :=
  ⟨fun x ↦ operatorP k γ (h01ValL (u x)),
    (operatorP k γ).continuous.comp (h01ValL.continuous.comp u.continuous)⟩

/-- Evaluation of `operatorPCont`. -/
@[simp]
theorem operatorPCont_apply (k γ : ℝ) (u : C(Set.Icc (0 : ℝ) 1, H01Unit))
    (x : Set.Icc (0 : ℝ) 1) :
    operatorPCont k γ u x = operatorP k γ (h01ValL (u x)) := by rfl

/-- Modal coupling coefficient `β_j` of the bounded operator `k² I - P_ε` on `dirichletSineL2 j`:
`k² + 2 λ_{j,k}` when `0 ≤ λ_{j,k} ≤ (log γ)²` and `k²` otherwise. -/
def iterBeta (k γ : ℝ) (j : ℕ) : ℝ :=
  if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then k ^ 2 + 2 * eigenFreq k j
  else k ^ 2

/-- Non-negativity of `iterBeta k γ j`. -/
theorem iterBeta_nonneg (k γ : ℝ) (j : ℕ) : 0 ≤ iterBeta k γ j := by
  unfold iterBeta
  split_ifs with h
  · linarith [sq_nonneg k, h.1]
  · exact sq_nonneg k

/-- Uniform upper bound `iterBeta k γ j ≤ k² + 2 (log γ)²` independent of the mode index `j`. -/
theorem iterBeta_le (k γ : ℝ) (j : ℕ) : iterBeta k γ j ≤ k ^ 2 + 2 * (Real.log γ) ^ 2 := by
  unfold iterBeta
  split_ifs with h
  · linarith [h.2]
  · linarith [sq_nonneg (Real.log γ)]

/-- Exact compatibility of `iterBeta` with the stabilized weak-solution modal frequency:
`iterBeta k γ j - μ_j = weakSolution_ode_coeff_freq k γ j`. -/
theorem iterBeta_sub_dirichletEigenvalue (k γ : ℝ) (j : ℕ) :
    iterBeta k γ j - dirichletEigenvalue j = weakSolution_ode_coeff_freq k γ j := by
  rw [iterBeta, weakSolution_ode_coeff_freq_def, eigenFreq_def]
  split_ifs <;> ring

/-- Modal decomposition `β_j + p_j = k²` corresponding to `(k² I - P_ε) + P_ε = k² I` on
`dirichletSineL2 j`. -/
theorem iterBeta_add_operatorP_coeff (k γ : ℝ) (j : ℕ) :
    iterBeta k γ j +
      (if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then
        -2 * eigenFreq k j else 0) = k ^ 2 := by
  unfold iterBeta
  split_ifs <;> ring

/-- Single weak wave-equation step `\eqref{iterative}` (`elsarticle-template.tex:L797--803`):
`u^{ε, q+1}_{xx} - u^{ε, q+1}_{yy} + P_ε u^{ε, q} = k² u^{ε, q}`, with homogeneous `y`-Dirichlet
boundary conditions and Cauchy data `u^{ε, q+1}(0, ·) = u₀^ε`, `u^{ε, q+1}_x(0, ·) = 0`. -/
structure IsIterativeStep (k γ : ℝ) (u0ε : H1Unit)
    (prev : C(Set.Icc (0 : ℝ) 1, H01Unit))
    (uNext : C(Set.Icc (0 : ℝ) 1, H01Unit))
    (uNextX : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
    (uNextXX : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) : Prop where
  /-- `uNextX` is the `x`-derivative of `uNext` in `L²(0, 1)`. -/
  hasDeriv_u : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun t ↦ h01ValL (uNext (proj01 t))) (uNextX (proj01 x)) (Set.Icc 0 1) x
  /-- `uNextXX` is the weak `x`-derivative of `uNextX` in `(H¹(0, 1))'`. -/
  hasWeakDeriv_ux : TauCeti.HasWeakLineDerivOn MeasureTheory.volume unitIntervalOpen
    (fun t ↦ l2ToH1Dual (uNextX (proj01 t))) (uNextXX : ℝ → H1UnitDual) 1
  /-- Weak variational identity for `\eqref{iterative}` tested against all `ψ ∈ H¹₀(0, 1)`. -/
  weak_eq : ∀ ψ : H01Unit,
    ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      uNextXX x (h01InclL ψ) +
        ⟪h01GradL (uNext (proj01 x)), h01GradL ψ⟫ +
        ⟪operatorP k γ (h01ValL (prev (proj01 x))), h01ValL ψ⟫ =
        k ^ 2 * ⟪h01ValL (prev (proj01 x)), h01ValL ψ⟫
  /-- Initial value `u^{ε, q+1}(0, ·) = u₀^ε` in `H¹(0, 1)`. -/
  init_val : h01InclL (uNext ⟨0, left_mem_Icc.mpr zero_le_one⟩) = u0ε
  /-- Initial `x`-derivative `∂_x u^{ε, q+1}(0, ·) = 0` in `L²(0, 1)`. -/
  init_deriv : uNextX ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0

/-- Full iterative sequence `{u^{ε, q}}_{q ∈ ℕ}` of `\eqref{iterative}`
(`elsarticle-template.tex:L796--804`) initialized with the constant-in-`x` guess
`u^{ε, 0}(x, ·) = u₀^ε` (`u^{ε, 0}_x = 0`). -/
structure IsIterativeSequence (k γ : ℝ) (u0ε : H01Unit)
    (seqU : ℕ → C(Set.Icc (0 : ℝ) 1, H01Unit))
    (seqUx : ℕ → C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
    (seqUxx : ℕ → Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) : Prop where
  /-- Initial guess `u^{ε, 0}(x, ·) = u₀^ε` (L804). -/
  init_zero : ∀ x : Set.Icc (0 : ℝ) 1, seqU 0 x = u0ε
  /-- Zero `x`-derivative of the constant-in-`x` initial guess `u^{ε, 0}`. -/
  init_zero_x : ∀ x : Set.Icc (0 : ℝ) 1, seqUx 0 x = 0
  /-- Iterative step `\eqref{iterative}` from `q` to `q + 1` for every `q ∈ ℕ`. -/
  step : ∀ q : ℕ, IsIterativeStep k γ (h01InclL u0ε) (seqU q)
    (seqU (q + 1)) (seqUx (q + 1)) (seqUxx (q + 1))

end Papers.arxiv_2206_11323

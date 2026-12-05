module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards,
   "Hoffmann-J{\o}rgensen Inequalities for Random Walks on the Cone of Positive Definite
   Matrices", arXiv:2206.10138, https://arxiv.org/abs/2206.10138. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10138.RandomWalk
public import TauCeti.Probability.Distributions.Wishart.Nonsingular
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Independence.Integration

/-!
# Wishart Random Walks, Tail Reductions, and Strict Log-Convexity

This module formalizes Section 4 of Bagyan and Richards
(`arXiv:2206.10138`):

* The standard Wishart distribution `W_m(a, I_m)` (`IsWishartStd`, Eq. `\label{wishart_pdf}`)
  bridged to `TauCeti.Probability.nonsingularWishartMeasure (2 * a) 1` and
  `TauCeti.multivariateGamma`, together with the normalizing constant `c_m`
  (`wishartNormConst`, Eq. `\label{cm_psi2}`).
* The extreme-eigenvalue Pfaffian integrals `F_{a+j}`, `F_{a+i,a+j}`, `r_{ij}`, `R`, `R_l`,
  `H`, `H_l`, and `ρ_m(u, v)` (`wishartExtremeEigFactor`, Eq. `\label{rho_function}`), and the
  complete unconditional probabilistic reduction of Proposition 4.1 (`\label{prop_Mn_bound}`,
  Eq. `\label{Mn_surviv_func_bound2}`).
* The MGF recursion `ξ_j(v) ≤ [ξ_1(v)]^j` (`mgf_riemannianDist_partialConeProd_le`,
  Eq. `\label{xi_j_bound}`), Chernoff bound (`prob_maxWalkDist_gt_le_mgf`,
  Eq. `\label{E_Un_bound}`), Selberg factor `I_m(θ)` (`selbergFactorI`, Eq. `\label{I_theta}`),
  feasible region `𝒟` (`feasibleParamSet`, Eq. `\label{D_set}`), kernel `K(v, θ)` (`kernelK`,
  Eq. `\label{Kvtheta_function}`), and objective `G(v, θ)` (`objectiveG`,
  Eq. `\label{Gvtheta_function}`) from Proposition 4.2.
* **Proposition 4.4(i)** (`\label{prop_convexity}`, lines 745): strict log-convexity of
  `K(v, θ)` jointly in `(v, θ) ∈ 𝒟` and separately in each variable (the unconditional proof of
  Proposition 4.4(ii)–(iii) and Proposition 4.2 is formalized in
  `Papers.arxiv_2206_10138.WishartTailBounds`).
* The unconditional Bonferroni, Cauchy–Schwarz determinant, and distributional product
  reductions of Proposition 4.5 (`\label{prop_Un_cdf_bound}`, lines 789–813).

## Source correspondence

* `main.tex`, Section 4, lines 445–837:
  - Eq. `\label{wishart_pdf}` (line 458), Eq. `\label{cm_psi2}` (line 474);
  - Proposition 4.1 (`\label{prop_Mn_bound}`, lines 496–552, Eq. `\label{Mn_surviv_func_bound2}`);
  - Proposition 4.2 (`\label{prop_Un_bound}`, lines 584–725, Eqs. `\label{I_theta}`–
    `\label{E_Un_bound}`);
  - Proposition 4.4(i) (`\label{prop_convexity}`, line 745);
  - Proposition 4.5 (`\label{prop_Un_cdf_bound}`, lines 775–832, Eq. `\label{Un_Bonferroni}`).

## Formalization notes

* In Proposition 4.4 (line 757), the paper writes `φ_2(λ) = (2a - m - 1) θ log λ` inside the
  exponential integrand where `θ` is a variable parameter rather than a fixed measure exponent;
  grouping `(2a - m - 1) θ log λ - θ λ = θ ((2a - m - 1) log λ - λ)` exhibits the exponent as
  strictly affine in `(v, θ)` (documented in `Papers/arxiv_2206_10138/README.md`).
* Proposition 4.2 and Proposition 4.4(ii)–(iii) require `(2a - m - 1)(1 - θ) + 1 > 0` for the
  Selberg integral `I_m(θ)` (Eq. `\label{selberg1}`) to converge, which holds on all of `(0, 1)`
  for `a ≥ m / 2` and on `selbergValidTheta m a` for `(m - 1) / 2 < a < m / 2` (formalized in
  `Papers.arxiv_2206_10138.WishartTailBounds`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2206_10138

variable {m : ℕ} {a : ℝ}

/-! ### Wishart distribution `W_m(a, I_m)` and normalizing constant `c_m` -/

/-- A random matrix `X : Ω → TauCeti.PosDefMatrix m` has the standard Wishart distribution
`W_m(a, I_m)` (Eq. `\label{wishart_pdf}`, line 458), i.e. `nonsingularWishartMeasure (2 * a) 1`
in `TauCeti`'s degrees-of-freedom parameterization `n = 2a`. -/
def IsWishartStd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → TauCeti.PosDefMatrix m) (a : ℝ) : Prop :=
  HasLaw (fun ω ↦ (X ω).1)
    (TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ)) P

@[simp]
theorem isWishartStd_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → TauCeti.PosDefMatrix m) (a : ℝ) :
    IsWishartStd P X a ↔
      HasLaw (fun ω ↦ (X ω).1)
        (TauCeti.Probability.nonsingularWishartMeasure (2 * a)
          (1 : Matrix (Fin m) (Fin m) ℝ)) P := by
  rfl

/-- **Wishart density formula** (Eq. `\label{wishart_pdf}`, line 458): at any `x ∈ 𝒫_m`, the
`TauCeti` Wishart PDF with `n = 2a` and scale `I_m` equals
`(det x)^{a - (m + 1)/2} exp(-tr(x)/2) / (2^{ma} Γ_m(a))`. -/
theorem wishartPDF_eq_paper (m : ℕ) (a : ℝ) (x : TauCeti.PosDefMatrix m) :
    TauCeti.Probability.nonsingularWishartPDFReal (2 * a)
      (1 : Matrix (Fin m) (Fin m) ℝ) x.1 =
      ((x : Matrix (Fin m) (Fin m) ℝ).det) ^ (a - ((m : ℝ) + 1) / 2) *
        Real.exp (-((x : Matrix (Fin m) (Fin m) ℝ).trace) / 2) /
        (2 ^ ((m : ℝ) * a) * TauCeti.multivariateGamma m a) := by
  rw [TauCeti.Probability.nonsingularWishartPDFReal_of_posDef (2 * a) _ x.2]
  have hexp1 : ((2 * a - (m : ℝ) - 1) / 2) = a - ((m : ℝ) + 1) / 2 := by ring
  have hexp3 : (2 * a / 2) = a := by ring
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  simp only [hexp1, hexp3, h1, Matrix.one_mul, Matrix.det_one, Real.one_rpow, mul_one]
  ring_nf

/-- Normalizing constant `c_m = π^{m^2 / 2} / (2^{ma} m! Γ_m(a) Γ_m(m / 2))`
(Eq. `\label{cm_psi2}`, line 474). -/
def wishartNormConst (m : ℕ) (a : ℝ) : ℝ :=
  Real.pi ^ (((m : ℝ) ^ 2) / 2) /
    (2 ^ ((m : ℝ) * a) * (Nat.factorial m : ℝ) *
      TauCeti.multivariateGamma m a * TauCeti.multivariateGamma m ((m : ℝ) / 2))

theorem wishartNormConst_def (m : ℕ) (a : ℝ) :
    wishartNormConst m a =
      Real.pi ^ (((m : ℝ) ^ 2) / 2) /
        (2 ^ ((m : ℝ) * a) * (Nat.factorial m : ℝ) *
          TauCeti.multivariateGamma m a * TauCeti.multivariateGamma m ((m : ℝ) / 2)) := by
  rfl

/-! ### Extreme-eigenvalue Pfaffian integrals and Proposition 4.1 reduction -/

/-- Single integral `F_{a+j}(u, v) = ∫_u^v t^{a + j - (m + 1)/2} exp(-t/2) dt` (line 478). -/
def wishartEigSingleInt (m : ℕ) (a : ℝ) (j : ℕ) (u v : ℝ) : ℝ :=
  ∫ t in u..v, t ^ (a + (j : ℝ) - ((m : ℝ) + 1) / 2) * Real.exp (-t / 2)

theorem wishartEigSingleInt_def (m : ℕ) (a : ℝ) (j : ℕ) (u v : ℝ) :
    wishartEigSingleInt m a j u v =
      ∫ t in u..v, t ^ (a + (j : ℝ) - ((m : ℝ) + 1) / 2) * Real.exp (-t / 2) := by
  unfold wishartEigSingleInt; rfl

/-- Iterated integral `F_{a+i, a+j}(u, v) = ∫_u^v t^{a + j - (m + 1)/2} exp(-t/2) F_{a+i}(u, t) dt`
(line 479). -/
def wishartEigDoubleInt (m : ℕ) (a : ℝ) (i j : ℕ) (u v : ℝ) : ℝ :=
  ∫ t in u..v,
    t ^ (a + (j : ℝ) - ((m : ℝ) + 1) / 2) * Real.exp (-t / 2) * wishartEigSingleInt m a i u t

theorem wishartEigDoubleInt_def (m : ℕ) (a : ℝ) (i j : ℕ) (u v : ℝ) :
    wishartEigDoubleInt m a i j u v =
      ∫ t in u..v,
        t ^ (a + (j : ℝ) - ((m : ℝ) + 1) / 2) * Real.exp (-t / 2) *
          wishartEigSingleInt m a i u t := by
  unfold wishartEigDoubleInt; rfl

/-- Skew-symmetric matrix entry `r_{ij}(u, v) = F_{a+i, a+j}(u, v) - F_{a+j, a+i}(u, v)`
(0-indexed `i, j : Fin m`, corresponding to 1-indexed `F_{a+i-1, a+j-1} - F_{a+j-1, a+i-1}` on
line 483). -/
def wishartPfaffianEntry (m : ℕ) (a u v : ℝ) (i j : Fin m) : ℝ :=
  wishartEigDoubleInt m a i.val j.val u v - wishartEigDoubleInt m a j.val i.val u v

theorem wishartPfaffianEntry_def (m : ℕ) (a u v : ℝ) (i j : Fin m) :
    wishartPfaffianEntry m a u v i j =
      wishartEigDoubleInt m a i.val j.val u v - wishartEigDoubleInt m a j.val i.val u v := by
  unfold wishartPfaffianEntry; rfl

/-- Matrix `R = (r_{ij}(u, v))` (line 485). -/
def wishartPfaffianMatrix (m : ℕ) (a u v : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of (wishartPfaffianEntry m a u v)

theorem wishartPfaffianMatrix_def (m : ℕ) (a u v : ℝ) :
    wishartPfaffianMatrix m a u v = Matrix.of (wishartPfaffianEntry m a u v) := by
  unfold wishartPfaffianMatrix; rfl

/-- Principal submatrix `R_l` obtained by deleting row and column `l` from `R` (line 487). -/
def wishartPfaffianSubmatrix (m : ℕ) (a u v : ℝ) (l : Fin m) :
    Matrix {i : Fin m // i ≠ l} {j : Fin m // j ≠ l} ℝ :=
  (wishartPfaffianMatrix m a u v).submatrix Subtype.val Subtype.val

theorem wishartPfaffianSubmatrix_def (m : ℕ) (a u v : ℝ) (l : Fin m) :
    wishartPfaffianSubmatrix m a u v l =
      (wishartPfaffianMatrix m a u v).submatrix Subtype.val Subtype.val := by
  unfold wishartPfaffianSubmatrix; rfl

/-- Pfaffian `H(u, v) = [det(R)]^{1/2}` (line 491). -/
def wishartPfaffianH (m : ℕ) (a u v : ℝ) : ℝ :=
  √(wishartPfaffianMatrix m a u v).det

theorem wishartPfaffianH_def (m : ℕ) (a u v : ℝ) :
    wishartPfaffianH m a u v = √(wishartPfaffianMatrix m a u v).det := by
  unfold wishartPfaffianH; rfl

/-- Principal minor Pfaffian `H_l(u, v) = [det(R_l)]^{1/2}` (line 492). -/
def wishartPfaffianHl (m : ℕ) (a u v : ℝ) (l : Fin m) : ℝ :=
  √(wishartPfaffianSubmatrix m a u v l).det

theorem wishartPfaffianHl_def (m : ℕ) (a u v : ℝ) (l : Fin m) :
    wishartPfaffianHl m a u v l = √(wishartPfaffianSubmatrix m a u v l).det := by
  unfold wishartPfaffianHl; rfl

/-- Extreme-eigenvalue factor `ρ_m(u, v)` in Proposition 4.1 (Eq. `\label{rho_function}`,
lines 506–510). -/
def wishartExtremeEigFactor (m : ℕ) (a u v : ℝ) : ℝ :=
  if Even m then
    wishartPfaffianH m a u v
  else
    ∑ j : Fin m, (-1 : ℝ) ^ j.val * wishartEigSingleInt m a j.val u v *
      wishartPfaffianHl m a u v j

theorem wishartExtremeEigFactor_def (m : ℕ) (a u v : ℝ) :
    wishartExtremeEigFactor m a u v =
      if Even m then
        wishartPfaffianH m a u v
      else
        ∑ j : Fin m, (-1 : ℝ) ^ j.val * wishartEigSingleInt m a j.val u v *
          wishartPfaffianHl m a u v j := by
  unfold wishartExtremeEigFactor; rfl

/-- **Eigenvalue box bound** (Eq. `\label{Mn_bound_ineq}`, lines 525–538): for `m ≥ 1` and
`t ≥ 0`, if every eigenvalue `λ_i(A)` lies in `[exp(-t / √m), exp(t / √m)]`, then
`d_R(I_m, A) ≤ t`. -/
theorem riemannianDist_posDefOne_le_of_eigenvalues_mem_Icc (hm : 0 < m)
    (A : TauCeti.PosDefMatrix m) {t : ℝ} (ht : 0 ≤ t)
    (heig : ∀ i : Fin m,
      Real.exp (-t / √(m : ℝ)) ≤ A.2.1.eigenvalues i ∧
        A.2.1.eigenvalues i ≤ Real.exp (t / √(m : ℝ))) :
    riemannianDist (posDefOne m) A ≤ t := by
  rw [riemannianDist_posDefOne_left]
  refine Real.sqrt_le_iff.mpr ⟨ht, ?_⟩
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Real.log (A.2.1.eigenvalues i) ^ 2 ≤ t ^ 2 / (m : ℝ) := by
    intro i _
    obtain ⟨hlo, hhi⟩ := heig i
    have hlog_lo : -t / √(m : ℝ) ≤ Real.log (A.2.1.eigenvalues i) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hlo
      rwa [Real.log_exp] at h1
    have hlog_hi : Real.log (A.2.1.eigenvalues i) ≤ t / √(m : ℝ) := by
      have h1 := Real.log_le_log (A.2.eigenvalues_pos i) hhi
      rwa [Real.log_exp] at h1
    have habs : |Real.log (A.2.1.eigenvalues i)| ≤ t / √(m : ℝ) := by
      rw [abs_le]
      refine ⟨?_, hlog_hi⟩
      linarith [neg_div (√(m : ℝ)) t]
    calc
      Real.log (A.2.1.eigenvalues i) ^ 2
        = |Real.log (A.2.1.eigenvalues i)| ^ 2 := (sq_abs _).symm
      _ ≤ (t / √(m : ℝ)) ^ 2 := by
        nlinarith [abs_nonneg (Real.log (A.2.1.eigenvalues i)),
          div_nonneg ht (Real.sqrt_nonneg (m : ℝ))]
      _ = t ^ 2 / (√(m : ℝ)) ^ 2 := by rw [div_pow]
      _ = t ^ 2 / (m : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg m)]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  calc
    ∑ i : Fin m, Real.log (A.2.1.eigenvalues i) ^ 2
      ≤ ∑ _i : Fin m, (t ^ 2 / (m : ℝ)) := Finset.sum_le_sum hterm
    _ = (m : ℝ) * (t ^ 2 / (m : ℝ)) := by simp
    _ = t ^ 2 := mul_div_cancel₀ _ hm_ne

/-- **Proposition 4.1 (unconditional probabilistic reduction)**
(Eq. `\label{Mn_surviv_func_bound2}`, lines 515–546): for i.i.d. random matrices `X_0, …, X_n`
in `𝒫_m` (`m ≥ 1`) and `t ≥ 0`,
`Pr(M_{n+1} > t) ≤ 1 - [Pr(∀ i, exp(-t/√m) ≤ λ_i(X_0) ≤ exp(t/√m))]^{n+1}`. -/
theorem prob_maxStepDist_gt_le_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hm : 0 < m) (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    P.real {ω | t < maxStepDist (fun k ↦ X k ω) n} ≤
      1 - (P.real {ω | ∀ i : Fin m,
        Real.exp (-t / √(m : ℝ)) ≤ (X 0 ω).2.1.eigenvalues i ∧
          (X 0 ω).2.1.eigenvalues i ≤ Real.exp (t / √(m : ℝ))}) ^ (n + 1) := by
  let E_le : Set Ω := {ω | maxStepDist (fun k ↦ X k ω) n ≤ t}
  let E_step : ℕ → Set Ω := fun j ↦ {ω | riemannianDist (posDefOne m) (X j ω) ≤ t}
  let E_box : Set Ω := {ω | ∀ i : Fin m,
    Real.exp (-t / √(m : ℝ)) ≤ (X 0 ω).2.1.eigenvalues i ∧
      (X 0 ω).2.1.eigenvalues i ≤ Real.exp (t / √(m : ℝ))}
  have hE_le_meas : MeasurableSet E_le :=
    measurableSet_le (measurable_maxStepDist hX n) measurable_const
  have hE_le_eq : E_le = ⋂ j ∈ Finset.range (n + 1), E_step j := by
    ext ω
    simp only [E_le, E_step, maxStepDist_le_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  have hind_events : iIndepSet E_step P := by
    have hproj : iIndepFun (fun j ω ↦ riemannianDist (posDefOne m) (X j ω)) P :=
      hindep.comp (fun _ A ↦ riemannianDist (posDefOne m) A)
        (fun _ ↦ measurable_riemannianDist.comp (measurable_const.prodMk measurable_id))
    have hsets := hproj.iIndepSets'
    refine hsets.iIndepSet_of_mem (fun j ↦ ?_) (fun j ↦ ?_)
    · exact ⟨Set.Iic t, measurableSet_Iic, rfl⟩
    · exact measurableSet_le (measurable_riemannianDist.comp (measurable_const.prodMk (hX j)))
        measurable_const
  have hprod : P.real E_le = ∏ j ∈ Finset.range (n + 1), P.real (E_step j) := by
    rw [hE_le_eq]
    have hmeas : ∀ j, MeasurableSet (E_step j) := fun j ↦
      measurableSet_le (measurable_riemannianDist.comp (measurable_const.prodMk (hX j)))
        measurable_const
    have h_en := (iIndepSet_iff_meas_biInter hmeas).mp hind_events (Finset.range (n + 1))
    simp only [Measure.real, h_en, ENNReal.toReal_prod]
  have hsame : ∀ j ∈ Finset.range (n + 1), P.real (E_step j) = P.real (E_step 0) := by
    intro j _
    have hid : IdentDistrib (fun ω ↦ riemannianDist (posDefOne m) (X j ω))
        (fun ω ↦ riemannianDist (posDefOne m) (X 0 ω)) P P :=
      (hident j).comp (measurable_riemannianDist.comp (measurable_const.prodMk measurable_id))
    simpa only [E_step, Measure.real, Set.preimage, Set.mem_Iic] using
      congrArg ENNReal.toReal (hid.measure_mem_eq measurableSet_Iic)
  have hE_le_pow : P.real E_le = (P.real (E_step 0)) ^ (n + 1) := by
    rw [hprod, Finset.prod_congr rfl hsame, Finset.prod_const, Finset.card_range]
  have hbox_sub : E_box ⊆ E_step 0 := fun ω hω ↦
    riemannianDist_posDefOne_le_of_eigenvalues_mem_Icc hm (X 0 ω) ht hω
  have hbox_le : P.real E_box ≤ P.real (E_step 0) :=
    measureReal_mono hbox_sub (measure_ne_top P _)
  have hcompl : {ω | t < maxStepDist (fun k ↦ X k ω) n} = E_leᶜ := by
    ext ω
    simp only [E_le, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hcompl, probReal_compl_eq_one_sub hE_le_meas, hE_le_pow]
  have hnonneg : 0 ≤ P.real E_box := measureReal_nonneg
  linarith [pow_le_pow_left₀ hnonneg hbox_le (n + 1)]

/-! ### MGF recursion, Selberg factor `I_m(θ)`, `K(v, θ)`, `G(v, θ)`, and Proposition 4.2 -/

/-- Selberg integral factor `I_m(θ)` (Eq. `\label{I_theta}`, line 563). -/
def selbergFactorI (m : ℕ) (a θ : ℝ) : ℝ :=
  (1 - θ) ^ (-(m : ℝ) * ((2 * a - (m : ℝ) - 1) * (1 - θ) + (m : ℝ))) *
    ∏ j ∈ Finset.range m,
      (Nat.factorial (j + 1) : ℝ) * Real.Gamma ((2 * a - (m : ℝ) - 1) * (1 - θ) + (j + 1 : ℝ))

theorem selbergFactorI_def (m : ℕ) (a θ : ℝ) :
    selbergFactorI m a θ =
      (1 - θ) ^ (-(m : ℝ) * ((2 * a - (m : ℝ) - 1) * (1 - θ) + (m : ℝ))) *
        ∏ j ∈ Finset.range m,
          (Nat.factorial (j + 1) : ℝ) *
            Real.Gamma ((2 * a - (m : ℝ) - 1) * (1 - θ) + (j + 1 : ℝ)) := by
  rfl

/-- Feasible parameter set `𝒟 = {(v, θ) : 0 ≤ v < (1/2)((2a - m - 1)θ + 1), 0 < θ < 1}`
(Eq. `\label{D_set}`, line 568). -/
def feasibleParamSet (m : ℕ) (a : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < ((2 * a - (m : ℝ) - 1) * p.2 + 1) / 2 ∧ 0 < p.2 ∧ p.2 < 1}

@[simp]
theorem mem_feasibleParamSet_iff (m : ℕ) (a : ℝ) (p : ℝ × ℝ) :
    p ∈ feasibleParamSet m a ↔
      0 ≤ p.1 ∧ p.1 < ((2 * a - (m : ℝ) - 1) * p.2 + 1) / 2 ∧ 0 < p.2 ∧ p.2 < 1 := by
  rfl

/-- One-dimensional kernel `K(v, θ) = ∫_0^∞ λ^{(2a - m - 1)θ} exp(2v |log λ| - θ λ) dλ`
(Eq. `\label{Kvtheta_function}`, line 573). -/
def kernelK (m : ℕ) (a v θ : ℝ) : ℝ :=
  ∫ l in Set.Ioi (0 : ℝ),
    l ^ ((2 * a - (m : ℝ) - 1) * θ) * Real.exp (2 * v * |Real.log l| - θ * l)

theorem kernelK_def (m : ℕ) (a v θ : ℝ) :
    kernelK m a v θ =
      ∫ l in Set.Ioi (0 : ℝ),
        l ^ ((2 * a - (m : ℝ) - 1) * θ) * Real.exp (2 * v * |Real.log l| - θ * l) := by
  rfl

/-- Objective function `G(v, θ) = 2 log c_m + log I_m(θ) + m log K(v, θ)`
(Eq. `\label{Gvtheta_function}`, line 578). -/
def objectiveG (m : ℕ) (a v θ : ℝ) : ℝ :=
  2 * Real.log (wishartNormConst m a) + Real.log (selbergFactorI m a θ) +
    (m : ℝ) * Real.log (kernelK m a v θ)

theorem objectiveG_def (m : ℕ) (a v θ : ℝ) :
    objectiveG m a v θ =
      2 * Real.log (wishartNormConst m a) + Real.log (selbergFactorI m a θ) +
        (m : ℝ) * Real.log (kernelK m a v θ) := by
  rfl

/-- **Logarithmic norm bound** (Eq. `\label{log_inequality}`, line 663):
`(∑_j (log λ_j)^2)^{1/2} ≤ ∑_j |log λ_j|`. -/
theorem sqrt_sum_sq_log_le_sum_abs_log (l : Fin m → ℝ) :
    √(∑ j : Fin m, Real.log (l j) ^ 2) ≤ ∑ j : Fin m, |Real.log (l j)| := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have hsq : ∑ j : Fin m, Real.log (l j) ^ 2 = ∑ j : Fin m, |Real.log (l j)| ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

/-- **Step distance bound** (lines 606–609):
`d_R(X_{j+1}^{-1}, S_j) ≤ d_R(I_m, X_{j+1}) + d_R(I_m, S_j)`. -/
theorem riemannianDist_inv_partialConeProd_le (X : ℕ → TauCeti.PosDefMatrix m) (j : ℕ) :
    riemannianDist (posDefInv (X (j + 1))) (partialConeProd X j) ≤
      riemannianDist (posDefOne m) (X (j + 1)) +
        riemannianDist (posDefOne m) (partialConeProd X j) := by
  calc
    riemannianDist (posDefInv (X (j + 1))) (partialConeProd X j)
      ≤ riemannianDist (posDefInv (X (j + 1))) (posDefOne m) +
          riemannianDist (posDefOne m) (partialConeProd X j) :=
        riemannianDist_triangle _ _ _
    _ = riemannianDist (posDefOne m) (X (j + 1)) +
          riemannianDist (posDefOne m) (partialConeProd X j) := by
        rw [riemannianDist_posDefInv_left]

/-- **MGF submultiplicativity** (Eq. `\label{xi_j_bound}`, lines 600–620): for i.i.d.
orthogonally invariant random matrices `X_k` and `v ≥ 0`, if `exp(v d_R(I_m, X_0))` is
integrable, then `∫ exp(v d_R(I_m, S_j)) dP ≤ (∫ exp(v d_R(I_m, X_0)) dP)^{j+1}`. -/
theorem mgf_riemannianDist_partialConeProd_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    {v : ℝ} (hv : 0 ≤ v)
    (hint0 : Integrable (fun ω ↦ Real.exp (v * riemannianDist (posDefOne m) (X 0 ω))) P) :
    ∀ j : ℕ,
      Integrable (fun ω ↦ Real.exp (v * riemannianDist (posDefOne m)
        (partialConeProd (fun k ↦ X k ω) j))) P ∧
      ∫ ω, Real.exp (v * riemannianDist (posDefOne m)
        (partialConeProd (fun k ↦ X k ω) j)) ∂P ≤
        (∫ ω, Real.exp (v * riemannianDist (posDefOne m) (X 0 ω)) ∂P) ^ (j + 1)
  | 0 => by
    simp only [partialConeProd_zero, zero_add, pow_one]
    exact ⟨hint0, le_rfl⟩
  | j + 1 => by
    obtain ⟨hint_j, hle_j⟩ := mgf_riemannianDist_partialConeProd_le hX hindep hident hinv hv hint0 j
    let f_step : TauCeti.PosDefMatrix m → ℝ :=
      fun A ↦ Real.exp (v * riemannianDist (posDefOne m) A)
    have hf_step_meas : Measurable f_step :=
      Real.measurable_exp.comp (measurable_const.mul
        (measurable_riemannianDist.comp (measurable_const.prodMk measurable_id)))
    have hid_next : IdentDistrib (fun ω ↦ f_step (X (j + 1) ω))
        (fun ω ↦ f_step (X 0 ω)) P P :=
      (hident (j + 1)).comp hf_step_meas
    have hint_next : Integrable (fun ω ↦ f_step (X (j + 1) ω)) P :=
      hid_next.integrable_iff.mpr hint0
    have heq_next : ∫ ω, f_step (X (j + 1) ω) ∂P = ∫ ω, f_step (X 0 ω) ∂P :=
      hid_next.integral_eq
    have hid_S : IdentDistrib (fun ω ↦ f_step (partialConeProd (fun k ↦ X k ω) (j + 1)))
        (fun ω ↦ f_step (coneConv (X (j + 1) ω) (partialConeProd (fun k ↦ X k ω) j))) P P :=
      (partialConeProd_succ_identDistrib hX hindep hinv j).comp hf_step_meas
    have hdom : ∀ ω, f_step (coneConv (X (j + 1) ω) (partialConeProd (fun k ↦ X k ω) j)) ≤
        f_step (X (j + 1) ω) * f_step (partialConeProd (fun k ↦ X k ω) j) := by
      intro ω
      simp only [f_step, ← Real.exp_add, ← mul_add]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hv)
      have hcomm : riemannianDist (posDefOne m)
          (coneConv (X (j + 1) ω) (partialConeProd (fun k ↦ X k ω) j)) =
          riemannianDist (posDefInv (X (j + 1) ω)) (partialConeProd (fun k ↦ X k ω) j) := by
        calc
          riemannianDist (posDefOne m)
              (coneConv (X (j + 1) ω) (partialConeProd (fun k ↦ X k ω) j))
            = riemannianDist (coneConv (X (j + 1) ω) (posDefInv (X (j + 1) ω)))
                (coneConv (X (j + 1) ω) (partialConeProd (fun k ↦ X k ω) j)) := by
              congr 1
              apply posDefMatrix_ext
              have hunit : IsUnit (posDefSqrt (X (j + 1) ω) : Matrix (Fin m) (Fin m) ℝ) :=
                (posDefSqrt (X (j + 1) ω)).2.isUnit
              have hdet : IsUnit (posDefSqrt (X (j + 1) ω) : Matrix (Fin m) (Fin m) ℝ).det :=
                (Matrix.isUnit_iff_isUnit_det _).mp hunit
              simp only [coe_posDefOne, coe_coneConv, coe_posDefInv]
              rw [← posDefSqrt_mul_self (X (j + 1) ω), Matrix.mul_inv_rev,
                ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
                Matrix.nonsing_inv_mul _ hdet]
          _ = riemannianDist (posDefInv (X (j + 1) ω)) (partialConeProd (fun k ↦ X k ω) j) :=
              riemannianDist_coneConv_left _ _ _
      rw [hcomm]
      exact riemannianDist_inv_partialConeProd_le (fun k ↦ X k ω) j
    have hind_pair : IndepFun (fun ω ↦ f_step (X (j + 1) ω))
        (fun ω ↦ f_step (partialConeProd (fun k ↦ X k ω) j)) P := by
      have hdisj : Disjoint {j + 1} (Finset.range (j + 1)) := by simp
      have hf := hindep.indepFun_finset {j + 1} (Finset.range (j + 1)) hdisj hX
      let g1 : (∀ i : ({j + 1} : Finset ℕ), TauCeti.PosDefMatrix m) → ℝ :=
        fun f ↦ f_step (f ⟨j + 1, Finset.mem_singleton_self _⟩)
      let g2 : (∀ i : Finset.range (j + 1), TauCeti.PosDefMatrix m) → ℝ :=
        fun f ↦ f_step (partialConeProd (fun k ↦ if hk : k ∈ Finset.range (j + 1) then f ⟨k, hk⟩
          else posDefOne m) j)
      have hg1 : Measurable g1 := hf_step_meas.comp
        (measurable_pi_apply (X := fun _ : ({j + 1} : Finset ℕ) ↦ TauCeti.PosDefMatrix m)
          ⟨j + 1, Finset.mem_singleton_self _⟩)
      have hg2 : Measurable g2 := by
        have aux : ∀ r ≤ j, Measurable (fun f : ∀ i : Finset.range (j + 1), TauCeti.PosDefMatrix m ↦
            partialConeProd (fun k ↦ if hk : k ∈ Finset.range (j + 1) then f ⟨k, hk⟩
              else posDefOne m) r) := by
          intro r
          induction r with
          | zero =>
            intro _
            have hk0 : 0 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.succ_pos j)
            simpa only [partialConeProd_zero, hk0, ↓reduceDIte] using
              measurable_pi_apply (X := fun _ : Finset.range (j + 1) ↦ TauCeti.PosDefMatrix m)
                ⟨0, hk0⟩
          | succ r ih =>
            intro hr
            have hkr : r + 1 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
            have hlast : Measurable (fun f : ∀ i : Finset.range (j + 1), TauCeti.PosDefMatrix m ↦
                if hk : r + 1 ∈ Finset.range (j + 1) then f ⟨r + 1, hk⟩ else posDefOne m) := by
              simpa only [hkr, ↓reduceDIte] using
                measurable_pi_apply (X := fun _ : Finset.range (j + 1) ↦ TauCeti.PosDefMatrix m)
                  ⟨r + 1, hkr⟩
            have hstep_eq : (fun f : ∀ i : Finset.range (j + 1), TauCeti.PosDefMatrix m ↦
                partialConeProd (fun k ↦ if hk : k ∈ Finset.range (j + 1) then f ⟨k, hk⟩
                  else posDefOne m) (r + 1)) =
                fun f ↦ coneConv
                  (partialConeProd (fun k ↦ if hk : k ∈ Finset.range (j + 1) then f ⟨k, hk⟩
                    else posDefOne m) r)
                  (if hk : r + 1 ∈ Finset.range (j + 1) then f ⟨r + 1, hk⟩ else posDefOne m) := by
              funext f
              exact partialConeProd_succ _ r
            rw [hstep_eq]
            exact measurable_coneConv.comp ((ih (Nat.le_of_succ_le hr)).prodMk hlast)
        exact hf_step_meas.comp (aux j le_rfl)
      have hcomp := hf.comp hg1 hg2
      have h_eq1 : (g1 ∘ fun ω (i : ({j + 1} : Finset ℕ)) ↦ X i.1 ω) =
          fun ω ↦ f_step (X (j + 1) ω) := rfl
      have h_eq2 : (g2 ∘ fun ω (i : Finset.range (j + 1)) ↦ X i.1 ω) =
          fun ω ↦ f_step (partialConeProd (fun k ↦ X k ω) j) := by
        funext ω
        have h_agree : ∀ r ≤ j,
            partialConeProd (fun k ↦ if hk : k ∈ Finset.range (j + 1) then X k ω
              else posDefOne m) r =
            partialConeProd (fun k ↦ X k ω) r := by
          intro r
          induction r with
          | zero =>
            intro _
            have hk0 : 0 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.succ_pos j)
            simp only [partialConeProd_zero, hk0, ↓reduceDIte]
          | succ r ih =>
            intro hr
            have hkr : r + 1 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
            simp only [partialConeProd_succ, ih (Nat.le_of_succ_le hr), hkr, ↓reduceDIte]
        exact congrArg f_step (h_agree j le_rfl)
      rwa [h_eq1, h_eq2] at hcomp
    have hint_prod : Integrable (fun ω ↦
        f_step (X (j + 1) ω) * f_step (partialConeProd (fun k ↦ X k ω) j)) P :=
      ProbabilityTheory.IndepFun.integrable_mul hind_pair hint_next hint_j
    have hint_conv : Integrable (fun ω ↦
        f_step (coneConv (X (j + 1) ω) (partialConeProd (fun k ↦ X k ω) j))) P :=
      hint_prod.mono' ((hf_step_meas.comp (measurable_coneConv.comp
        ((hX (j + 1)).prodMk (measurable_partialConeProd hX j)))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact hdom ω)
    refine ⟨hid_S.integrable_iff.mpr hint_conv, ?_⟩
    have h1 : 1 ≤ ∫ ω, f_step (X 0 ω) ∂P := by
      have h_one : ∫ _ω : Ω, (1 : ℝ) ∂P = 1 := by simp
      rw [← h_one]
      refine integral_mono (integrable_const 1) hint0 fun ω ↦ ?_
      exact Real.one_le_exp (mul_nonneg hv (riemannianDist_nonneg _ _))
    calc
      ∫ ω, f_step (partialConeProd (fun k ↦ X k ω) (j + 1)) ∂P
        = ∫ ω, f_step (coneConv (X (j + 1) ω) (partialConeProd (fun k ↦ X k ω) j)) ∂P :=
          hid_S.integral_eq
      _ ≤ ∫ ω, f_step (X (j + 1) ω) * f_step (partialConeProd (fun k ↦ X k ω) j) ∂P :=
          integral_mono hint_conv hint_prod hdom
      _ = (∫ ω, f_step (X (j + 1) ω) ∂P) *
            (∫ ω, f_step (partialConeProd (fun k ↦ X k ω) j) ∂P) :=
          ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_pair
            hint_next.aestronglyMeasurable hint_j.aestronglyMeasurable
      _ = (∫ ω, f_step (X 0 ω) ∂P) *
            (∫ ω, f_step (partialConeProd (fun k ↦ X k ω) j) ∂P) := by rw [heq_next]
      _ ≤ (∫ ω, f_step (X 0 ω) ∂P) * (∫ ω, f_step (X 0 ω) ∂P) ^ (j + 1) :=
          mul_le_mul_of_nonneg_left hle_j (by linarith)
      _ = (∫ ω, f_step (X 0 ω) ∂P) ^ (j + 1 + 1) := by ring

/-- **Chernoff / MGF upper tail bound for `U_{n+1}`** (Eq. `\label{E_Un_bound}`, line 632):
for `v > 0` and `t ∈ ℝ`,
`Pr(U_{n+1} > t) ≤ (n + 1) exp(-v t) [ξ_1(v)]^{n+1}`. -/
theorem prob_maxWalkDist_gt_le_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    {v : ℝ} (hv : 0 < v)
    (hint0 : Integrable (fun ω ↦ Real.exp (v * riemannianDist (posDefOne m) (X 0 ω))) P)
    (t : ℝ) (n : ℕ) :
    P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} ≤
      ((n + 1 : ℕ) : ℝ) * Real.exp (-v * t) *
        (∫ ω, Real.exp (v * riemannianDist (posDefOne m) (X 0 ω)) ∂P) ^ (n + 1) := by
  let ξ0 : ℝ := ∫ ω, Real.exp (v * riemannianDist (posDefOne m) (X 0 ω)) ∂P
  have hξ0_ge1 : 1 ≤ ξ0 := by
    have h_one : ∫ _ω : Ω, (1 : ℝ) ∂P = 1 := by simp
    rw [← h_one]
    exact integral_mono (integrable_const 1) hint0 fun ω ↦
      Real.one_le_exp (mul_nonneg hv.le (riemannianDist_nonneg _ _))
  have hstep : ∀ j ∈ Finset.range (n + 1),
      Integrable (fun ω ↦ Real.exp (v * riemannianDist (posDefOne m)
        (partialConeProd (fun k ↦ X k ω) j))) P ∧
      ∫ ω, Real.exp (v * riemannianDist (posDefOne m)
        (partialConeProd (fun k ↦ X k ω) j)) ∂P ≤ ξ0 ^ (n + 1) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨hj_int, hj_le⟩ :=
      mgf_riemannianDist_partialConeProd_le hX hindep hident hinv hv.le hint0 j
    exact ⟨hj_int, hj_le.trans (pow_le_pow_right₀ hξ0_ge1 (Nat.add_le_add_right hjn 1))⟩
  have aux_int : ∀ s : Finset ℕ, (∀ j ∈ s, Integrable (fun ω ↦ Real.exp (v *
      riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j))) P) →
      Integrable (fun ω ↦ ∑ j ∈ s, Real.exp (v *
        riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j))) P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact integrable_zero Ω ℝ P
    | insert a s ha ih =>
      intro hs
      have h_eq : (fun ω ↦ ∑ j ∈ insert a s, Real.exp (v *
          riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j))) =
          fun ω ↦
            Real.exp (v * riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) a)) +
            ∑ j ∈ s, Real.exp (v *
              riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j)) := by
        funext ω
        exact Finset.sum_insert ha
      rw [h_eq]
      exact (hs a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
  have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (n + 1),
      Real.exp (v * riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j))) P :=
    aux_int (Finset.range (n + 1)) fun j hj ↦ (hstep j hj).1
  have hdom_max : ∀ ω, Real.exp (v * maxWalkDist (fun k ↦ X k ω) n) ≤
      ∑ j ∈ Finset.range (n + 1),
        Real.exp (v * riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j)) := by
    intro ω
    rw [maxWalkDist_eq_sup']
    obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
      (fun j ↦ riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j))
    rw [hj_eq]
    exact Finset.single_le_sum
      (f := fun k ↦ Real.exp (v * riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) k)))
      (fun k _ ↦ Real.exp_nonneg _) hj_mem
  have hint_max : Integrable (fun ω ↦ Real.exp (v * maxWalkDist (fun k ↦ X k ω) n)) P :=
    hsum_int.mono' ((Real.measurable_exp.comp
      (measurable_const.mul (measurable_maxWalkDist hX n))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact hdom_max ω)
  have hmgf_max : ∫ ω, Real.exp (v * maxWalkDist (fun k ↦ X k ω) n) ∂P ≤
      ((n + 1 : ℕ) : ℝ) * ξ0 ^ (n + 1) := by
    have h_int_sum : ∫ ω, ∑ j ∈ Finset.range (n + 1),
        Real.exp (v * riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j)) ∂P =
        ∑ j ∈ Finset.range (n + 1), ∫ ω, Real.exp (v * riemannianDist (posDefOne m)
          (partialConeProd (fun k ↦ X k ω) j)) ∂P := by
      have aux : ∀ s : Finset ℕ, (∀ j ∈ s, Integrable (fun ω ↦ Real.exp (v *
          riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j))) P) →
          ∫ ω, ∑ j ∈ s, Real.exp (v *
            riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j)) ∂P =
            ∑ j ∈ s, ∫ ω, Real.exp (v *
              riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j)) ∂P := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs
          have h_eq : (fun ω ↦ ∑ j ∈ insert a s, Real.exp (v *
              riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j))) =
              fun ω ↦
                Real.exp (v * riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) a)) +
                ∑ j ∈ s, Real.exp (v *
                  riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j)) := by
            funext ω
            exact Finset.sum_insert ha
          rw [h_eq, integral_add (hs a (Finset.mem_insert_self a s))
            (aux_int s fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)),
            Finset.sum_insert ha, ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)]
      exact aux (Finset.range (n + 1)) fun j hj ↦ (hstep j hj).1
    calc
      ∫ ω, Real.exp (v * maxWalkDist (fun k ↦ X k ω) n) ∂P
        ≤ ∫ ω, ∑ j ∈ Finset.range (n + 1),
            Real.exp (v * riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j)) ∂P :=
          integral_mono hint_max hsum_int hdom_max
      _ = ∑ j ∈ Finset.range (n + 1), ∫ ω, Real.exp (v * riemannianDist (posDefOne m)
            (partialConeProd (fun k ↦ X k ω) j)) ∂P := h_int_sum
      _ ≤ ∑ _j ∈ Finset.range (n + 1), ξ0 ^ (n + 1) :=
          Finset.sum_le_sum fun j hj ↦ (hstep j hj).2
      _ = ((n + 1 : ℕ) : ℝ) * ξ0 ^ (n + 1) := by simp
  have hsub : {ω | t < maxWalkDist (fun k ↦ X k ω) n} ⊆
      {ω | Real.exp (v * t) ≤ Real.exp (v * maxWalkDist (fun k ↦ X k ω) n)} := by
    intro ω hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hv.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ Real.exp_nonneg _) hint_max (Real.exp (v * t))
  have hmono : P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} ≤
      P.real {ω | Real.exp (v * t) ≤ Real.exp (v * maxWalkDist (fun k ↦ X k ω) n)} :=
    measureReal_mono hsub (measure_ne_top P _)
  have hexp_pos : 0 < Real.exp (v * t) := Real.exp_pos _
  have hdiv : P.real {ω | Real.exp (v * t) ≤ Real.exp (v * maxWalkDist (fun k ↦ X k ω) n)} ≤
      Real.exp (-v * t) * ((n + 1 : ℕ) : ℝ) * ξ0 ^ (n + 1) := by
    have h1 : Real.exp (v * t) *
        P.real {ω | Real.exp (v * t) ≤ Real.exp (v * maxWalkDist (fun k ↦ X k ω) n)} ≤
        ((n + 1 : ℕ) : ℝ) * ξ0 ^ (n + 1) := hmarkov.trans hmgf_max
    calc
      P.real {ω | Real.exp (v * t) ≤ Real.exp (v * maxWalkDist (fun k ↦ X k ω) n)}
        = (Real.exp (v * t))⁻¹ * (Real.exp (v * t) *
            P.real {ω | Real.exp (v * t) ≤ Real.exp (v * maxWalkDist (fun k ↦ X k ω) n)}) := by
          rw [inv_mul_cancel_left₀ hexp_pos.ne']
      _ ≤ (Real.exp (v * t))⁻¹ * (((n + 1 : ℕ) : ℝ) * ξ0 ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hexp_pos.le)
      _ = Real.exp (-v * t) * ((n + 1 : ℕ) : ℝ) * ξ0 ^ (n + 1) := by
          rw [← Real.exp_neg, show -(v * t) = -v * t by ring, mul_assoc]
  calc
    P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n}
      ≤ Real.exp (-v * t) * ((n + 1 : ℕ) : ℝ) * ξ0 ^ (n + 1) := hmono.trans hdiv
    _ = ((n + 1 : ℕ) : ℝ) * Real.exp (-v * t) * ξ0 ^ (n + 1) := by ring

/-! ### Proposition 4.4: Strict log-convexity of `K(v, θ)` and strict convexity of `G` -/

private def kernelKIntegrand (m : ℕ) (a v θ l : ℝ) : ℝ :=
  l ^ ((2 * a - (m : ℝ) - 1) * θ) * Real.exp (2 * v * |Real.log l| - θ * l)

private theorem kernelKIntegrand_pos {v θ l : ℝ} (hl : 0 < l) :
    0 < kernelKIntegrand m a v θ l :=
  mul_pos (Real.rpow_pos_of_pos hl _) (Real.exp_pos _)

private theorem kernelKIntegrand_eq_exp {v θ l : ℝ} (hl : 0 < l) :
    kernelKIntegrand m a v θ l =
      Real.exp (2 * v * |Real.log l| + θ * ((2 * a - (m : ℝ) - 1) * Real.log l - l)) := by
  simp only [kernelKIntegrand, Real.rpow_def_of_pos hl, ← Real.exp_add]
  congr 1
  ring

private theorem continuousOn_kernelKIntegrand (m : ℕ) (a v θ : ℝ) :
    ContinuousOn (kernelKIntegrand m a v θ) (Set.Ioi (0 : ℝ)) := by
  refine ContinuousOn.mul
    (ContinuousOn.rpow continuousOn_id continuousOn_const fun l hl ↦
      Or.inl (Set.mem_Ioi.mp hl).ne') ?_
  refine Real.continuous_exp.comp_continuousOn ?_
  refine ContinuousOn.sub ?_ (ContinuousOn.mul continuousOn_const continuousOn_id)
  refine ContinuousOn.mul continuousOn_const ?_
  exact continuous_abs.comp_continuousOn
    (Real.continuousOn_log.mono fun x hx ↦ (Set.mem_Ioi.mp hx).ne')

private theorem kernelKIntegrand_integrable {v θ : ℝ} (hp : (v, θ) ∈ feasibleParamSet m a) :
    IntegrableOn (kernelKIntegrand m a v θ) (Set.Ioi (0 : ℝ)) volume := by
  obtain ⟨_hv0, hv_hi, hθ0, _hθ1⟩ := hp
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hp_pos : 0 < (2 * a - (m : ℝ) - 1) * θ - 2 * v + 1 := by linarith
    have hint_gamma0 : IntegrableOn (fun l : ℝ ↦
        Real.exp 1 * (Real.exp (-l) * l ^ (((2 * a - (m : ℝ) - 1) * θ - 2 * v + 1) - 1)))
        (Set.Ioc 0 1) volume :=
      ((Real.GammaIntegral_convergent hp_pos).mono_set Set.Ioc_subset_Ioi_self).const_mul _
    have hint_rpow : IntegrableOn (fun l : ℝ ↦ l ^ ((2 * a - (m : ℝ) - 1) * θ - 2 * v))
        (Set.Ioc 0 1) volume := by
      refine hint_gamma0.mono'
        ((ContinuousOn.rpow continuousOn_id continuousOn_const fun l hl ↦
          Or.inl (Set.mem_Ioc.mp hl).1.ne').aestronglyMeasurable measurableSet_Ioc) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun l hl ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.1.le _), add_sub_cancel_right]
      have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-l) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith [hl.2])
      calc
        l ^ ((2 * a - (m : ℝ) - 1) * θ - 2 * v)
          = 1 * l ^ ((2 * a - (m : ℝ) - 1) * θ - 2 * v) := (one_mul _).symm
        _ ≤ (Real.exp 1 * Real.exp (-l)) * l ^ ((2 * a - (m : ℝ) - 1) * θ - 2 * v) :=
            mul_le_mul_of_nonneg_right hexp1 (Real.rpow_nonneg hl.1.le _)
        _ = Real.exp 1 * (Real.exp (-l) * l ^ ((2 * a - (m : ℝ) - 1) * θ - 2 * v)) := by ring
    refine hint_rpow.mono'
      ((continuousOn_kernelKIntegrand m a v θ).mono Set.Ioc_subset_Ioi_self |>.aestronglyMeasurable
        measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun l hl ↦ ?_
    rw [Real.norm_of_nonneg (kernelKIntegrand_pos hl.1).le]
    have hlog_nonpos : Real.log l ≤ 0 := Real.log_nonpos hl.1.le hl.2
    have habs : |Real.log l| = -Real.log l := abs_of_nonpos hlog_nonpos
    rw [kernelKIntegrand_eq_exp hl.1, Real.rpow_def_of_pos hl.1, habs]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hl.1, hθ0]
  · set N : ℕ := Nat.ceil ((2 * a - (m : ℝ) - 1) * θ + 2 * v) + 1
    have hN_ge : (2 * a - (m : ℝ) - 1) * θ + 2 * v ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Nat.le_succ _))
    set C : ℝ := ((Nat.factorial (N + 2) : ℝ) / θ ^ (N + 2))
    have hint_rpow : IntegrableOn (fun l : ℝ ↦ C * l ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
    refine hint_rpow.mono'
      ((continuousOn_kernelKIntegrand m a v θ).mono (Set.Ioi_subset_Ioi zero_le_one)
        |>.aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun l hl ↦ ?_
    have hl0 : 0 < l := zero_lt_one.trans hl
    rw [Real.norm_of_nonneg (kernelKIntegrand_pos hl0).le]
    have hlog_pos : 0 ≤ Real.log l := Real.log_nonneg hl.le
    have habs : |Real.log l| = Real.log l := abs_of_nonneg hlog_pos
    have hexp_bound : ((θ * l) ^ (N + 2)) / (Nat.factorial (N + 2) : ℝ) ≤ Real.exp (θ * l) :=
      Real.pow_div_factorial_le_exp (θ * l) (mul_nonneg hθ0.le hl0.le) (N + 2)
    have hinv_exp : Real.exp (-θ * l) ≤ C * (l ^ (N + 2))⁻¹ := by
      have hpos_fac : (0 : ℝ) < (Nat.factorial (N + 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hpos_θ : 0 < θ ^ (N + 2) := pow_pos hθ0 _
      have hpos_l : 0 < l ^ (N + 2) := pow_pos hl0 _
      rw [show -θ * l = -(θ * l) by ring, Real.exp_neg]
      have h1 : (Real.exp (θ * l))⁻¹ ≤ (((θ * l) ^ (N + 2)) / (Nat.factorial (N + 2) : ℝ))⁻¹ :=
        inv_anti₀ (div_pos (pow_pos (mul_pos hθ0 hl0) _) hpos_fac) hexp_bound
      calc
        (Real.exp (θ * l))⁻¹
          ≤ (((θ * l) ^ (N + 2)) / (Nat.factorial (N + 2) : ℝ))⁻¹ := h1
        _ = C * (l ^ (N + 2))⁻¹ := by
          simp only [C, mul_pow]
          field_simp [hpos_fac.ne', hpos_θ.ne', hpos_l.ne']
    calc
      kernelKIntegrand m a v θ l
        = l ^ ((2 * a - (m : ℝ) - 1) * θ + 2 * v) * Real.exp (-θ * l) := by
          rw [kernelKIntegrand_eq_exp hl0, Real.rpow_def_of_pos hl0, habs, ← Real.exp_add]
          congr 1
          ring
      _ ≤ l ^ (N : ℝ) * (C * (l ^ (N + 2))⁻¹) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hl.le hN_ge) hinv_exp
            (Real.exp_nonneg _) (Real.rpow_nonneg hl0.le _)
      _ = C * l ^ (-2 : ℝ) := by
          rw [Real.rpow_natCast, Real.rpow_neg hl0.le, Real.rpow_two, pow_add, pow_two]
          have hl_ne : l ≠ 0 := hl0.ne'
          field_simp [hl_ne]
          ring

/-- Convexity of the feasible parameter set `𝒟` (Eq. `\label{D_set}`). -/
theorem convex_feasibleParamSet (m : ℕ) (a : ℝ) : Convex ℝ (feasibleParamSet m a) := by
  intro p1 hp1 p2 hp2 a1 b1 ha1 hb1 hab
  obtain ⟨hv1, hhi1, hθ1_0, hθ1_1⟩ := hp1
  obtain ⟨hv2, hhi2, hθ2_0, hθ2_1⟩ := hp2
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
    nlinarith
  · dsimp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    have hlin : ((2 * a - (m : ℝ) - 1) * (a1 * p1.2 + b1 * p2.2) + 1) / 2 =
        a1 * (((2 * a - (m : ℝ) - 1) * p1.2 + 1) / 2) +
          b1 * (((2 * a - (m : ℝ) - 1) * p2.2 + 1) / 2) := by
      calc
        ((2 * a - (m : ℝ) - 1) * (a1 * p1.2 + b1 * p2.2) + 1) / 2
          = ((2 * a - (m : ℝ) - 1) * (a1 * p1.2 + b1 * p2.2) + (a1 + b1)) / 2 := by rw [hab]
        _ = a1 * (((2 * a - (m : ℝ) - 1) * p1.2 + 1) / 2) +
              b1 * (((2 * a - (m : ℝ) - 1) * p2.2 + 1) / 2) := by ring
    rw [hlin]
    by_cases ha0 : a1 = 0
    · subst ha0
      simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul, one_mul]
      exact hhi2
    · have ha_pos : 0 < a1 := lt_of_le_of_ne ha1 (Ne.symm ha0)
      nlinarith [mul_lt_mul_of_pos_left hhi1 ha_pos, mul_le_mul_of_nonneg_left hhi2.le hb1]
  · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    by_cases ha0 : a1 = 0
    · subst ha0
      simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hθ2_0
    · have ha_pos : 0 < a1 := lt_of_le_of_ne ha1 (Ne.symm ha0)
      nlinarith [mul_pos ha_pos hθ1_0, mul_nonneg hb1 hθ2_0.le]
  · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    by_cases ha0 : a1 = 0
    · subst ha0
      simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hθ2_1
    · have ha_pos : 0 < a1 := lt_of_le_of_ne ha1 (Ne.symm ha0)
      have h1 : a1 * p1.2 < a1 * 1 := mul_lt_mul_of_pos_left hθ1_1 ha_pos
      have h2 : b1 * p2.2 ≤ b1 * 1 := mul_le_mul_of_nonneg_left hθ2_1.le hb1
      linarith

/-- Positivity of `K(v, θ)` on `𝒟`. -/
theorem kernelK_pos {v θ : ℝ} (hp : (v, θ) ∈ feasibleParamSet m a) :
    0 < kernelK m a v θ := by
  change 0 < ∫ l in Set.Ioi (0 : ℝ), kernelKIntegrand m a v θ l
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun l hl ↦
      (kernelKIntegrand_pos hl).le)) (kernelKIntegrand_integrable hp)]
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (kernelKIntegrand m a v θ) :=
    fun l hl ↦ (kernelKIntegrand_pos hl).ne'
  rw [Set.inter_eq_right.mpr hsub]
  simp

private theorem kernelKIntegrand_ratio_eq_imp_params_eq (m : ℕ) (a : ℝ)
    {p1 p2 : ℝ × ℝ} {K1 K2 : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hall : ∀ l ∈ Set.Ioi (0 : ℝ),
      kernelKIntegrand m a p1.1 p1.2 l / K1 = kernelKIntegrand m a p2.1 p2.2 l / K2) :
    p1 = p2 := by
  have hexp_id : ∀ l : ℝ, 0 < l →
      2 * p1.1 * |Real.log l| + p1.2 * ((2 * a - (m : ℝ) - 1) * Real.log l - l) -
        Real.log K1 =
      2 * p2.1 * |Real.log l| + p2.2 * ((2 * a - (m : ℝ) - 1) * Real.log l - l) -
        Real.log K2 := by
    intro l hl
    have hlog := congrArg Real.log (hall l hl)
    rw [Real.log_div (kernelKIntegrand_pos hl).ne' hK1.ne',
      Real.log_div (kernelKIntegrand_pos hl).ne' hK2.ne',
      kernelKIntegrand_eq_exp hl, kernelKIntegrand_eq_exp hl,
      Real.log_exp, Real.log_exp] at hlog
    exact hlog
  have h_at_1 := hexp_id 1 zero_lt_one
  simp only [Real.log_one, abs_zero, mul_zero, zero_add, zero_sub] at h_at_1
  have h_at_e1 := hexp_id (Real.exp 1) (Real.exp_pos 1)
  simp only [Real.log_exp, abs_one, mul_one] at h_at_e1
  have h_at_em1 := hexp_id (Real.exp (-1)) (Real.exp_pos (-1))
  simp only [Real.log_exp, abs_neg, abs_one, mul_one] at h_at_em1
  have h_at_e2 := hexp_id (Real.exp 2) (Real.exp_pos 2)
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  simp only [Real.log_exp, abs_of_pos h2_pos] at h_at_e2
  have h_at_em2 := hexp_id (Real.exp (-2)) (Real.exp_pos (-2))
  simp only [Real.log_exp, abs_neg, abs_of_pos h2_pos] at h_at_em2
  have hdiff1 : (p1.2 - p2.2) * (2 * (2 * a - (m : ℝ) - 1) -
      (Real.exp 1 - Real.exp (-1))) = 0 := by linarith
  have hdiff2 : (p1.2 - p2.2) * (4 * (2 * a - (m : ℝ) - 1) -
      (Real.exp 2 - Real.exp (-2))) = 0 := by linarith
  have hfactor : (p1.2 - p2.2) *
      (2 * (Real.exp 1 - Real.exp (-1)) - (Real.exp 2 - Real.exp (-2))) = 0 := by linarith
  have he1_gt : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hem1_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hem1_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hfactor_ne : 2 * (Real.exp 1 - Real.exp (-1)) - (Real.exp 2 - Real.exp (-2)) ≠ 0 := by
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have hexpm2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]
      norm_num
    rw [hexp2, hexpm2]
    nlinarith
  have hθ_eq : p1.2 = p2.2 := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hfactor_ne)
  rw [hθ_eq] at h_at_1 h_at_e1
  have hv_eq : p1.1 = p2.1 := by linarith
  exact Prod.ext hv_eq hθ_eq

/-- **Proposition 4.4(i)** (`\label{prop_convexity}`, line 745): the kernel `K(v, θ)` is
strictly log-convex jointly in `(v, θ) ∈ 𝒟`. -/
theorem strictLogConvex_kernelK (m : ℕ) (a : ℝ) :
    StrictConvexOn ℝ (feasibleParamSet m a) (fun p ↦ Real.log (kernelK m a p.1 p.2)) := by
  refine ⟨convex_feasibleParamSet m a, ?_⟩
  intro p1 hp1 p2 hp2 hpne a1 b1 ha1 hb1 hab
  have hpt : a1 • p1 + b1 • p2 ∈ feasibleParamSet m a :=
    convex_feasibleParamSet m a hp1 hp2 ha1.le hb1.le hab
  set K1 := kernelK m a p1.1 p1.2
  set K2 := kernelK m a p2.1 p2.2
  set Kt := kernelK m a (a1 * p1.1 + b1 * p2.1) (a1 * p1.2 + b1 * p2.2)
  have hK1 : 0 < K1 := kernelK_pos hp1
  have hK2 : 0 < K2 := kernelK_pos hp2
  have hKt : 0 < Kt := kernelK_pos hpt
  let g1 : ℝ → ℝ := fun l ↦ kernelKIntegrand m a p1.1 p1.2 l / K1
  let g2 : ℝ → ℝ := fun l ↦ kernelKIntegrand m a p2.1 p2.2 l / K2
  have hgeom_eq : ∀ l : ℝ, 0 < l →
      g1 l ^ a1 * g2 l ^ b1 =
        kernelKIntegrand m a (a1 * p1.1 + b1 * p2.1) (a1 * p1.2 + b1 * p2.2) l /
          (K1 ^ a1 * K2 ^ b1) := by
    intro l hl
    have hf1 : 0 ≤ kernelKIntegrand m a p1.1 p1.2 l := (kernelKIntegrand_pos hl).le
    have hf2 : 0 ≤ kernelKIntegrand m a p2.1 p2.2 l := (kernelKIntegrand_pos hl).le
    simp only [g1, g2, Real.div_rpow hf1 hK1.le, Real.div_rpow hf2 hK2.le, div_mul_div_comm]
    congr 1
    rw [kernelKIntegrand_eq_exp hl, kernelKIntegrand_eq_exp hl, kernelKIntegrand_eq_exp hl,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hpoint : ∀ l ∈ Set.Ioi (0 : ℝ),
      g1 l ^ a1 * g2 l ^ b1 ≤ a1 * g1 l + b1 * g2 l := by
    intro l hl
    exact Real.geom_mean_le_arith_mean2_weighted ha1.le hb1.le
      (div_nonneg (kernelKIntegrand_pos hl).le hK1.le)
      (div_nonneg (kernelKIntegrand_pos hl).le hK2.le) hab
  have hint_g1 : IntegrableOn g1 (Set.Ioi (0 : ℝ)) volume :=
    (kernelKIntegrand_integrable hp1).div_const K1
  have hint_g2 : IntegrableOn g2 (Set.Ioi (0 : ℝ)) volume :=
    (kernelKIntegrand_integrable hp2).div_const K2
  have hint_rhs : IntegrableOn (fun l ↦ a1 * g1 l + b1 * g2 l) (Set.Ioi (0 : ℝ)) volume :=
    (hint_g1.const_mul a1).add (hint_g2.const_mul b1)
  have hint_lhs : IntegrableOn (fun l ↦ g1 l ^ a1 * g2 l ^ b1) (Set.Ioi (0 : ℝ)) volume :=
    MeasureTheory.IntegrableOn.congr_fun
      ((kernelKIntegrand_integrable hpt).div_const (K1 ^ a1 * K2 ^ b1))
      (fun l hl ↦ (hgeom_eq l hl).symm) measurableSet_Ioi
  have hint_le : ∫ l in Set.Ioi (0 : ℝ), g1 l ^ a1 * g2 l ^ b1 ≤
      ∫ l in Set.Ioi (0 : ℝ), (a1 * g1 l + b1 * g2 l) :=
    setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hpoint
  have hval_lhs : ∫ l in Set.Ioi (0 : ℝ), g1 l ^ a1 * g2 l ^ b1 =
      Kt / (K1 ^ a1 * K2 ^ b1) := by
    calc
      ∫ l in Set.Ioi (0 : ℝ), g1 l ^ a1 * g2 l ^ b1
        = ∫ l in Set.Ioi (0 : ℝ),
            kernelKIntegrand m a (a1 * p1.1 + b1 * p2.1) (a1 * p1.2 + b1 * p2.2) l /
              (K1 ^ a1 * K2 ^ b1) :=
          setIntegral_congr_fun measurableSet_Ioi fun l hl ↦ hgeom_eq l hl
      _ = Kt / (K1 ^ a1 * K2 ^ b1) := by
          rw [integral_div]
          rfl
  have hval_rhs : ∫ l in Set.Ioi (0 : ℝ), (a1 * g1 l + b1 * g2 l) = 1 := by
    calc
      ∫ l in Set.Ioi (0 : ℝ), (a1 * g1 l + b1 * g2 l)
        = (∫ l in Set.Ioi (0 : ℝ), a1 * g1 l) + (∫ l in Set.Ioi (0 : ℝ), b1 * g2 l) :=
          integral_add (hint_g1.const_mul a1) (hint_g2.const_mul b1)
      _ = a1 * (K1 / K1) + b1 * (K2 / K2) := by
          simp only [integral_const_mul, g1, g2, integral_div]
          rfl
      _ = a1 * 1 + b1 * 1 := by rw [div_self hK1.ne', div_self hK2.ne']
      _ = 1 := by linarith
  have hprod_pos : 0 < K1 ^ a1 * K2 ^ b1 :=
    mul_pos (Real.rpow_pos_of_pos hK1 _) (Real.rpow_pos_of_pos hK2 _)
  have hKt_le : Kt ≤ K1 ^ a1 * K2 ^ b1 := by
    have hdiv_le : Kt / (K1 ^ a1 * K2 ^ b1) ≤ 1 := by
      rw [← hval_lhs, ← hval_rhs]
      exact hint_le
    exact (div_le_one hprod_pos).mp hdiv_le
  have hKt_lt : Kt < K1 ^ a1 * K2 ^ b1 := by
    refine lt_of_le_of_ne hKt_le fun h_eq ↦ hpne ?_
    have hint_diff : ∫ l in Set.Ioi (0 : ℝ),
        ((a1 * g1 l + b1 * g2 l) - g1 l ^ a1 * g2 l ^ b1) = 0 := by
      rw [integral_sub hint_rhs hint_lhs, hval_rhs, hval_lhs, h_eq, div_self hprod_pos.ne',
        sub_self]
    have hcont_diff : ContinuousOn
        (fun l : ℝ ↦ (a1 * g1 l + b1 * g2 l) - g1 l ^ a1 * g2 l ^ b1) (Set.Ioi (0 : ℝ)) := by
      have hg1_cont : ContinuousOn g1 (Set.Ioi (0 : ℝ)) :=
        (continuousOn_kernelKIntegrand m a p1.1 p1.2).div_const K1
      have hg2_cont : ContinuousOn g2 (Set.Ioi (0 : ℝ)) :=
        (continuousOn_kernelKIntegrand m a p2.1 p2.2).div_const K2
      exact ((continuousOn_const.mul hg1_cont).add (continuousOn_const.mul hg2_cont)).sub
        ((hg1_cont.rpow continuousOn_const fun l hl ↦ Or.inl
          (div_pos (kernelKIntegrand_pos hl) hK1).ne').mul
          (hg2_cont.rpow continuousOn_const fun l hl ↦ Or.inl
            (div_pos (kernelKIntegrand_pos hl) hK2).ne'))
    have hae_zero : (fun l : ℝ ↦ (a1 * g1 l + b1 * g2 l) - g1 l ^ a1 * g2 l ^ b1)
        =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun l hl ↦
          sub_nonneg.mpr (hpoint l hl)))
        (hint_rhs.sub hint_lhs)]
      exact hint_diff
    have hall_eq : ∀ l ∈ Set.Ioi (0 : ℝ), g1 l = g2 l := by
      intro l hl
      have hzero : (a1 * g1 l + b1 * g2 l) - g1 l ^ a1 * g2 l ^ b1 = 0 := by
        have h_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ),
            0 ≤ (a1 * g1 x + b1 * g2 x) - g1 x ^ a1 * g2 x ^ b1 :=
          fun x hx ↦ sub_nonneg.mpr (hpoint x hx)
        by_contra hne_zero
        have hpos_l : 0 < (a1 * g1 l + b1 * g2 l) - g1 l ^ a1 * g2 l ^ b1 :=
          lt_of_le_of_ne (h_nonneg l hl) (Ne.symm hne_zero)
        have hnhds : ∀ᶠ x in nhds l,
            0 < (a1 * g1 x + b1 * g2 x) - g1 x ^ a1 * g2 x ^ b1 :=
          (hcont_diff.continuousAt (isOpen_Ioi.mem_nhds hl)).eventually (lt_mem_nhds hpos_l)
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
        let U := Metric.ball l ε ∩ Set.Ioi (0 : ℝ)
        have hU_open : IsOpen U := Metric.isOpen_ball.inter isOpen_Ioi
        have hU_ne : U.Nonempty := ⟨l, Metric.mem_ball_self hε, hl⟩
        have hU_pos : (0 : ENNReal) < volume U := hU_open.measure_pos volume hU_ne
        have hae_U : ∀ᵐ x ∂volume, x ∈ U →
            (a1 * g1 x + b1 * g2 x) - g1 x ^ a1 * g2 x ^ b1 = 0 :=
          ((ae_restrict_iff' measurableSet_Ioi).mp hae_zero).mono fun x hx hxU ↦ hx hxU.2
        have hsub_null : U ⊆ {x | (a1 * g1 x + b1 * g2 x) - g1 x ^ a1 * g2 x ^ b1 ≠ 0} :=
          fun x hxU ↦ (hball hxU.1).ne'
        have hae_not_U : ∀ᵐ x ∂volume, x ∉ U :=
          hae_U.mono fun x hx hxU ↦ hsub_null hxU (hx hxU)
        have hU_null : volume U = 0 := by
          have h1 := ae_iff.mp hae_not_U
          have hset : {a | ¬a ∉ U} = U := by
            ext x
            simp
          rwa [hset] at h1
        exact absurd hU_null hU_pos.ne'
      have harith_eq : g1 l ^ a1 * g2 l ^ b1 = a1 * g1 l + b1 * g2 l := by linarith
      set u1 := Real.log (g1 l)
      set u2 := Real.log (g2 l)
      have hg1_pos : 0 < g1 l := div_pos (kernelKIntegrand_pos hl) hK1
      have hg2_pos : 0 < g2 l := div_pos (kernelKIntegrand_pos hl) hK2
      have hexp_eq : Real.exp (a1 * u1 + b1 * u2) = a1 * Real.exp u1 + b1 * Real.exp u2 := by
        rw [Real.exp_add, mul_comm a1 u1, Real.exp_mul, Real.exp_log hg1_pos,
          mul_comm b1 u2, Real.exp_mul, Real.exp_log hg2_pos]
        exact harith_eq
      have hu_eq : u1 = u2 := by
        by_contra hne
        have hstrict := strictConvexOn_exp.2 (Set.mem_univ u1) (Set.mem_univ u2) hne ha1 hb1 hab
        simp only [smul_eq_mul] at hstrict
        linarith
      calc
        g1 l = Real.exp u1 := (Real.exp_log hg1_pos).symm
        _ = Real.exp u2 := by rw [hu_eq]
        _ = g2 l := Real.exp_log hg2_pos
    exact kernelKIntegrand_ratio_eq_imp_params_eq m a hK1 hK2 hall_eq
  have hlog_lt := Real.log_lt_log hKt hKt_lt
  rw [Real.log_mul (Real.rpow_pos_of_pos hK1 _).ne' (Real.rpow_pos_of_pos hK2 _).ne',
    Real.log_rpow hK1, Real.log_rpow hK2] at hlog_lt
  simpa only [smul_eq_mul, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    K1, K2, Kt] using hlog_lt

/-- **Proposition 4.4(i) (marginal in `v`)**: for fixed `θ ∈ (0, 1)`, `v ↦ log K(v, θ)` is
strictly convex on `[0, ((2a - m - 1)θ + 1)/2)`. -/
theorem strictLogConvex_kernelK_left (m : ℕ) (a θ : ℝ) :
    StrictConvexOn ℝ {v : ℝ | (v, θ) ∈ feasibleParamSet m a}
      (fun v ↦ Real.log (kernelK m a v θ)) := by
  refine ⟨?_, ?_⟩
  · intro v1 hv1 v2 hv2 a1 b1 ha1 hb1 hab
    have h := convex_feasibleParamSet m a hv1 hv2 ha1 hb1 hab
    have hθ : a1 * θ + b1 * θ = θ := by
      calc
        a1 * θ + b1 * θ = (a1 + b1) * θ := by ring
        _ = θ := by rw [hab, one_mul]
    rw [Set.mem_ofPred_eq]
    simpa only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, hθ] using h
  · intro v1 hv1 v2 hv2 hvne a1 b1 ha1 hb1 hab
    have hpne : (v1, θ) ≠ (v2, θ) := fun h ↦ hvne (congrArg Prod.fst h)
    have h := (strictLogConvex_kernelK m a).2 hv1 hv2 hpne ha1 hb1 hab
    have hθ : a1 * θ + b1 * θ = θ := by
      calc
        a1 * θ + b1 * θ = (a1 + b1) * θ := by ring
        _ = θ := by rw [hab, one_mul]
    simpa only [smul_eq_mul, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, hθ] using h

/-- **Proposition 4.4(i) (marginal in `θ`)**: for fixed `v ≥ 0`, `θ ↦ log K(v, θ)` is strictly
convex on `{θ : (v, θ) ∈ 𝒟}`. -/
theorem strictLogConvex_kernelK_right (m : ℕ) (a v : ℝ) :
    StrictConvexOn ℝ {θ : ℝ | (v, θ) ∈ feasibleParamSet m a}
      (fun θ ↦ Real.log (kernelK m a v θ)) := by
  refine ⟨?_, ?_⟩
  · intro θ1 hθ1 θ2 hθ2 a1 b1 ha1 hb1 hab
    have h := convex_feasibleParamSet m a hθ1 hθ2 ha1 hb1 hab
    have hv : a1 * v + b1 * v = v := by
      calc
        a1 * v + b1 * v = (a1 + b1) * v := by ring
        _ = v := by rw [hab, one_mul]
    rw [Set.mem_ofPred_eq]
    simpa only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, hv] using h
  · intro θ1 hθ1 θ2 hθ2 hθne a1 b1 ha1 hb1 hab
    have hpne : (v, θ1) ≠ (v, θ2) := fun h ↦ hθne (congrArg Prod.snd h)
    have h := (strictLogConvex_kernelK m a).2 hθ1 hθ2 hpne ha1 hb1 hab
    have hv : a1 * v + b1 * v = v := by
      calc
        a1 * v + b1 * v = (a1 + b1) * v := by ring
        _ = v := by rw [hab, one_mul]
    simpa only [smul_eq_mul, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, hv] using h

/-! ### Unconditional reductions of Proposition 4.5 -/

/-- **Bonferroni upper bound on `Pr(U_{n+1} ≤ t)`** (Eq. `\label{Un_Bonferroni}`, line 795):
`Pr(U_{n+1} ≤ t) ≤ Pr(d_R(I_m, S_j) ≤ t)` for every `j ≤ n`. -/
theorem prob_maxWalkDist_le_le_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    {j n : ℕ} (hjn : j ≤ n) (t : ℝ) :
    P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ t} ≤
      P.real {ω | riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j) ≤ t} := by
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  exact (riemannianDist_partialConeProd_le_maxWalkDist (fun k ↦ X k ω) hjn).trans hω

/-- **Cauchy–Schwarz determinant bound** (lines 804–811): for every `S ∈ 𝒫_m` and `t ≥ 0`,
`d_R(I_m, S) ≤ t` implies `det S ≤ exp(√m * t)`, and hence for `m ≥ 1` and `j : ℕ`,
`m^{j+1} (det S)^{1/m} ≤ m^{j+1} exp(t / √m)`. -/
theorem det_le_exp_of_riemannianDist_le (hm : 0 < m) (S : TauCeti.PosDefMatrix m)
    {t : ℝ} (ht : 0 ≤ t) (hd : riemannianDist (posDefOne m) S ≤ t) (j : ℕ) :
    (m : ℝ) ^ (j + 1) * ((S : Matrix (Fin m) (Fin m) ℝ).det) ^ ((1 : ℝ) / (m : ℝ)) ≤
      (m : ℝ) ^ (j + 1) * Real.exp (t / √(m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdet_pos : 0 < (S : Matrix (Fin m) (Fin m) ℝ).det := S.2.det_pos
  have hlog_det : Real.log ((S : Matrix (Fin m) (Fin m) ℝ).det) =
      ∑ i : Fin m, Real.log (S.2.1.eigenvalues i) := by
    rw [S.2.1.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Real.log_prod fun i _ ↦ (S.2.eigenvalues_pos i).ne'
  have hcs : (Real.log ((S : Matrix (Fin m) (Fin m) ℝ).det)) ^ 2 ≤
      (m : ℝ) * (riemannianDist (posDefOne m) S) ^ 2 := by
    rw [hlog_det, riemannianDist_posDefOne_left,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
        (f := fun i : Fin m ↦ Real.log (S.2.1.eigenvalues i)))
  have hcs_t : (Real.log ((S : Matrix (Fin m) (Fin m) ℝ).det)) ^ 2 ≤ (√(m : ℝ) * t) ^ 2 := by
    have hsq_le : (riemannianDist (posDefOne m) S) ^ 2 ≤ t ^ 2 :=
      pow_le_pow_left₀ (riemannianDist_nonneg (posDefOne m) S) hd 2
    calc
      (Real.log ((S : Matrix (Fin m) (Fin m) ℝ).det)) ^ 2
        ≤ (m : ℝ) * (riemannianDist (posDefOne m) S) ^ 2 := hcs
      _ ≤ (m : ℝ) * t ^ 2 := mul_le_mul_of_nonneg_left hsq_le hm_pos.le
      _ = (√(m : ℝ)) ^ 2 * t ^ 2 := by rw [Real.sq_sqrt hm_pos.le]
      _ = (√(m : ℝ) * t) ^ 2 := by ring
  have hlog_le : Real.log ((S : Matrix (Fin m) (Fin m) ℝ).det) ≤ √(m : ℝ) * t := by
    have habs : |Real.log ((S : Matrix (Fin m) (Fin m) ℝ).det)| ≤ √(m : ℝ) * t := by
      have hsq : |Real.log ((S : Matrix (Fin m) (Fin m) ℝ).det)| ^ 2 ≤ (√(m : ℝ) * t) ^ 2 := by
        rwa [sq_abs]
      nlinarith [abs_nonneg (Real.log ((S : Matrix (Fin m) (Fin m) ℝ).det)),
        mul_nonneg (Real.sqrt_nonneg (m : ℝ)) ht]
    exact (le_abs_self _).trans habs
  have hdet_le : (S : Matrix (Fin m) (Fin m) ℝ).det ≤ Real.exp (√(m : ℝ) * t) := by
    have h1 := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log hdet_pos] at h1
  have hrpow_le : ((S : Matrix (Fin m) (Fin m) ℝ).det) ^ ((1 : ℝ) / (m : ℝ)) ≤
      Real.exp (t / √(m : ℝ)) := by
    calc
      ((S : Matrix (Fin m) (Fin m) ℝ).det) ^ ((1 : ℝ) / (m : ℝ))
        ≤ (Real.exp (√(m : ℝ) * t)) ^ ((1 : ℝ) / (m : ℝ)) :=
          Real.rpow_le_rpow hdet_pos.le hdet_le (by positivity)
      _ = Real.exp ((√(m : ℝ) * t) * ((1 : ℝ) / (m : ℝ))) := by
          rw [← Real.exp_mul]
      _ = Real.exp (t / √(m : ℝ)) := by
          congr 1
          have hsq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
          have hsqrt_ne : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
          field_simp [hsqrt_ne]
          rw [sq, hsq]
          ring
  exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)

/-- **Distributional product identity for `det S_j`** (line 813):
`det S_j = ∏_{i=0}^j det X_i` deterministically and hence in distribution. -/
theorem det_partialConeProd_identDistrib_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → TauCeti.PosDefMatrix m} (hX : ∀ k, Measurable (X k)) (j : ℕ) :
    IdentDistrib (fun ω ↦ (partialConeProd (fun k ↦ X k ω) j : Matrix (Fin m) (Fin m) ℝ).det)
      (fun ω ↦ ∏ i ∈ Finset.range (j + 1), (X i ω : Matrix (Fin m) (Fin m) ℝ).det) P P := by
  have heq : (fun ω ↦ (partialConeProd (fun k ↦ X k ω) j : Matrix (Fin m) (Fin m) ℝ).det) =
      (fun ω ↦ ∏ i ∈ Finset.range (j + 1), (X i ω : Matrix (Fin m) (Fin m) ℝ).det) := by
    funext ω
    exact det_partialConeProd (fun k ↦ X k ω) j
  rw [heq]
  have hmeas : Measurable (fun ω ↦ ∏ i ∈ Finset.range (j + 1),
      (X i ω : Matrix (Fin m) (Fin m) ℝ).det) :=
    Finset.measurable_prod _ fun i _ ↦
      (Continuous.measurable (Continuous.matrix_det continuous_id)).comp
        (measurable_posDefVal.comp (hX i))
  exact IdentDistrib.refl hmeas.aemeasurable

end Papers.arxiv_2206_10138

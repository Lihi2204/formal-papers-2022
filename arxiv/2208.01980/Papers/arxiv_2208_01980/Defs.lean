module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, Bishal Chhetri, D. K. K.
   Vamsi, Swapna Muthusamy, Vijay M. Bhagat, "A Comprehensive and Detailed Within-Host Modeling
   Study involving crucial Bio markers and Optimal Drug regimen for Lepra Type-I Reaction : A
   Deterministic Approach", arXiv:2208.01980, https://arxiv.org/abs/2208.01980. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Within-Host Type-I Lepra Reaction Model, Equilibria, Jacobians, and Lyapunov Functions

Core within-host compartmental ODE definitions, equilibria, Jacobians, Korobeinikov Lyapunov
functions, and drug-modified reproduction numbers for Dinesh Nayak, Bishal Chhetri, D. K. K.
Vamsi, Swapna Muthusamy, and Vijay M. Bhagat, *A Comprehensive and Detailed Within-Host Modeling
Study involving crucial Bio markers and Optimal Drug regimen for Lepra Type-I Reaction : A
Deterministic Approach* (`arXiv:2208.01980v1`).

## Main declarations

- `Papers.arxiv_2208_01980.positiveOrthant`, `cytokineRemovalSum`: positive state cone
  $\mathbb{R}_+^3$ and aggregate cytokine removal rate $y = \sum_{k=0}^{6} d_k$ (`main.tex` L154,
  L237).
- `Papers.arxiv_2208_01980.lepraField`: three-compartment ODE vector field `(1)–(3)` on
  `EuclideanSpace ℝ (Fin 3)` (`main.tex` L151–155).
- `Papers.arxiv_2208_01980.basicReproductionNumber`, `nextGenF`, `nextGenV`, `nextGenMatrix`:
  basic reproduction number $\mathcal{R}_0$ and next-generation matrices (`main.tex` L298–299).
- `Papers.arxiv_2208_01980.diseaseFreeEquilibrium`, `printedDiseaseFreePoint`,
  `endemicEquilibrium`: disease-free equilibrium $E_0 = (\omega/(\gamma+\mu_1), 0, 0)$, the L301
  printed point $(\omega/\mu_1, 0, 0)$, and endemic equilibrium $E^*$ (`main.tex` L301–306).
- `Papers.arxiv_2208_01980.lepraJacobian`, `dfeJacobian`, `endemicJacobian`, `dfeLyapunov`,
  `endemicLyapunov`: Jacobian matrices and Korobeinikov Lyapunov functions (`main.tex` L319–404).
- `Papers.arxiv_2208_01980.modifiedReproductionNumber`, `reproductionReductionPct`: drug-modified
  reproduction number $\overline{\mathcal{R}_0}$ and percentage reduction (`main.tex` L1249–1253).

## Source correspondence

- Equations `sec2equ1`–`sec2equ3` (`main.tex` L151–155): `lepraField`.
- Reproduction number and equilibria (`main.tex` L298–306): `basicReproductionNumber`,
  `nextGenF`, `nextGenV`, `nextGenMatrix`, `diseaseFreeEquilibrium`, `endemicEquilibrium`.
- Stability Jacobians and Lyapunov functions (`main.tex` L319–404): `dfeJacobian`,
  `endemicJacobian`, `dfeLyapunov`, `endemicLyapunov`.
- Comparative effectiveness formulas (`main.tex` L1249–1253): `modifiedReproductionNumber`,
  `reproductionReductionPct`.

## Formalization notes

- Section 3.3 (`main.tex` L301) prints $E_0 = (\omega/\mu_1, 0, 0)$ (omitting $\gamma$ in the
  denominator), whereas Sections 3.4, 3.6, and 4.1 use $E_0 = (\omega/(\gamma+\mu_1), 0, 0)$. Both
  `diseaseFreeEquilibrium` and `printedDiseaseFreePoint` are provided here.
-/

public section

namespace Papers.arxiv_2208_01980

open Set

/-! ### State orthant and cytokine removal rate -/

/-- Strict positive orthant $\mathbb{R}_+^3 = \{x \in \mathbb{R}^3 \mid \forall i, 0 < x_i\}$ for
the compartmental state $(S, I, B)$. -/
def positiveOrthant : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i, 0 < x i}

theorem positiveOrthant_def :
    positiveOrthant = {x : EuclideanSpace ℝ (Fin 3) | ∀ i, 0 < x i} := by rfl

@[simp]
theorem mem_positiveOrthant_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ positiveOrthant ↔ ∀ i, 0 < x i := by rfl

theorem mem_positiveOrthant_iff_coords {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ positiveOrthant ↔ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 := by
  rw [mem_positiveOrthant_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

theorem positiveOrthant_subset_nonnegOrthant :
    positiveOrthant ⊆ ODE.nonnegOrthant (Fin 3) := by
  intro x hx
  rw [ODE.mem_nonnegOrthant_iff]
  rw [mem_positiveOrthant_iff] at hx
  exact fun i ↦ (hx i).le

theorem isOpen_positiveOrthant : IsOpen positiveOrthant := by
  have h : positiveOrthant = ⋂ i : Fin 3, {x : EuclideanSpace ℝ (Fin 3) | 0 < x i} := by
    ext x; simp
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)

/-- Aggregate cytokine-induced *M. leprae* removal rate
$y = d_{11} + d_{12} + d_{13} + d_{14} + d_{15} + d_{16} + d_{17}$ corresponding to IL-2, IL-7,
TNF-$\alpha$, IFN-$\gamma$, IL-12, IL-15, and IL-17 (`main.tex` L154, L197–201, L237). -/
def cytokineRemovalSum (d : Fin 7 → ℝ) : ℝ :=
  ∑ k : Fin 7, d k

theorem cytokineRemovalSum_def (d : Fin 7 → ℝ) :
    cytokineRemovalSum d = ∑ k : Fin 7, d k := by rfl

theorem cytokineRemovalSum_nonneg {d : Fin 7 → ℝ} (hd : ∀ k, 0 ≤ d k) :
    0 ≤ cytokineRemovalSum d :=
  Finset.sum_nonneg fun k _ ↦ hd k

theorem cytokineRemovalSum_pos_of_pos {d : Fin 7 → ℝ} (hd : ∀ k, 0 < d k) :
    0 < cytokineRemovalSum d :=
  Finset.sum_pos (fun k _ ↦ hd k) Finset.univ_nonempty

/-! ### Uncontrolled within-host model `(1)–(3)` -/

/-- Autonomous vector field of the three-compartment within-host Type-I lepra reaction ODE system
`(1)–(3)` (`main.tex` L151–155) on `EuclideanSpace ℝ (Fin 3)` with coordinates
`x 0 = S`, `x 1 = I`, `x 2 = B`. -/
noncomputable def lepraField (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![ω - β * x 0 * x 2 - γ * x 0 - μ₁ * x 0,
      β * x 0 * x 2 - δ * x 1 - μ₁ * x 1,
      α * x 1 - cytokineRemovalSum d * x 2 - μ₂ * x 2]

theorem lepraField_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lepraField ω β γ μ₁ δ α μ₂ d x =
      WithLp.toLp 2
        ![ω - β * x 0 * x 2 - γ * x 0 - μ₁ * x 0,
          β * x 0 * x 2 - δ * x 1 - μ₁ * x 1,
          α * x 1 - cytokineRemovalSum d * x 2 - μ₂ * x 2] := by rfl

@[simp]
theorem lepraField_apply_zero (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lepraField ω β γ μ₁ δ α μ₂ d x 0 = ω - β * x 0 * x 2 - γ * x 0 - μ₁ * x 0 := by rfl

@[simp]
theorem lepraField_apply_one (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lepraField ω β γ μ₁ δ α μ₂ d x 1 = β * x 0 * x 2 - δ * x 1 - μ₁ * x 1 := by rfl

@[simp]
theorem lepraField_apply_two (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lepraField ω β γ μ₁ δ α μ₂ d x 2 =
      α * x 1 - cytokineRemovalSum d * x 2 - μ₂ * x 2 := by rfl

/-! ### Reproduction number, next-generation matrices, and equilibria -/

/-- Basic reproduction number
$\mathcal{R}_0 = \frac{\alpha \beta \omega}{(\gamma + \mu_1)(\delta + \mu_1)(y + \mu_2)}$
of the uncontrolled system `(1)–(3)` (`main.tex` L299). -/
noncomputable def basicReproductionNumber (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) : ℝ :=
  (α * β * ω) / ((γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂))

theorem basicReproductionNumber_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    basicReproductionNumber ω β γ μ₁ δ α μ₂ d =
      (α * β * ω) / ((γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) := by rfl

theorem basicReproductionNumber_pos {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁)
    (hδ : 0 < δ) (hα : 0 < α) (hμ₂ : 0 < μ₂) (hd : ∀ k, 0 ≤ d k) :
    0 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d := by
  have hy : 0 ≤ cytokineRemovalSum d := cytokineRemovalSum_nonneg hd
  rw [basicReproductionNumber_def]
  positivity

/-- Linearized new-infection matrix $F$ on the infected compartments $(I, B)$ at the disease-free
equilibrium $S_0 = \omega / (\gamma + \mu_1)$ (`main.tex` L298). -/
noncomputable def nextGenF (ω β γ μ₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, β * (ω / (γ + μ₁))], ![0, 0]]

theorem nextGenF_def (ω β γ μ₁ : ℝ) :
    nextGenF ω β γ μ₁ = Matrix.of ![![0, β * (ω / (γ + μ₁))], ![0, 0]] := by rfl

/-- Linearized compartment-transition matrix $V$ on the infected compartments $(I, B)$ at the
disease-free equilibrium (`main.tex` L298). -/
noncomputable def nextGenV (μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![δ + μ₁, 0], ![-α, cytokineRemovalSum d + μ₂]]

theorem nextGenV_def (μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    nextGenV μ₁ δ α μ₂ d = Matrix.of ![![δ + μ₁, 0], ![-α, cytokineRemovalSum d + μ₂]] := by rfl

/-- Next-generation matrix $K = F V^{-1}$ on the infected compartments $(I, B)$, whose spectral
radius equals $\mathcal{R}_0$ (`main.tex` L298–299). -/
noncomputable def nextGenMatrix (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  nextGenF ω β γ μ₁ * (nextGenV μ₁ δ α μ₂ d)⁻¹

theorem nextGenMatrix_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    nextGenMatrix ω β γ μ₁ δ α μ₂ d = nextGenF ω β γ μ₁ * (nextGenV μ₁ δ α μ₂ d)⁻¹ := by rfl

/-- Disease-free equilibrium $E_0 = (\omega / (\gamma + \mu_1), 0, 0)$ of `(1)–(3)`
(`main.tex` L322–323, L454, L547). -/
noncomputable def diseaseFreeEquilibrium (ω γ μ₁ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ω / (γ + μ₁), 0, 0]

theorem diseaseFreeEquilibrium_def (ω γ μ₁ : ℝ) :
    diseaseFreeEquilibrium ω γ μ₁ = WithLp.toLp 2 ![ω / (γ + μ₁), 0, 0] := by rfl

@[simp]
theorem diseaseFreeEquilibrium_apply_zero (ω γ μ₁ : ℝ) :
    diseaseFreeEquilibrium ω γ μ₁ 0 = ω / (γ + μ₁) := by rfl

@[simp]
theorem diseaseFreeEquilibrium_apply_one (ω γ μ₁ : ℝ) :
    diseaseFreeEquilibrium ω γ μ₁ 1 = 0 := by rfl

@[simp]
theorem diseaseFreeEquilibrium_apply_two (ω γ μ₁ : ℝ) :
    diseaseFreeEquilibrium ω γ μ₁ 2 = 0 := by rfl

/-- The point $(\omega / \mu_1, 0, 0)$ printed in `main.tex` L301 (which omits $\gamma$ in the
denominator and is non-equilibrium whenever $\omega, \gamma, \mu_1 > 0$). -/
noncomputable def printedDiseaseFreePoint (ω μ₁ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ω / μ₁, 0, 0]

theorem printedDiseaseFreePoint_def (ω μ₁ : ℝ) :
    printedDiseaseFreePoint ω μ₁ = WithLp.toLp 2 ![ω / μ₁, 0, 0] := by rfl

@[simp]
theorem printedDiseaseFreePoint_apply_zero (ω μ₁ : ℝ) :
    printedDiseaseFreePoint ω μ₁ 0 = ω / μ₁ := by rfl

@[simp]
theorem printedDiseaseFreePoint_apply_one (ω μ₁ : ℝ) :
    printedDiseaseFreePoint ω μ₁ 1 = 0 := by rfl

@[simp]
theorem printedDiseaseFreePoint_apply_two (ω μ₁ : ℝ) :
    printedDiseaseFreePoint ω μ₁ 2 = 0 := by rfl

/-- Infected (endemic) equilibrium $E^* = (S^*, I^*, B^*)$ of `(1)–(3)` (`main.tex` L302–306). -/
noncomputable def endemicEquilibrium (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let y := cytokineRemovalSum d
  WithLp.toLp 2
    ![(δ + μ₁) * (y + μ₂) / (α * β),
      (α * β * ω - (γ + μ₁) * (δ + μ₁) * (y + μ₂)) / (α * β * (δ + μ₁)),
      (α * β * ω - (γ + μ₁) * (δ + μ₁) * (y + μ₂)) / (β * (δ + μ₁) * (y + μ₂))]

theorem endemicEquilibrium_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    endemicEquilibrium ω β γ μ₁ δ α μ₂ d =
      WithLp.toLp 2
        ![(δ + μ₁) * (cytokineRemovalSum d + μ₂) / (α * β),
          (α * β * ω - (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) /
            (α * β * (δ + μ₁)),
          (α * β * ω - (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) /
            (β * (δ + μ₁) * (cytokineRemovalSum d + μ₂))] := by rfl

@[simp]
theorem endemicEquilibrium_apply_zero (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    endemicEquilibrium ω β γ μ₁ δ α μ₂ d 0 =
      (δ + μ₁) * (cytokineRemovalSum d + μ₂) / (α * β) := by rfl

@[simp]
theorem endemicEquilibrium_apply_one (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    endemicEquilibrium ω β γ μ₁ δ α μ₂ d 1 =
      (α * β * ω - (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) /
        (α * β * (δ + μ₁)) := by rfl

@[simp]
theorem endemicEquilibrium_apply_two (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    endemicEquilibrium ω β γ μ₁ δ α μ₂ d 2 =
      (α * β * ω - (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) /
        (β * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) := by rfl

/-- Equivalent $\mathcal{R}_0$-ratio form $S^* = \frac{\omega}{(\gamma + \mu_1)\mathcal{R}_0}$
of the endemic susceptible level (`main.tex` L302). -/
theorem endemicEquilibrium_zero_eq_div_reproduction {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hω : ω ≠ 0) (hβ : β ≠ 0) (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0)
    (hα : α ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    endemicEquilibrium ω β γ μ₁ δ α μ₂ d 0 =
      ω / ((γ + μ₁) * basicReproductionNumber ω β γ μ₁ δ α μ₂ d) := by
  rw [endemicEquilibrium_apply_zero, basicReproductionNumber_def]
  field_simp

/-- Equivalent $\mathcal{R}_0$-excess form
$I^* = \frac{(\gamma + \mu_1)(y + \mu_2)(\mathcal{R}_0 - 1)}{\alpha \beta}$ (`main.tex` L303). -/
theorem endemicEquilibrium_one_eq_reproduction {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : β ≠ 0) (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0)
    (hα : α ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    endemicEquilibrium ω β γ μ₁ δ α μ₂ d 1 =
      (γ + μ₁) * (cytokineRemovalSum d + μ₂) *
        (basicReproductionNumber ω β γ μ₁ δ α μ₂ d - 1) / (α * β) := by
  rw [endemicEquilibrium_apply_one, basicReproductionNumber_def]
  field_simp

/-- Equivalent $\mathcal{R}_0$-excess form
$B^* = \frac{(\gamma + \mu_1)(\mathcal{R}_0 - 1)}{\beta}$ (`main.tex` L306). -/
theorem endemicEquilibrium_two_eq_reproduction {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : β ≠ 0) (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0)
    (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    endemicEquilibrium ω β γ μ₁ δ α μ₂ d 2 =
      (γ + μ₁) * (basicReproductionNumber ω β γ μ₁ δ α μ₂ d - 1) / β := by
  rw [endemicEquilibrium_apply_two, basicReproductionNumber_def]
  field_simp

/-! ### Jacobian matrices and Korobeinikov Lyapunov functions -/

/-- State Jacobian matrix $Df(S, I, B)$ of `lepraField` at an arbitrary state `x`. -/
noncomputable def lepraJacobian (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![-β * x 2 - (γ + μ₁), 0, -β * x 0],
      ![β * x 2, -(δ + μ₁), β * x 0],
      ![0, α, -(cytokineRemovalSum d + μ₂)]]

theorem lepraJacobian_def (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lepraJacobian β γ μ₁ δ α μ₂ d x =
      Matrix.of
        ![![-β * x 2 - (γ + μ₁), 0, -β * x 0],
          ![β * x 2, -(δ + μ₁), β * x 0],
          ![0, α, -(cytokineRemovalSum d + μ₂)]] := by rfl

/-- Jacobian matrix $J_{E_0}$ of `(1)–(3)` at the disease-free equilibrium $E_0$
(`main.tex` L320–325). -/
noncomputable def dfeJacobian (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![-(γ + μ₁), 0, -(β * ω) / (γ + μ₁)],
      ![0, -(δ + μ₁), (β * ω) / (γ + μ₁)],
      ![0, α, -(cytokineRemovalSum d + μ₂)]]

theorem dfeJacobian_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    dfeJacobian ω β γ μ₁ δ α μ₂ d =
      Matrix.of
        ![![-(γ + μ₁), 0, -(β * ω) / (γ + μ₁)],
          ![0, -(δ + μ₁), (β * ω) / (γ + μ₁)],
          ![0, α, -(cytokineRemovalSum d + μ₂)]] := by rfl

/-- Jacobian matrix $J_{E^*}$ of `(1)–(3)` at the endemic equilibrium $E^*$
(`main.tex` L386–391). -/
noncomputable def endemicJacobian (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let y := cytokineRemovalSum d
  let r₀ := basicReproductionNumber ω β γ μ₁ δ α μ₂ d
  Matrix.of
    ![![-(γ + μ₁) * r₀, 0, -((δ + μ₁) * (y + μ₂)) / α],
      ![(γ + μ₁) * (r₀ - 1), -(δ + μ₁), ((δ + μ₁) * (y + μ₂)) / α],
      ![0, α, -(y + μ₂)]]

theorem endemicJacobian_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    endemicJacobian ω β γ μ₁ δ α μ₂ d =
      Matrix.of
        ![![-(γ + μ₁) * basicReproductionNumber ω β γ μ₁ δ α μ₂ d, 0,
            -((δ + μ₁) * (cytokineRemovalSum d + μ₂)) / α],
          ![(γ + μ₁) * (basicReproductionNumber ω β γ μ₁ δ α μ₂ d - 1), -(δ + μ₁),
            ((δ + μ₁) * (cytokineRemovalSum d + μ₂)) / α],
          ![0, α, -(cytokineRemovalSum d + μ₂)]] := by rfl

/-- Korobeinikov Lyapunov function
$U(S, I, B) = S_0 (\frac{S}{S_0} - \ln\frac{S}{S_0}) + I + \frac{\delta + \mu_1}{\alpha} B$
with $S_0 = \frac{\omega}{\gamma + \mu_1}$ for global stability of $E_0$ (`main.tex` L372). -/
noncomputable def dfeLyapunov (ω γ μ₁ δ α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let s₀ := ω / (γ + μ₁)
  s₀ * (x 0 / s₀ - Real.log (x 0 / s₀)) + x 1 + ((δ + μ₁) / α) * x 2

theorem dfeLyapunov_def (ω γ μ₁ δ α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dfeLyapunov ω γ μ₁ δ α x =
      (ω / (γ + μ₁)) * (x 0 / (ω / (γ + μ₁)) - Real.log (x 0 / (ω / (γ + μ₁)))) +
        x 1 + ((δ + μ₁) / α) * x 2 := by rfl

/-- Korobeinikov Lyapunov function
$U^*(S, I, B) = S^*\left(\frac{S}{S^*} - \ln\frac{S}{S^*}\right)
+ I^*\left(\frac{I}{I^*} - \ln\frac{I}{I^*}\right)
+ \frac{\delta + \mu_1}{\alpha} B^*\left(\frac{B}{B^*} - \ln\frac{B}{B^*}\right)$
for global stability of $E^*$ (`main.tex` L403). -/
noncomputable def endemicLyapunov (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let e := endemicEquilibrium ω β γ μ₁ δ α μ₂ d
  e 0 * (x 0 / e 0 - Real.log (x 0 / e 0)) +
    e 1 * (x 1 / e 1 - Real.log (x 1 / e 1)) +
    ((δ + μ₁) / α) * e 2 * (x 2 / e 2 - Real.log (x 2 / e 2))

theorem endemicLyapunov_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    endemicLyapunov ω β γ μ₁ δ α μ₂ d x =
      let e := endemicEquilibrium ω β γ μ₁ δ α μ₂ d
      e 0 * (x 0 / e 0 - Real.log (x 0 / e 0)) +
        e 1 * (x 1 / e 1 - Real.log (x 1 / e 1)) +
        ((δ + μ₁) / α) * e 2 * (x 2 / e 2 - Real.log (x 2 / e 2)) := by rfl

/-! ### Section 8: Drug-modified reproduction number and effectiveness -/

/-- Drug-modified reproduction number
$\overline{\mathcal{R}_0}(\epsilon, \rho, c) =
\frac{\alpha(1-\epsilon)\beta(1-\rho)\omega}{(\frac{\gamma}{1-c} + \mu_1)(\delta+\mu_1)(y+\mu_2)}$
under dapsone efficacy $\epsilon$, rifampin efficacy $\rho$, and clofazimine efficacy $c$
(`main.tex` L1249). -/
noncomputable def modifiedReproductionNumber (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (ε ρ c : ℝ) : ℝ :=
  (α * (1 - ε) * β * (1 - ρ) * ω) /
    ((γ / (1 - c) + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂))

theorem modifiedReproductionNumber_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (ε ρ c : ℝ) :
    modifiedReproductionNumber ω β γ μ₁ δ α μ₂ d ε ρ c =
      (α * (1 - ε) * β * (1 - ρ) * ω) /
        ((γ / (1 - c) + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) := by rfl

/-- Percentage reduction in the basic reproduction number
$\frac{\mathcal{R}_0 - \overline{\mathcal{R}_0}}{\mathcal{R}_0} \times 100$ (`main.tex` L1253). -/
noncomputable def reproductionReductionPct (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (ε ρ c : ℝ) : ℝ :=
  ((basicReproductionNumber ω β γ μ₁ δ α μ₂ d -
      modifiedReproductionNumber ω β γ μ₁ δ α μ₂ d ε ρ c) /
    basicReproductionNumber ω β γ μ₁ δ α μ₂ d) * 100

theorem reproductionReductionPct_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (ε ρ c : ℝ) :
    reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ c =
      ((basicReproductionNumber ω β γ μ₁ δ α μ₂ d -
          modifiedReproductionNumber ω β γ μ₁ δ α μ₂ d ε ρ c) /
        basicReproductionNumber ω β γ μ₁ δ α μ₂ d) * 100 := by rfl

end Papers.arxiv_2208_01980

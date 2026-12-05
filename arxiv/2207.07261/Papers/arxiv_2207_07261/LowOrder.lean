module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hennes Hajduk, Dmitri Kuzmin,
   "Bound-preserving and entropy-stable algebraic flux correction schemes for the shallow water
   equations with topography", arXiv:2207.07261, https://arxiv.org/abs/2207.07261v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07261.ConservationLawAFC
public import Papers.arxiv_2207_07261.ContinuousAndTargetSWE
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Low-Order Property-Preserving Scheme for the Shallow Water Equations

Formalizes the low-order algebraic Lax–Friedrichs (ALF) shallow water scheme with bathymetry
limiting from Section 3.2 (`L379–493`, `L675–684`) of `arXiv:2207.07261v1` (`iccfd11-3003.tex`)
under standard Lean axioms:

1. **Naive low-order scheme and non-well-balancedness**:
   `naiveLowOrderMassRhs`, `naiveLowOrderMomRhs`, and an explicit lake-at-rest counterexample
   (`exists_naiveLowOrderMassRhs_ne_zero_of_isDiscreteLakeAtRest`) showing the naive mass equation
   fails to vanish when $h_i + b_i$ is constant with $h_i \neq h_j$.
2. **Surface-diffusion mass discretization**:
   `surfDiffMassRhs`, well-balancedness on constant surface elevation
   (`surfDiffMassRhs_eq_zero_of_const_surface`), and negativity witness
   (`surfDiffBarState_neg_witness`) near dry zones.
3. **Rusanov / local Lax–Friedrichs viscosity and height bar-state
   positivity**: `rusanovWaveSpeed`, `rusanovCoeff`, nonnegativity and symmetry
   (`rusanovWaveSpeed_nonneg`, `rusanovCoeff_nonneg`, `rusanovCoeff_symm`), `alfHeightBarState`,
   compatibility with `alfBarState` (`alfHeightBarState_eq_alfBarState_fst`), and positivity
   (`alfHeightBarState_nonneg_of_rusanov`).
4. **Bathymetry limiter and low-order height scheme**: `bathymetryLimiter`, symmetry
   (`bathymetryLimiter_symm`), `[0, 1]` bounds (`bathymetryLimiter_mem_Icc`),
   `lowOrderHeightBarState`, nonnegativity (`lowOrderHeightBarState_nonneg`), symmetric-sum
   reduction (`lowOrderHeightBarState_add_symm`), `lowOrderMassRhs`, and bar-state reformulation
   (`lowOrderMassRhs_eq_sum_barState`).
5. **Lake-at-rest well-balancedness of the bathymetry limiter**:
   `wellBalanced_bathymetryLimiter` and component lemmas.
6. **Low-order momentum scheme and momentum bar states**:
   `lowOrderMomRhs`, `alfMomBarState`, `lowOrderMomBarState`, compatibility with `alfBarState`
   (`alfMomBarState_eq_alfBarState_snd`), expanded bar-state form
   (`lowOrderMomBarState_eq_expanded`), bar-state RHS identity (`lowOrderMomRhs_eq_sum_barState`),
   symmetric-pair identity (`lowOrderMomBarState_add_symm`), and lake-at-rest vanishing
   (`lowOrderMomRhs_eq_zero_of_isDiscreteLakeAtRest`).

## Source correspondence

- `iccfd11-3003.tex`, Section 3.2 (`\label{eq-naive}`, and lines 675–684).

## Formalization notes

None for the definitions and results in this module.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_07261

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Naive Low-Order Scheme and Non-Well-Balanced Counterexample -/

section NaiveAndSurfaceDiffusion

variable {ι : Type*} {d : ℕ}

/-- Naive low-order continuity RHS
$\sum_{j \in \mathcal{N}_i \setminus \{i\}} [d_{ij}(h_j - h_i) - ((h\mathbf{v})_j -
(h\mathbf{v})_i)^\top \mathbf{c}_{ij}]$. -/
def naiveLowOrderMassRhs [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h : ι → ℝ) (hv : ι → Euc[d]) (i : ι) : ℝ :=
  ∑ j ∈ (stencil i).erase i, (d_coeff i j * (h j - h i) - ⟪hv j - hv i, c i j⟫)

@[grind =]
theorem naiveLowOrderMassRhs_apply [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h : ι → ℝ) (hv : ι → Euc[d]) (i : ι) :
    naiveLowOrderMassRhs stencil d_coeff c h hv i =
      ∑ j ∈ (stencil i).erase i, (d_coeff i j * (h j - h i) - ⟪hv j - hv i, c i j⟫) := by
  unfold naiveLowOrderMassRhs; rfl

/-- Naive low-order momentum RHS
$\sum_{j \in \mathcal{N}_i \setminus \{i\}} [d_{ij}((h\mathbf{v})_j - (h\mathbf{v})_i) -
(\mathbf{f}_j^{h\mathbf{v}} - \mathbf{f}_i^{h\mathbf{v}})\mathbf{c}_{ij} -
\frac{g}{2}(h_i + h_j)(b_j - b_i)\mathbf{c}_{ij}]$. -/
def naiveLowOrderMomRhs [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι) : Euc[d] :=
  ∑ j ∈ (stencil i).erase i,
    (d_coeff i j • (hv j - hv i) -
      (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j)) -
      (g / 2 * (h i + h j) * (b j - b i)) • c i j)

@[grind =]
theorem naiveLowOrderMomRhs_apply [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι) :
    naiveLowOrderMomRhs g stencil d_coeff c h b hv i =
      ∑ j ∈ (stencil i).erase i,
        (d_coeff i j • (hv j - hv i) -
          (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j)) -
          (g / 2 * (h i + h j) * (b j - b i)) • c i j) := by
  unfold naiveLowOrderMomRhs; rfl

/-- Counterexample showing the naive low-order mass discretization is not
well-balanced for lake-at-rest equilibria with non-constant bathymetry: on two nodes with
$h = (1, 2)$, $b = (1, 0)$, constant free surface $H \equiv 2$, zero velocity and discharge, and
$d_{ij} = 1 > 0$, `naiveLowOrderMassRhs` is nonzero. -/
theorem exists_naiveLowOrderMassRhs_ne_zero_of_isDiscreteLakeAtRest :
    ∃ (stencil : Fin 2 → Finset (Fin 2)) (d_coeff : Fin 2 → Fin 2 → ℝ)
      (c : Fin 2 → Fin 2 → Euc[1]) (h b : Fin 2 → ℝ) (hv v : Fin 2 → Euc[1]) (i : Fin 2),
      (∀ k l, 0 < d_coeff k l) ∧
      IsDiscreteLakeAtRest stencil h b hv v ∧
      (∀ k l, h k + b k = h l + b l) ∧
      naiveLowOrderMassRhs stencil d_coeff c h hv i ≠ 0 := by
  let stencil : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  let d_coeff : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let c : Fin 2 → Fin 2 → Euc[1] := fun _ _ ↦ 0
  let h : Fin 2 → ℝ := ![1, 2]
  let b : Fin 2 → ℝ := ![1, 0]
  let hv : Fin 2 → Euc[1] := 0
  let v : Fin 2 → Euc[1] := 0
  refine ⟨stencil, d_coeff, c, h, b, hv, v, 0, fun _ _ ↦ zero_lt_one, ?_, ?_, ?_⟩
  · rw [isDiscreteLakeAtRest_iff]
    refine ⟨?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
    · simp [Fin.forall_fin_two, h]
    · simp only [Fin.forall_fin_two]
      refine ⟨⟨fun _ ↦ Or.inr (by norm_num [h, b]), fun _ ↦ Or.inr (by norm_num [h, b])⟩,
        ⟨fun _ ↦ Or.inr (by norm_num [h, b]), fun _ ↦ Or.inr (by norm_num [h, b])⟩⟩
  · simp only [Fin.forall_fin_two]
    refine ⟨⟨by norm_num [h, b], by norm_num [h, b]⟩,
      ⟨by norm_num [h, b], by norm_num [h, b]⟩⟩
  · have herase : (stencil 0).erase 0 = {1} := by decide
    rw [naiveLowOrderMassRhs_apply, herase, Finset.sum_singleton]
    norm_num [d_coeff, c, h, hv]

/-! ### 2. Intermediate Surface-Diffusion Mass Discretization -/

/-- Total-height-diffusion continuity RHS
$\sum_{j \in \mathcal{N}_i \setminus \{i\}} [d_{ij}(H_j - H_i) - ((h\mathbf{v})_j -
(h\mathbf{v})_i)^\top \mathbf{c}_{ij}]$ where $H_k = h_k + b_k$. -/
def surfDiffMassRhs [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι) : ℝ :=
  ∑ j ∈ (stencil i).erase i,
    (d_coeff i j * ((h j + b j) - (h i + b i)) - ⟪hv j - hv i, c i j⟫)

@[grind =]
theorem surfDiffMassRhs_apply [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι) :
    surfDiffMassRhs stencil d_coeff c h b hv i =
      ∑ j ∈ (stencil i).erase i,
        (d_coeff i j * ((h j + b j) - (h i + b i)) - ⟪hv j - hv i, c i j⟫) := by
  unfold surfDiffMassRhs; rfl

/-- The total-height-diffusion discretization vanishes when
$(h\mathbf{v}) \equiv 0$ and the free surface elevation $H_k = h_k + b_k$ is constant across
neighbors. -/
theorem surfDiffMassRhs_eq_zero_of_const_surface [DecidableEq ι] (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι)
    (hhv : ∀ k, hv k = 0) (hH : ∀ j ∈ (stencil i).erase i, h j + b j = h i + b i) :
    surfDiffMassRhs stencil d_coeff c h b hv i = 0 := by
  rw [surfDiffMassRhs_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  simp [hhv j, hhv i, hH j hj]

/-- Witness showing that the intermediate total-height-diffusion discretization can produce
negative intermediate bar states $(h_i + h_j)/2 + (b_j - b_i)/2 < 0$ (and a negative mass RHS
at a dry node) even when $h \ge 0$ and $(h\mathbf{v}) \equiv 0$. -/
theorem surfDiffBarState_neg_witness :
    ∃ (stencil : Fin 2 → Finset (Fin 2)) (d_coeff : Fin 2 → Fin 2 → ℝ)
      (c : Fin 2 → Fin 2 → Euc[1]) (h b : Fin 2 → ℝ) (hv : Fin 2 → Euc[1]) (i j : Fin 2),
      (∀ k, 0 ≤ h k) ∧ (∀ k, hv k = 0) ∧ (∀ k l, 0 < d_coeff k l) ∧
      j ∈ (stencil i).erase i ∧ b j < b i ∧ h i + h j < b i - b j ∧
      (h i + h j) / 2 + (b j - b i) / 2 < 0 ∧
      surfDiffMassRhs stencil d_coeff c h b hv i < 0 := by
  let stencil : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  let d_coeff : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let c : Fin 2 → Fin 2 → Euc[1] := fun _ _ ↦ 0
  let h : Fin 2 → ℝ := ![0, 0]
  let b : Fin 2 → ℝ := ![1, 0]
  let hv : Fin 2 → Euc[1] := 0
  refine ⟨stencil, d_coeff, c, h, b, hv, 0, 1, ?_, fun _ ↦ rfl, fun _ _ ↦ zero_lt_one,
    by decide, by norm_num [b], by norm_num [h, b], by norm_num [h, b], ?_⟩
  · simp [Fin.forall_fin_two, h]
  · have herase : (stencil 0).erase 0 = {1} := by decide
    rw [surfDiffMassRhs_apply, herase, Finset.sum_singleton]
    norm_num [d_coeff, c, h, b, hv]

end NaiveAndSurfaceDiffusion

/-! ### 3. Rusanov Viscosity and ALF Height Bar-State Positivity -/

section RusanovAndAlfBarState

variable {ι : Type*} {d : ℕ}

/-- Local maximum Rusanov wave speed
$\lambda_{ij}^{\max} = \max\{|\mathbf{v}_i \cdot \mathbf{c}_{ij}/|\mathbf{c}_{ij}|| +
\sqrt{g h_i},\; |\mathbf{v}_j \cdot \mathbf{c}_{ij}/|\mathbf{c}_{ij}|| + \sqrt{g h_j}\}$. When
$\mathbf{c}_{ij} = 0$, the unit-direction inner products evaluate to
$0$. -/
def rusanovWaveSpeed (g h_i h_j : ℝ) (v_i v_j c_ij : Euc[d]) : ℝ :=
  max (|⟪v_i, (‖c_ij‖)⁻¹ • c_ij⟫| + Real.sqrt (g * h_i))
      (|⟪v_j, (‖c_ij‖)⁻¹ • c_ij⟫| + Real.sqrt (g * h_j))

@[grind =]
theorem rusanovWaveSpeed_apply (g h_i h_j : ℝ) (v_i v_j c_ij : Euc[d]) :
    rusanovWaveSpeed g h_i h_j v_i v_j c_ij =
      max (|⟪v_i, (‖c_ij‖)⁻¹ • c_ij⟫| + Real.sqrt (g * h_i))
          (|⟪v_j, (‖c_ij‖)⁻¹ • c_ij⟫| + Real.sqrt (g * h_j)) := by
  unfold rusanovWaveSpeed; rfl

/-- Symmetric Rusanov / local Lax–Friedrichs artificial viscosity coefficient
$d_{ij} = \max\{\lambda_{ij}^{\max} |\mathbf{c}_{ij}|, \lambda_{ji}^{\max} |\mathbf{c}_{ji}|\}$. -/
def rusanovCoeff (g : ℝ) (c : ι → ι → Euc[d]) (h : ι → ℝ) (v : ι → Euc[d])
    (i j : ι) : ℝ :=
  max (rusanovWaveSpeed g (h i) (h j) (v i) (v j) (c i j) * ‖c i j‖)
      (rusanovWaveSpeed g (h j) (h i) (v j) (v i) (c j i) * ‖c j i‖)

@[grind =]
theorem rusanovCoeff_apply (g : ℝ) (c : ι → ι → Euc[d]) (h : ι → ℝ) (v : ι → Euc[d])
    (i j : ι) :
    rusanovCoeff g c h v i j =
      max (rusanovWaveSpeed g (h i) (h j) (v i) (v j) (c i j) * ‖c i j‖)
          (rusanovWaveSpeed g (h j) (h i) (v j) (v i) (c j i) * ‖c j i‖) := by
  unfold rusanovCoeff; rfl

/-- Nonnegativity of `rusanovWaveSpeed`. -/
theorem rusanovWaveSpeed_nonneg (g h_i h_j : ℝ) (v_i v_j c_ij : Euc[d]) :
    0 ≤ rusanovWaveSpeed g h_i h_j v_i v_j c_ij := by
  rw [rusanovWaveSpeed_apply]
  exact le_max_of_le_left (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

/-- Nonnegativity of `rusanovCoeff`. -/
theorem rusanovCoeff_nonneg (g : ℝ) (c : ι → ι → Euc[d]) (h : ι → ℝ) (v : ι → Euc[d])
    (i j : ι) : 0 ≤ rusanovCoeff g c h v i j := by
  rw [rusanovCoeff_apply]
  exact le_max_of_le_left (mul_nonneg (rusanovWaveSpeed_nonneg _ _ _ _ _ _) (norm_nonneg _))

/-- Symmetry of `rusanovCoeff`: $d_{ij} = d_{ji}$. -/
theorem rusanovCoeff_symm (g : ℝ) (c : ι → ι → Euc[d]) (h : ι → ℝ) (v : ι → Euc[d])
    (i j : ι) : rusanovCoeff g c h v i j = rusanovCoeff g c h v j i := by
  simp only [rusanovCoeff_apply, max_comm]

/-- First component of the algebraic Lax–Friedrichs bar state for the shallow water equations:
$\bar{h}_{ij} = \frac{h_j + h_i}{2} - \frac{((h\mathbf{v})_j - (h\mathbf{v})_i) \cdot
\mathbf{c}_{ij}}{2 d_{ij}}$. -/
def alfHeightBarState (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h : ι → ℝ)
    (hv : ι → Euc[d]) (i j : ι) : ℝ :=
  (h j + h i) / 2 - ⟪hv j - hv i, c i j⟫ / (2 * d_coeff i j)

@[grind =]
theorem alfHeightBarState_apply (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h : ι → ℝ)
    (hv : ι → Euc[d]) (i j : ι) :
    alfHeightBarState d_coeff c h hv i j =
      (h j + h i) / 2 - ⟪hv j - hv i, c i j⟫ / (2 * d_coeff i j) := by
  unfold alfHeightBarState; rfl

/-- `alfHeightBarState` coincides with the first component of `alfBarState` applied to the
shallow water flux `sweFlux g`. -/
theorem alfHeightBarState_eq_alfBarState_fst (g : ℝ) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h : ι → ℝ) (hv : ι → Euc[d]) (i j : ι) :
    alfHeightBarState d_coeff c h hv i j =
      (alfBarState d_coeff (sweFlux g) c (fun k ↦ (h k, hv k)) i j).1 := by
  rw [alfHeightBarState_apply, alfBarState_apply]
  change (h j + h i) / 2 - ⟪hv j - hv i, c i j⟫ / (2 * d_coeff i j) =
    (1 / 2 : ℝ) * (h j + h i) -
      (1 / (2 * d_coeff i j)) *
        ((sweFlux g (h j, hv j) (c i j)).1 - (sweFlux g (h i, hv i) (c i j)).1)
  rw [sweFlux_apply, sweFlux_apply, sweMassFlux_apply, sweMassFlux_apply, ← inner_sub_left]
  ring

/-- Nonnegativity of the ALF height bar state $\bar{h}_{ij} \ge 0$ when $d_{ij}$ bounds the
Rusanov artificial viscosity coefficient and $(h\mathbf{v})_k = h_k \mathbf{v}_k$ with
$h_i, h_j \ge 0$. -/
theorem alfHeightBarState_nonneg_of_rusanov {g : ℝ} (_hg : 0 ≤ g) {d_coeff : ι → ι → ℝ}
    {c : ι → ι → Euc[d]} {h : ι → ℝ} {hv v : ι → Euc[d]} {i j : ι}
    (hhi : 0 ≤ h i) (hhj : 0 ≤ h j) (hhvi : hv i = h i • v i) (hhvj : hv j = h j • v j)
    (hrus : rusanovCoeff g c h v i j ≤ d_coeff i j)
    (hd : c i j = 0 ∨ 0 < d_coeff i j) :
    0 ≤ alfHeightBarState d_coeff c h hv i j := by
  rw [alfHeightBarState_apply]
  rcases hd with hc0 | hdpos
  · simp [hc0]; linarith
  · by_cases hc0 : c i j = 0
    · simp [hc0]; linarith
    · have hrpos : 0 < ‖c i j‖ := norm_pos_iff.mpr hc0
      let n : Euc[d] := (‖c i j‖)⁻¹ • c i j
      have hcij : c i j = ‖c i j‖ • n := by
        simp only [n, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
      have hlam : rusanovWaveSpeed g (h i) (h j) (v i) (v j) (c i j) * ‖c i j‖ ≤
          d_coeff i j :=
        (le_max_left _ _).trans (by simpa [rusanovCoeff_apply] using hrus)
      have hvi_abs : |⟪v i, n⟫| ≤ rusanovWaveSpeed g (h i) (h j) (v i) (v j) (c i j) := by
        rw [rusanovWaveSpeed_apply]
        exact le_max_of_le_left
          (le_add_of_nonneg_right (Real.sqrt_nonneg (g * h i)))
      have hvj_abs : |⟪v j, n⟫| ≤ rusanovWaveSpeed g (h i) (h j) (v i) (v j) (c i j) := by
        rw [rusanovWaveSpeed_apply]
        exact le_max_of_le_right
          (le_add_of_nonneg_right (Real.sqrt_nonneg (g * h j)))
      have hvi_bd : -⟪v i, n⟫ * ‖c i j‖ ≤ d_coeff i j :=
        ((mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hvi_abs) hrpos.le).trans hlam)
      have hvj_bd : ⟪v j, n⟫ * ‖c i j‖ ≤ d_coeff i j :=
        ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans hvj_abs) hrpos.le).trans hlam)
      have hn_j : ⟪v j, c i j⟫ = ⟪v j, n⟫ * ‖c i j‖ := by
        conv_lhs => rw [hcij]
        rw [real_inner_smul_right, mul_comm]
      have hn_i : ⟪v i, c i j⟫ = ⟪v i, n⟫ * ‖c i j‖ := by
        conv_lhs => rw [hcij]
        rw [real_inner_smul_right, mul_comm]
      have hinner_eq : ⟪hv j - hv i, c i j⟫ =
          h j * (⟪v j, n⟫ * ‖c i j‖) + h i * (-⟪v i, n⟫ * ‖c i j‖) := by
        rw [hhvj, hhvi, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hn_j, hn_i]
        ring
      have hinner_le : ⟪hv j - hv i, c i j⟫ ≤ (h j + h i) * d_coeff i j := by
        rw [hinner_eq]
        have h1 : h j * (⟪v j, n⟫ * ‖c i j‖) ≤ h j * d_coeff i j :=
          mul_le_mul_of_nonneg_left hvj_bd hhj
        have h2 : h i * (-⟪v i, n⟫ * ‖c i j‖) ≤ h i * d_coeff i j :=
          mul_le_mul_of_nonneg_left hvi_bd hhi
        linarith
      have hdiv_le : ⟪hv j - hv i, c i j⟫ / (2 * d_coeff i j) ≤ (h j + h i) / 2 := by
        have hd2 : 0 < 2 * d_coeff i j := by linarith
        rw [div_le_iff₀ hd2]
        have hmul : (h j + h i) / 2 * (2 * d_coeff i j) = (h j + h i) * d_coeff i j := by
          ring
        linarith
      linarith

end RusanovAndAlfBarState

/-! ### 4. Bathymetry Limiter and Low-Order Continuity Scheme -/

section BathymetryLimiterAndMassScheme

variable {ι : Type*} {d : ℕ}

/-- Bathymetry limiter $\alpha_{ij}^b$ ensuring nonnegativity of both
$\bar{h}_{ij}^b$ and $\bar{h}_{ji}^b$ while keeping $\alpha_{ij}^b = \alpha_{ji}^b \in [0, 1]$:
$\min\{1, 2\bar{h}_{ji}/(b_j - b_i)\}$ if $b_i - b_j < 0$, $1$ if $b_i - b_j = 0$, and
$\min\{1, 2\bar{h}_{ij}/(b_i - b_j)\}$ if $b_i - b_j > 0$. -/
def bathymetryLimiter (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv : ι → Euc[d]) (i j : ι) : ℝ :=
  if b i - b j < 0 then
    min 1 (2 * alfHeightBarState d_coeff c h hv j i / (b j - b i))
  else if b i - b j = 0 then
    1
  else
    min 1 (2 * alfHeightBarState d_coeff c h hv i j / (b i - b j))

@[grind =]
theorem bathymetryLimiter_apply (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv : ι → Euc[d]) (i j : ι) :
    bathymetryLimiter d_coeff c h b hv i j =
      if b i - b j < 0 then
        min 1 (2 * alfHeightBarState d_coeff c h hv j i / (b j - b i))
      else if b i - b j = 0 then
        1
      else
        min 1 (2 * alfHeightBarState d_coeff c h hv i j / (b i - b j)) := by
  unfold bathymetryLimiter; rfl

/-- Symmetry of the bathymetry limiter: $\alpha_{ij}^b = \alpha_{ji}^b$. -/
theorem bathymetryLimiter_symm (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv : ι → Euc[d]) (i j : ι) :
    bathymetryLimiter d_coeff c h b hv i j = bathymetryLimiter d_coeff c h b hv j i := by
  rw [bathymetryLimiter_apply, bathymetryLimiter_apply]
  rcases lt_trichotomy (b i) (b j) with hlt | heq | hgt
  · have h1 : b i - b j < 0 := sub_neg.mpr hlt
    have h2 : ¬ b j - b i < 0 := not_lt.mpr (sub_nonneg.mpr hlt.le)
    have h3 : b j - b i ≠ 0 := sub_ne_zero.mpr hlt.ne'
    simp [h1, h2, h3]
  · simp [heq]
  · have h1 : ¬ b i - b j < 0 := not_lt.mpr (sub_nonneg.mpr hgt.le)
    have h2 : b i - b j ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have h3 : b j - b i < 0 := sub_neg.mpr hgt
    simp [h1, h2, h3]

/-- Bounds $\alpha_{ij}^b \in [0, 1]$ whenever both $\bar{h}_{ij} \ge 0$ and $\bar{h}_{ji} \ge 0$.
-/
theorem bathymetryLimiter_mem_Icc {d_coeff : ι → ι → ℝ} {c : ι → ι → Euc[d]} {h b : ι → ℝ}
    {hv : ι → Euc[d]} {i j : ι}
    (hhi : 0 ≤ alfHeightBarState d_coeff c h hv i j)
    (hhj : 0 ≤ alfHeightBarState d_coeff c h hv j i) :
    bathymetryLimiter d_coeff c h b hv i j ∈ Set.Icc 0 1 := by
  rw [bathymetryLimiter_apply, Set.mem_Icc]
  split_ifs with hlt heq
  · have hpos : 0 < b j - b i := by linarith
    refine ⟨le_min zero_le_one (div_nonneg (by linarith) hpos.le), min_le_left _ _⟩
  · norm_num
  · have hpos : 0 < b i - b j := lt_of_le_of_ne (by linarith) (Ne.symm heq)
    refine ⟨le_min zero_le_one (div_nonneg (by linarith) hpos.le), min_le_left _ _⟩

/-- When $b_i = b_j$, the bathymetry limiter equals $1$. -/
theorem bathymetryLimiter_eq_one_of_eq (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) {i j : ι} (hb : b i = b j) :
    bathymetryLimiter d_coeff c h b hv i j = 1 := by
  simp [bathymetryLimiter_apply, hb]

/-- Bathymetry-limited low-order water-height bar state
$\bar{h}_{ij}^b = \bar{h}_{ij} + \frac{\alpha_{ij}^b}{2}(b_j - b_i)$. -/
def lowOrderHeightBarState (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv : ι → Euc[d]) (i j : ι) : ℝ :=
  alfHeightBarState d_coeff c h hv i j +
    (bathymetryLimiter d_coeff c h b hv i j / 2) * (b j - b i)

@[grind =]
theorem lowOrderHeightBarState_apply (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv : ι → Euc[d]) (i j : ι) :
    lowOrderHeightBarState d_coeff c h b hv i j =
      alfHeightBarState d_coeff c h hv i j +
        (bathymetryLimiter d_coeff c h b hv i j / 2) * (b j - b i) := by
  unfold lowOrderHeightBarState; rfl

/-- Nonnegativity of the bathymetry-limited low-order height bar state $\bar{h}_{ij}^b \ge 0$
whenever $\bar{h}_{ij} \ge 0$ and $\bar{h}_{ji} \ge 0$. -/
theorem lowOrderHeightBarState_nonneg {d_coeff : ι → ι → ℝ} {c : ι → ι → Euc[d]} {h b : ι → ℝ}
    {hv : ι → Euc[d]} {i j : ι}
    (hhi : 0 ≤ alfHeightBarState d_coeff c h hv i j)
    (hhj : 0 ≤ alfHeightBarState d_coeff c h hv j i) :
    0 ≤ lowOrderHeightBarState d_coeff c h b hv i j := by
  rw [lowOrderHeightBarState_apply, bathymetryLimiter_apply]
  split_ifs with hlt heq
  · have hpos : 0 < b j - b i := by linarith
    have hal : 0 ≤ min 1 (2 * alfHeightBarState d_coeff c h hv j i / (b j - b i)) :=
      le_min zero_le_one (div_nonneg (by linarith) hpos.le)
    nlinarith
  · have hbj : b j - b i = 0 := by linarith
    rw [hbj, mul_zero, add_zero]
    exact hhi
  · have hpos : 0 < b i - b j := lt_of_le_of_ne (by linarith) (Ne.symm heq)
    have hle : min 1 (2 * alfHeightBarState d_coeff c h hv i j / (b i - b j)) ≤
        2 * alfHeightBarState d_coeff c h hv i j / (b i - b j) := min_le_right _ _
    have hmul : min 1 (2 * alfHeightBarState d_coeff c h hv i j / (b i - b j)) * (b i - b j) ≤
        2 * alfHeightBarState d_coeff c h hv i j := by
      calc
        min 1 (2 * alfHeightBarState d_coeff c h hv i j / (b i - b j)) * (b i - b j)
          ≤ (2 * alfHeightBarState d_coeff c h hv i j / (b i - b j)) * (b i - b j) :=
            mul_le_mul_of_nonneg_right hle hpos.le
        _ = 2 * alfHeightBarState d_coeff c h hv i j := div_mul_cancel₀ _ hpos.ne'
    linarith

/-- Nonnegativity of $\bar{h}_{ij}^b \ge 0$ directly under the Rusanov viscosity bound. -/
theorem lowOrderHeightBarState_nonneg_of_rusanov {g : ℝ} (hg : 0 ≤ g) {d_coeff : ι → ι → ℝ}
    {c : ι → ι → Euc[d]} {h b : ι → ℝ} {hv v : ι → Euc[d]} {i j : ι}
    (hhi : 0 ≤ h i) (hhj : 0 ≤ h j) (hhvi : hv i = h i • v i) (hhvj : hv j = h j • v j)
    (hrus_ij : rusanovCoeff g c h v i j ≤ d_coeff i j)
    (hrus_ji : rusanovCoeff g c h v j i ≤ d_coeff j i)
    (hd_ij : c i j = 0 ∨ 0 < d_coeff i j) (hd_ji : c j i = 0 ∨ 0 < d_coeff j i) :
    0 ≤ lowOrderHeightBarState d_coeff c h b hv i j :=
  lowOrderHeightBarState_nonneg
    (alfHeightBarState_nonneg_of_rusanov hg hhi hhj hhvi hhvj hrus_ij hd_ij)
    (alfHeightBarState_nonneg_of_rusanov hg hhj hhi hhvj hhvi hrus_ji hd_ji)

/-- Cancellation of bathymetry terms in the sum $\bar{h}_{ij}^b + \bar{h}_{ji}^b =
\bar{h}_{ij} + \bar{h}_{ji}$ by symmetry of $\alpha_{ij}^b$. -/
theorem lowOrderHeightBarState_add_symm (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) (i j : ι) :
    lowOrderHeightBarState d_coeff c h b hv i j +
      lowOrderHeightBarState d_coeff c h b hv j i =
      alfHeightBarState d_coeff c h hv i j + alfHeightBarState d_coeff c h hv j i := by
  rw [lowOrderHeightBarState_apply, lowOrderHeightBarState_apply, bathymetryLimiter_symm]
  ring

/-- General pair-sum identity for `alfHeightBarState` when $d_{ij} = d_{ji}$. -/
theorem alfHeightBarState_add_eq (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h : ι → ℝ) (hv : ι → Euc[d]) {i j : ι} (hd : d_coeff i j = d_coeff j i) :
    alfHeightBarState d_coeff c h hv i j + alfHeightBarState d_coeff c h hv j i =
      h i + h j - ⟪hv j - hv i, c i j - c j i⟫ / (2 * d_coeff i j) := by
  rw [alfHeightBarState_apply, alfHeightBarState_apply, ← hd, inner_sub_right]
  have hflip : ⟪hv i - hv j, c j i⟫ = -⟪hv j - hv i, c j i⟫ := by
    rw [← inner_neg_left, neg_sub]
  rw [hflip]
  ring

/-- When $\mathbf{c}_{ij} = -\mathbf{c}_{ji}$ and $d_{ij} = d_{ji}$, $\bar{h}_{ij}^b +
\bar{h}_{ji}^b = h_i + h_j - \frac{((h\mathbf{v})_j - (h\mathbf{v})_i) \cdot
\mathbf{c}_{ij}}{d_{ij}}$. -/
theorem lowOrderHeightBarState_add_of_skew_c (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) {i j : ι}
    (hc : c i j = -c j i) (hd : d_coeff i j = d_coeff j i) :
    lowOrderHeightBarState d_coeff c h b hv i j +
      lowOrderHeightBarState d_coeff c h b hv j i =
      h i + h j - ⟪hv j - hv i, c i j⟫ / d_coeff i j := by
  rw [lowOrderHeightBarState_add_symm, alfHeightBarState_add_eq d_coeff c h hv hd]
  have hcji : c j i = -c i j := by rw [hc, neg_neg]
  rw [hcji, sub_neg_eq_add, ← two_smul ℝ (c i j), real_inner_smul_right]
  ring

/-- When $\mathbf{c}_{ij} = \mathbf{c}_{ji}$ (or $(h\mathbf{v})_i = (h\mathbf{v})_j$) and
$d_{ij} = d_{ji}$, $\bar{h}_{ij}^b + \bar{h}_{ji}^b = h_i + h_j$. -/
theorem lowOrderHeightBarState_add_of_symm_c (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) {i j : ι}
    (hc : c i j = c j i) (hd : d_coeff i j = d_coeff j i) :
    lowOrderHeightBarState d_coeff c h b hv i j +
      lowOrderHeightBarState d_coeff c h b hv j i = h i + h j := by
  rw [lowOrderHeightBarState_add_symm, alfHeightBarState_add_eq d_coeff c h hv hd, hc, sub_self,
    inner_zero_right, zero_div, sub_zero]

/-- Low-order continuity RHS
$\sum_{j \in \mathcal{N}_i \setminus \{i\}} [d_{ij}(h_j - h_i + \alpha_{ij}^b (b_j - b_i)) -
((h\mathbf{v})_j - (h\mathbf{v})_i)^\top \mathbf{c}_{ij}]$. -/
def lowOrderMassRhs [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι) : ℝ :=
  ∑ j ∈ (stencil i).erase i,
    (d_coeff i j * (h j - h i + bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) -
      ⟪hv j - hv i, c i j⟫)

@[grind =]
theorem lowOrderMassRhs_apply [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι) :
    lowOrderMassRhs stencil d_coeff c h b hv i =
      ∑ j ∈ (stencil i).erase i,
        (d_coeff i j * (h j - h i + bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) -
          ⟪hv j - hv i, c i j⟫) := by
  unfold lowOrderMassRhs; rfl

/-- Bar-state reformulation of the low-order continuity RHS:
$\mathrm{lowOrderMassRhs}_i = \sum_{j \in \mathcal{N}_i \setminus \{i\}}
2 d_{ij}(\bar{h}_{ij}^b - h_i)$ whenever $d_{ij} \neq 0$ for all
$j \in \mathcal{N}_i \setminus \{i\}$. -/
theorem lowOrderMassRhs_eq_sum_barState [DecidableEq ι] (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι)
    (hd : ∀ j ∈ (stencil i).erase i, d_coeff i j ≠ 0) :
    lowOrderMassRhs stencil d_coeff c h b hv i =
      ∑ j ∈ (stencil i).erase i,
        2 * d_coeff i j * (lowOrderHeightBarState d_coeff c h b hv i j - h i) := by
  rw [lowOrderMassRhs_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hd2 : (2 : ℝ) * d_coeff i j ≠ 0 := mul_ne_zero two_ne_zero (hd j hj)
  rw [lowOrderHeightBarState_apply, alfHeightBarState_apply]
  have hcancel : 2 * d_coeff i j * (⟪hv j - hv i, c i j⟫ / (2 * d_coeff i j)) =
      ⟪hv j - hv i, c i j⟫ := mul_div_cancel₀ _ hd2
  linarith [show 2 * d_coeff i j * ((h j + h i) / 2 - ⟪hv j - hv i, c i j⟫ /
      (2 * d_coeff i j) + bathymetryLimiter d_coeff c h b hv i j / 2 * (b j - b i) - h i) =
    d_coeff i j * (h j - h i + bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) -
      2 * d_coeff i j * (⟪hv j - hv i, c i j⟫ / (2 * d_coeff i j)) by ring]

end BathymetryLimiterAndMassScheme

/-! ### 5. Lemma `lem:lar`: Well-Balancedness of the Bathymetry Limiter -/

section WellBalancedLimiter

variable {ι : Type*} {d : ℕ}

/-- Under zero discharge and dry pair $h_i = h_j = 0$, $\alpha_{ij}^b (b_j - b_i) = 0$ (and
$\alpha_{ij}^b = 0$ whenever $b_i \neq b_j$). -/
theorem bathymetryLimiter_mul_eq_zero_of_dry (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    {h : ι → ℝ} (b : ι → ℝ) {hv : ι → Euc[d]} {i j : ι}
    (hhvi : hv i = 0) (hhvj : hv j = 0) (hi0 : h i = 0) (hj0 : h j = 0) :
    bathymetryLimiter d_coeff c h b hv i j * (b j - b i) = 0 ∧
      (b i ≠ b j → bathymetryLimiter d_coeff c h b hv i j = 0) := by
  have hbar_ij : alfHeightBarState d_coeff c h hv i j = 0 := by
    simp [alfHeightBarState_apply, hhvi, hhvj, hi0, hj0]
  have hbar_ji : alfHeightBarState d_coeff c h hv j i = 0 := by
    simp [alfHeightBarState_apply, hhvi, hhvj, hi0, hj0]
  rw [bathymetryLimiter_apply, hbar_ij, hbar_ji]
  split_ifs with hlt heq
  · simp
  · have hbj : b j - b i = 0 := by linarith
    refine ⟨by simp [hbj], fun hne ↦ absurd (sub_eq_zero.mp heq) hne⟩
  · simp

/-- Under zero discharge, $h_i, h_j \ge 0$, and equal free surface $h_i + b_i = h_j + b_j$, the
bathymetry limiter satisfies $\alpha_{ij}^b = 1$. -/
theorem bathymetryLimiter_eq_one_of_const_surface (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    {h b : ι → ℝ} {hv : ι → Euc[d]} {i j : ι}
    (hhi : 0 ≤ h i) (hhj : 0 ≤ h j) (hhvi : hv i = 0) (hhvj : hv j = 0)
    (hH : h i + b i = h j + b j) :
    bathymetryLimiter d_coeff c h b hv i j = 1 := by
  have hbar_ij : alfHeightBarState d_coeff c h hv i j = (h j + h i) / 2 := by
    simp [alfHeightBarState_apply, hhvi, hhvj]
  have hbar_ji : alfHeightBarState d_coeff c h hv j i = (h i + h j) / 2 := by
    simp [alfHeightBarState_apply, hhvi, hhvj]
  rw [bathymetryLimiter_apply, hbar_ij, hbar_ji]
  split_ifs with hlt heq
  · have hpos : 0 < b j - b i := by linarith
    have hge : 1 ≤ 2 * ((h i + h j) / 2) / (b j - b i) := by
      rw [one_le_div hpos]
      linarith
    exact min_eq_left hge
  · rfl
  · have hpos : 0 < b i - b j := lt_of_le_of_ne (by linarith) (Ne.symm heq)
    have hge : 1 ≤ 2 * ((h j + h i) / 2) / (b i - b j) := by
      rw [one_le_div hpos]
      linarith
    exact min_eq_left hge

/-- Under `IsDiscreteLakeAtRest`, the low-order continuity RHS vanishes identically. -/
theorem lowOrderMassRhs_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι]
    {stencil : ι → Finset ι} (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    {h b : ι → ℝ} {hv v : ι → Euc[d]} (hLAR : IsDiscreteLakeAtRest stencil h b hv v) (i : ι) :
    lowOrderMassRhs stencil d_coeff c h b hv i = 0 := by
  rcases isDiscreteLakeAtRest_iff.mp hLAR with ⟨hh, hhv, _, hwb⟩
  rw [lowOrderMassRhs_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hinner : ⟪hv j - hv i, c i j⟫ = 0 := by simp [hhv j, hhv i]
  rw [hinner, sub_zero]
  rcases hwb i j hj with ⟨hi0, hj0⟩ | hH
  · have hmul := (bathymetryLimiter_mul_eq_zero_of_dry d_coeff c b (hhv i) (hhv j) hi0 hj0).1
    rw [hi0, hj0, sub_self, zero_add, hmul, mul_zero]
  · have ha := bathymetryLimiter_eq_one_of_const_surface d_coeff c (hh i) (hh j)
      (hhv i) (hhv j) hH
    rw [ha, one_mul]
    have hzero : h j - h i + (b j - b i) = 0 := by linarith
    rw [hzero, mul_zero]

/-- **Lemma `lem:lar`** (`L445–455`): under `IsDiscreteLakeAtRest`, for every neighbor
$j \in \mathcal{N}_i \setminus \{i\}$:
(i) if $h_i = h_j = 0$, then $\alpha_{ij}^b (b_j - b_i) = 0$ (and $\alpha_{ij}^b = 0$ when
$b_i \neq b_j$);
(ii) if $h_i + b_i = h_j + b_j$, then $\alpha_{ij}^b = 1$;
(iii) the low-order continuity RHS `lowOrderMassRhs` vanishes at every node $i$. -/
theorem wellBalanced_bathymetryLimiter [DecidableEq ι] {stencil : ι → Finset ι}
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b : ι → ℝ} {hv v : ι → Euc[d]}
    (hLAR : IsDiscreteLakeAtRest stencil h b hv v) (i : ι) :
    (∀ j ∈ (stencil i).erase i, h i = 0 ∧ h j = 0 →
      bathymetryLimiter d_coeff c h b hv i j * (b j - b i) = 0 ∧
      (b i ≠ b j → bathymetryLimiter d_coeff c h b hv i j = 0)) ∧
    (∀ j ∈ (stencil i).erase i, h i + b i = h j + b j →
      bathymetryLimiter d_coeff c h b hv i j = 1) ∧
    lowOrderMassRhs stencil d_coeff c h b hv i = 0 := by
  rcases isDiscreteLakeAtRest_iff.mp hLAR with ⟨hh, hhv, _, _⟩
  refine ⟨fun j _ ⟨hi0, hj0⟩ ↦
      bathymetryLimiter_mul_eq_zero_of_dry d_coeff c b (hhv i) (hhv j) hi0 hj0,
    fun j _ hH ↦
      bathymetryLimiter_eq_one_of_const_surface d_coeff c (hh i) (hh j) (hhv i) (hhv j) hH,
    lowOrderMassRhs_eq_zero_of_isDiscreteLakeAtRest d_coeff c hLAR i⟩

end WellBalancedLimiter

/-! ### 6. Low-Order Momentum Scheme and Momentum Bar States -/

section LowOrderMomentum

variable {ι : Type*} {d : ℕ}

/-- Low-order momentum RHS:
$\sum_{j \in \mathcal{N}_i \setminus \{i\}} [d_{ij}((h\mathbf{v})_j - (h\mathbf{v})_i +
\frac{\mathbf{v}_i + \mathbf{v}_j}{2} \alpha_{ij}^b (b_j - b_i)) -
(\mathbf{f}_j^{h\mathbf{v}} - \mathbf{f}_i^{h\mathbf{v}})\mathbf{c}_{ij} -
g \frac{h_i + h_j}{2} \alpha_{ij}^b (b_j - b_i)\mathbf{c}_{ij}]$. -/
def lowOrderMomRhs [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (i : ι) : Euc[d] :=
  ∑ j ∈ (stencil i).erase i,
    (d_coeff i j • (hv j - hv i +
        ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 2) • (v i + v j)) -
      (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j)) -
      (g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) • c i j)

@[grind =]
theorem lowOrderMomRhs_apply [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (i : ι) :
    lowOrderMomRhs g stencil d_coeff c h b hv v i =
      ∑ j ∈ (stencil i).erase i,
        (d_coeff i j • (hv j - hv i +
            ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 2) • (v i + v j)) -
          (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j)) -
          (g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) •
            c i j) := by
  unfold lowOrderMomRhs; rfl

/-- Second (momentum) component of the algebraic Lax–Friedrichs bar state for the shallow water
equations:
$\overline{(h\mathbf{v})}_{ij} = \frac{(h\mathbf{v})_j + (h\mathbf{v})_i}{2} -
\frac{(\mathbf{f}_j^{h\mathbf{v}} - \mathbf{f}_i^{h\mathbf{v}}) \mathbf{c}_{ij}}{2 d_{ij}}$. -/
def alfMomBarState (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h : ι → ℝ)
    (hv : ι → Euc[d]) (i j : ι) : Euc[d] :=
  (1 / 2 : ℝ) • (hv j + hv i) -
    (1 / (2 * d_coeff i j)) •
      (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j))

@[grind =]
theorem alfMomBarState_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h : ι → ℝ)
    (hv : ι → Euc[d]) (i j : ι) :
    alfMomBarState g d_coeff c h hv i j =
      (1 / 2 : ℝ) • (hv j + hv i) -
        (1 / (2 * d_coeff i j)) •
          (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j)) := by
  unfold alfMomBarState; rfl

/-- `alfMomBarState` coincides with the second component of `alfBarState` applied to `sweFlux g`.
-/
theorem alfMomBarState_eq_alfBarState_snd (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h : ι → ℝ) (hv : ι → Euc[d]) (i j : ι) :
    alfMomBarState g d_coeff c h hv i j =
      (alfBarState d_coeff (sweFlux g) c (fun k ↦ (h k, hv k)) i j).2 := by
  rw [alfMomBarState_apply, alfBarState_apply]
  change (1 / 2 : ℝ) • (hv j + hv i) -
      (1 / (2 * d_coeff i j)) •
        (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j)) =
    (1 / 2 : ℝ) • (hv j + hv i) -
      (1 / (2 * d_coeff i j)) •
        ((sweFlux g (h j, hv j) (c i j)).2 - (sweFlux g (h i, hv i) (c i j)).2)
  rw [sweFlux_apply, sweFlux_apply]

/-- Low-order discharge bar state (`L681`):
$\overline{(h\mathbf{v})}_{ij}^b = \overline{(h\mathbf{v})}_{ij} +
\frac{\mathbf{v}_i + \mathbf{v}_j}{4} \alpha_{ij}^b (b_j - b_i) -
\frac{g \frac{h_i + h_j}{2} \alpha_{ij}^b (b_j - b_i) \mathbf{c}_{ij}}{2 d_{ij}}$. -/
def lowOrderMomBarState (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i j : ι) : Euc[d] :=
  alfMomBarState g d_coeff c h hv i j +
    ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 4) • (v i + v j) -
    ((g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) /
      (2 * d_coeff i j)) • c i j

@[grind =]
theorem lowOrderMomBarState_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (i j : ι) :
    lowOrderMomBarState g d_coeff c h b hv v i j =
      alfMomBarState g d_coeff c h hv i j +
        ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 4) • (v i + v j) -
        ((g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) /
          (2 * d_coeff i j)) • c i j := by
  unfold lowOrderMomBarState; rfl

/-- Expanded symmetric/skew-symmetric decomposition of `lowOrderMomBarState` (`L681–682`). -/
theorem lowOrderMomBarState_eq_expanded (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (i j : ι) :
    lowOrderMomBarState g d_coeff c h b hv v i j =
      (1 / 2 : ℝ) • (hv i + hv j +
        ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 2) • (v i + v j)) -
      (1 / (2 * d_coeff i j)) •
        (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j) +
          (g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) •
            c i j) := by
  rw [lowOrderMomBarState_apply, alfMomBarState_apply]
  have h1 : (1 / 2 : ℝ) • (hv i + hv j +
      ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 2) • (v i + v j)) =
      (1 / 2 : ℝ) • (hv j + hv i) +
        ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 4) • (v i + v j) := by
    rw [smul_add, smul_smul]
    have hq : (1 / 2 : ℝ) * ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 2) =
        (bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 4 := by ring
    rw [hq]
    module
  have h2 : (1 / (2 * d_coeff i j)) •
      (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j) +
        (g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) •
          c i j) =
      (1 / (2 * d_coeff i j)) •
          (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j)) +
        ((g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) /
          (2 * d_coeff i j)) • c i j := by
    rw [smul_add, smul_smul]
    congr 1; congr 1; ring
  rw [h1, h2]
  module

/-- Bar-state reformulation of the low-order momentum RHS (`L677`):
$\mathrm{lowOrderMomRhs}_i = \sum_{j \in \mathcal{N}_i \setminus \{i\}}
2 d_{ij}(\overline{(h\mathbf{v})}_{ij}^b - (h\mathbf{v})_i)$ whenever $d_{ij} \neq 0$. -/
theorem lowOrderMomRhs_eq_sum_barState [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (i : ι)
    (hd : ∀ j ∈ (stencil i).erase i, d_coeff i j ≠ 0) :
    lowOrderMomRhs g stencil d_coeff c h b hv v i =
      ∑ j ∈ (stencil i).erase i,
        (2 * d_coeff i j) • (lowOrderMomBarState g d_coeff c h b hv v i j - hv i) := by
  rw [lowOrderMomRhs_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hd2 : (2 : ℝ) * d_coeff i j ≠ 0 := mul_ne_zero two_ne_zero (hd j hj)
  rw [lowOrderMomBarState_eq_expanded, smul_sub, smul_sub]
  have h1 : (2 * d_coeff i j) • ((1 / 2 : ℝ) • (hv i + hv j +
      ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 2) • (v i + v j))) =
      d_coeff i j • (hv i + hv j +
        ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 2) • (v i + v j)) := by
    rw [smul_smul]; congr 1; ring
  have h2 : (2 * d_coeff i j) • ((1 / (2 * d_coeff i j)) •
      (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j) +
        (g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) •
          c i j)) =
      sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j) +
        (g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) •
          c i j := by
    rw [smul_smul, mul_one_div_cancel hd2, one_smul]
  rw [h1, h2]
  module

/-- Symmetric edge sum identity for the low-order discharge bar states when $d_{ij} = d_{ji}$:
the entropy-stabilizing velocity terms cancel and the source terms combine on
$\mathbf{c}_{ij} - \mathbf{c}_{ji}$ (`L737–741`). -/
theorem lowOrderMomBarState_add_symm (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) {i j : ι} (hd : d_coeff i j = d_coeff j i) :
    lowOrderMomBarState g d_coeff c h b hv v i j +
      lowOrderMomBarState g d_coeff c h b hv v j i =
      alfMomBarState g d_coeff c h hv i j + alfMomBarState g d_coeff c h hv j i -
        ((g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) /
          (2 * d_coeff i j)) • (c i j - c j i) := by
  rw [lowOrderMomBarState_apply, lowOrderMomBarState_apply, bathymetryLimiter_symm, ← hd]
  have hvsum : v j + v i = v i + v j := add_comm (v j) (v i)
  have hhsum : h j + h i = h i + h j := add_comm (h j) (h i)
  have hvel : ((bathymetryLimiter d_coeff c h b hv j i * (b i - b j)) / 4) • (v j + v i) =
      -(((bathymetryLimiter d_coeff c h b hv j i * (b j - b i)) / 4) • (v i + v j)) := by
    rw [hvsum, ← neg_smul]
    congr 1; ring
  have hsrc : ((g * ((h j + h i) / 2) * bathymetryLimiter d_coeff c h b hv j i * (b i - b j)) /
        (2 * d_coeff i j)) • c j i =
      -(((g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv j i * (b j - b i)) /
        (2 * d_coeff i j)) • c j i) := by
    rw [hhsum, ← neg_smul]
    congr 1; ring
  rw [hvel, hsrc]
  module

/-- Cleared-denominator form of `lowOrderMomBarState_add_symm` when $d_{ij} = d_{ji} \neq 0$
(`L737`). -/
theorem smul_lowOrderMomBarState_add_symm (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) {i j : ι}
    (hd : d_coeff i j = d_coeff j i) (hd0 : d_coeff i j ≠ 0) :
    (2 * d_coeff i j) • (lowOrderMomBarState g d_coeff c h b hv v i j +
        lowOrderMomBarState g d_coeff c h b hv v j i) =
      (2 * d_coeff i j) •
          (alfMomBarState g d_coeff c h hv i j + alfMomBarState g d_coeff c h hv j i) -
        (g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) •
          (c i j - c j i) := by
  have hd2 : (2 : ℝ) * d_coeff i j ≠ 0 := mul_ne_zero two_ne_zero hd0
  rw [lowOrderMomBarState_add_symm g d_coeff c h b hv v hd, smul_sub, smul_smul,
    mul_div_cancel₀ _ hd2]

/-- **Lake-at-rest well-balancedness of the low-order momentum scheme**: under
`IsDiscreteLakeAtRest`, `lowOrderMomRhs` vanishes identically at every node $i$. -/
theorem lowOrderMomRhs_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] (g : ℝ)
    {stencil : ι → Finset ι} (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    {h b : ι → ℝ} {hv v : ι → Euc[d]} (hLAR : IsDiscreteLakeAtRest stencil h b hv v) (i : ι) :
    lowOrderMomRhs g stencil d_coeff c h b hv v i = 0 := by
  rcases isDiscreteLakeAtRest_iff.mp hLAR with ⟨hh, hhv, hv0, hwb⟩
  rw [lowOrderMomRhs_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [hhv j, hhv i, hv0 i, hv0 j]
  simp only [sub_self, add_zero, smul_zero, zero_sub]
  rcases hwb i j hj with ⟨hi0, hj0⟩ | hH
  · simp [hi0, hj0]
  · have ha : bathymetryLimiter d_coeff c h b hv i j = 1 :=
      bathymetryLimiter_eq_one_of_const_surface d_coeff c (hh i) (hh j) (hhv i) (hhv j) hH
    rw [ha, mul_one]
    have hneg : -(sweMomFlux g (h j) 0 (c i j) - sweMomFlux g (h i) 0 (c i j)) -
        (g * ((h i + h j) / 2) * (b j - b i)) • c i j =
        -(sweMomFlux g (h j) 0 (c i j) - sweMomFlux g (h i) 0 (c i j) +
          (g * ((h i + h j) / 2 * (b j - b i))) • c i j) := by
      have hmul : g * ((h i + h j) / 2) * (b j - b i) =
          g * ((h i + h j) / 2 * (b j - b i)) := by ring
      rw [hmul]
      module
    rw [hneg, sweTargetMom_edge_of_discharge_zero]
    have hH' : h j + b j - (h i + b i) = 0 := by linarith
    simp [hH']

/-! ### 7. Flat-Topography Reduction to Conservation-Law AFC -/

/-- On flat topography ($b_j = b_i$), the low-order bar states and right-hand sides reduce to the
flat-bottom conservation-law AFC expressions (`alfBarState`, `afcRhs` with $f^* = 0$). -/
theorem lowOrder_flat_eq_afc [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b : ι → ℝ} (hv v : ι → Euc[d])
    (hb : ∀ k l, b k = b l) (i j : ι) :
    lowOrderHeightBarState d_coeff c h b hv i j = alfHeightBarState d_coeff c h hv i j ∧
      lowOrderMomBarState g d_coeff c h b hv v i j = alfMomBarState g d_coeff c h hv i j ∧
      (lowOrderMassRhs stencil d_coeff c h b hv i,
        lowOrderMomRhs g stencil d_coeff c h b hv v i) =
        afcRhs stencil d_coeff (sweFlux g) c 0 (fun k ↦ (h k, hv k)) i := by
  refine ⟨?_, ?_, ?_⟩
  · simp [lowOrderHeightBarState_apply, hb j i]
  · simp [lowOrderMomBarState_apply, hb j i]
  · rw [lowOrderMassRhs_apply, lowOrderMomRhs_apply, afcRhs_apply]
    simp only [Pi.zero_apply, add_zero]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [hb k i, sweFlux_apply, sweMassFlux_apply, inner_sub_left]
    · rw [Prod.snd_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [hb k i, sweFlux_apply, sub_zero]

end LowOrderMomentum

end Papers.arxiv_2207_07261

end

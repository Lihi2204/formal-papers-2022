module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Kailiang Wu, "A New Locally Divergence-Free Path-Conservative Central-Upwind Scheme
   for Ideal and Shallow Water Magnetohydrodynamics", arXiv:2212.02682,
   https://arxiv.org/abs/2212.02682, DOI: https://doi.org/10.1137/22m1539009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02682.BenchmarkExtrapolation
public import Papers.arxiv_2212_02682.IdealMHD3D

/-!
# Ideal MHD Numerical Benchmarks (Examples 1–4)

Formalization of all four 2D ideal MHD benchmark initial value problems (`\label{sec23}`,
Examples 1–4: Brio–Wu shock-tube, Orszag–Tang vortex, Balsara–Spicer/Tóth rotor with inner radius
`rotorR0 = 1 / 10`, and MHD blast wave) at minmod parameter $\theta = 13 / 10$ from Chertock,
Kurganov, Redle, and Wu (`arXiv:2212.02682v1`) under standard Lean axioms.

## Main declarations

- `brioWuGamma`, `brioWuInitPrim`, `brioWuInitCons`, `brioWuInitCons_props`,
  `brioWu_extrap_divFree_and_pos`.
- `orszagTangGamma`, `orszagTangInitPrim`, `orszagTangInitCons`, `orszagTangSample`,
  `orszagTang_periodic`, `orszagTang_divFree_cont`, `orszagTangInitCons_pos`,
  `orszagTangSample_divFree_and_flux`.
- `rotorGamma`, `rotorR0`, `rotorRadius`, `rotorTaper`, `rotorInitPrim`, `rotorInitCons`,
  `rotorSample`, `rotorTaper_at_endpoints`, `rotorInitPrim_match_inner`,
  `rotorInitPrim_match_outer`, `continuous_rotorInitPrim`, `rotorInitCons_bounds`,
  `rotorSample_divFree_and_pos`.
- `blastGamma`, `blastInitPrim`, `blastInitCons`, `blastInitCons_props`,
  `blast_extrap_divFree_and_pressure`.

## Source correspondence

- `main.tex` lines 735–862 (`arXiv:2212.02682v1`): `\label{sec23}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open NumericalAnalysis.FiniteVolume
open scoped Matrix

section IdealMHDBenchmarks

private lemma idealMHD_gridRecon_pos_and_flux {ιx ιy : Type*} [AddGroup ιx] [One ιx]
    [AddGroup ιy] [One ιy] {γ dx dy : ℝ} (hγ : 1 < γ) (hdx : 0 < dx) (hdy : 0 < dy)
    {U₀ : ιx → ιy → Fin 10 → ℝ}
    (hρ : ∀ j k, 0 < U₀ j k 0) (hp : ∀ j k, 0 < idealMHDPressure γ (U₀ j k))
    (j : ιx) (k : ιy) :
    let W := idealMHDPrimGrid γ U₀
    let θ : ℝ := 13 / 10
    (0 < idealMHDReconE θ dx dy W j k 0 ∧ 0 < idealMHDReconW θ dx dy W j k 0 ∧
      0 < idealMHDReconN θ dx dy W j k 0 ∧ 0 < idealMHDReconS θ dx dy W j k 0) ∧
    (0 < idealMHDReconE θ dx dy W j k 7 ∧ 0 < idealMHDReconW θ dx dy W j k 7 ∧
      0 < idealMHDReconN θ dx dy W j k 7 ∧ 0 < idealMHDReconS θ dx dy W j k 7) ∧
    (0 < idealMHDConsReconE γ θ dx dy W j k 7 ∧ 0 < idealMHDConsReconW γ θ dx dy W j k 7 ∧
      0 < idealMHDConsReconN γ θ dx dy W j k 7 ∧ 0 < idealMHDConsReconS γ θ dx dy W j k 7) ∧
    (idealMHDCUFluxX γ θ dx dy W j k =
      hllFlux (idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy W j k)
        (idealMHDReconW θ dx dy W (j + 1) k))
        (idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy W j k)
          (idealMHDReconW θ dx dy W (j + 1) k))
        (idealMHDConsReconE γ θ dx dy W j k) (idealMHDConsReconW γ θ dx dy W (j + 1) k)
        (idealMHDFluxX γ (idealMHDSlopeY θ dx dy W j k 1)
          (idealMHDConsReconE γ θ dx dy W j k))
        (idealMHDFluxX γ (idealMHDSlopeY θ dx dy W (j + 1) k 1)
          (idealMHDConsReconW γ θ dx dy W (j + 1) k)) ∧
      idealMHDCUFluxY γ θ dx dy W j k =
        hllFlux (idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy W j k)
          (idealMHDReconS θ dx dy W j (k + 1)))
          (idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy W j k)
            (idealMHDReconS θ dx dy W j (k + 1)))
          (idealMHDConsReconN γ θ dx dy W j k) (idealMHDConsReconS γ θ dx dy W j (k + 1))
          (idealMHDFluxY γ (idealMHDSlopeX θ dx dy W j k 2)
            (idealMHDConsReconN γ θ dx dy W j k))
          (idealMHDFluxY γ (idealMHDSlopeX θ dx dy W j (k + 1) 2)
            (idealMHDConsReconS γ θ dx dy W j (k + 1))) ∧
      idealMHDSpeedXMinus γ (idealMHDReconE θ dx dy W j k)
        (idealMHDReconW θ dx dy W (j + 1) k) <
        idealMHDSpeedXPlus γ (idealMHDReconE θ dx dy W j k)
          (idealMHDReconW θ dx dy W (j + 1) k) ∧
      idealMHDSpeedYMinus γ (idealMHDReconN θ dx dy W j k)
        (idealMHDReconS θ dx dy W j (k + 1)) <
        idealMHDSpeedYPlus γ (idealMHDReconN θ dx dy W j k)
          (idealMHDReconS θ dx dy W j (k + 1))) := by
  have hθ0 : (0 : ℝ) ≤ 13 / 10 := by norm_num
  have hθ2 : (13 / 10 : ℝ) ≤ 2 := by norm_num
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hρW : ∀ a b, 0 < idealMHDPrimGrid γ U₀ a b 0 := fun a b ↦ by
    rw [idealMHDPrimGrid_apply, idealMHDToPrim_zero]; exact hρ a b
  have hpW : ∀ a b, 0 < idealMHDPrimGrid γ U₀ a b 7 := fun a b ↦ by
    rw [idealMHDPrimGrid_apply, idealMHDToPrim_seven]; exact hp a b
  have hρE := idealMHDReconE_zero_pos dy hθ0 hθ2 hdx (hρW (j - 1) k) (hρW j k) (hρW (j + 1) k)
  have hρW_r := idealMHDReconW_zero_pos dy hθ0 hθ2 hdx (hρW (j - 1) k) (hρW j k) (hρW (j + 1) k)
  have hρN := idealMHDReconN_zero_pos dx hθ0 hθ2 hdy (hρW j (k - 1)) (hρW j k) (hρW j (k + 1))
  have hρS := idealMHDReconS_zero_pos dx hθ0 hθ2 hdy (hρW j (k - 1)) (hρW j k) (hρW j (k + 1))
  have hpE := idealMHDReconE_seven_pos dy hθ0 hθ2 hdx (hpW (j - 1) k) (hpW j k) (hpW (j + 1) k)
  have hpW_r := idealMHDReconW_seven_pos dy hθ0 hθ2 hdx (hpW (j - 1) k) (hpW j k) (hpW (j + 1) k)
  have hpN := idealMHDReconN_seven_pos dx hθ0 hθ2 hdy (hpW j (k - 1)) (hpW j k) (hpW j (k + 1))
  have hpS := idealMHDReconS_seven_pos dx hθ0 hθ2 hdy (hpW j (k - 1)) (hpW j k) (hpW j (k + 1))
  refine ⟨⟨hρE, hρW_r, hρN, hρS⟩, ⟨hpE, hpW_r, hpN, hpS⟩,
    ⟨idealMHDConsReconE_seven_pos dy hγ hθ0 hθ2 hdx
      (hρW (j - 1) k) (hρW j k) (hρW (j + 1) k) (hpW (j - 1) k) (hpW j k) (hpW (j + 1) k),
    idealMHDConsReconW_seven_pos dy hγ hθ0 hθ2 hdx
      (hρW (j - 1) k) (hρW j k) (hρW (j + 1) k) (hpW (j - 1) k) (hpW j k) (hpW (j + 1) k),
    idealMHDConsReconN_seven_pos dx hγ hθ0 hθ2 hdy
      (hρW j (k - 1)) (hρW j k) (hρW j (k + 1)) (hpW j (k - 1)) (hpW j k) (hpW j (k + 1)),
    idealMHDConsReconS_seven_pos dx hγ hθ0 hθ2 hdy
      (hρW j (k - 1)) (hρW j k) (hρW j (k + 1)) (hpW j (k - 1)) (hpW j k) (hpW j (k + 1))⟩,
    idealMHDCUFluxX_eq_hllFlux hγ0 hρE hpE, idealMHDCUFluxY_eq_hllFlux hγ0 hρN hpN,
    idealMHDSpeedXMinus_lt_idealMHDSpeedXPlus hρE hγ0 hpE,
    idealMHDSpeedYMinus_lt_idealMHDSpeedYPlus hρN hγ0 hpN⟩

/-- Specific heat ratio $\gamma = 2$ for the Brio–Wu shock-tube benchmark. -/
def brioWuGamma : ℝ := 2
lemma brioWuGamma_def : brioWuGamma = 2 := rfl

/-- Initial primitive state for the Brio–Wu shock-tube benchmark:
$(1, 0, 0, 0, 3/4, 1, 0, 1, 0, 0)$ for $x < 0$ and $(1/8, 0, 0, 0, 3/4, -1, 0, 1/10, 0, 0)$
otherwise. -/
def brioWuInitPrim (x _y : ℝ) : Fin 10 → ℝ :=
  if x < 0 then ![1, 0, 0, 0, 3 / 4, 1, 0, 1, 0, 0]
  else ![1 / 8, 0, 0, 0, 3 / 4, -1, 0, 1 / 10, 0, 0]
lemma brioWuInitPrim_def (x y : ℝ) :
    brioWuInitPrim x y =
      if x < 0 then ![1, 0, 0, 0, 3 / 4, 1, 0, 1, 0, 0]
      else ![1 / 8, 0, 0, 0, 3 / 4, -1, 0, 1 / 10, 0, 0] := rfl

/-- Initial conservative state for the Brio–Wu shock-tube benchmark obtained by applying
`idealMHDOfPrim brioWuGamma` to `brioWuInitPrim`. -/
def brioWuInitCons (x y : ℝ) : Fin 10 → ℝ :=
  idealMHDOfPrim brioWuGamma (brioWuInitPrim x y)
lemma brioWuInitCons_def (x y : ℝ) :
    brioWuInitCons x y = idealMHDOfPrim brioWuGamma (brioWuInitPrim x y) := rfl

/-- Spatial $y$-independence, constant normal magnetic field $b_1 = 3 / 4$, transverse magnetic jump
$b_2(-1, 0) - b_2(1, 0) = 2 \ne 0$, and uniform density, pressure, and energy bounds for the
Brio–Wu initial condition. -/
theorem brioWuInitCons_props (x y₁ y₂ : ℝ) :
    brioWuInitCons x y₁ = brioWuInitCons x y₂ ∧
    brioWuInitCons x y₁ 4 = 3 / 4 ∧
    brioWuInitCons (-1) 0 5 - brioWuInitCons 1 0 5 = 2 ∧
    (1 / 8 ≤ brioWuInitCons x y₁ 0 ∧ brioWuInitCons x y₁ 0 ≤ 1) ∧
    (1 / 10 ≤ idealMHDPressure brioWuGamma (brioWuInitCons x y₁) ∧
      idealMHDPressure brioWuGamma (brioWuInitCons x y₁) ≤ 1) ∧
    0 < brioWuInitCons x y₁ 7 ∧
    brioWuInitCons x y₁ 8 + brioWuInitCons x y₁ 9 = 0 := by
  have hγ : brioWuGamma ≠ 1 := by rw [brioWuGamma_def]; norm_num
  have hγ1 : 1 < brioWuGamma := by rw [brioWuGamma_def]; norm_num
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hx : x < 0 <;> simp [brioWuInitCons_def, brioWuInitPrim_def, hx]
  · simp [brioWuInitCons_def, brioWuInitPrim_def]; norm_num
  · by_cases hx : x < 0 <;>
      · simp only [brioWuInitCons_def, brioWuInitPrim_def, idealMHDOfPrim_zero, hx, ↓reduceIte,
          Matrix.cons_val_zero]; norm_num
  · rw [brioWuInitCons_def, idealMHDPressure_idealMHDOfPrim _ hγ]
    by_cases hx : x < 0 <;>
      · simp only [brioWuInitPrim_def, hx, ↓reduceIte, Matrix.cons_val]; norm_num
  · rw [brioWuInitCons_def, idealMHDOfPrim_seven]
    refine idealMHDEnergy_pos hγ1 ?_ ?_ <;> by_cases hx : x < 0 <;>
      · simp only [brioWuInitPrim_def, hx, ↓reduceIte, Matrix.cons_val]; norm_num
  · by_cases hx : x < 0 <;>
      · simp only [brioWuInitCons_def, brioWuInitPrim_def, idealMHDOfPrim_eight,
          idealMHDOfPrim_nine, hx, ↓reduceIte, Matrix.cons_val]; norm_num

/-- Joint verification for the Brio–Wu shock-tube benchmark on any finite mesh `Fin Nx × Fin Ny`
(covering $800 \times 8$ and $1600 \times 16$ meshes) under zero-order extrapolation: sampling
`brioWuInitCons` preserves discrete local divergence-freeness across all $n \in \mathbb{N}$
`shuOsherRK3Step` steps, and yields strictly positive reconstructed densities, pressures, and
energies as well as `s^- < s^+` at $\theta = 13 / 10$. -/
theorem brioWu_extrap_divFree_and_pos {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (xC : Fin Nx → ℝ) (yC : Fin Ny → ℝ) {dx dy : ℝ} (Δt : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) :
    let U₀ : Fin Nx → Fin Ny → Fin 10 → ℝ := fun i m ↦ brioWuInitCons (xC i) (yC m)
    let θ : ℝ := 13 / 10
    (∀ n i m,
      let Un := (shuOsherRK3Step (idealMHDPCCURHSExtrap Nx Ny brioWuGamma θ dx dy) Δt)^[n] U₀
      Un i m 8 + Un i m 9 = 0 ∧
        idealMHDSlopeX θ dx dy (idealMHDPrimGrid brioWuGamma (extrapolateGrid2D Un))
          (i : ℤ) (m : ℤ) 4 +
          idealMHDSlopeY θ dx dy (idealMHDPrimGrid brioWuGamma (extrapolateGrid2D Un))
            (i : ℤ) (m : ℤ) 5 = 0) ∧
    (∀ i m,
      let W := idealMHDPrimGrid brioWuGamma (extrapolateGrid2D U₀)
      (0 < idealMHDReconE θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        0 < idealMHDReconW θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        0 < idealMHDReconN θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        0 < idealMHDReconS θ dx dy W (i : ℤ) (m : ℤ) 0) ∧
      (0 < idealMHDReconE θ dx dy W (i : ℤ) (m : ℤ) 7 ∧
        0 < idealMHDReconW θ dx dy W (i : ℤ) (m : ℤ) 7 ∧
        0 < idealMHDReconN θ dx dy W (i : ℤ) (m : ℤ) 7 ∧
        0 < idealMHDReconS θ dx dy W (i : ℤ) (m : ℤ) 7) ∧
      (0 < idealMHDConsReconE brioWuGamma θ dx dy W (i : ℤ) (m : ℤ) 7 ∧
        0 < idealMHDConsReconW brioWuGamma θ dx dy W (i : ℤ) (m : ℤ) 7 ∧
        0 < idealMHDConsReconN brioWuGamma θ dx dy W (i : ℤ) (m : ℤ) 7 ∧
        0 < idealMHDConsReconS brioWuGamma θ dx dy W (i : ℤ) (m : ℤ) 7) ∧
      idealMHDSpeedXMinus brioWuGamma (idealMHDReconE θ dx dy W (i : ℤ) (m : ℤ))
        (idealMHDReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ)) <
        idealMHDSpeedXPlus brioWuGamma (idealMHDReconE θ dx dy W (i : ℤ) (m : ℤ))
          (idealMHDReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ))) := by
  intro U₀ θ
  have hdiv : ∀ i m, U₀ i m 8 + U₀ i m 9 = 0 := fun i m ↦
    (brioWuInitCons_props (xC i) (yC m) (yC m)).2.2.2.2.2.2
  have hγ : 1 < brioWuGamma := by rw [brioWuGamma_def]; norm_num
  have hρ_ext : ∀ j k, 0 < extrapolateGrid2D U₀ j k 0 := fun j k ↦ by
    have hb := (brioWuInitCons_props (xC (clampFin Nx j)) (yC (clampFin Ny k))
      (yC (clampFin Ny k))).2.2.2.1.1
    rw [extrapolateGrid2D_def]; dsimp only [U₀]; linarith
  have hp_ext : ∀ j k, 0 < idealMHDPressure brioWuGamma (extrapolateGrid2D U₀ j k) := fun j k ↦ by
    have hb := (brioWuInitCons_props (xC (clampFin Nx j)) (yC (clampFin Ny k))
      (yC (clampFin Ny k))).2.2.2.2.1.1
    rw [extrapolateGrid2D_def]; dsimp only [U₀]; linarith
  refine ⟨fun n i m ↦
    idealMHD_extrap_iterate_shuOsherRK3Step_divFree brioWuGamma θ dx dy Δt hdiv n i m,
    fun i m ↦ ?_⟩
  have hg := idealMHD_gridRecon_pos_and_flux hγ hdx hdy hρ_ext hp_ext (i : ℤ) (m : ℤ)
  exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.2.2.1⟩

/-- Specific heat ratio $\gamma = 5 / 3$ for the ideal MHD Orszag–Tang vortex benchmark. -/
def orszagTangGamma : ℝ := 5 / 3
lemma orszagTangGamma_def : orszagTangGamma = 5 / 3 := rfl

/-- Initial primitive state for the ideal MHD Orszag–Tang vortex benchmark:
$(\gamma^2, -\sin y, \sin x, 0, -\sin y, \sin(2x), 0, \gamma, 0, 0)$. -/
def orszagTangInitPrim (x y : ℝ) : Fin 10 → ℝ :=
  ![orszagTangGamma ^ 2, -Real.sin y, Real.sin x, 0,
    -Real.sin y, Real.sin (2 * x), 0, orszagTangGamma, 0, 0]
lemma orszagTangInitPrim_def (x y : ℝ) :
    orszagTangInitPrim x y =
      ![orszagTangGamma ^ 2, -Real.sin y, Real.sin x, 0,
        -Real.sin y, Real.sin (2 * x), 0, orszagTangGamma, 0, 0] := rfl

/-- Initial conservative state for the ideal MHD Orszag–Tang vortex benchmark. -/
def orszagTangInitCons (x y : ℝ) : Fin 10 → ℝ :=
  idealMHDOfPrim orszagTangGamma (orszagTangInitPrim x y)
lemma orszagTangInitCons_def (x y : ℝ) :
    orszagTangInitCons x y = idealMHDOfPrim orszagTangGamma (orszagTangInitPrim x y) := rfl

/-- Cell-center periodic sampling of `orszagTangInitCons` on `ZMod N × ZMod N` over
$[0, 2\pi]^2$ with cell width $2\pi / N$ at `(j.val + 1/2) * dx`. -/
def orszagTangSample (N : ℕ) (j k : ZMod N) : Fin 10 → ℝ :=
  let dx := 2 * Real.pi / N
  orszagTangInitCons (((j.val : ℝ) + 1 / 2) * dx) (((k.val : ℝ) + 1 / 2) * dx)
lemma orszagTangSample_def (N : ℕ) (j k : ZMod N) :
    orszagTangSample N j k =
      let dx := 2 * Real.pi / N
      orszagTangInitCons (((j.val : ℝ) + 1 / 2) * dx) (((k.val : ℝ) + 1 / 2) * dx) := rfl

/-- Exact $2\pi$-periodicity of `orszagTangInitPrim` and `orszagTangInitCons` in both $x$ and
$y$. -/
theorem orszagTang_periodic (x y : ℝ) :
    orszagTangInitPrim (x + 2 * Real.pi) y = orszagTangInitPrim x y ∧
    orszagTangInitPrim x (y + 2 * Real.pi) = orszagTangInitPrim x y ∧
    orszagTangInitCons (x + 2 * Real.pi) y = orszagTangInitCons x y ∧
    orszagTangInitCons x (y + 2 * Real.pi) = orszagTangInitCons x y := by
  have hx : Real.sin (2 * (x + 2 * Real.pi)) = Real.sin (2 * x) := by
    rw [show 2 * (x + 2 * Real.pi) = 2 * x + (2 : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]
  have hp1 : orszagTangInitPrim (x + 2 * Real.pi) y = orszagTangInitPrim x y := by
    ext i; fin_cases i <;> simp [orszagTangInitPrim_def, Real.sin_add_two_pi, hx]
  have hp2 : orszagTangInitPrim x (y + 2 * Real.pi) = orszagTangInitPrim x y := by
    ext i; fin_cases i <;> simp [orszagTangInitPrim_def, Real.sin_add_two_pi]
  exact ⟨hp1, hp2, by simp [orszagTangInitCons_def, hp1], by simp [orszagTangInitCons_def, hp2]⟩

/-- Exact continuum magnetic divergence-freeness `(b₁)_x + (b₂)_y = 0` for the Orszag–Tang
vortex initial field $b_1(x, y) = -\sin y$, $b_2(x, y) = \sin(2x)$. -/
theorem orszagTang_divFree_cont (x y t : ℝ) :
    planarPartialX (fun z ↦ orszagTangInitPrim z.1 z.2.1 4) (x, y, t) +
      planarPartialY (fun z ↦ orszagTangInitPrim z.1 z.2.1 5) (x, y, t) = 0 := by
  have hb1 : (fun ξ ↦ orszagTangInitPrim ξ y 4) = fun _ ↦ -Real.sin y := by
    ext ξ; simp [orszagTangInitPrim_def]
  have hb2 : (fun η ↦ orszagTangInitPrim x η 5) = fun _ ↦ Real.sin (2 * x) := by
    ext η; simp [orszagTangInitPrim_def]
  rw [planarPartialX_def, planarPartialY_def, hb1, hb2, deriv_const, deriv_const, add_zero]

/-- Exact initial density, pressure, total energy positivity, and $A + B = 0$ for the
Orszag–Tang initial condition. -/
theorem orszagTangInitCons_pos (x y : ℝ) :
    orszagTangInitCons x y 0 = 25 / 9 ∧
    0 < orszagTangInitCons x y 0 ∧
    idealMHDPressure orszagTangGamma (orszagTangInitCons x y) = 5 / 3 ∧
    0 < idealMHDPressure orszagTangGamma (orszagTangInitCons x y) ∧
    0 < orszagTangInitCons x y 7 ∧
    orszagTangInitCons x y 8 + orszagTangInitCons x y 9 = 0 := by
  have hγ : orszagTangGamma ≠ 1 := by rw [orszagTangGamma_def]; norm_num
  have hγ1 : 1 < orszagTangGamma := by rw [orszagTangGamma_def]; norm_num
  have hρ : orszagTangInitCons x y 0 = 25 / 9 := by
    simp [orszagTangInitCons_def, orszagTangInitPrim_def, orszagTangGamma_def]; norm_num
  have hp : idealMHDPressure orszagTangGamma (orszagTangInitCons x y) = 5 / 3 := by
    rw [orszagTangInitCons_def, idealMHDPressure_idealMHDOfPrim _ hγ]
    simp [orszagTangInitPrim_def, orszagTangGamma_def]
  refine ⟨hρ, by linarith, hp, by linarith, ?_, ?_⟩
  · rw [orszagTangInitCons_def, idealMHDOfPrim_seven]
    exact idealMHDEnergy_pos hγ1
      (by simp only [orszagTangInitPrim_def, orszagTangGamma_def, Matrix.cons_val_zero]; norm_num)
      (by simp only [orszagTangInitPrim_def, orszagTangGamma_def, Matrix.cons_val]; norm_num)
  · simp [orszagTangInitCons_def, orszagTangInitPrim_def]

/-- Joint main-theorem verification on periodic `ZMod N × ZMod N` (`[NeZero N]`) for the ideal MHD
Orszag–Tang vortex benchmark at $\theta = 13 / 10$:
1. For `N = 4`, `orszagTangSample 4` is genuinely non-constant (`U 0 0 ≠ U 1 0`);
2. For all `[NeZero N]`, `n : ℕ`, and `Δt : ℝ`, `orszagTangSample N` satisfies
   `idealMHD_iterate_shuOsherRK3Step_divFree` (both $A^n + B^n = 0$ and reconstructed magnetic
   divergence $= 0$);
3. For all `j k : ZMod N`, reconstructed interface densities, pressures, and energies are strictly
   positive, `idealMHDCUFluxX/Y` equal `hllFlux`, and `s^- < s^+`. -/
theorem orszagTangSample_divFree_and_flux (N : ℕ) [NeZero N] (Δt : ℝ) :
    let dx := 2 * Real.pi / N
    let θ : ℝ := 13 / 10
    (orszagTangSample 4 0 0 ≠ orszagTangSample 4 1 0) ∧
    (∀ n j k,
      let Un := (shuOsherRK3Step (idealMHDPCCURHS orszagTangGamma θ dx dx) Δt)^[n]
        (orszagTangSample N)
      Un j k 8 + Un j k 9 = 0 ∧
        idealMHDSlopeX θ dx dx (idealMHDPrimGrid orszagTangGamma Un) j k 4 +
          idealMHDSlopeY θ dx dx (idealMHDPrimGrid orszagTangGamma Un) j k 5 = 0) ∧
    (∀ j k,
      let W := idealMHDPrimGrid orszagTangGamma (orszagTangSample N)
      (0 < idealMHDReconE θ dx dx W j k 0 ∧ 0 < idealMHDReconW θ dx dx W j k 0 ∧
        0 < idealMHDReconN θ dx dx W j k 0 ∧ 0 < idealMHDReconS θ dx dx W j k 0) ∧
      (0 < idealMHDReconE θ dx dx W j k 7 ∧ 0 < idealMHDReconW θ dx dx W j k 7 ∧
        0 < idealMHDReconN θ dx dx W j k 7 ∧ 0 < idealMHDReconS θ dx dx W j k 7) ∧
      (0 < idealMHDConsReconE orszagTangGamma θ dx dx W j k 7 ∧
        0 < idealMHDConsReconW orszagTangGamma θ dx dx W j k 7 ∧
        0 < idealMHDConsReconN orszagTangGamma θ dx dx W j k 7 ∧
        0 < idealMHDConsReconS orszagTangGamma θ dx dx W j k 7) ∧
      idealMHDCUFluxX orszagTangGamma θ dx dx W j k =
        hllFlux (idealMHDSpeedXMinus orszagTangGamma (idealMHDReconE θ dx dx W j k)
          (idealMHDReconW θ dx dx W (j + 1) k))
          (idealMHDSpeedXPlus orszagTangGamma (idealMHDReconE θ dx dx W j k)
            (idealMHDReconW θ dx dx W (j + 1) k))
          (idealMHDConsReconE orszagTangGamma θ dx dx W j k)
          (idealMHDConsReconW orszagTangGamma θ dx dx W (j + 1) k)
          (idealMHDFluxX orszagTangGamma (idealMHDSlopeY θ dx dx W j k 1)
            (idealMHDConsReconE orszagTangGamma θ dx dx W j k))
          (idealMHDFluxX orszagTangGamma (idealMHDSlopeY θ dx dx W (j + 1) k 1)
            (idealMHDConsReconW orszagTangGamma θ dx dx W (j + 1) k)) ∧
      idealMHDCUFluxY orszagTangGamma θ dx dx W j k =
        hllFlux (idealMHDSpeedYMinus orszagTangGamma (idealMHDReconN θ dx dx W j k)
          (idealMHDReconS θ dx dx W j (k + 1)))
          (idealMHDSpeedYPlus orszagTangGamma (idealMHDReconN θ dx dx W j k)
            (idealMHDReconS θ dx dx W j (k + 1)))
          (idealMHDConsReconN orszagTangGamma θ dx dx W j k)
          (idealMHDConsReconS orszagTangGamma θ dx dx W j (k + 1))
          (idealMHDFluxY orszagTangGamma (idealMHDSlopeX θ dx dx W j k 2)
            (idealMHDConsReconN orszagTangGamma θ dx dx W j k))
          (idealMHDFluxY orszagTangGamma (idealMHDSlopeX θ dx dx W j (k + 1) 2)
            (idealMHDConsReconS orszagTangGamma θ dx dx W j (k + 1))) ∧
      idealMHDSpeedXMinus orszagTangGamma (idealMHDReconE θ dx dx W j k)
        (idealMHDReconW θ dx dx W (j + 1) k) <
        idealMHDSpeedXPlus orszagTangGamma (idealMHDReconE θ dx dx W j k)
          (idealMHDReconW θ dx dx W (j + 1) k) ∧
      idealMHDSpeedYMinus orszagTangGamma (idealMHDReconN θ dx dx W j k)
        (idealMHDReconS θ dx dx W j (k + 1)) <
        idealMHDSpeedYPlus orszagTangGamma (idealMHDReconN θ dx dx W j k)
          (idealMHDReconS θ dx dx W j (k + 1))) := by
  intro dx θ
  have hne : orszagTangSample 4 0 0 ≠ orszagTangSample 4 1 0 := by
    intro heq
    have h5 := congrFun heq 5
    have h0v : (0 : ZMod 4).val = 0 := rfl
    have h1v : (1 : ZMod 4).val = 1 := rfl
    simp only [orszagTangSample_def, orszagTangInitCons_def, orszagTangInitPrim_def,
      idealMHDOfPrim_five, h0v, h1v, Nat.cast_zero, Nat.cast_one, zero_add] at h5
    have hs1 : Real.sin (2 * ((1 / 2 : ℝ) * (2 * Real.pi / (4 : ℕ)))) = 1 := by
      rw [show (4 : ℕ) = (4 : ℝ) by norm_num,
        show 2 * ((1 / 2 : ℝ) * (2 * Real.pi / 4)) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hs2 : Real.sin (2 * (((1 : ℝ) + 1 / 2) * (2 * Real.pi / (4 : ℕ)))) = -1 := by
      rw [show (4 : ℕ) = (4 : ℝ) by norm_num,
        show 2 * (((1 : ℝ) + 1 / 2) * (2 * Real.pi / 4)) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    dsimp only [Matrix.cons_val] at h5
    rw [hs1, hs2] at h5; norm_num at h5
  have hdiv : ∀ j k, orszagTangSample N j k 8 + orszagTangSample N j k 9 = 0 := fun j k ↦
    (orszagTangInitCons_pos _ _).2.2.2.2.2
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hdx : 0 < dx := div_pos (mul_pos two_pos Real.pi_pos) hNpos
  have hγ : 1 < orszagTangGamma := by rw [orszagTangGamma_def]; norm_num
  have hρ : ∀ j k, 0 < orszagTangSample N j k 0 := fun j k ↦ (orszagTangInitCons_pos _ _).2.1
  have hp : ∀ j k, 0 < idealMHDPressure orszagTangGamma (orszagTangSample N j k) :=
    fun j k ↦ (orszagTangInitCons_pos _ _).2.2.2.1
  exact ⟨hne,
    fun n j k ↦ idealMHD_iterate_shuOsherRK3Step_divFree orszagTangGamma θ dx dx Δt hdiv n j k,
    fun j k ↦ idealMHD_gridRecon_pos_and_flux hγ hdx hdx hρ hp j k⟩

/-- Specific heat ratio $\gamma = 5 / 3$ for the ideal MHD rotor benchmark. -/
def rotorGamma : ℝ := 5 / 3
lemma rotorGamma_def : rotorGamma = 5 / 3 := rfl
/-- Inner disk radius $r_0 = 1 / 10$ for the ideal MHD rotor benchmark. -/
def rotorR0 : ℝ := 1 / 10
lemma rotorR0_def : rotorR0 = 1 / 10 := rfl
/-- Radial distance $r(x, y) = \sqrt{(x - 1/2)^2 + (y - 1/2)^2}$ from the rotor center
$(1/2, 1/2)$. -/
def rotorRadius (x y : ℝ) : ℝ := Real.sqrt ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2)
lemma rotorRadius_def (x y : ℝ) :
    rotorRadius x y = Real.sqrt ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2) := rfl
lemma rotorRadius_nonneg (x y : ℝ) : 0 ≤ rotorRadius x y := Real.sqrt_nonneg _
/-- Linear radial taper $\lambda(r) = (23/200 - r) / (3/200)$ across the transition annulus
$[1/10, 23/200]$. -/
def rotorTaper (r : ℝ) : ℝ := (23 / 200 - r) / (3 / 200)
lemma rotorTaper_def (r : ℝ) : rotorTaper r = (23 / 200 - r) / (3 / 200) := rfl

/-- Endpoint values $\lambda(1/10) = 1$, $\lambda(23/200) = 0$, and annulus bounds
$0 \le \lambda(r) \le 1$ on $[1/10, 23/200]$. -/
theorem rotorTaper_at_endpoints :
    rotorTaper (1 / 10) = 1 ∧ rotorTaper (23 / 200) = 0 ∧
      ∀ r, 1 / 10 ≤ r → r ≤ 23 / 200 → 0 ≤ rotorTaper r ∧ rotorTaper r ≤ 1 := by
  refine ⟨by rw [rotorTaper_def]; norm_num, by rw [rotorTaper_def]; norm_num, fun r h1 h2 ↦ ?_⟩
  rw [rotorTaper_def]
  constructor <;> linarith

/-- Initial primitive state for the ideal MHD rotor benchmark across the three radial zones:
inner rotating disk ($r < 1/10$), linear taper annulus ($1/10 \le r \le 23/200$), and static
background ($r > 23/200$), with uniform $b_1 = 5 / (2 \sqrt{4\pi})$, $p = 1/2$, and
$A = B = 0$. -/
def rotorInitPrim (x y : ℝ) : Fin 10 → ℝ :=
  let r := rotorRadius x y
  let lam := rotorTaper r
  let b1 := (5 / 2) / Real.sqrt (4 * Real.pi)
  if r < 1 / 10 then
    ![10, (1 / 2 - y) / rotorR0, (x - 1 / 2) / rotorR0, 0, b1, 0, 0, 1 / 2, 0, 0]
  else if r ≤ 23 / 200 then
    ![1 + 9 * lam, lam * (1 / 2 - y) / r, lam * (x - 1 / 2) / r, 0, b1, 0, 0, 1 / 2, 0, 0]
  else
    ![1, 0, 0, 0, b1, 0, 0, 1 / 2, 0, 0]
lemma rotorInitPrim_def (x y : ℝ) :
    rotorInitPrim x y =
      let r := rotorRadius x y
      let lam := rotorTaper r
      let b1 := (5 / 2) / Real.sqrt (4 * Real.pi)
      if r < 1 / 10 then
        ![10, (1 / 2 - y) / rotorR0, (x - 1 / 2) / rotorR0, 0, b1, 0, 0, 1 / 2, 0, 0]
      else if r ≤ 23 / 200 then
        ![1 + 9 * lam, lam * (1 / 2 - y) / r, lam * (x - 1 / 2) / r, 0, b1, 0, 0, 1 / 2, 0, 0]
      else
        ![1, 0, 0, 0, b1, 0, 0, 1 / 2, 0, 0] := rfl
/-- Initial conservative state for the ideal MHD rotor benchmark. -/
def rotorInitCons (x y : ℝ) : Fin 10 → ℝ :=
  idealMHDOfPrim rotorGamma (rotorInitPrim x y)
lemma rotorInitCons_def (x y : ℝ) :
    rotorInitCons x y = idealMHDOfPrim rotorGamma (rotorInitPrim x y) := rfl
/-- Cell-center periodic sampling of `rotorInitCons` on `ZMod N × ZMod N` over $[0, 1]^2$ with
cell width $1 / N$ at `(j.val + 1/2) / N`. -/
def rotorSample (N : ℕ) (j k : ZMod N) : Fin 10 → ℝ :=
  rotorInitCons (((j.val : ℝ) + 1 / 2) / N) (((k.val : ℝ) + 1 / 2) / N)
lemma rotorSample_def (N : ℕ) (j k : ZMod N) :
    rotorSample N j k =
      rotorInitCons (((j.val : ℝ) + 1 / 2) / N) (((k.val : ℝ) + 1 / 2) / N) := rfl

/-- Exact boundary matching of the inner and middle radial formulas of `rotorInitPrim` at
$r = 1 / 10$ (where `rotorTaper (1 / 10) = 1` and `rotorR0 = 1 / 10`). -/
theorem rotorInitPrim_match_inner {x y : ℝ} (hr : rotorRadius x y = 1 / 10) :
    ![10, (1 / 2 - y) / rotorR0, (x - 1 / 2) / rotorR0, 0,
        (5 / 2) / Real.sqrt (4 * Real.pi), 0, 0, 1 / 2, 0, 0] =
      ![1 + 9 * rotorTaper (rotorRadius x y),
        rotorTaper (rotorRadius x y) * (1 / 2 - y) / rotorRadius x y,
        rotorTaper (rotorRadius x y) * (x - 1 / 2) / rotorRadius x y, 0,
        (5 / 2) / Real.sqrt (4 * Real.pi), 0, 0, 1 / 2, 0, 0] := by
  rw [hr, rotorTaper_at_endpoints.1, rotorR0_def]
  ext i; fin_cases i
  · simp; norm_num
  · simp
  · simp
  all_goals simp

/-- Exact boundary matching of the middle and outer radial formulas of `rotorInitPrim` at
$r = 23 / 200$ (where `rotorTaper (23 / 200) = 0`). -/
theorem rotorInitPrim_match_outer {x y : ℝ} (hr : rotorRadius x y = 23 / 200) :
    ![1 + 9 * rotorTaper (rotorRadius x y),
        rotorTaper (rotorRadius x y) * (1 / 2 - y) / rotorRadius x y,
        rotorTaper (rotorRadius x y) * (x - 1 / 2) / rotorRadius x y, 0,
        (5 / 2) / Real.sqrt (4 * Real.pi), 0, 0, 1 / 2, 0, 0] =
      ![1, 0, 0, 0, (5 / 2) / Real.sqrt (4 * Real.pi), 0, 0, 1 / 2, 0, 0] := by
  rw [hr, rotorTaper_at_endpoints.2.1]
  ext i; fin_cases i <;> simp

/-- Global continuity of `rotorInitPrim` on $\mathbb{R} \times \mathbb{R}$, proved by gluing the
three closed radial zones via `rotorInitPrim_match_inner` and `rotorInitPrim_match_outer`. -/
theorem continuous_rotorInitPrim :
    Continuous (fun p : ℝ × ℝ ↦ rotorInitPrim p.1 p.2) := by
  let b1 : ℝ := (5 / 2) / Real.sqrt (4 * Real.pi)
  let rFn : ℝ × ℝ → ℝ := fun p ↦ rotorRadius p.1 p.2
  have hrCont : Continuous rFn := by
    refine Continuous.sqrt ?_
    change Continuous (fun p : ℝ × ℝ ↦ (p.1 - 1 / 2) ^ 2 + (p.2 - 1 / 2) ^ 2)
    fun_prop
  let f1 : ℝ × ℝ → Fin 10 → ℝ := fun p ↦
    ![10, (1 / 2 - p.2) / rotorR0, (p.1 - 1 / 2) / rotorR0, 0, b1, 0, 0, 1 / 2, 0, 0]
  let f2 : ℝ × ℝ → Fin 10 → ℝ := fun p ↦
    ![1 + 9 * rotorTaper (rFn p), rotorTaper (rFn p) * (1 / 2 - p.2) / rFn p,
      rotorTaper (rFn p) * (p.1 - 1 / 2) / rFn p, 0, b1, 0, 0, 1 / 2, 0, 0]
  let f3 : ℝ × ℝ → Fin 10 → ℝ := fun _ ↦ ![1, 0, 0, 0, b1, 0, 0, 1 / 2, 0, 0]
  have hf1 : Continuous f1 := by
    rw [continuous_pi_iff]; intro i; fin_cases i <;> fun_prop
  let g23 : ℝ × ℝ → Fin 10 → ℝ := fun p ↦ if rFn p ≤ 23 / 200 then f2 p else f3 p
  have hg23_on : ContinuousOn g23 {p : ℝ × ℝ | 1 / 10 ≤ rFn p} := by
    have hcont2 : ContinuousOn (fun q : {p : ℝ × ℝ | 1 / 10 ≤ rFn p} ↦ f2 q.1)
        {q | rFn q.1 ≤ 23 / 200} := by
      rw [continuousOn_pi]; intro i
      have hrSub : Continuous (fun q : {p : ℝ × ℝ | 1 / 10 ≤ rFn p} ↦ rFn q.1) :=
        hrCont.comp continuous_subtype_val
      have hlam : Continuous (fun q : {p : ℝ × ℝ | 1 / 10 ≤ rFn p} ↦ rotorTaper (rFn q.1)) :=
        (continuous_const.sub hrSub).div_const _
      have hdiv_r : Continuous (fun q : {p : ℝ × ℝ | 1 / 10 ≤ rFn p} ↦ (rFn q.1)⁻¹) :=
        Continuous.inv₀ hrSub fun q ↦ by have hq := q.2; dsimp at hq; linarith
      fin_cases i
      · exact (continuous_const.add (continuous_const.mul hlam)).continuousOn
      · simp only [f2, div_eq_mul_inv]
        exact ((hlam.mul (continuous_const.sub (continuous_snd.comp continuous_subtype_val))).mul
          hdiv_r).continuousOn
      · simp only [f2, div_eq_mul_inv]
        exact ((hlam.mul ((continuous_fst.comp continuous_subtype_val).sub continuous_const)).mul
          hdiv_r).continuousOn
      all_goals exact continuousOn_const
    have hf3_on : ContinuousOn (fun q : {p : ℝ × ℝ | 1 / 10 ≤ rFn p} ↦ f3 q.1)
        {q | (23 / 200 : ℝ) ≤ rFn q.1} := continuousOn_const
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_if_le (hrCont.comp continuous_subtype_val) continuous_const hcont2 hf3_on
      fun q hq ↦ rotorInitPrim_match_outer (x := q.1.1) (y := q.1.2) hq
  have hfull : (fun p : ℝ × ℝ ↦ rotorInitPrim p.1 p.2) =
      fun p ↦ if rFn p ≤ 1 / 10 then f1 p else g23 p := by
    ext p i
    rw [rotorInitPrim_def]
    dsimp only [rFn, f1, f2, f3, g23, b1]
    rcases lt_trichotomy (rotorRadius p.1 p.2) (1 / 10) with hlt | heq | hgt
    · have hle : rotorRadius p.1 p.2 ≤ 1 / 10 := hlt.le
      rw [ite_eq_left hlt, ite_eq_left hle]
    · have hle1 : rotorRadius p.1 p.2 ≤ 1 / 10 := heq.le
      have hle2 : rotorRadius p.1 p.2 ≤ 23 / 200 := by linarith
      have hnlt : ¬ rotorRadius p.1 p.2 < 1 / 10 := lt_irrefl _ ∘ heq.symm.trans_lt
      rw [ite_eq_right hnlt, ite_eq_left hle2, ite_eq_left hle1]
      exact congrFun (rotorInitPrim_match_inner heq).symm i
    · have hnlt : ¬ rotorRadius p.1 p.2 < 1 / 10 := not_lt.mpr hgt.le
      have hnle : ¬ rotorRadius p.1 p.2 ≤ 1 / 10 := not_le.mpr hgt
      rw [ite_eq_right hnlt, ite_eq_right hnle]
  rw [hfull]
  refine continuous_if_le hrCont continuous_const hf1.continuousOn hg23_on fun p hp ↦ ?_
  have hle2 : rFn p ≤ 23 / 200 := by dsimp [rFn] at hp ⊢; linarith
  dsimp only [g23]; rw [ite_eq_left hle2]
  exact rotorInitPrim_match_inner (x := p.1) (y := p.2) hp

/-- Uniform density bounds `1 ≤ ρ ≤ 10`, constant pressure `p = 1/2 > 0`, positive sound speed
$c_s > 0$, positive energy $\mathcal{E} > 0$, magnetic pressure equality, and $A + B = 0$ for the
ideal MHD rotor initial condition. -/
theorem rotorInitCons_bounds (x y : ℝ) :
    (1 ≤ rotorInitCons x y 0 ∧ rotorInitCons x y 0 ≤ 10) ∧
    idealMHDPressure rotorGamma (rotorInitCons x y) = 1 / 2 ∧
    0 < idealMHDSoundSpeed rotorGamma (rotorInitCons x y 0)
      (idealMHDPressure rotorGamma (rotorInitCons x y)) ∧
    0 < rotorInitCons x y 7 ∧
    idealMHDMagPressure (rotorInitCons x y) = (25 / 8) / (4 * Real.pi) ∧
    rotorInitCons x y 8 + rotorInitCons x y 9 = 0 := by
  have hγ : rotorGamma ≠ 1 := by rw [rotorGamma_def]; norm_num
  have hγpos : 0 < rotorGamma := by rw [rotorGamma_def]; norm_num
  have hγ1 : 1 < rotorGamma := by rw [rotorGamma_def]; norm_num
  have hρ : 1 ≤ rotorInitCons x y 0 ∧ rotorInitCons x y 0 ≤ 10 := by
    rw [rotorInitCons_def, idealMHDOfPrim_zero, rotorInitPrim_def]
    dsimp only
    split_ifs with h1 h2
    · norm_num
    · have ht := rotorTaper_at_endpoints.2.2 (rotorRadius x y) (not_lt.mp h1) h2
      dsimp only [Matrix.cons_val_zero]; constructor <;> linarith
    · norm_num
  have hp : idealMHDPressure rotorGamma (rotorInitCons x y) = 1 / 2 := by
    rw [rotorInitCons_def, idealMHDPressure_idealMHDOfPrim _ hγ, rotorInitPrim_def]
    dsimp only; split_ifs <;> norm_num
  have hE : 0 < rotorInitCons x y 7 := by
    rw [rotorInitCons_def, idealMHDOfPrim_seven]
    refine idealMHDEnergy_pos hγ1 ?_ ?_
    · rw [rotorInitCons_def, idealMHDOfPrim_zero] at hρ; linarith [hρ.1]
    · rw [rotorInitPrim_def]; dsimp only; split_ifs <;> norm_num
  have hmag : idealMHDMagPressure (rotorInitCons x y) = (25 / 8) / (4 * Real.pi) := by
    have hb4 : rotorInitCons x y 4 = (5 / 2) / Real.sqrt (4 * Real.pi) := by
      rw [rotorInitCons_def, idealMHDOfPrim_four, rotorInitPrim_def]
      dsimp only; split_ifs <;> rfl
    have hb5 : rotorInitCons x y 5 = 0 := by
      rw [rotorInitCons_def, idealMHDOfPrim_five, rotorInitPrim_def]
      dsimp only; split_ifs <;> rfl
    have hb6 : rotorInitCons x y 6 = 0 := by
      rw [rotorInitCons_def, idealMHDOfPrim_six, rotorInitPrim_def]
      dsimp only; split_ifs <;> rfl
    rw [idealMHDMagPressure_def, hb4, hb5, hb6, div_pow,
      Real.sq_sqrt (mul_pos (by norm_num) Real.pi_pos).le]
    ring
  have hdiv : rotorInitCons x y 8 + rotorInitCons x y 9 = 0 := by
    rw [rotorInitCons_def, idealMHDOfPrim_eight, idealMHDOfPrim_nine, rotorInitPrim_def]
    dsimp only; split_ifs <;> norm_num
  exact ⟨hρ, hp, idealMHDSoundSpeed_pos hγpos (by linarith [hρ.1]) (by linarith), hE,
    hmag, hdiv⟩

/-- Periodic `ZMod N × ZMod N` (`[NeZero N]`) verification for the ideal MHD rotor benchmark at
$\theta = 13 / 10$: all SSP-RK3 iterates remain discrete locally divergence-free, all initial
reconstructed interface densities, pressures, and energies are strictly positive,
`idealMHDCUFluxX/Y` agree with `hllFlux`, and `s^- < s^+`. -/
theorem rotorSample_divFree_and_pos (N : ℕ) [NeZero N] (Δt : ℝ) :
    let dx := (1 : ℝ) / N
    let θ : ℝ := 13 / 10
    (∀ n j k,
      let Un := (shuOsherRK3Step (idealMHDPCCURHS rotorGamma θ dx dx) Δt)^[n] (rotorSample N)
      Un j k 8 + Un j k 9 = 0 ∧
        idealMHDSlopeX θ dx dx (idealMHDPrimGrid rotorGamma Un) j k 4 +
          idealMHDSlopeY θ dx dx (idealMHDPrimGrid rotorGamma Un) j k 5 = 0) ∧
    (∀ j k,
      let W := idealMHDPrimGrid rotorGamma (rotorSample N)
      (0 < idealMHDReconE θ dx dx W j k 0 ∧ 0 < idealMHDReconW θ dx dx W j k 0 ∧
        0 < idealMHDReconN θ dx dx W j k 0 ∧ 0 < idealMHDReconS θ dx dx W j k 0) ∧
      (0 < idealMHDReconE θ dx dx W j k 7 ∧ 0 < idealMHDReconW θ dx dx W j k 7 ∧
        0 < idealMHDReconN θ dx dx W j k 7 ∧ 0 < idealMHDReconS θ dx dx W j k 7) ∧
      (0 < idealMHDConsReconE rotorGamma θ dx dx W j k 7 ∧
        0 < idealMHDConsReconW rotorGamma θ dx dx W j k 7 ∧
        0 < idealMHDConsReconN rotorGamma θ dx dx W j k 7 ∧
        0 < idealMHDConsReconS rotorGamma θ dx dx W j k 7) ∧
      idealMHDCUFluxX rotorGamma θ dx dx W j k =
        hllFlux (idealMHDSpeedXMinus rotorGamma (idealMHDReconE θ dx dx W j k)
          (idealMHDReconW θ dx dx W (j + 1) k))
          (idealMHDSpeedXPlus rotorGamma (idealMHDReconE θ dx dx W j k)
            (idealMHDReconW θ dx dx W (j + 1) k))
          (idealMHDConsReconE rotorGamma θ dx dx W j k)
          (idealMHDConsReconW rotorGamma θ dx dx W (j + 1) k)
          (idealMHDFluxX rotorGamma (idealMHDSlopeY θ dx dx W j k 1)
            (idealMHDConsReconE rotorGamma θ dx dx W j k))
          (idealMHDFluxX rotorGamma (idealMHDSlopeY θ dx dx W (j + 1) k 1)
            (idealMHDConsReconW rotorGamma θ dx dx W (j + 1) k)) ∧
      idealMHDCUFluxY rotorGamma θ dx dx W j k =
        hllFlux (idealMHDSpeedYMinus rotorGamma (idealMHDReconN θ dx dx W j k)
          (idealMHDReconS θ dx dx W j (k + 1)))
          (idealMHDSpeedYPlus rotorGamma (idealMHDReconN θ dx dx W j k)
            (idealMHDReconS θ dx dx W j (k + 1)))
          (idealMHDConsReconN rotorGamma θ dx dx W j k)
          (idealMHDConsReconS rotorGamma θ dx dx W j (k + 1))
          (idealMHDFluxY rotorGamma (idealMHDSlopeX θ dx dx W j k 2)
            (idealMHDConsReconN rotorGamma θ dx dx W j k))
          (idealMHDFluxY rotorGamma (idealMHDSlopeX θ dx dx W j (k + 1) 2)
            (idealMHDConsReconS rotorGamma θ dx dx W j (k + 1))) ∧
      idealMHDSpeedXMinus rotorGamma (idealMHDReconE θ dx dx W j k)
        (idealMHDReconW θ dx dx W (j + 1) k) <
        idealMHDSpeedXPlus rotorGamma (idealMHDReconE θ dx dx W j k)
          (idealMHDReconW θ dx dx W (j + 1) k) ∧
      idealMHDSpeedYMinus rotorGamma (idealMHDReconN θ dx dx W j k)
        (idealMHDReconS θ dx dx W j (k + 1)) <
        idealMHDSpeedYPlus rotorGamma (idealMHDReconN θ dx dx W j k)
          (idealMHDReconS θ dx dx W j (k + 1))) := by
  intro dx θ
  have hdiv : ∀ j k, rotorSample N j k 8 + rotorSample N j k 9 = 0 := fun j k ↦
    (rotorInitCons_bounds _ _).2.2.2.2.2
  have hdx : 0 < dx := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hγ : 1 < rotorGamma := by rw [rotorGamma_def]; norm_num
  have hρ : ∀ j k, 0 < rotorSample N j k 0 := fun j k ↦ by
    rw [rotorSample_def]; linarith [(rotorInitCons_bounds (((j.val : ℝ) + 1 / 2) / N)
      (((k.val : ℝ) + 1 / 2) / N)).1.1]
  have hp : ∀ j k, 0 < idealMHDPressure rotorGamma (rotorSample N j k) := fun j k ↦ by
    rw [rotorSample_def, (rotorInitCons_bounds _ _).2.1]; norm_num
  exact ⟨fun n j k ↦ idealMHD_iterate_shuOsherRK3Step_divFree rotorGamma θ dx dx Δt hdiv n j k,
    fun j k ↦ idealMHD_gridRecon_pos_and_flux hγ hdx hdx hρ hp j k⟩

/-- Specific heat ratio $\gamma = 7 / 5$ for the ideal MHD blast benchmark. -/
def blastGamma : ℝ := 7 / 5
lemma blastGamma_def : blastGamma = 7 / 5 := rfl
/-- Initial primitive state for the ideal MHD blast benchmark:
$(\rho, u, v, w, b_1, b_2, b_3) = (1, 0, 0, 0, 100 / \sqrt{4\pi}, 0, 0)$, with pressure
$p = 1000$ inside $\sqrt{x^2 + y^2} < 1/10$ and $p = 1/10$ otherwise, and $A = B = 0$. -/
def blastInitPrim (x y : ℝ) : Fin 10 → ℝ :=
  let b1 := 100 / Real.sqrt (4 * Real.pi)
  let p := if Real.sqrt (x ^ 2 + y ^ 2) < 1 / 10 then 1000 else 1 / 10
  ![1, 0, 0, 0, b1, 0, 0, p, 0, 0]
lemma blastInitPrim_def (x y : ℝ) : blastInitPrim x y =
    ![1, 0, 0, 0, 100 / Real.sqrt (4 * Real.pi), 0, 0,
      if Real.sqrt (x ^ 2 + y ^ 2) < 1 / 10 then 1000 else 1 / 10, 0, 0] := rfl
/-- Initial conservative state for the ideal MHD blast benchmark. -/
def blastInitCons (x y : ℝ) : Fin 10 → ℝ := idealMHDOfPrim blastGamma (blastInitPrim x y)
lemma blastInitCons_def (x y : ℝ) :
    blastInitCons x y = idealMHDOfPrim blastGamma (blastInitPrim x y) := rfl

/-- Exact magnetic pressure $|\bm b|^2 / 2 = 1250 / \pi > 0$, uniform density $\rho = 1$,
pressure bounds $1 / 10 \le p \le 1000$, positive total energy, and $A + B = 0$ for the blast
initial condition. -/
theorem blastInitCons_props (x y : ℝ) :
    blastInitCons x y 0 = 1 ∧
    idealMHDMagPressure (blastInitCons x y) = 1250 / Real.pi ∧
    0 < idealMHDMagPressure (blastInitCons x y) ∧
    (1 / 10 ≤ idealMHDPressure blastGamma (blastInitCons x y) ∧
      idealMHDPressure blastGamma (blastInitCons x y) ≤ 1000) ∧
    0 < blastInitCons x y 7 ∧
    blastInitCons x y 8 + blastInitCons x y 9 = 0 := by
  have hγ : blastGamma ≠ 1 := by rw [blastGamma_def]; norm_num
  have hγ1 : 1 < blastGamma := by rw [blastGamma_def]; norm_num
  have hmag : idealMHDMagPressure (blastInitCons x y) = 1250 / Real.pi := by
    have hb4 : blastInitCons x y 4 = 100 / Real.sqrt (4 * Real.pi) := by
      rw [blastInitCons_def, idealMHDOfPrim_four, blastInitPrim_def]; rfl
    have hb56 : blastInitCons x y 5 = 0 ∧ blastInitCons x y 6 = 0 :=
      ⟨by rw [blastInitCons_def, idealMHDOfPrim_five, blastInitPrim_def]; rfl,
       by rw [blastInitCons_def, idealMHDOfPrim_six, blastInitPrim_def]; rfl⟩
    rw [idealMHDMagPressure_def, hb4, hb56.1, hb56.2, div_pow,
      Real.sq_sqrt (mul_pos (by norm_num) Real.pi_pos).le]
    field_simp [Real.pi_ne_zero]; norm_num
  have hp : 1 / 10 ≤ idealMHDPressure blastGamma (blastInitCons x y) ∧
      idealMHDPressure blastGamma (blastInitCons x y) ≤ 1000 := by
    rw [blastInitCons_def, idealMHDPressure_idealMHDOfPrim _ hγ, blastInitPrim_def]
    dsimp only [Matrix.cons_val]; split_ifs <;> norm_num
  refine ⟨by rw [blastInitCons_def, idealMHDOfPrim_zero, blastInitPrim_def]; rfl,
    hmag, by rw [hmag]; exact div_pos (by norm_num) Real.pi_pos, hp, ?_, ?_⟩
  · rw [blastInitCons_def, idealMHDOfPrim_seven]
    refine idealMHDEnergy_pos hγ1 (by rw [blastInitPrim_def]; norm_num) ?_
    rw [blastInitPrim_def]; dsimp only [Matrix.cons_val]; split_ifs <;> norm_num
  · simp [blastInitCons_def, blastInitPrim_def]

private lemma idealMHD_recon_seven_ge_of_ge {ιx ιy : Type*} [AddGroup ιx] [One ιx]
    [AddGroup ιy] [One ιy] {dx dy c : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {W : ιx → ιy → Fin 10 → ℝ} (hc : ∀ a b, c ≤ W a b 7) (j : ιx) (k : ιy) :
    let θ : ℝ := 13 / 10
    c ≤ idealMHDReconE θ dx dy W j k 7 ∧ c ≤ idealMHDReconW θ dx dy W j k 7 ∧
      c ≤ idealMHDReconN θ dx dy W j k 7 ∧ c ≤ idealMHDReconS θ dx dy W j k 7 := by
  have hθ0 : (0 : ℝ) ≤ 13 / 10 := by norm_num
  have hθ2 : (13 / 10 : ℝ) ≤ 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [idealMHDReconE_apply, idealMHDSlopeX_seven]
    exact (le_min (hc (j - 1) k) (le_min (hc j k) (hc (j + 1) k))).trans
      (genMinmod_right_mem_Icc hθ0 hθ2 hdx _ _ _).1
  · rw [idealMHDReconW_apply, idealMHDSlopeX_seven]
    exact (le_min (hc (j - 1) k) (le_min (hc j k) (hc (j + 1) k))).trans
      (genMinmod_left_mem_Icc hθ0 hθ2 hdx _ _ _).1
  · rw [idealMHDReconN_apply, idealMHDSlopeY_seven]
    exact (le_min (hc j (k - 1)) (le_min (hc j k) (hc j (k + 1)))).trans
      (genMinmod_right_mem_Icc hθ0 hθ2 hdy _ _ _).1
  · rw [idealMHDReconS_apply, idealMHDSlopeY_seven]
    exact (le_min (hc j (k - 1)) (le_min (hc j k) (hc j (k + 1)))).trans
      (genMinmod_left_mem_Icc hθ0 hθ2 hdy _ _ _).1

/-- Finite-mesh zero-order extrapolated verification for the blast benchmark at $\theta = 13 / 10$:
all SSP-RK3 iterates remain discrete locally divergence-free, all initial reconstructed interface
pressures satisfy the lower bound $1 / 10 \le p^{\mathrm{E},\mathrm{W},\mathrm{N},\mathrm{S}}$
(matching the paper's minimum pressure $0.10$), reconstructed densities and total energies are
strictly positive, and `s^- < s^+`. -/
theorem blast_extrap_divFree_and_pressure {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (xC : Fin Nx → ℝ) (yC : Fin Ny → ℝ) {dx dy : ℝ} (Δt : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) :
    let U₀ : Fin Nx → Fin Ny → Fin 10 → ℝ := fun i m ↦ blastInitCons (xC i) (yC m)
    let θ : ℝ := 13 / 10
    (∀ n i m,
      let Un := (shuOsherRK3Step (idealMHDPCCURHSExtrap Nx Ny blastGamma θ dx dy) Δt)^[n] U₀
      Un i m 8 + Un i m 9 = 0 ∧
        idealMHDSlopeX θ dx dy (idealMHDPrimGrid blastGamma (extrapolateGrid2D Un))
          (i : ℤ) (m : ℤ) 4 +
          idealMHDSlopeY θ dx dy (idealMHDPrimGrid blastGamma (extrapolateGrid2D Un))
            (i : ℤ) (m : ℤ) 5 = 0) ∧
    (∀ i m,
      let W := idealMHDPrimGrid blastGamma (extrapolateGrid2D U₀)
      (1 / 10 ≤ idealMHDReconE θ dx dy W (i : ℤ) (m : ℤ) 7 ∧
        1 / 10 ≤ idealMHDReconW θ dx dy W (i : ℤ) (m : ℤ) 7 ∧
        1 / 10 ≤ idealMHDReconN θ dx dy W (i : ℤ) (m : ℤ) 7 ∧
        1 / 10 ≤ idealMHDReconS θ dx dy W (i : ℤ) (m : ℤ) 7) ∧
      (0 < idealMHDReconE θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        0 < idealMHDReconW θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        0 < idealMHDReconN θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        0 < idealMHDReconS θ dx dy W (i : ℤ) (m : ℤ) 0) ∧
      (0 < idealMHDConsReconE blastGamma θ dx dy W (i : ℤ) (m : ℤ) 7 ∧
        0 < idealMHDConsReconW blastGamma θ dx dy W (i : ℤ) (m : ℤ) 7 ∧
        0 < idealMHDConsReconN blastGamma θ dx dy W (i : ℤ) (m : ℤ) 7 ∧
        0 < idealMHDConsReconS blastGamma θ dx dy W (i : ℤ) (m : ℤ) 7) ∧
      idealMHDSpeedXMinus blastGamma (idealMHDReconE θ dx dy W (i : ℤ) (m : ℤ))
        (idealMHDReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ)) <
        idealMHDSpeedXPlus blastGamma (idealMHDReconE θ dx dy W (i : ℤ) (m : ℤ))
          (idealMHDReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ))) := by
  intro U₀ θ
  have hγ : 1 < blastGamma := by rw [blastGamma_def]; norm_num
  have hdiv : ∀ i m, U₀ i m 8 + U₀ i m 9 = 0 := fun i m ↦
    (blastInitCons_props (xC i) (yC m)).2.2.2.2.2
  have hρ_ext : ∀ j k, 0 < extrapolateGrid2D U₀ j k 0 := fun j k ↦ by
    rw [extrapolateGrid2D_def]; dsimp only [U₀]; rw [(blastInitCons_props _ _).1]; norm_num
  have hp_lo : ∀ j k, 1 / 10 ≤ idealMHDPrimGrid blastGamma (extrapolateGrid2D U₀) j k 7 :=
    fun j k ↦ by
      rw [idealMHDPrimGrid_apply, idealMHDToPrim_seven, extrapolateGrid2D_def]
      exact (blastInitCons_props _ _).2.2.2.1.1
  have hp_ext : ∀ j k, 0 < idealMHDPressure blastGamma (extrapolateGrid2D U₀ j k) := fun j k ↦ by
    have h := hp_lo j k; rw [idealMHDPrimGrid_apply, idealMHDToPrim_seven] at h; linarith
  refine ⟨fun n i m ↦
    idealMHD_extrap_iterate_shuOsherRK3Step_divFree blastGamma θ dx dy Δt hdiv n i m, fun i m ↦ ?_⟩
  have hg := idealMHD_gridRecon_pos_and_flux hγ hdx hdy hρ_ext hp_ext (i : ℤ) (m : ℤ)
  exact ⟨idealMHD_recon_seven_ge_of_ge hdx hdy hp_lo (i : ℤ) (m : ℤ),
    hg.1, hg.2.2.1, hg.2.2.2.2.2.1⟩

end IdealMHDBenchmarks

end Papers.arxiv_2212_02682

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
public import Papers.arxiv_2212_02682.ShallowWaterMHDPDE

/-!
# Shallow Water MHD Numerical Benchmarks (Examples 5–7)

Formalization of all three two-dimensional shallow water MHD benchmark initial value problems
(`\label{sec33}`, Examples 5–7: Orszag–Tang-like turbulence, rotor-like problem, and circular
explosion) at minmod parameter $\theta = 13 / 10$ from Chertock, Kurganov, Redle, and Wu
(`arXiv:2212.02682v1`) under standard Lean axioms.

## Main declarations

- `swOrszagTangInitPrim`, `swOrszagTangInitCons`, `swOrszagTangSample`, `swOrszagTang_periodic`,
  `swOrszagTang_divFree_cont`, `swOrszagTangSample_divFree_and_quad`.
- `swRotorInitPrim`, `swRotorInitCons`, `swRotorInitCons_props`, `swRotor_extrap_divFree_and_quad`.
- `swExplosionInitPrim`, `swExplosionInitCons`, `swExplosion_ha_hb_const`,
  `swExplosionInitCons_props`, `swExplosion_extrap_divFree_and_pos`.

## Source correspondence

- `main.tex` lines 1083–1154 (`arXiv:2212.02682v1`): `\label{sec33}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open NumericalAnalysis.FiniteVolume
open scoped Matrix

section SWMHDBenchmarks

private lemma swmhd_gridRecon_pos_quad_and_flux {ιx ιy : Type*} [AddGroup ιx] [One ιx]
    [AddGroup ιy] [One ιy] {g dx dy : ℝ} (hg : 0 < g) (hdx : 0 < dx) (hdy : 0 < dy)
    {U₀ : ιx → ιy → Fin 7 → ℝ} (hh : ∀ j k, 0 < U₀ j k 0)
    (j : ιx) (k : ιy) :
    let W := swmhdPrimGrid U₀
    let θ : ℝ := 13 / 10
    (0 < swmhdReconE θ dx dy W j k 0 ∧ 0 < swmhdReconW θ dx dy W j k 0 ∧
      0 < swmhdReconN θ dx dy W j k 0 ∧ 0 < swmhdReconS θ dx dy W j k 0) ∧
    (∀ x₀ i,
      (∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
        (swmhdNonconsQ (swmhdOfPrim (linearCellRecon1D x₀ (W j k) (swmhdSlopeX θ dx dy W j k) x)) *ᵥ
          deriv (fun ξ ↦ swmhdOfPrim (linearCellRecon1D x₀ (W j k)
            (swmhdSlopeX θ dx dy W j k) ξ)) x) i) =
        swmhdCellNonconsX dx (W j k) (swmhdSlopeX θ dx dy W j k) i) ∧
    (∀ i,
      (∫ s in (0 : ℝ)..1,
        (swmhdNonconsQ (swmhdOfPrim (linearPath (swmhdReconE θ dx dy W j k)
          (swmhdReconW θ dx dy W (j + 1) k) s)) *ᵥ
          (swmhdReconW θ dx dy W (j + 1) k - swmhdReconE θ dx dy W j k)) i) =
        swmhdPathNonconsX (swmhdReconE θ dx dy W j k) (swmhdReconW θ dx dy W (j + 1) k) i) ∧
    (swmhdCUFluxX g (swmhdSlopeY θ dx dy W j k 1) (swmhdSlopeY θ dx dy W (j + 1) k 1)
        (swmhdReconE θ dx dy W j k) (swmhdReconW θ dx dy W (j + 1) k) =
      hllFlux (swmhdSpeedXMinus g (swmhdReconE θ dx dy W j k) (swmhdReconW θ dx dy W (j + 1) k))
        (swmhdSpeedXPlus g (swmhdReconE θ dx dy W j k) (swmhdReconW θ dx dy W (j + 1) k))
        (swmhdOfPrim (swmhdReconE θ dx dy W j k))
        (swmhdOfPrim (swmhdReconW θ dx dy W (j + 1) k))
        (swmhdFluxX g (swmhdSlopeY θ dx dy W j k 1) (swmhdOfPrim (swmhdReconE θ dx dy W j k)))
        (swmhdFluxX g (swmhdSlopeY θ dx dy W (j + 1) k 1)
          (swmhdOfPrim (swmhdReconW θ dx dy W (j + 1) k))) ∧
      swmhdCUFluxY g (swmhdSlopeX θ dx dy W j k 2) (swmhdSlopeX θ dx dy W j (k + 1) 2)
        (swmhdReconN θ dx dy W j k) (swmhdReconS θ dx dy W j (k + 1)) =
      hllFlux (swmhdSpeedYMinus g (swmhdReconN θ dx dy W j k) (swmhdReconS θ dx dy W j (k + 1)))
        (swmhdSpeedYPlus g (swmhdReconN θ dx dy W j k) (swmhdReconS θ dx dy W j (k + 1)))
        (swmhdOfPrim (swmhdReconN θ dx dy W j k))
        (swmhdOfPrim (swmhdReconS θ dx dy W j (k + 1)))
        (swmhdFluxY g (swmhdSlopeX θ dx dy W j k 2) (swmhdOfPrim (swmhdReconN θ dx dy W j k)))
        (swmhdFluxY g (swmhdSlopeX θ dx dy W j (k + 1) 2)
          (swmhdOfPrim (swmhdReconS θ dx dy W j (k + 1)))) ∧
      swmhdSpeedXMinus g (swmhdReconE θ dx dy W j k) (swmhdReconW θ dx dy W (j + 1) k) <
        swmhdSpeedXPlus g (swmhdReconE θ dx dy W j k) (swmhdReconW θ dx dy W (j + 1) k) ∧
      swmhdSpeedYMinus g (swmhdReconN θ dx dy W j k) (swmhdReconS θ dx dy W j (k + 1)) <
        swmhdSpeedYPlus g (swmhdReconN θ dx dy W j k) (swmhdReconS θ dx dy W j (k + 1))) := by
  have hθ0 : (0 : ℝ) ≤ 13 / 10 := by norm_num
  have hθ2 : (13 / 10 : ℝ) ≤ 2 := by norm_num
  have hhW : ∀ a b, 0 < swmhdPrimGrid U₀ a b 0 := fun a b ↦ by
    rw [swmhdPrimGrid_apply, swmhdToPrim_zero]; exact hh a b
  have hhE := swmhdReconE_zero_pos dy hθ0 hθ2 hdx (hhW (j - 1) k) (hhW j k) (hhW (j + 1) k)
  have hhW_r := swmhdReconW_zero_pos dy hθ0 hθ2 hdx (hhW (j - 1) k) (hhW j k) (hhW (j + 1) k)
  have hhW1 := swmhdReconW_zero_pos dy hθ0 hθ2 hdx (hhW (j + 1 - 1) k) (hhW (j + 1) k)
    (hhW (j + 1 + 1) k)
  have hhN := swmhdReconN_zero_pos dx hθ0 hθ2 hdy (hhW j (k - 1)) (hhW j k) (hhW j (k + 1))
  have hhS := swmhdReconS_zero_pos dx hθ0 hθ2 hdy (hhW j (k - 1)) (hhW j k) (hhW j (k + 1))
  refine ⟨⟨hhE, hhW_r, hhN, hhS⟩, fun x₀ i ↦ ?_, fun i ↦ ?_,
    swmhdCUFluxX_eq_hllFlux _ _ _ hg hhE, swmhdCUFluxY_eq_hllFlux _ _ _ hg hhN,
    swmhdSpeedXMinus_lt_swmhdSpeedXPlus _ hg hhE,
    swmhdSpeedYMinus_lt_swmhdSpeedYPlus _ hg hhN⟩
  · have hw : 0 < reconWest dx (swmhdPrimGrid U₀ j k 0) (swmhdSlopeX (13 / 10) dx dy
        (swmhdPrimGrid U₀) j k 0) := by
      rw [reconWest_def, smul_eq_mul, ← swmhdReconW_apply]; exact hhW_r
    have he : 0 < reconEast dx (swmhdPrimGrid U₀ j k 0) (swmhdSlopeX (13 / 10) dx dy
        (swmhdPrimGrid U₀) j k 0) := by
      rw [reconEast_def, smul_eq_mul, ← swmhdReconE_apply]; exact hhE
    exact swmhdCellNonconsX_intervalIntegral x₀ dx hw he i
  · exact swmhdPathNonconsX_intervalIntegral hhE hhW1 i

/-- Initial reconstruction state $(h, u, v, ha, hb, A, B)$ for the shallow water MHD
Orszag–Tang-like benchmark: $h = 25/9$, $u = -\sin y$, $v = \sin x$, $ha = -(25/9)\sin y$,
$hb = (25/9)\sin(2x)$, $A = B = 0$. -/
def swOrszagTangInitPrim (x y : ℝ) : Fin 7 → ℝ :=
  ![25 / 9, -Real.sin y, Real.sin x, -(25 / 9) * Real.sin y, (25 / 9) * Real.sin (2 * x), 0, 0]
lemma swOrszagTangInitPrim_def (x y : ℝ) :
    swOrszagTangInitPrim x y =
      ![25 / 9, -Real.sin y, Real.sin x,
        -(25 / 9) * Real.sin y, (25 / 9) * Real.sin (2 * x), 0, 0] := rfl
/-- Initial conservative state $(h, hu, hv, ha, hb, A, B)$ for the SWMHD Orszag–Tang-like
benchmark. -/
def swOrszagTangInitCons (x y : ℝ) : Fin 7 → ℝ :=
  swmhdOfPrim (swOrszagTangInitPrim x y)
lemma swOrszagTangInitCons_def (x y : ℝ) :
    swOrszagTangInitCons x y = swmhdOfPrim (swOrszagTangInitPrim x y) := rfl
/-- Cell-center periodic sampling of `swOrszagTangInitCons` on `ZMod N × ZMod N` over $[0, 2\pi]^2$
with cell width $2\pi / N$ at `(j.val + 1/2) * dx`. -/
def swOrszagTangSample (N : ℕ) (j k : ZMod N) : Fin 7 → ℝ :=
  let dx := 2 * Real.pi / N
  swOrszagTangInitCons (((j.val : ℝ) + 1 / 2) * dx) (((k.val : ℝ) + 1 / 2) * dx)
lemma swOrszagTangSample_def (N : ℕ) (j k : ZMod N) :
    swOrszagTangSample N j k =
      let dx := 2 * Real.pi / N
      swOrszagTangInitCons (((j.val : ℝ) + 1 / 2) * dx) (((k.val : ℝ) + 1 / 2) * dx) := rfl

/-- Exact $2\pi$-periodicity of `swOrszagTangInitPrim` and `swOrszagTangInitCons` in both $x$ and
$y$. -/
theorem swOrszagTang_periodic (x y : ℝ) :
    swOrszagTangInitPrim (x + 2 * Real.pi) y = swOrszagTangInitPrim x y ∧
    swOrszagTangInitPrim x (y + 2 * Real.pi) = swOrszagTangInitPrim x y ∧
    swOrszagTangInitCons (x + 2 * Real.pi) y = swOrszagTangInitCons x y ∧
    swOrszagTangInitCons x (y + 2 * Real.pi) = swOrszagTangInitCons x y := by
  have hx : Real.sin (2 * (x + 2 * Real.pi)) = Real.sin (2 * x) := by
    rw [show 2 * (x + 2 * Real.pi) = 2 * x + (2 : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]
  have hp1 : swOrszagTangInitPrim (x + 2 * Real.pi) y = swOrszagTangInitPrim x y := by
    ext i; fin_cases i <;> simp [swOrszagTangInitPrim_def, Real.sin_add_two_pi, hx]
  have hp2 : swOrszagTangInitPrim x (y + 2 * Real.pi) = swOrszagTangInitPrim x y := by
    ext i; fin_cases i <;> simp [swOrszagTangInitPrim_def, Real.sin_add_two_pi]
  exact ⟨hp1, hp2, by simp [swOrszagTangInitCons_def, hp1], by simp [swOrszagTangInitCons_def, hp2]⟩

/-- Exact continuum divergence-freeness $(ha)_x + (hb)_y = 0$ for the SWMHD Orszag–Tang-like
initial condition. -/
theorem swOrszagTang_divFree_cont (x y t : ℝ) :
    planarPartialX (fun z ↦ swOrszagTangInitCons z.1 z.2.1 3) (x, y, t) +
      planarPartialY (fun z ↦ swOrszagTangInitCons z.1 z.2.1 4) (x, y, t) = 0 := by
  have hha : (fun ξ ↦ swOrszagTangInitCons ξ y 3) = fun _ ↦ -(25 / 9 : ℝ) * Real.sin y := by
    ext ξ; simp [swOrszagTangInitCons_def, swOrszagTangInitPrim_def]
  have hhb : (fun η ↦ swOrszagTangInitCons x η 4) =
      fun _ ↦ (25 / 9 : ℝ) * Real.sin (2 * x) := by
    ext η; simp [swOrszagTangInitCons_def, swOrszagTangInitPrim_def]
  rw [planarPartialX_def, planarPartialY_def, hha, hhb, deriv_const, deriv_const, add_zero]

/-- Joint main-theorem verification on periodic `ZMod N × ZMod N` (`[NeZero N]`) for the SWMHD
Orszag–Tang-like benchmark at $\theta = 13 / 10$ for any gravity $g > 0$:
1. For `N = 4`, `swOrszagTangSample 4` is genuinely non-constant (`U 0 0 ≠ U 1 0`);
2. For all `[NeZero N]`, `n : ℕ`, and `Δt : ℝ`, `swOrszagTangSample N` satisfies
   `swmhd_iterate_shuOsherRK3Step_divFree`;
3. For all `j k : ZMod N`, reconstructed water depths are strictly positive, exact logarithmic cell
   and interface-path quadrature identities hold (`swmhdCellNonconsX`, `swmhdPathNonconsX`),
   `swmhdCUFluxX/Y` agree with `hllFlux`, and `s^- < s^+`. -/
theorem swOrszagTangSample_divFree_and_quad (N : ℕ) [NeZero N] {g : ℝ} (hg : 0 < g) (Δt : ℝ) :
    let dx := 2 * Real.pi / N
    let θ : ℝ := 13 / 10
    (swOrszagTangSample 4 0 0 ≠ swOrszagTangSample 4 1 0) ∧
    (∀ n j k,
      let Un := (shuOsherRK3Step (swmhdPCCURHS g θ dx dx) Δt)^[n] (swOrszagTangSample N)
      Un j k 5 + Un j k 6 = 0 ∧
        swmhdSlopeX θ dx dx (swmhdPrimGrid Un) j k 3 +
          swmhdSlopeY θ dx dx (swmhdPrimGrid Un) j k 4 = 0) ∧
    (∀ j k,
      let W := swmhdPrimGrid (swOrszagTangSample N)
      (0 < swmhdReconE θ dx dx W j k 0 ∧ 0 < swmhdReconW θ dx dx W j k 0 ∧
        0 < swmhdReconN θ dx dx W j k 0 ∧ 0 < swmhdReconS θ dx dx W j k 0) ∧
      (∀ x₀ i,
        (∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
          (swmhdNonconsQ (swmhdOfPrim (linearCellRecon1D x₀ (W j k)
            (swmhdSlopeX θ dx dx W j k) x)) *ᵥ
            deriv (fun ξ ↦ swmhdOfPrim (linearCellRecon1D x₀ (W j k)
              (swmhdSlopeX θ dx dx W j k) ξ)) x) i) =
          swmhdCellNonconsX dx (W j k) (swmhdSlopeX θ dx dx W j k) i) ∧
      (∀ i,
        (∫ s in (0 : ℝ)..1,
          (swmhdNonconsQ (swmhdOfPrim (linearPath (swmhdReconE θ dx dx W j k)
            (swmhdReconW θ dx dx W (j + 1) k) s)) *ᵥ
            (swmhdReconW θ dx dx W (j + 1) k - swmhdReconE θ dx dx W j k)) i) =
          swmhdPathNonconsX (swmhdReconE θ dx dx W j k) (swmhdReconW θ dx dx W (j + 1) k) i) ∧
      swmhdCUFluxX g (swmhdSlopeY θ dx dx W j k 1) (swmhdSlopeY θ dx dx W (j + 1) k 1)
          (swmhdReconE θ dx dx W j k) (swmhdReconW θ dx dx W (j + 1) k) =
        hllFlux (swmhdSpeedXMinus g (swmhdReconE θ dx dx W j k) (swmhdReconW θ dx dx W (j + 1) k))
          (swmhdSpeedXPlus g (swmhdReconE θ dx dx W j k) (swmhdReconW θ dx dx W (j + 1) k))
          (swmhdOfPrim (swmhdReconE θ dx dx W j k))
          (swmhdOfPrim (swmhdReconW θ dx dx W (j + 1) k))
          (swmhdFluxX g (swmhdSlopeY θ dx dx W j k 1) (swmhdOfPrim (swmhdReconE θ dx dx W j k)))
          (swmhdFluxX g (swmhdSlopeY θ dx dx W (j + 1) k 1)
            (swmhdOfPrim (swmhdReconW θ dx dx W (j + 1) k))) ∧
      swmhdCUFluxY g (swmhdSlopeX θ dx dx W j k 2) (swmhdSlopeX θ dx dx W j (k + 1) 2)
          (swmhdReconN θ dx dx W j k) (swmhdReconS θ dx dx W j (k + 1)) =
        hllFlux (swmhdSpeedYMinus g (swmhdReconN θ dx dx W j k) (swmhdReconS θ dx dx W j (k + 1)))
          (swmhdSpeedYPlus g (swmhdReconN θ dx dx W j k) (swmhdReconS θ dx dx W j (k + 1)))
          (swmhdOfPrim (swmhdReconN θ dx dx W j k))
          (swmhdOfPrim (swmhdReconS θ dx dx W j (k + 1)))
          (swmhdFluxY g (swmhdSlopeX θ dx dx W j k 2) (swmhdOfPrim (swmhdReconN θ dx dx W j k)))
          (swmhdFluxY g (swmhdSlopeX θ dx dx W j (k + 1) 2)
            (swmhdOfPrim (swmhdReconS θ dx dx W j (k + 1)))) ∧
      swmhdSpeedXMinus g (swmhdReconE θ dx dx W j k) (swmhdReconW θ dx dx W (j + 1) k) <
        swmhdSpeedXPlus g (swmhdReconE θ dx dx W j k) (swmhdReconW θ dx dx W (j + 1) k) ∧
      swmhdSpeedYMinus g (swmhdReconN θ dx dx W j k) (swmhdReconS θ dx dx W j (k + 1)) <
        swmhdSpeedYPlus g (swmhdReconN θ dx dx W j k) (swmhdReconS θ dx dx W j (k + 1))) := by
  intro dx θ
  have hne : swOrszagTangSample 4 0 0 ≠ swOrszagTangSample 4 1 0 := by
    intro heq
    have h4 := congrFun heq 4
    have h0v : (0 : ZMod 4).val = 0 := rfl
    have h1v : (1 : ZMod 4).val = 1 := rfl
    simp only [swOrszagTangSample_def, swOrszagTangInitCons_def, swOrszagTangInitPrim_def,
      swmhdOfPrim_four, h0v, h1v, Nat.cast_zero, Nat.cast_one, zero_add] at h4
    have hs1 : Real.sin (2 * ((1 / 2 : ℝ) * (2 * Real.pi / (4 : ℕ)))) = 1 := by
      rw [show (4 : ℕ) = (4 : ℝ) by norm_num,
        show 2 * ((1 / 2 : ℝ) * (2 * Real.pi / 4)) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hs2 : Real.sin (2 * (((1 : ℝ) + 1 / 2) * (2 * Real.pi / (4 : ℕ)))) = -1 := by
      rw [show (4 : ℕ) = (4 : ℝ) by norm_num,
        show 2 * (((1 : ℝ) + 1 / 2) * (2 * Real.pi / 4)) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    dsimp only [Matrix.cons_val] at h4
    rw [hs1, hs2] at h4; norm_num at h4
  have hdiv : ∀ j k, swOrszagTangSample N j k 5 + swOrszagTangSample N j k 6 = 0 := fun j k ↦ by
    simp [swOrszagTangSample_def, swOrszagTangInitCons_def, swOrszagTangInitPrim_def]
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hdx : 0 < dx := div_pos (mul_pos two_pos Real.pi_pos) hNpos
  have hh : ∀ j k, 0 < swOrszagTangSample N j k 0 := fun j k ↦ by
    simp only [swOrszagTangSample_def, swOrszagTangInitCons_def, swOrszagTangInitPrim_def,
      swmhdOfPrim_zero, Matrix.cons_val_zero]; norm_num
  exact ⟨hne, fun n j k ↦ swmhd_iterate_shuOsherRK3Step_divFree g θ dx dx Δt hdiv n j k,
    fun j k ↦ swmhd_gridRecon_pos_quad_and_flux hg hdx hdx hh j k⟩

/-- Initial reconstruction state $(h, u, v, ha, hb, A, B)$ for the shallow water MHD rotor-like
benchmark: $(10, -y, x, 1, 0, 0, 0)$ inside $\sqrt{x^2 + y^2} < 1/10$ and $(1, 0, 0, 1, 0, 0, 0)$
otherwise. -/
def swRotorInitPrim (x y : ℝ) : Fin 7 → ℝ :=
  if Real.sqrt (x ^ 2 + y ^ 2) < 1 / 10 then ![10, -y, x, 1, 0, 0, 0]
  else ![1, 0, 0, 1, 0, 0, 0]
lemma swRotorInitPrim_def (x y : ℝ) :
    swRotorInitPrim x y =
      if Real.sqrt (x ^ 2 + y ^ 2) < 1 / 10 then ![10, -y, x, 1, 0, 0, 0]
      else ![1, 0, 0, 1, 0, 0, 0] := rfl
/-- Initial conservative state $(h, hu, hv, ha, hb, A, B)$ for the SWMHD rotor-like benchmark. -/
def swRotorInitCons (x y : ℝ) : Fin 7 → ℝ :=
  swmhdOfPrim (swRotorInitPrim x y)
lemma swRotorInitCons_def (x y : ℝ) :
    swRotorInitCons x y = swmhdOfPrim (swRotorInitPrim x y) := rfl

/-- Depth bounds $1 \le h \le 10$, constant $ha = 1$, $hb = 0$, $A + B = 0$, and the $10\times$
jump in reduced magnetic field $a = (ha)/h$ across the disk boundary ($a(0, 0) = 1/10$ vs
$a(1, 0) = 1$) for the SWMHD rotor-like initial condition. -/
theorem swRotorInitCons_props (x y : ℝ) :
    (1 ≤ swRotorInitCons x y 0 ∧ swRotorInitCons x y 0 ≤ 10) ∧
    swRotorInitCons x y 3 = 1 ∧
    swRotorInitCons x y 4 = 0 ∧
    swmhdMagA (swRotorInitCons 0 0) = 1 / 10 ∧
    swmhdMagA (swRotorInitCons 1 0) = 1 ∧
    swmhdMagMagnitude (swRotorInitCons 0 0) = 1 / 10 ∧
    swmhdMagMagnitude (swRotorInitCons 1 0) = 1 ∧
    swRotorInitCons x y 5 + swRotorInitCons x y 6 = 0 := by
  have hh : 1 ≤ swRotorInitCons x y 0 ∧ swRotorInitCons x y 0 ≤ 10 := by
    rw [swRotorInitCons_def, swmhdOfPrim_zero, swRotorInitPrim_def]
    split_ifs <;> norm_num
  have hha : swRotorInitCons x y 3 = 1 := by
    rw [swRotorInitCons_def, swmhdOfPrim_three, swRotorInitPrim_def]
    split_ifs <;> rfl
  have hhb : swRotorInitCons x y 4 = 0 := by
    rw [swRotorInitCons_def, swmhdOfPrim_four, swRotorInitPrim_def]
    split_ifs <;> rfl
  have hdiv : swRotorInitCons x y 5 + swRotorInitCons x y 6 = 0 := by
    rw [swRotorInitCons_def, swmhdOfPrim_five, swmhdOfPrim_six, swRotorInitPrim_def]
    split_ifs <;> norm_num
  have h00_lt : Real.sqrt ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) < 1 / 10 := by norm_num
  have h10_nlt : ¬ Real.sqrt ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) < 1 / 10 := by
    rw [show (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 by norm_num, Real.sqrt_one]; norm_num
  have ha0 : swmhdMagA (swRotorInitCons 0 0) = 1 / 10 := by
    rw [swmhdMagA_def, swRotorInitCons_def, swmhdOfPrim_three, swmhdOfPrim_zero,
      swRotorInitPrim_def, ite_eq_left h00_lt]
    norm_num
  have ha1 : swmhdMagA (swRotorInitCons 1 0) = 1 := by
    rw [swmhdMagA_def, swRotorInitCons_def, swmhdOfPrim_three, swmhdOfPrim_zero,
      swRotorInitPrim_def, ite_eq_right h10_nlt]
    norm_num
  have hm0 : swmhdMagMagnitude (swRotorInitCons 0 0) = 1 / 10 := by
    rw [swmhdMagMagnitude_def, swRotorInitCons_def, swmhdOfPrim_three, swmhdOfPrim_four,
      swmhdOfPrim_zero, swRotorInitPrim_def, ite_eq_left h00_lt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq (by norm_num)]
  have hm1 : swmhdMagMagnitude (swRotorInitCons 1 0) = 1 := by
    rw [swmhdMagMagnitude_def, swRotorInitCons_def, swmhdOfPrim_three, swmhdOfPrim_four,
      swmhdOfPrim_zero, swRotorInitPrim_def, ite_eq_right h10_nlt]
    norm_num
  exact ⟨hh, hha, hhb, ha0, ha1, hm0, hm1, hdiv⟩

/-- Finite-mesh zero-order extrapolated verification for the SWMHD rotor-like benchmark at
$\theta = 13 / 10$ for any $g > 0$: discrete local divergence-freeness across all SSP-RK3 steps,
positive reconstructed water depths, exact logarithmic cell and interface-path quadrature
identities, and `s^- < s^+`. -/
theorem swRotor_extrap_divFree_and_quad {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (xC : Fin Nx → ℝ) (yC : Fin Ny → ℝ) {g dx dy : ℝ} (Δt : ℝ)
    (hg : 0 < g) (hdx : 0 < dx) (hdy : 0 < dy) :
    let U₀ : Fin Nx → Fin Ny → Fin 7 → ℝ := fun i m ↦ swRotorInitCons (xC i) (yC m)
    let θ : ℝ := 13 / 10
    (∀ n i m,
      let Un := (shuOsherRK3Step (swmhdPCCURHSExtrap Nx Ny g θ dx dy) Δt)^[n] U₀
      Un i m 5 + Un i m 6 = 0 ∧
        swmhdSlopeX θ dx dy (swmhdPrimGrid (extrapolateGrid2D Un)) (i : ℤ) (m : ℤ) 3 +
          swmhdSlopeY θ dx dy (swmhdPrimGrid (extrapolateGrid2D Un)) (i : ℤ) (m : ℤ) 4 = 0) ∧
    (∀ i m,
      let W := swmhdPrimGrid (extrapolateGrid2D U₀)
      (0 < swmhdReconE θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        0 < swmhdReconW θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        0 < swmhdReconN θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        0 < swmhdReconS θ dx dy W (i : ℤ) (m : ℤ) 0) ∧
      (∀ x₀ c,
        (∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
          (swmhdNonconsQ (swmhdOfPrim (linearCellRecon1D x₀ (W (i : ℤ) (m : ℤ))
            (swmhdSlopeX θ dx dy W (i : ℤ) (m : ℤ)) x)) *ᵥ
            deriv (fun ξ ↦ swmhdOfPrim (linearCellRecon1D x₀ (W (i : ℤ) (m : ℤ))
              (swmhdSlopeX θ dx dy W (i : ℤ) (m : ℤ)) ξ)) x) c) =
          swmhdCellNonconsX dx (W (i : ℤ) (m : ℤ))
            (swmhdSlopeX θ dx dy W (i : ℤ) (m : ℤ)) c) ∧
      (∀ c,
        (∫ s in (0 : ℝ)..1,
          (swmhdNonconsQ (swmhdOfPrim (linearPath (swmhdReconE θ dx dy W (i : ℤ) (m : ℤ))
            (swmhdReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ)) s)) *ᵥ
            (swmhdReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ) -
              swmhdReconE θ dx dy W (i : ℤ) (m : ℤ))) c) =
          swmhdPathNonconsX (swmhdReconE θ dx dy W (i : ℤ) (m : ℤ))
            (swmhdReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ)) c) ∧
      swmhdSpeedXMinus g (swmhdReconE θ dx dy W (i : ℤ) (m : ℤ))
        (swmhdReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ)) <
        swmhdSpeedXPlus g (swmhdReconE θ dx dy W (i : ℤ) (m : ℤ))
          (swmhdReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ))) := by
  intro U₀ θ
  have hdiv : ∀ i m, U₀ i m 5 + U₀ i m 6 = 0 := fun i m ↦
    (swRotorInitCons_props (xC i) (yC m)).2.2.2.2.2.2.2
  have hh_ext : ∀ j k, 0 < extrapolateGrid2D U₀ j k 0 := fun j k ↦ by
    have hb := (swRotorInitCons_props (xC (clampFin Nx j)) (yC (clampFin Ny k))).1.1
    rw [extrapolateGrid2D_def]; dsimp only [U₀]; linarith
  refine ⟨fun n i m ↦ swmhd_extrap_iterate_shuOsherRK3Step_divFree g θ dx dy Δt hdiv n i m,
    fun i m ↦ ?_⟩
  have hgq := swmhd_gridRecon_pos_quad_and_flux hg hdx hdy hh_ext (i : ℤ) (m : ℤ)
  exact ⟨hgq.1, hgq.2.1, hgq.2.2.1, hgq.2.2.2.2.2.1⟩

/-- Initial reconstruction state $(h, u, v, ha, hb, A, B)$ for the shallow water MHD explosion
benchmark, derived from $(h, u, v, a, b) = (1, 0, 0, 1/10, 0)$ inside $\sqrt{x^2 + y^2} < 3/10$
and $(1/10, 0, 0, 1, 0)$ otherwise. -/
def swExplosionInitPrim (x y : ℝ) : Fin 7 → ℝ :=
  if Real.sqrt (x ^ 2 + y ^ 2) < 3 / 10 then ![1, 0, 0, 1 * (1 / 10), 0, 0, 0]
  else ![1 / 10, 0, 0, (1 / 10) * 1, 0, 0, 0]
lemma swExplosionInitPrim_def (x y : ℝ) :
    swExplosionInitPrim x y =
      if Real.sqrt (x ^ 2 + y ^ 2) < 3 / 10 then ![1, 0, 0, 1 * (1 / 10), 0, 0, 0]
      else ![1 / 10, 0, 0, (1 / 10) * 1, 0, 0, 0] := rfl
/-- Initial conservative state $(h, hu, hv, ha, hb, A, B)$ for the SWMHD explosion benchmark. -/
def swExplosionInitCons (x y : ℝ) : Fin 7 → ℝ :=
  swmhdOfPrim (swExplosionInitPrim x y)
lemma swExplosionInitCons_def (x y : ℝ) :
    swExplosionInitCons x y = swmhdOfPrim (swExplosionInitPrim x y) := rfl

/-- Exact global invariant identity for the SWMHD explosion initial condition: despite the
$10\times$ jumps in both water depth $h$ ($1$ vs $1/10$) and reduced magnetic component $a$
($1/10$ vs $1$) across $\sqrt{x^2 + y^2} = 3/10$, the conservative magnetic components $h a = 1/10$
and $h b = 0$ are globally constant everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem swExplosion_ha_hb_const (x y : ℝ) :
    swExplosionInitCons x y 3 = 1 / 10 ∧ swExplosionInitCons x y 4 = 0 := by
  rw [swExplosionInitCons_def, swmhdOfPrim_three, swmhdOfPrim_four, swExplosionInitPrim_def]
  split_ifs <;> norm_num

/-- Depth bounds $1/10 \le h \le 1$, jump in $h$ and reduced field $a$ across $\sqrt{x^2 + y^2} =
3/10$, and $A + B = 0$ for the SWMHD explosion initial condition. -/
theorem swExplosionInitCons_props (x y : ℝ) :
    (1 / 10 ≤ swExplosionInitCons x y 0 ∧ swExplosionInitCons x y 0 ≤ 1) ∧
    swExplosionInitCons 0 0 0 = 1 ∧ swExplosionInitCons 1 0 0 = 1 / 10 ∧
    swmhdMagA (swExplosionInitCons 0 0) = 1 / 10 ∧
    swmhdMagA (swExplosionInitCons 1 0) = 1 ∧
    swExplosionInitCons x y 5 + swExplosionInitCons x y 6 = 0 := by
  have hh : 1 / 10 ≤ swExplosionInitCons x y 0 ∧ swExplosionInitCons x y 0 ≤ 1 := by
    rw [swExplosionInitCons_def, swmhdOfPrim_zero, swExplosionInitPrim_def]
    split_ifs <;> norm_num
  have h00 : Real.sqrt ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) < 3 / 10 := by norm_num
  have h10 : ¬ Real.sqrt ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) < 3 / 10 := by
    rw [show (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 by norm_num, Real.sqrt_one]; norm_num
  have hh0 : swExplosionInitCons 0 0 0 = 1 := by
    rw [swExplosionInitCons_def, swmhdOfPrim_zero, swExplosionInitPrim_def, ite_eq_left h00]
    rfl
  have hh1 : swExplosionInitCons 1 0 0 = 1 / 10 := by
    rw [swExplosionInitCons_def, swmhdOfPrim_zero, swExplosionInitPrim_def, ite_eq_right h10]
    rfl
  have ha0 : swmhdMagA (swExplosionInitCons 0 0) = 1 / 10 := by
    rw [swmhdMagA_def, swExplosionInitCons_def, swmhdOfPrim_three, swmhdOfPrim_zero,
      swExplosionInitPrim_def, ite_eq_left h00]
    norm_num
  have ha1 : swmhdMagA (swExplosionInitCons 1 0) = 1 := by
    rw [swmhdMagA_def, swExplosionInitCons_def, swmhdOfPrim_three, swmhdOfPrim_zero,
      swExplosionInitPrim_def, ite_eq_right h10]
    norm_num
  have hdiv : swExplosionInitCons x y 5 + swExplosionInitCons x y 6 = 0 := by
    rw [swExplosionInitCons_def, swmhdOfPrim_five, swmhdOfPrim_six, swExplosionInitPrim_def]
    split_ifs <;> norm_num
  exact ⟨hh, hh0, hh1, ha0, ha1, hdiv⟩

private lemma swmhd_recon_zero_ge_of_ge {ιx ιy : Type*} [AddGroup ιx] [One ιx]
    [AddGroup ιy] [One ιy] {dx dy c : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {W : ιx → ιy → Fin 7 → ℝ} (hc : ∀ a b, c ≤ W a b 0) (j : ιx) (k : ιy) :
    let θ : ℝ := 13 / 10
    c ≤ swmhdReconE θ dx dy W j k 0 ∧ c ≤ swmhdReconW θ dx dy W j k 0 ∧
      c ≤ swmhdReconN θ dx dy W j k 0 ∧ c ≤ swmhdReconS θ dx dy W j k 0 := by
  have hθ0 : (0 : ℝ) ≤ 13 / 10 := by norm_num
  have hθ2 : (13 / 10 : ℝ) ≤ 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [swmhdReconE_apply, swmhdSlopeX_zero]
    exact (le_min (hc (j - 1) k) (le_min (hc j k) (hc (j + 1) k))).trans
      (genMinmod_right_mem_Icc hθ0 hθ2 hdx _ _ _).1
  · rw [swmhdReconW_apply, swmhdSlopeX_zero]
    exact (le_min (hc (j - 1) k) (le_min (hc j k) (hc (j + 1) k))).trans
      (genMinmod_left_mem_Icc hθ0 hθ2 hdx _ _ _).1
  · rw [swmhdReconN_apply, swmhdSlopeY_zero]
    exact (le_min (hc j (k - 1)) (le_min (hc j k) (hc j (k + 1)))).trans
      (genMinmod_right_mem_Icc hθ0 hθ2 hdy _ _ _).1
  · rw [swmhdReconS_apply, swmhdSlopeY_zero]
    exact (le_min (hc j (k - 1)) (le_min (hc j k) (hc j (k + 1)))).trans
      (genMinmod_left_mem_Icc hθ0 hθ2 hdy _ _ _).1

/-- Finite-mesh zero-order extrapolated verification for the SWMHD explosion benchmark at
$\theta = 13 / 10$ for any $g > 0$: discrete local divergence-freeness across all SSP-RK3 steps,
positive reconstructed water depths bounded below by $1 / 10$, exact logarithmic quadrature
identities, and `s^- < s^+`. -/
theorem swExplosion_extrap_divFree_and_pos {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (xC : Fin Nx → ℝ) (yC : Fin Ny → ℝ) {g dx dy : ℝ} (Δt : ℝ)
    (hg : 0 < g) (hdx : 0 < dx) (hdy : 0 < dy) :
    let U₀ : Fin Nx → Fin Ny → Fin 7 → ℝ := fun i m ↦ swExplosionInitCons (xC i) (yC m)
    let θ : ℝ := 13 / 10
    (∀ n i m,
      let Un := (shuOsherRK3Step (swmhdPCCURHSExtrap Nx Ny g θ dx dy) Δt)^[n] U₀
      Un i m 5 + Un i m 6 = 0 ∧
        swmhdSlopeX θ dx dy (swmhdPrimGrid (extrapolateGrid2D Un)) (i : ℤ) (m : ℤ) 3 +
          swmhdSlopeY θ dx dy (swmhdPrimGrid (extrapolateGrid2D Un)) (i : ℤ) (m : ℤ) 4 = 0) ∧
    (∀ i m,
      let W := swmhdPrimGrid (extrapolateGrid2D U₀)
      (1 / 10 ≤ swmhdReconE θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        1 / 10 ≤ swmhdReconW θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        1 / 10 ≤ swmhdReconN θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        1 / 10 ≤ swmhdReconS θ dx dy W (i : ℤ) (m : ℤ) 0) ∧
      (0 < swmhdReconE θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        0 < swmhdReconW θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        0 < swmhdReconN θ dx dy W (i : ℤ) (m : ℤ) 0 ∧
        0 < swmhdReconS θ dx dy W (i : ℤ) (m : ℤ) 0) ∧
      (∀ x₀ c,
        (∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
          (swmhdNonconsQ (swmhdOfPrim (linearCellRecon1D x₀ (W (i : ℤ) (m : ℤ))
            (swmhdSlopeX θ dx dy W (i : ℤ) (m : ℤ)) x)) *ᵥ
            deriv (fun ξ ↦ swmhdOfPrim (linearCellRecon1D x₀ (W (i : ℤ) (m : ℤ))
              (swmhdSlopeX θ dx dy W (i : ℤ) (m : ℤ)) ξ)) x) c) =
          swmhdCellNonconsX dx (W (i : ℤ) (m : ℤ))
            (swmhdSlopeX θ dx dy W (i : ℤ) (m : ℤ)) c) ∧
      (∀ c,
        (∫ s in (0 : ℝ)..1,
          (swmhdNonconsQ (swmhdOfPrim (linearPath (swmhdReconE θ dx dy W (i : ℤ) (m : ℤ))
            (swmhdReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ)) s)) *ᵥ
            (swmhdReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ) -
              swmhdReconE θ dx dy W (i : ℤ) (m : ℤ))) c) =
          swmhdPathNonconsX (swmhdReconE θ dx dy W (i : ℤ) (m : ℤ))
            (swmhdReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ)) c) ∧
      swmhdSpeedXMinus g (swmhdReconE θ dx dy W (i : ℤ) (m : ℤ))
        (swmhdReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ)) <
        swmhdSpeedXPlus g (swmhdReconE θ dx dy W (i : ℤ) (m : ℤ))
          (swmhdReconW θ dx dy W ((i : ℤ) + 1) (m : ℤ))) := by
  intro U₀ θ
  have hdiv : ∀ i m, U₀ i m 5 + U₀ i m 6 = 0 := fun i m ↦
    (swExplosionInitCons_props (xC i) (yC m)).2.2.2.2.2
  have hh_lo : ∀ j k, 1 / 10 ≤ swmhdPrimGrid (extrapolateGrid2D U₀) j k 0 := fun j k ↦ by
    rw [swmhdPrimGrid_apply, swmhdToPrim_zero, extrapolateGrid2D_def]
    exact (swExplosionInitCons_props _ _).1.1
  have hh_ext : ∀ j k, 0 < extrapolateGrid2D U₀ j k 0 := fun j k ↦ by
    have h := hh_lo j k; rw [swmhdPrimGrid_apply, swmhdToPrim_zero] at h; linarith
  refine ⟨fun n i m ↦ swmhd_extrap_iterate_shuOsherRK3Step_divFree g θ dx dy Δt hdiv n i m,
    fun i m ↦ ?_⟩
  have hgq := swmhd_gridRecon_pos_quad_and_flux hg hdx hdy hh_ext (i : ℤ) (m : ℤ)
  exact ⟨swmhd_recon_zero_ge_of_ge hdx hdy hh_lo (i : ℤ) (m : ℤ),
    hgq.1, hgq.2.1, hgq.2.2.1, hgq.2.2.2.2.2.1⟩

end SWMHDBenchmarks

end Papers.arxiv_2212_02682

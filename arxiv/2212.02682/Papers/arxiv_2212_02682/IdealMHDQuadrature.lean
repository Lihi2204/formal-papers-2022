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

public import Papers.arxiv_2212_02682.IdealMHDReconstruction

/-!
# Exact Nonconservative Quadratures for Augmented Ideal MHD

Formalization of the exact cell-interior and interface linear-path quadratures
for the Godunov–Powell nonconservative products in 2D augmented ideal MHD from Chertock, Kurganov,
Redle, and Wu (`arXiv:2212.02682v1`) under standard Lean axioms.

## Main declarations

- `idealMHDCellNonconsX`, `idealMHDCellNonconsY`, `idealMHDPathNonconsX`, `idealMHDPathNonconsY`.
- `idealMHD_intervalIntegral_cellNonconsX`, `idealMHD_intervalIntegral_cellNonconsY`,
  `idealMHD_intervalIntegral_pathNonconsX`, `idealMHD_intervalIntegral_pathNonconsY`,
  `idealMHD_intervalIntegral_pathNonconsX_deriv`, `idealMHD_intervalIntegral_pathNonconsY_deriv`.

## Source correspondence

- `main.tex` lines 593–666 (`arXiv:2212.02682v1`): `\label{sec223}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open NumericalAnalysis.FiniteVolume
open scoped Matrix

section NonconservativeDiscretization

/-- Closed-form cell $x$-nonconservative vector $\bm Q_{j,k}$ obtained by integrating
$Q(\bm U(\widetilde{\bm W}(x, y_k))) \partial_x \bm U(\widetilde{\bm W}(x, y_k))$ across a cell of
width `dx` with cell-center primitive state `W` and $x$-slope `Wx`. -/
def idealMHDCellNonconsX (dx : ℝ) (W Wx : Fin 10 → ℝ) : Fin 10 → ℝ
  | 1 => -W 4 * Wx 4 * dx | 2 => -W 5 * Wx 4 * dx | 3 => -W 6 * Wx 4 * dx
  | 4 => -W 1 * Wx 4 * dx | 5 => -W 2 * Wx 4 * dx | 6 => -W 3 * Wx 4 * dx
  | 7 => -(W 1 * W 4 + W 2 * W 5 + W 3 * W 6 +
      dx ^ 2 / 12 * (Wx 1 * Wx 4 + Wx 2 * Wx 5 + Wx 3 * Wx 6)) * Wx 4 * dx
  | _ => 0

lemma idealMHDCellNonconsX_def (dx : ℝ) (W Wx : Fin 10 → ℝ) :
    idealMHDCellNonconsX dx W Wx = fun i ↦ match i with
      | 1 => -W 4 * Wx 4 * dx | 2 => -W 5 * Wx 4 * dx | 3 => -W 6 * Wx 4 * dx
      | 4 => -W 1 * Wx 4 * dx | 5 => -W 2 * Wx 4 * dx | 6 => -W 3 * Wx 4 * dx
      | 7 => -(W 1 * W 4 + W 2 * W 5 + W 3 * W 6 +
          dx ^ 2 / 12 * (Wx 1 * Wx 4 + Wx 2 * Wx 5 + Wx 3 * Wx 6)) * Wx 4 * dx
      | _ => 0 := rfl

@[simp, grind =] lemma idealMHDCellNonconsX_eight (dx : ℝ) (W Wx : Fin 10 → ℝ) :
    idealMHDCellNonconsX dx W Wx 8 = 0 := rfl
@[simp, grind =] lemma idealMHDCellNonconsX_nine (dx : ℝ) (W Wx : Fin 10 → ℝ) :
    idealMHDCellNonconsX dx W Wx 9 = 0 := rfl

/-- Closed-form cell $y$-nonconservative vector $\bm R_{j,k}$ obtained by integrating
$R(\bm U(\widetilde{\bm W}(x_j, y))) \partial_y \bm U(\widetilde{\bm W}(x_j, y))$ across a cell of
height `dy` with cell-center primitive state `W` and $y$-slope `Wy`. -/
def idealMHDCellNonconsY (dy : ℝ) (W Wy : Fin 10 → ℝ) : Fin 10 → ℝ
  | 1 => -W 4 * Wy 5 * dy | 2 => -W 5 * Wy 5 * dy | 3 => -W 6 * Wy 5 * dy
  | 4 => -W 1 * Wy 5 * dy | 5 => -W 2 * Wy 5 * dy | 6 => -W 3 * Wy 5 * dy
  | 7 => -(W 1 * W 4 + W 2 * W 5 + W 3 * W 6 +
      dy ^ 2 / 12 * (Wy 1 * Wy 4 + Wy 2 * Wy 5 + Wy 3 * Wy 6)) * Wy 5 * dy
  | _ => 0

lemma idealMHDCellNonconsY_def (dy : ℝ) (W Wy : Fin 10 → ℝ) :
    idealMHDCellNonconsY dy W Wy = fun i ↦ match i with
      | 1 => -W 4 * Wy 5 * dy | 2 => -W 5 * Wy 5 * dy | 3 => -W 6 * Wy 5 * dy
      | 4 => -W 1 * Wy 5 * dy | 5 => -W 2 * Wy 5 * dy | 6 => -W 3 * Wy 5 * dy
      | 7 => -(W 1 * W 4 + W 2 * W 5 + W 3 * W 6 +
          dy ^ 2 / 12 * (Wy 1 * Wy 4 + Wy 2 * Wy 5 + Wy 3 * Wy 6)) * Wy 5 * dy
      | _ => 0 := rfl

@[simp, grind =] lemma idealMHDCellNonconsY_eight (dy : ℝ) (W Wy : Fin 10 → ℝ) :
    idealMHDCellNonconsY dy W Wy 8 = 0 := rfl
@[simp, grind =] lemma idealMHDCellNonconsY_nine (dy : ℝ) (W Wy : Fin 10 → ℝ) :
    idealMHDCellNonconsY dy W Wy 9 = 0 := rfl

/-- Closed-form interface path $x$-nonconservative vector $\bm Q_{\bm\Psi, j+1/2, k}$ along the
linear primitive segment path connecting `WE` ($\bm W^{\mathrm{E}}_{j,k}$) to `WW`
($\bm W^{\mathrm{W}}_{j+1,k}$). -/
def idealMHDPathNonconsX (WE WW : Fin 10 → ℝ) : Fin 10 → ℝ
  | 1 => -(1 / 2) * (WE 4 + WW 4) * (WW 4 - WE 4)
  | 2 => -(1 / 2) * (WE 5 + WW 5) * (WW 4 - WE 4)
  | 3 => -(1 / 2) * (WE 6 + WW 6) * (WW 4 - WE 4)
  | 4 => -(1 / 2) * (WE 1 + WW 1) * (WW 4 - WE 4)
  | 5 => -(1 / 2) * (WE 2 + WW 2) * (WW 4 - WE 4)
  | 6 => -(1 / 2) * (WE 3 + WW 3) * (WW 4 - WE 4)
  | 7 => -(1 / 6) * (2 * (WE 1 * WE 4 + WE 2 * WE 5 + WE 3 * WE 6) +
      (WE 1 * WW 4 + WE 2 * WW 5 + WE 3 * WW 6) +
      (WW 1 * WE 4 + WW 2 * WE 5 + WW 3 * WE 6) +
      2 * (WW 1 * WW 4 + WW 2 * WW 5 + WW 3 * WW 6)) * (WW 4 - WE 4)
  | _ => 0

lemma idealMHDPathNonconsX_def (WE WW : Fin 10 → ℝ) :
    idealMHDPathNonconsX WE WW = fun i ↦ match i with
      | 1 => -(1 / 2) * (WE 4 + WW 4) * (WW 4 - WE 4)
      | 2 => -(1 / 2) * (WE 5 + WW 5) * (WW 4 - WE 4)
      | 3 => -(1 / 2) * (WE 6 + WW 6) * (WW 4 - WE 4)
      | 4 => -(1 / 2) * (WE 1 + WW 1) * (WW 4 - WE 4)
      | 5 => -(1 / 2) * (WE 2 + WW 2) * (WW 4 - WE 4)
      | 6 => -(1 / 2) * (WE 3 + WW 3) * (WW 4 - WE 4)
      | 7 => -(1 / 6) * (2 * (WE 1 * WE 4 + WE 2 * WE 5 + WE 3 * WE 6) +
          (WE 1 * WW 4 + WE 2 * WW 5 + WE 3 * WW 6) +
          (WW 1 * WE 4 + WW 2 * WE 5 + WW 3 * WE 6) +
          2 * (WW 1 * WW 4 + WW 2 * WW 5 + WW 3 * WW 6)) * (WW 4 - WE 4)
      | _ => 0 := rfl

@[simp, grind =] lemma idealMHDPathNonconsX_eight (WE WW : Fin 10 → ℝ) :
    idealMHDPathNonconsX WE WW 8 = 0 := rfl
@[simp, grind =] lemma idealMHDPathNonconsX_nine (WE WW : Fin 10 → ℝ) :
    idealMHDPathNonconsX WE WW 9 = 0 := rfl

/-- Closed-form interface path $y$-nonconservative vector $\bm R_{\bm\Psi, j, k+1/2}$ along the
linear primitive segment path connecting `WN` ($\bm W^{\mathrm{N}}_{j,k}$) to `WS`
($\bm W^{\mathrm{S}}_{j,k+1}$). -/
def idealMHDPathNonconsY (WN WS : Fin 10 → ℝ) : Fin 10 → ℝ
  | 1 => -(1 / 2) * (WN 4 + WS 4) * (WS 5 - WN 5)
  | 2 => -(1 / 2) * (WN 5 + WS 5) * (WS 5 - WN 5)
  | 3 => -(1 / 2) * (WN 6 + WS 6) * (WS 5 - WN 5)
  | 4 => -(1 / 2) * (WN 1 + WS 1) * (WS 5 - WN 5)
  | 5 => -(1 / 2) * (WN 2 + WS 2) * (WS 5 - WN 5)
  | 6 => -(1 / 2) * (WN 3 + WS 3) * (WS 5 - WN 5)
  | 7 => -(1 / 6) * (2 * (WN 1 * WN 4 + WN 2 * WN 5 + WN 3 * WN 6) +
      (WN 1 * WS 4 + WN 2 * WS 5 + WN 3 * WS 6) +
      (WS 1 * WN 4 + WS 2 * WN 5 + WS 3 * WN 6) +
      2 * (WS 1 * WS 4 + WS 2 * WS 5 + WS 3 * WS 6)) * (WS 5 - WN 5)
  | _ => 0

lemma idealMHDPathNonconsY_def (WN WS : Fin 10 → ℝ) :
    idealMHDPathNonconsY WN WS = fun i ↦ match i with
      | 1 => -(1 / 2) * (WN 4 + WS 4) * (WS 5 - WN 5)
      | 2 => -(1 / 2) * (WN 5 + WS 5) * (WS 5 - WN 5)
      | 3 => -(1 / 2) * (WN 6 + WS 6) * (WS 5 - WN 5)
      | 4 => -(1 / 2) * (WN 1 + WS 1) * (WS 5 - WN 5)
      | 5 => -(1 / 2) * (WN 2 + WS 2) * (WS 5 - WN 5)
      | 6 => -(1 / 2) * (WN 3 + WS 3) * (WS 5 - WN 5)
      | 7 => -(1 / 6) * (2 * (WN 1 * WN 4 + WN 2 * WN 5 + WN 3 * WN 6) +
          (WN 1 * WS 4 + WN 2 * WS 5 + WN 3 * WS 6) +
          (WS 1 * WN 4 + WS 2 * WN 5 + WS 3 * WN 6) +
          2 * (WS 1 * WS 4 + WS 2 * WS 5 + WS 3 * WS 6)) * (WS 5 - WN 5)
      | _ => 0 := rfl

@[simp, grind =] lemma idealMHDPathNonconsY_eight (WN WS : Fin 10 → ℝ) :
    idealMHDPathNonconsY WN WS 8 = 0 := rfl
@[simp, grind =] lemma idealMHDPathNonconsY_nine (WN WS : Fin 10 → ℝ) :
    idealMHDPathNonconsY WN WS 9 = 0 := rfl

private lemma idealMHD_deriv_ofPrim_comp {γ x : ℝ} {g : ℝ → Fin 10 → ℝ} {g' : Fin 10 → ℝ}
    (hg : HasDerivAt g g' x) :
    (deriv (fun ξ ↦ idealMHDOfPrim γ (g ξ)) x) 4 = g' 4 ∧
      (deriv (fun ξ ↦ idealMHDOfPrim γ (g ξ)) x) 5 = g' 5 := by
  have hc : ∀ m : Fin 10, DifferentiableAt ℝ (fun ξ ↦ g ξ m) x := fun m ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) m).differentiableAt.comp
      x hg.differentiableAt
  have hdiff : DifferentiableAt ℝ (fun ξ ↦ idealMHDOfPrim γ (g ξ)) x := by
    rw [differentiableAt_pi]; intro j; fin_cases j
    · exact hc 0
    · exact (hc 0).mul (hc 1)
    · exact (hc 0).mul (hc 2)
    · exact (hc 0).mul (hc 3)
    · exact hc 4
    · exact hc 5
    · exact hc 6
    · change DifferentiableAt ℝ (fun ξ ↦ idealMHDOfPrim γ (g ξ) 7) x
      have hfn : (fun ξ ↦ idealMHDOfPrim γ (g ξ) 7) = fun ξ ↦
          g ξ 7 / (γ - 1) + (1 / 2) * g ξ 0 * (g ξ 1 ^ 2 + g ξ 2 ^ 2 + g ξ 3 ^ 2) +
            (1 / 2) * (g ξ 4 ^ 2 + g ξ 5 ^ 2 + g ξ 6 ^ 2) := by
        ext ξ; rw [idealMHDOfPrim_seven, idealMHDEnergy_def]
      rw [hfn]
      exact (((hc 7).div_const _).add (((hc 0).const_mul _).mul
        ((((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)))).add
        (((((hc 4).pow 2).add ((hc 5).pow 2)).add ((hc 6).pow 2)).const_mul _)
    · exact hc 8
    · exact hc 9
  have hproj : ∀ k : Fin 10, (deriv (fun ξ ↦ idealMHDOfPrim γ (g ξ)) x) k =
      deriv (fun ξ ↦ idealMHDOfPrim γ (g ξ) k) x := fun k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ)
      k).hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv.symm
  exact ⟨(hproj 4).trans ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ)
      4).hasFDerivAt.comp_hasDerivAt x hg).deriv,
    (hproj 5).trans ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ)
      5).hasFDerivAt.comp_hasDerivAt x hg).deriv⟩

private def idealMHDNonconsPrimRow (W : Fin 10 → ℝ) (v : ℝ) : Fin 10 → ℝ
  | 1 => -(W 4 * v) | 2 => -(W 5 * v) | 3 => -(W 6 * v)
  | 4 => -(W 1 * v) | 5 => -(W 2 * v) | 6 => -(W 3 * v)
  | 7 => -((W 1 * W 4 + W 2 * W 5 + W 3 * W 6) * v) | _ => 0

private lemma idealMHD_nonconsRow_ofPrim (γ : ℝ) {W : Fin 10 → ℝ} (hρ : W 0 ≠ 0)
    (v : ℝ) (i : Fin 10) :
    (match i with
      | 1 => -idealMHDOfPrim γ W 4 | 2 => -idealMHDOfPrim γ W 5 | 3 => -idealMHDOfPrim γ W 6
      | 4 => -(idealMHDOfPrim γ W 1 / idealMHDOfPrim γ W 0)
      | 5 => -(idealMHDOfPrim γ W 2 / idealMHDOfPrim γ W 0)
      | 6 => -(idealMHDOfPrim γ W 3 / idealMHDOfPrim γ W 0)
      | 7 => -(idealMHDOfPrim γ W 1 / idealMHDOfPrim γ W 0 * idealMHDOfPrim γ W 4 +
          idealMHDOfPrim γ W 2 / idealMHDOfPrim γ W 0 * idealMHDOfPrim γ W 5 +
          idealMHDOfPrim γ W 3 / idealMHDOfPrim γ W 0 * idealMHDOfPrim γ W 6)
      | _ => 0) * v = idealMHDNonconsPrimRow W v i := by
  fin_cases i <;> simp [idealMHDNonconsPrimRow, hρ, neg_mul]; ring

private lemma idealMHD_linearCellRecon1D_pos {x₀ dx h hx : ℝ}
    (hw : 0 < reconWest dx h hx) (he : 0 < reconEast dx h hx)
    {x : ℝ} (hx_mem : x ∈ Set.uIcc (x₀ - dx / 2) (x₀ + dx / 2)) :
    0 < linearCellRecon1D x₀ h hx x := by
  rw [reconWest_def, smul_eq_mul] at hw; rw [reconEast_def, smul_eq_mul] at he
  rw [linearCellRecon1D_def, smul_eq_mul]
  rcases Set.mem_uIcc.mp hx_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases le_total 0 hx with hhx | hhx <;> nlinarith

private lemma idealMHD_linearPath_pos {hL hR : ℝ} (hL_pos : 0 < hL) (hR_pos : 0 < hR)
    {s : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) 1) : 0 < linearPath hL hR s := by
  have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
  rw [linearPath_def, smul_eq_mul, show hL + s * (hR - hL) = (1 - s) * hL + s * hR by ring]
  rcases hs_Icc.1.eq_or_lt with rfl | hs0
  · linarith
  · linarith [mul_nonneg (by linarith [hs_Icc.2] : 0 ≤ 1 - s) hL_pos.le, mul_pos hs0 hR_pos]

private lemma idealMHD_cellQuad_finCases (x₀ dx v : ℝ) (W Wx : Fin 10 → ℝ) (i : Fin 10) :
    (∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
        idealMHDNonconsPrimRow (linearCellRecon1D x₀ W Wx x) v i) =
      match i with
      | 1 => -W 4 * v * dx | 2 => -W 5 * v * dx | 3 => -W 6 * v * dx
      | 4 => -W 1 * v * dx | 5 => -W 2 * v * dx | 6 => -W 3 * v * dx
      | 7 => -(W 1 * W 4 + W 2 * W 5 + W 3 * W 6 +
          dx ^ 2 / 12 * (Wx 1 * Wx 4 + Wx 2 * Wx 5 + Wx 3 * Wx 6)) * v * dx
      | _ => 0 := by
  have h1 : ∀ j : Fin 10, (∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
      -(linearCellRecon1D x₀ W Wx x j * v)) = -W j * v * dx := fun j ↦ by
    simp_rw [show ∀ x, linearCellRecon1D x₀ W Wx x j = linearCellRecon1D x₀ (W j) (Wx j) x from
      fun _ ↦ by simp [linearCellRecon1D_def]]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const,
      intervalIntegral_linearCellRecon1D]; ring
  fin_cases i
  · simp [idealMHDNonconsPrimRow]
  · exact h1 4
  · exact h1 5
  · exact h1 6
  · exact h1 1
  · exact h1 2
  · exact h1 3
  · let u3 : Fin 3 → ℝ := fun | 0 => W 1 | 1 => W 2 | 2 => W 3
    let ux3 : Fin 3 → ℝ := fun | 0 => Wx 1 | 1 => Wx 2 | 2 => Wx 3
    let b3 : Fin 3 → ℝ := fun | 0 => W 4 | 1 => W 5 | 2 => W 6
    let bx3 : Fin 3 → ℝ := fun | 0 => Wx 4 | 1 => Wx 5 | 2 => Wx 6
    have hdot : ∀ x, idealMHDNonconsPrimRow (linearCellRecon1D x₀ W Wx x) v 7 =
        -((∑ m : Fin 3, linearCellRecon1D x₀ (u3 m) (ux3 m) x *
          linearCellRecon1D x₀ (b3 m) (bx3 m) x) * v) := fun x ↦ by
      simp [idealMHDNonconsPrimRow, linearCellRecon1D_def, Fin.sum_univ_three, u3, ux3, b3, bx3]
    change (∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
        idealMHDNonconsPrimRow (linearCellRecon1D x₀ W Wx x) v 7) = _
    rw [intervalIntegral.integral_congr fun x _ ↦ hdot x, intervalIntegral.integral_neg,
      intervalIntegral.integral_mul_const, intervalIntegral_dot_linearCellRecon1D]
    simp only [Fin.sum_univ_three]; change _ = -(W 1 * W 4 + W 2 * W 5 + W 3 * W 6 +
      dx ^ 2 / 12 * (Wx 1 * Wx 4 + Wx 2 * Wx 5 + Wx 3 * Wx 6)) * v * dx
    dsimp only [u3, ux3, b3, bx3]; ring
  · simp [idealMHDNonconsPrimRow]
  · simp [idealMHDNonconsPrimRow]

private lemma idealMHD_pathQuad_finCases (v : ℝ) (WL WR : Fin 10 → ℝ) (i : Fin 10) :
    (∫ s in (0 : ℝ)..1, idealMHDNonconsPrimRow (linearPath WL WR s) v i) =
      match i with
      | 1 => -(1 / 2) * (WL 4 + WR 4) * v | 2 => -(1 / 2) * (WL 5 + WR 5) * v
      | 3 => -(1 / 2) * (WL 6 + WR 6) * v | 4 => -(1 / 2) * (WL 1 + WR 1) * v
      | 5 => -(1 / 2) * (WL 2 + WR 2) * v | 6 => -(1 / 2) * (WL 3 + WR 3) * v
      | 7 => -(1 / 6) * (2 * (WL 1 * WL 4 + WL 2 * WL 5 + WL 3 * WL 6) +
          (WL 1 * WR 4 + WL 2 * WR 5 + WL 3 * WR 6) +
          (WR 1 * WL 4 + WR 2 * WL 5 + WR 3 * WL 6) +
          2 * (WR 1 * WR 4 + WR 2 * WR 5 + WR 3 * WR 6)) * v
      | _ => 0 := by
  have h1 : ∀ j : Fin 10, (∫ s in (0 : ℝ)..1, -(linearPath WL WR s j * v)) =
      -(1 / 2) * (WL j + WR j) * v := fun j ↦ by
    simp_rw [show ∀ s, linearPath WL WR s j = linearPath (WL j) (WR j) s from
      fun _ ↦ by simp [linearPath_def]]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const,
      intervalIntegral_linearPath]; ring
  fin_cases i
  · simp [idealMHDNonconsPrimRow]
  · exact h1 4
  · exact h1 5
  · exact h1 6
  · exact h1 1
  · exact h1 2
  · exact h1 3
  · let uL3 : Fin 3 → ℝ := fun | 0 => WL 1 | 1 => WL 2 | 2 => WL 3
    let uR3 : Fin 3 → ℝ := fun | 0 => WR 1 | 1 => WR 2 | 2 => WR 3
    let bL3 : Fin 3 → ℝ := fun | 0 => WL 4 | 1 => WL 5 | 2 => WL 6
    let bR3 : Fin 3 → ℝ := fun | 0 => WR 4 | 1 => WR 5 | 2 => WR 6
    have hdot : ∀ s, idealMHDNonconsPrimRow (linearPath WL WR s) v 7 =
        -((∑ m : Fin 3, linearPath (uL3 m) (uR3 m) s *
          linearPath (bL3 m) (bR3 m) s) * v) := fun s ↦ by
      simp [idealMHDNonconsPrimRow, linearPath_def, Fin.sum_univ_three, uL3, uR3, bL3, bR3]
    change (∫ s in (0 : ℝ)..1, idealMHDNonconsPrimRow (linearPath WL WR s) v 7) = _
    rw [intervalIntegral.integral_congr fun s _ ↦ hdot s, intervalIntegral.integral_neg,
      intervalIntegral.integral_mul_const, intervalIntegral_dot_linearPath]
    simp only [Fin.sum_univ_three]; change _ = -(1 / 6) *
      (2 * (WL 1 * WL 4 + WL 2 * WL 5 + WL 3 * WL 6) +
        (WL 1 * WR 4 + WL 2 * WR 5 + WL 3 * WR 6) +
        (WR 1 * WL 4 + WR 2 * WL 5 + WR 3 * WL 6) +
        2 * (WR 1 * WR 4 + WR 2 * WR 5 + WR 3 * WR 6)) * v
    dsimp only [uL3, uR3, bL3, bR3]; ring
  · simp [idealMHDNonconsPrimRow]
  · simp [idealMHDNonconsPrimRow]

/-- Exact cell quadrature for the $x$-directional nonconservative product: whenever the West and
East reconstructed densities of `(W, Wx)` are strictly positive, integrating the $i$-th component
of $Q(\bm U(\widetilde{\bm W}(x))) \partial_x \bm U(\widetilde{\bm W}(x))$ over
$[x_0 - \Delta x / 2,\, x_0 + \Delta x / 2]$ yields `idealMHDCellNonconsX dx W Wx i`. -/
theorem idealMHD_intervalIntegral_cellNonconsX (γ x₀ dx : ℝ) {W Wx : Fin 10 → ℝ}
    (hw : 0 < reconWest dx (W 0) (Wx 0)) (he : 0 < reconEast dx (W 0) (Wx 0)) (i : Fin 10) :
    (∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
      (idealMHDNonconsQ (idealMHDOfPrim γ (linearCellRecon1D x₀ W Wx x)) *ᵥ
        deriv (fun ξ ↦ idealMHDOfPrim γ (linearCellRecon1D x₀ W Wx ξ)) x) i) =
      idealMHDCellNonconsX dx W Wx i := by
  have hcongr : ∀ x ∈ Set.uIcc (x₀ - dx / 2) (x₀ + dx / 2),
      (idealMHDNonconsQ (idealMHDOfPrim γ (linearCellRecon1D x₀ W Wx x)) *ᵥ
        deriv (fun ξ ↦ idealMHDOfPrim γ (linearCellRecon1D x₀ W Wx ξ)) x) i =
      idealMHDNonconsPrimRow (linearCellRecon1D x₀ W Wx x) (Wx 4) i := fun x hx ↦ by
    have hρ : linearCellRecon1D x₀ W Wx x 0 ≠ 0 := by
      simpa [linearCellRecon1D_def] using (idealMHD_linearCellRecon1D_pos hw he hx).ne'
    rw [idealMHDNonconsQ_mulVec_apply,
      (idealMHD_deriv_ofPrim_comp (hasDerivAt_linearCellRecon1D x₀ W Wx x)).1,
      idealMHDNonconsQ_apply, ite_eq_left rfl]
    exact idealMHD_nonconsRow_ofPrim γ hρ (Wx 4) i
  rw [intervalIntegral.integral_congr hcongr, idealMHD_cellQuad_finCases]; fin_cases i <;> rfl

/-- Exact cell quadrature for the $y$-directional nonconservative product: whenever the South and
North reconstructed densities of `(W, Wy)` are strictly positive, integrating the $i$-th component
of $R(\bm U(\widetilde{\bm W}(y))) \partial_y \bm U(\widetilde{\bm W}(y))$ over
$[y_0 - \Delta y / 2,\, y_0 + \Delta y / 2]$ yields `idealMHDCellNonconsY dy W Wy i`. -/
theorem idealMHD_intervalIntegral_cellNonconsY (γ y₀ dy : ℝ) {W Wy : Fin 10 → ℝ}
    (hs : 0 < reconSouth dy (W 0) (Wy 0)) (hn : 0 < reconNorth dy (W 0) (Wy 0)) (i : Fin 10) :
    (∫ y in (y₀ - dy / 2)..(y₀ + dy / 2),
      (idealMHDNonconsR (idealMHDOfPrim γ (linearCellRecon1D y₀ W Wy y)) *ᵥ
        deriv (fun η ↦ idealMHDOfPrim γ (linearCellRecon1D y₀ W Wy η)) y) i) =
      idealMHDCellNonconsY dy W Wy i := by
  have hw : 0 < reconWest dy (W 0) (Wy 0) := by rwa [reconWest_def, ← reconSouth_def]
  have he : 0 < reconEast dy (W 0) (Wy 0) := by rwa [reconEast_def, ← reconNorth_def]
  have hcongr : ∀ y ∈ Set.uIcc (y₀ - dy / 2) (y₀ + dy / 2),
      (idealMHDNonconsR (idealMHDOfPrim γ (linearCellRecon1D y₀ W Wy y)) *ᵥ
        deriv (fun η ↦ idealMHDOfPrim γ (linearCellRecon1D y₀ W Wy η)) y) i =
      idealMHDNonconsPrimRow (linearCellRecon1D y₀ W Wy y) (Wy 5) i := fun y hy ↦ by
    have hρ : linearCellRecon1D y₀ W Wy y 0 ≠ 0 := by
      simpa [linearCellRecon1D_def] using (idealMHD_linearCellRecon1D_pos hw he hy).ne'
    rw [idealMHDNonconsR_mulVec_apply,
      (idealMHD_deriv_ofPrim_comp (hasDerivAt_linearCellRecon1D y₀ W Wy y)).2,
      idealMHDNonconsR_apply, ite_eq_left rfl]
    exact idealMHD_nonconsRow_ofPrim γ hρ (Wy 5) i
  rw [intervalIntegral.integral_congr hcongr, idealMHD_cellQuad_finCases]; fin_cases i <;> rfl

/-- Exact unit-interval quadrature for the $x$-directional interface path nonconservative term
$\int_0^1 Q(\bm U(\bm\Psi(s))) (\bm W^{\mathrm{W}} - \bm W^{\mathrm{E}})\,ds$ under strictly
positive endpoint densities `0 < WE 0` and `0 < WW 0`. -/
theorem idealMHD_intervalIntegral_pathNonconsX (γ : ℝ) {WE WW : Fin 10 → ℝ}
    (hE : 0 < WE 0) (hW : 0 < WW 0) (i : Fin 10) :
    (∫ s in (0 : ℝ)..1,
      (idealMHDNonconsQ (idealMHDOfPrim γ (linearPath WE WW s)) *ᵥ (WW - WE)) i) =
      idealMHDPathNonconsX WE WW i := by
  have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      (idealMHDNonconsQ (idealMHDOfPrim γ (linearPath WE WW s)) *ᵥ (WW - WE)) i =
      idealMHDNonconsPrimRow (linearPath WE WW s) (WW 4 - WE 4) i := fun s hs ↦ by
    have hρ : linearPath WE WW s 0 ≠ 0 := by
      simpa [linearPath_def] using (idealMHD_linearPath_pos hE hW hs).ne'
    rw [idealMHDNonconsQ_mulVec_apply, Pi.sub_apply, idealMHDNonconsQ_apply, ite_eq_left rfl]
    exact idealMHD_nonconsRow_ofPrim γ hρ (WW 4 - WE 4) i
  rw [intervalIntegral.integral_congr hcongr, idealMHD_pathQuad_finCases]; fin_cases i <;> rfl

/-- Conservative chain-rule form of `idealMHD_intervalIntegral_pathNonconsX`: integrating
$Q(\bm U(\bm\Psi(s))) \frac{d}{ds}\bm U(\bm\Psi(s))$ over $[0, 1]$ also equals
`idealMHDPathNonconsX WE WW i`. -/
theorem idealMHD_intervalIntegral_pathNonconsX_deriv (γ : ℝ) {WE WW : Fin 10 → ℝ}
    (hE : 0 < WE 0) (hW : 0 < WW 0) (i : Fin 10) :
    (∫ s in (0 : ℝ)..1,
      (idealMHDNonconsQ (idealMHDOfPrim γ (linearPath WE WW s)) *ᵥ
        deriv (fun τ ↦ idealMHDOfPrim γ (linearPath WE WW τ)) s) i) =
      idealMHDPathNonconsX WE WW i := by
  have hcongr : ∀ s,
      (idealMHDNonconsQ (idealMHDOfPrim γ (linearPath WE WW s)) *ᵥ
        deriv (fun τ ↦ idealMHDOfPrim γ (linearPath WE WW τ)) s) i =
      (idealMHDNonconsQ (idealMHDOfPrim γ (linearPath WE WW s)) *ᵥ (WW - WE)) i := fun s ↦ by
    rw [idealMHDNonconsQ_mulVec_apply, idealMHDNonconsQ_mulVec_apply,
      (idealMHD_deriv_ofPrim_comp (hasDerivAt_linearPath WE WW s)).1, Pi.sub_apply]
  simp_rw [hcongr]; exact idealMHD_intervalIntegral_pathNonconsX γ hE hW i

/-- Exact unit-interval quadrature for the $y$-directional interface path nonconservative term
$\int_0^1 R(\bm U(\bm\Psi(s))) (\bm W^{\mathrm{S}} - \bm W^{\mathrm{N}})\,ds$ under strictly
positive endpoint densities `0 < WN 0` and `0 < WS 0`. -/
theorem idealMHD_intervalIntegral_pathNonconsY (γ : ℝ) {WN WS : Fin 10 → ℝ}
    (hN : 0 < WN 0) (hS : 0 < WS 0) (i : Fin 10) :
    (∫ s in (0 : ℝ)..1,
      (idealMHDNonconsR (idealMHDOfPrim γ (linearPath WN WS s)) *ᵥ (WS - WN)) i) =
      idealMHDPathNonconsY WN WS i := by
  have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      (idealMHDNonconsR (idealMHDOfPrim γ (linearPath WN WS s)) *ᵥ (WS - WN)) i =
      idealMHDNonconsPrimRow (linearPath WN WS s) (WS 5 - WN 5) i := fun s hs ↦ by
    have hρ : linearPath WN WS s 0 ≠ 0 := by
      simpa [linearPath_def] using (idealMHD_linearPath_pos hN hS hs).ne'
    rw [idealMHDNonconsR_mulVec_apply, Pi.sub_apply, idealMHDNonconsR_apply, ite_eq_left rfl]
    exact idealMHD_nonconsRow_ofPrim γ hρ (WS 5 - WN 5) i
  rw [intervalIntegral.integral_congr hcongr, idealMHD_pathQuad_finCases]; fin_cases i <;> rfl

/-- Conservative chain-rule form of `idealMHD_intervalIntegral_pathNonconsY`: integrating
$R(\bm U(\bm\Psi(s))) \frac{d}{ds}\bm U(\bm\Psi(s))$ over $[0, 1]$ also equals
`idealMHDPathNonconsY WN WS i`. -/
theorem idealMHD_intervalIntegral_pathNonconsY_deriv (γ : ℝ) {WN WS : Fin 10 → ℝ}
    (hN : 0 < WN 0) (hS : 0 < WS 0) (i : Fin 10) :
    (∫ s in (0 : ℝ)..1,
      (idealMHDNonconsR (idealMHDOfPrim γ (linearPath WN WS s)) *ᵥ
        deriv (fun τ ↦ idealMHDOfPrim γ (linearPath WN WS τ)) s) i) =
      idealMHDPathNonconsY WN WS i := by
  have hcongr : ∀ s,
      (idealMHDNonconsR (idealMHDOfPrim γ (linearPath WN WS s)) *ᵥ
        deriv (fun τ ↦ idealMHDOfPrim γ (linearPath WN WS τ)) s) i =
      (idealMHDNonconsR (idealMHDOfPrim γ (linearPath WN WS s)) *ᵥ (WS - WN)) i := fun s ↦ by
    rw [idealMHDNonconsR_mulVec_apply, idealMHDNonconsR_mulVec_apply,
      (idealMHD_deriv_ofPrim_comp (hasDerivAt_linearPath WN WS s)).2, Pi.sub_apply]
  simp_rw [hcongr]; exact idealMHD_intervalIntegral_pathNonconsY γ hN hS i

end NonconservativeDiscretization

end Papers.arxiv_2212_02682

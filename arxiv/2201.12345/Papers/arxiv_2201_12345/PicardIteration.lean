/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemal Rogava, Mikheil Tsiklauri, Zurab
   Vashakidze, "On stability and convergence of a three-layer semi-discrete scheme for an
   abstract analogue of the Ball integro-differential equation", arXiv:2201.12345 (v3),
   https://arxiv.org/abs/2201.12345, DOI: https://doi.org/10.1016/j.jmaa.2022.126664. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12345.MidpointOperators
public import Papers.arxiv_2201_12345.UniformBounds

/-!
# Midpoint Reformulation and Uniform Boundedness of Picard Iterates

Midpoint operator reformulation of the three-layer nonlinear semi-discrete scheme, construction and
well-posedness of the Picard-type step iteration sequence in $D(B)$, and uniform boundedness of the
fractional-power iterates $w^{(m)} = B^{1/2} v^{(m)}$ for Rogava, Tsiklauri, and Vashakidze
(`arXiv:2201.12345v3`,
`Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex`).
All declarations are verified under standard Lean axioms.

## Main declarations

* `picardRhsVec`, `picardAlpha`, `picardGamma`, `two_le_picardAlpha`, `picardGamma_nonneg`.
* `discrete_step_iff_midpoint_eq`, `picardIterStep`, `picardIterSeq`, `IsPicardIterSeq`,
  `existsUnique_isPicardIterSeq`, `picardHalfMap_step_eq`.
* `picard_step_one_single`, `picard_iter_step_one_bound`.

## Source correspondence

* Section 7 (`i1.1`, `i1.3`, `i3.5`–`i2.31`): `picardRhsVec`, `picardAlpha`, `picardGamma`,
  `discrete_step_iff_midpoint_eq`, `picardIterStep`, `picardIterSeq`, `IsPicardIterSeq`,
  `existsUnique_isPicardIterSeq`, `picardHalfMap_step_eq`.
* Section 7, Step 1 (`i2.35`, `i2.39`): `picard_step_one_single`, `picard_iter_step_one_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_12345

open LinearPMap Set
open scoped InnerProductSpace LinearPMap NNReal

private lemma pmap_congr_arg {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E →ₗ.[ℝ] E}
    {x y : E} (hxy : x = y) (hx : x ∈ f.domain) (hy : y ∈ f.domain) :
    f ⟨x, hx⟩ = f ⟨y, hy⟩ := by subst hxy; rfl

/-! ### 1. Midpoint Reformulation and Picard-Type Step Iteration -/

section MidpointAndPicard

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Midpoint right-hand side vector
$\widetilde{f}_k = \tau(\tau f_k - \tau M(u_k) + N u_{k-1} - \tau C u_k) +
\tau a_1 B u_{k-1} + 2 u_k$ at a discrete time step. -/
def picardRhsVec (B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (a₁ τ : ℝ) (u_prev : B.domain) (u_curr : C.domain) (f_k : H) : H :=
  τ • (τ • f_k - τ • M (u_curr : H) + N (u_prev : H) - τ • C u_curr) +
    (τ * a₁) • B u_prev + (2 : ℝ) • (u_curr : H)

omit [CompleteSpace H] in
/-- Definitional unfolding of `picardRhsVec`. -/
theorem picardRhsVec_def (B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (a₁ τ : ℝ) (u_prev : B.domain) (u_curr : C.domain) (f_k : H) :
    picardRhsVec B C N M a₁ τ u_prev u_curr f_k =
      τ • (τ • f_k - τ • M (u_curr : H) + N (u_prev : H) - τ • C u_curr) +
        (τ * a₁) • B u_prev + (2 : ℝ) • (u_curr : H) := by rfl

/-- Scalar identity coefficient $2 + \tau^2 \widetilde{\psi}_3(\|u_{\mathrm{prev}}\|^2,
\|2 v - u_{\mathrm{prev}}\|^2)$ of the midpoint step operator. -/
def picardAlpha (ψ₃ : ℝ → ℝ) (τ : ℝ) (u_prev v : H) : ℝ :=
  2 + τ ^ 2 * integralMean ψ₃ (‖u_prev‖ ^ 2) (‖(2 : ℝ) • v - u_prev‖ ^ 2)

omit [CompleteSpace H] in
/-- Definitional unfolding of `picardAlpha`. -/
theorem picardAlpha_def (ψ₃ : ℝ → ℝ) (τ : ℝ) (u_prev v : H) :
    picardAlpha ψ₃ τ u_prev v =
      2 + τ ^ 2 * integralMean ψ₃ (‖u_prev‖ ^ 2) (‖(2 : ℝ) • v - u_prev‖ ^ 2) := by rfl

/-- Scalar $A$-coefficient $\tau(\tau \widetilde{\psi}_1(\gamma_{\mathrm{prev}}, \gamma(v)) +
\frac{1}{2}\psi_2(\gamma(v)))$ of the midpoint step operator. -/
def picardGamma (A : H →ₗ.[ℝ] H) (ψ₁ ψ₂ : ℝ → ℝ) (τ : ℝ)
    (u_prev v : (A.posRpow (1 / 2)).domain) : ℝ :=
  let γ_prev := ‖A.posRpow (1 / 2) u_prev‖ ^ 2
  let γ_cand := ‖A.posRpow (1 / 2) ((2 : ℝ) • v - u_prev)‖ ^ 2
  τ * (τ * integralMean ψ₁ γ_prev γ_cand + (1 / 2) * ψ₂ γ_cand)

/-- Definitional unfolding of `picardGamma`. -/
theorem picardGamma_def (A : H →ₗ.[ℝ] H) (ψ₁ ψ₂ : ℝ → ℝ) (τ : ℝ)
    (u_prev v : (A.posRpow (1 / 2)).domain) :
    picardGamma A ψ₁ ψ₂ τ u_prev v =
      let γ_prev := ‖A.posRpow (1 / 2) u_prev‖ ^ 2
      let γ_cand := ‖A.posRpow (1 / 2) ((2 : ℝ) • v - u_prev)‖ ^ 2
      τ * (τ * integralMean ψ₁ γ_prev γ_cand + (1 / 2) * ψ₂ γ_cand) := by rfl

omit [CompleteSpace H] in
/-- Lower bound `2 ≤ picardAlpha ψ₃ τ u_prev v` when $\psi_3 \ge 0$ on $[0, \infty)$. -/
theorem two_le_picardAlpha {ψ₃ : ℝ → ℝ} (hψ₃_cont : ContinuousOn ψ₃ (Ici 0))
    (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s) (τ : ℝ) (u_prev v : H) : 2 ≤ picardAlpha ψ₃ τ u_prev v := by
  rw [picardAlpha_def]
  have him := integralMean_nonneg hψ₃_cont hψ₃_nn (sq_nonneg ‖u_prev‖)
    (sq_nonneg ‖(2 : ℝ) • v - u_prev‖)
  nlinarith [sq_nonneg τ]

/-- Nonnegativity `0 ≤ picardGamma A ψ₁ ψ₂ τ u_prev v` when $\psi_1, \psi_2 \ge 0$ on $[0, \infty)$
and $\tau \ge 0$. -/
theorem picardGamma_nonneg {A : H →ₗ.[ℝ] H} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁_cont : ContinuousOn ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂_nn : ∀ s ≥ 0, 0 ≤ ψ₂ s) {τ : ℝ} (hτ : 0 ≤ τ)
    (u_prev v : (A.posRpow (1 / 2)).domain) : 0 ≤ picardGamma A ψ₁ ψ₂ τ u_prev v := by
  rw [picardGamma_def]; dsimp only
  have him := integralMean_nonneg hψ₁_cont hψ₁_nn (sq_nonneg ‖A.posRpow (1 / 2) u_prev‖)
    (sq_nonneg ‖A.posRpow (1 / 2) ((2 : ℝ) • v - u_prev)‖)
  have h2 := hψ₂_nn _ (sq_nonneg ‖A.posRpow (1 / 2) ((2 : ℝ) • v - u_prev)‖)
  positivity

/-- Equivalence between the three-layer nonlinear discrete step equation and its midpoint
operator reformulation
$T_k v_{k+1} = \frac{1}{2}\tau\psi_2(\gamma_{k-1}) A v_{k+1} - \tau N v_{k+1} + \widetilde{f}_k$
for $v_{k+1} = \frac{1}{2}(u_{k+1} + u_{k-1})$ and $\tau \neq 0$. -/
theorem discrete_step_iff_midpoint_eq {A B C : H →ₗ.[ℝ] H} (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (hdom_BA : B.domain ≤ A.domain) (hdom_AC : A.domain ≤ C.domain)
    (hdom_A_Ah : A.domain ≤ (A.posRpow (1 / 2)).domain) (u : ℕ → H) (k : ℕ) (f_k : H)
    (hp : u (k + 1) ∈ B.domain) (h0 : u k ∈ B.domain) (hm : u (k - 1) ∈ B.domain) :
    let γ_prev := ‖A.posRpow (1 / 2) ⟨u (k - 1), hdom_A_Ah (hdom_BA hm)⟩‖ ^ 2
    let γ_next := ‖A.posRpow (1 / 2) ⟨u (k + 1), hdom_A_Ah (hdom_BA hp)⟩‖ ^ 2
    let a₁k := integralMean ψ₁ γ_prev γ_next; let dk := (ψ₂ γ_next - ψ₂ γ_prev) / (2 * τ)
    let a₃k := integralMean ψ₃ (‖u (k - 1)‖ ^ 2) (‖u (k + 1)‖ ^ 2)
    let hvB : symAvg u k ∈ B.domain := symAvg_mem hp hm
    let um_Ah : (A.posRpow (1 / 2)).domain := ⟨u (k - 1), hdom_A_Ah (hdom_BA hm)⟩
    let v_Ah : (A.posRpow (1 / 2)).domain := ⟨symAvg u k, hdom_A_Ah (hdom_BA hvB)⟩
    let α_k := picardAlpha ψ₃ τ (u (k - 1)) (symAvg u k); let β := τ * (a₁ + τ * a₂)
    let γ_k := picardGamma A ψ₁ ψ₂ τ um_Ah v_Ah
    (secondDiff τ u k + a₁ • B ⟨centralDiff τ u k, centralDiff_mem hp hm⟩ +
        a₂ • B ⟨symAvg u k, hvB⟩ +
        a₁k • A ⟨symAvg u k, symAvg_mem (hdom_BA hp) (hdom_BA hm)⟩ +
        dk • A ⟨symAvg u k, symAvg_mem (hdom_BA hp) (hdom_BA hm)⟩ +
        a₃k • symAvg u k + C ⟨u k, hdom_AC (hdom_BA h0)⟩ + N (centralDiff τ u k) + M (u k) =
      f_k) ↔
      picardStepOp A B hdom_BA α_k β γ_k
          ⟨symAvg u k, mem_picardStepOp_domain hdom_BA α_k β γ_k hvB⟩ =
        ((1 / 2 : ℝ) * τ * ψ₂ γ_prev) • A ⟨symAvg u k, hdom_BA hvB⟩ - τ • N (symAvg u k) +
          picardRhsVec B C N M a₁ τ ⟨u (k - 1), hm⟩ ⟨u k, hdom_AC (hdom_BA h0)⟩ f_k := by
  intro γ_prev γ_next a₁k dk a₃k hvB um_Ah v_Ah α_k β γ_k
  have h2v : (2 : ℝ) • symAvg u k - u (k - 1) = u (k + 1) := by rw [symAvg_def]; module
  have h2v_Ah : ((2 : ℝ) • v_Ah - um_Ah : (A.posRpow (1 / 2)).domain) =
      ⟨u (k + 1), hdom_A_Ah (hdom_BA hp)⟩ :=
    Subtype.ext (by rw [Submodule.coe_sub, Submodule.coe_smul]; exact h2v)
  have hα_eq : α_k = 2 + τ ^ 2 * a₃k := by dsimp only [α_k]; rw [picardAlpha_def, h2v]
  have hγ_eq : γ_k = τ * (τ * a₁k + (1 / 2) * ψ₂ γ_next) := by
    dsimp only [γ_k]; rw [picardGamma_def, h2v_Ah]
  have hcd_eq : centralDiff τ u k = τ⁻¹ • (symAvg u k - u (k - 1)) := by
    rw [centralDiff_def, symAvg_def, mul_inv_rev]; module
  have hcd_sub : (⟨centralDiff τ u k, centralDiff_mem hp hm⟩ : B.domain) =
      τ⁻¹ • (⟨symAvg u k, hvB⟩ - ⟨u (k - 1), hm⟩) :=
    Subtype.ext (by rw [Submodule.coe_smul, Submodule.coe_sub]; exact hcd_eq)
  have hB_cd : B ⟨centralDiff τ u k, centralDiff_mem hp hm⟩ =
      τ⁻¹ • (B ⟨symAvg u k, hvB⟩ - B ⟨u (k - 1), hm⟩) := by rw [hcd_sub, B.map_smul, B.map_sub]
  have hN_cd : N (centralDiff τ u k) = τ⁻¹ • (N (symAvg u k) - N (u (k - 1))) := by
    rw [hcd_eq, ContinuousLinearMap.map_smul, _root_.map_sub]
  have hsd_eq : secondDiff τ u k = (τ ^ 2)⁻¹ • ((2 : ℝ) • symAvg u k - (2 : ℝ) • u k) := by
    rw [secondDiff_def, symAvg_def, two_nsmul]; module
  have hA_congr : A ⟨symAvg u k, symAvg_mem (hdom_BA hp) (hdom_BA hm)⟩ =
      A ⟨symAvg u k, hdom_BA hvB⟩ := rfl
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
  let L_step := secondDiff τ u k + a₁ • B ⟨centralDiff τ u k, centralDiff_mem hp hm⟩ +
    a₂ • B ⟨symAvg u k, hvB⟩ + a₁k • A ⟨symAvg u k, symAvg_mem (hdom_BA hp) (hdom_BA hm)⟩ +
    dk • A ⟨symAvg u k, symAvg_mem (hdom_BA hp) (hdom_BA hm)⟩ + a₃k • symAvg u k +
    C ⟨u k, hdom_AC (hdom_BA h0)⟩ + N (centralDiff τ u k) + M (u k)
  have hscale_iff : L_step = f_k ↔ (τ ^ 2) • L_step = (τ ^ 2) • f_k :=
    ⟨fun h ↦ congrArg ((τ ^ 2) • ·) h, fun h ↦ by
      have h1 := congrArg ((τ ^ 2)⁻¹ • ·) h; rwa [inv_smul_smul₀ hτ2, inv_smul_smul₀ hτ2] at h1⟩
  rw [hscale_iff, ← sub_eq_zero (a := (τ ^ 2) • L_step),
    ← sub_eq_zero (a := picardStepOp A B hdom_BA α_k β γ_k _)]
  have hdiff : (τ ^ 2) • L_step - (τ ^ 2) • f_k =
      picardStepOp A B hdom_BA α_k β γ_k
        ⟨symAvg u k, mem_picardStepOp_domain hdom_BA α_k β γ_k hvB⟩ -
      (((1 / 2 : ℝ) * τ * ψ₂ γ_prev) • A ⟨symAvg u k, hdom_BA hvB⟩ - τ • N (symAvg u k) +
        picardRhsVec B C N M a₁ τ ⟨u (k - 1), hm⟩ ⟨u k, hdom_AC (hdom_BA h0)⟩ f_k) := by
    dsimp only [L_step, β]
    rw [hsd_eq, hB_cd, hN_cd, hA_congr,
      picardStepOp_apply A B hdom_BA α_k β γ_k _ hvB, picardRhsVec_def, hα_eq, hγ_eq]
    simp only [smul_add, smul_sub, smul_smul]
    have hc1 : τ ^ 2 * ((τ ^ 2)⁻¹ * 2) = 2 := by field_simp [hτ]
    have hc2 : τ ^ 2 * (a₁ * τ⁻¹) = τ * a₁ := by field_simp [hτ]
    have hc3 : τ ^ 2 * dk = (1 / 2 : ℝ) * τ * ψ₂ γ_next - (1 / 2 : ℝ) * τ * ψ₂ γ_prev := by
      dsimp only [dk]; field_simp [hτ]
    have hc4 : τ ^ 2 * τ⁻¹ = τ := by field_simp [hτ]
    rw [hc1, hc2, hc3, hc4]; module
  rw [hdiff]

/-- Single-step Picard update operator mapping $v \in D(A)$ to
$T(v)^{-1}\left(\frac{1}{2}\tau\psi_2(\gamma_{\mathrm{prev}}) A v - \tau N v +
\widetilde{f}_k\right)$, and $0$ outside $D(A)$. -/
def picardIterStep (A B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ τ : ℝ) (hdom_BA : B.domain ≤ A.domain)
    (hdom_AC : A.domain ≤ C.domain) (hdom_A_Ah : A.domain ≤ (A.posRpow (1 / 2)).domain)
    (u_prev u_curr : B.domain) (f_k : H) (v : H) : H := by
  classical
  exact if hv : v ∈ A.domain then
      let u_prev_Ah : (A.posRpow (1 / 2)).domain := ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
      let v_Ah : (A.posRpow (1 / 2)).domain := ⟨v, hdom_A_Ah hv⟩
      let rhs := ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) u_prev_Ah‖ ^ 2)) • A ⟨v, hv⟩ -
        τ • N v + picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k
      picardStepInv A B (picardAlpha ψ₃ τ (u_prev : H) v) (τ * (a₁ + τ * a₂))
        (picardGamma A ψ₁ ψ₂ τ u_prev_Ah v_Ah) rhs
    else 0

/-- Definitional unfolding of `picardIterStep`. -/
theorem picardIterStep_def (A B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ τ : ℝ) (hdom_BA : B.domain ≤ A.domain)
    (hdom_AC : A.domain ≤ C.domain) (hdom_A_Ah : A.domain ≤ (A.posRpow (1 / 2)).domain)
    (u_prev u_curr : B.domain) (f_k : H) (v : H) :
    picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k v =
      @dite _ (v ∈ A.domain) (Classical.propDecidable _)
        (fun hv ↦
          let u_prev_Ah : (A.posRpow (1 / 2)).domain :=
            ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
          let v_Ah : (A.posRpow (1 / 2)).domain := ⟨v, hdom_A_Ah hv⟩
          let rhs := ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) u_prev_Ah‖ ^ 2)) • A ⟨v, hv⟩ -
            τ • N v +
            picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k
          picardStepInv A B (picardAlpha ψ₃ τ (u_prev : H) v) (τ * (a₁ + τ * a₂))
            (picardGamma A ψ₁ ψ₂ τ u_prev_Ah v_Ah) rhs)
        (fun _ ↦ 0) := by rfl

/-- Picard iterate sequence $v^{(m)}$ starting from $v^{(0)} = \frac{1}{2}(u_k + u_{k-1})$ and
evolving via $v^{(m+1)} = \mathrm{picardIterStep}(v^{(m)})$. -/
def picardIterSeq (A B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ τ : ℝ) (hdom_BA : B.domain ≤ A.domain)
    (hdom_AC : A.domain ≤ C.domain) (hdom_A_Ah : A.domain ≤ (A.posRpow (1 / 2)).domain)
    (u_prev u_curr : B.domain) (f_k : H) (m : ℕ) : H :=
  (picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k)^[m]
    ((2 : ℝ)⁻¹ • ((u_curr : H) + (u_prev : H)))

/-- Definitional unfolding of `picardIterSeq`. -/
theorem picardIterSeq_def (A B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ τ : ℝ) (hdom_BA : B.domain ≤ A.domain)
    (hdom_AC : A.domain ≤ C.domain) (hdom_A_Ah : A.domain ≤ (A.posRpow (1 / 2)).domain)
    (u_prev u_curr : B.domain) (f_k : H) (m : ℕ) :
    picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k m =
      (picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k)^[m]
        ((2 : ℝ)⁻¹ • ((u_curr : H) + (u_prev : H))) := by rfl

/-- Implicit relational specification of a Picard iterate sequence $(v^{(m)})_{m \ge 0} \subseteq
D(B)$ solving $T_{k,m} v^{(m+1)} = \frac{1}{2}\tau\psi_2(\gamma_{k-1}) A v^{(m)} - \tau N v^{(m)} +
\widetilde{f}_k$ with initial guess $v^{(0)} = \frac{1}{2}(u_k + u_{k-1})$. -/
def IsPicardIterSeq (A B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ τ : ℝ) (hdom_BA : B.domain ≤ A.domain)
    (hdom_AC : A.domain ≤ C.domain) (hdom_A_Ah : A.domain ≤ (A.posRpow (1 / 2)).domain)
    (u_prev u_curr : B.domain) (f_k : H) (v : ℕ → H) : Prop :=
  v 0 = (2 : ℝ)⁻¹ • ((u_curr : H) + (u_prev : H)) ∧
    ∃ hvB : ∀ m, v m ∈ B.domain, ∀ m,
      let u_prev_Ah : (A.posRpow (1 / 2)).domain := ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
      let vm_Ah : (A.posRpow (1 / 2)).domain := ⟨v m, hdom_A_Ah (hdom_BA (hvB m))⟩
      let α_m := picardAlpha ψ₃ τ (u_prev : H) (v m); let β := τ * (a₁ + τ * a₂)
      let γ_m := picardGamma A ψ₁ ψ₂ τ u_prev_Ah vm_Ah
      picardStepOp A B hdom_BA α_m β γ_m
          ⟨v (m + 1), mem_picardStepOp_domain hdom_BA α_m β γ_m (hvB (m + 1))⟩ =
        ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) u_prev_Ah‖ ^ 2)) • A ⟨v m, hdom_BA (hvB m)⟩ -
          τ • N (v m) +
          picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k

/-- Definitional unfolding of `IsPicardIterSeq`. -/
theorem isPicardIterSeq_def (A B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ τ : ℝ) (hdom_BA : B.domain ≤ A.domain)
    (hdom_AC : A.domain ≤ C.domain) (hdom_A_Ah : A.domain ≤ (A.posRpow (1 / 2)).domain)
    (u_prev u_curr : B.domain) (f_k : H) (v : ℕ → H) :
    IsPicardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k v ↔
      v 0 = (2 : ℝ)⁻¹ • ((u_curr : H) + (u_prev : H)) ∧
        ∃ hvB : ∀ m, v m ∈ B.domain, ∀ m,
          let u_prev_Ah : (A.posRpow (1 / 2)).domain :=
            ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
          let vm_Ah : (A.posRpow (1 / 2)).domain := ⟨v m, hdom_A_Ah (hdom_BA (hvB m))⟩
          let α_m := picardAlpha ψ₃ τ (u_prev : H) (v m); let β := τ * (a₁ + τ * a₂)
          let γ_m := picardGamma A ψ₁ ψ₂ τ u_prev_Ah vm_Ah
          picardStepOp A B hdom_BA α_m β γ_m
              ⟨v (m + 1), mem_picardStepOp_domain hdom_BA α_m β γ_m (hvB (m + 1))⟩ =
            ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) u_prev_Ah‖ ^ 2)) •
                A ⟨v m, hdom_BA (hvB m)⟩ - τ • N (v m) +
              picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k := by
  rfl

/-- Existence, uniqueness, and $D(B)$-regularity of the Picard iterate sequence `picardIterSeq`
solving `IsPicardIterSeq`. -/
theorem existsUnique_isPicardIterSeq {A B C : H →ₗ.[ℝ] H} (N : H →L[ℝ] H) (M : H → H)
    {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ τ : ℝ}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) (hdom_A_Ah : A.domain ≤ (A.posRpow (1 / 2)).domain)
    (hψ₁_cont : ContinuousOn ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂_nn : ∀ s ≥ 0, 0 ≤ ψ₂ s)
    (hψ₃_cont : ContinuousOn ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (hτ : 0 < τ) (hβ : 0 < τ * (a₁ + τ * a₂)) (u_prev u_curr : B.domain) (f_k : H) :
    let v_seq := picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
      u_prev u_curr f_k
    (∀ m, v_seq m ∈ B.domain) ∧
      IsPicardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
        u_prev u_curr f_k v_seq ∧
      ∀ v' : ℕ → H,
        IsPicardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
          u_prev u_curr f_k v' → v' = v_seq := by
  intro v_seq
  have hstep_B : ∀ x : H, x ∈ A.domain →
      picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k x ∈
        B.domain := fun x hxA ↦ by
    rw [picardIterStep_def]; simp only [hxA, ↓reduceDIte]
    have hα := lt_of_lt_of_le two_pos (two_le_picardAlpha hψ₃_cont hψ₃_nn τ (u_prev : H) x)
    have hγ := picardGamma_nonneg hψ₁_cont hψ₁_nn hψ₂_nn hτ.le
      ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩ ⟨x, hdom_A_Ah hxA⟩
    exact (isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB
      hα hβ hγ).2.2.2.2.1 _ |>.choose
  have hvB : ∀ m, v_seq m ∈ B.domain := fun m ↦ by
    induction m with
    | zero =>
      dsimp only [v_seq]; rw [picardIterSeq_def, Function.iterate_zero_apply]
      exact B.domain.smul_mem (2 : ℝ)⁻¹ (B.domain.add_mem u_curr.2 u_prev.2)
    | succ m ih =>
      dsimp only [v_seq] at ih ⊢
      rw [picardIterSeq_def, Function.iterate_succ_apply', ← picardIterSeq_def]
      exact hstep_B _ (hdom_BA ih)
  have his : IsPicardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
      u_prev u_curr f_k v_seq := by
    rw [isPicardIterSeq_def]
    refine ⟨by dsimp only [v_seq]; rw [picardIterSeq_def, Function.iterate_zero_apply], hvB,
      fun m ↦ ?_⟩
    have hvmA : v_seq m ∈ A.domain := hdom_BA (hvB m)
    have hsucc : v_seq (m + 1) = picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
        hdom_A_Ah u_prev u_curr f_k (v_seq m) := by
      dsimp only [v_seq]; rw [picardIterSeq_def, Function.iterate_succ_apply', ← picardIterSeq_def]
    rw [picardIterStep_def] at hsucc; simp only [hvmA, ↓reduceDIte] at hsucc
    have hα := lt_of_lt_of_le two_pos (two_le_picardAlpha hψ₃_cont hψ₃_nn τ (u_prev : H) (v_seq m))
    have hγ := picardGamma_nonneg hψ₁_cont hψ₁_nn hψ₂_nn hτ.le
      ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩ ⟨v_seq m, hdom_A_Ah hvmA⟩
    obtain ⟨_, hTu, -, -⟩ := (isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB
      hdom_BA hb₀ hAB hα hβ hγ).2.2.2.2.1 _
    exact (pmap_congr_arg hsucc _ _).trans hTu
  refine ⟨hvB, his, fun v' hv' ↦ ?_⟩
  rw [isPicardIterSeq_def] at hv'; obtain ⟨hv'0, hv'B, hv'step⟩ := hv'
  ext1 m; induction m with
  | zero => rw [hv'0]; dsimp only [v_seq]; rw [picardIterSeq_def, Function.iterate_zero_apply]
  | succ m ih =>
    have hstep_m := hv'step m
    have hα := lt_of_lt_of_le two_pos (two_le_picardAlpha hψ₃_cont hψ₃_nn τ (u_prev : H) (v' m))
    have hγ := picardGamma_nonneg hψ₁_cont hψ₁_nn hψ₂_nn hτ.le
      ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩ ⟨v' m, hdom_A_Ah (hdom_BA (hv'B m))⟩
    have hleft := ((isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀
      hAB hα hβ hγ).2.2.2.2.2 ⟨v' (m + 1), hv'B (m + 1)⟩).1
    have hv'_succ : v' (m + 1) = picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
        hdom_A_Ah u_prev u_curr f_k (v' m) := by
      have hvmA : v' m ∈ A.domain := hdom_BA (hv'B m)
      rw [picardIterStep_def]; simp only [hvmA, ↓reduceDIte, ← hstep_m]; exact hleft.symm
    rw [hv'_succ, ih]
    dsimp only [v_seq]; rw [picardIterSeq_def, picardIterSeq_def, Function.iterate_succ_apply']

/-- Fractional-power resolvent representation of a single Picard step on $D(B^{1/2})$:
`picardIterStep` maps every $v \in D(B^{1/2})$ into $D(B)$ with
$B^{1/2}(\mathrm{picardIterStep}(v)) = P(v)\,\mathrm{rhs}(v)$. -/
theorem picardHalfMap_step_eq {A B C : H →ₗ.[ℝ] H} (N : H →L[ℝ] H) (M : H → H)
    {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ τ : ℝ} (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA)
    (hmA : A.HasLowerBound mA) (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB)
    (hmB : B.HasLowerBound mB) (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) (hdom_A_Ah : A.domain ≤ (A.posRpow (1 / 2)).domain)
    (hψ₁_cont : ContinuousOn ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂_nn : ∀ s ≥ 0, 0 ≤ ψ₂ s) (hψ₃_cont : ContinuousOn ψ₃ (Ici 0))
    (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s) (hτ : 0 < τ) (hβ : 0 < τ * (a₁ + τ * a₂))
    (u_prev u_curr : B.domain) (f_k : H) (v : (B.posRpow (1 / 2)).domain) :
    let v_step := picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
      u_prev u_curr f_k (v : H)
    let hvA : (v : H) ∈ A.domain :=
      posRpow_half_domain_le_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hAB v.2
    let u_prev_Ah : (A.posRpow (1 / 2)).domain := ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
    let v_Ah : (A.posRpow (1 / 2)).domain := ⟨(v : H), hdom_A_Ah hvA⟩
    let α := picardAlpha ψ₃ τ (u_prev : H) (v : H)
    let γ := picardGamma A ψ₁ ψ₂ τ u_prev_Ah v_Ah
    let rhs := ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) u_prev_Ah‖ ^ 2)) •
        abInvHalf A B (B.posRpow (1 / 2) v) - τ • N (v : H) +
      picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k
    ∃ hvs : v_step ∈ B.domain,
      B.posRpow (1 / 2) ⟨v_step, B.domain_le_posRpow_half hB hmB_pos hmB hvs⟩ =
        picardP A B α (τ * (a₁ + τ * a₂)) γ rhs := by
  intro v_step hvA u_prev_Ah v_Ah α γ rhs
  have hL := (abInvHalf_spec hA hB hmB_pos hmB hdom_BA hb₀ hAB).2 v
  have hstep_eq : v_step = picardStepInv A B α (τ * (a₁ + τ * a₂)) γ rhs := by
    dsimp only [v_step]; rw [picardIterStep_def]; simp only [hvA, ↓reduceDIte, ← hL]; rfl
  have hα := lt_of_lt_of_le two_pos (two_le_picardAlpha hψ₃_cont hψ₃_nn τ (u_prev : H) (v : H))
  have hγ := picardGamma_nonneg hψ₁_cont hψ₁_nn hψ₂_nn hτ.le u_prev_Ah v_Ah
  obtain ⟨hu, -, hPu, -⟩ := (isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB
    hdom_BA hb₀ hAB hα hβ hγ).2.2.2.2.1 rhs
  refine ⟨hstep_eq.symm ▸ hu, (pmap_congr_arg hstep_eq _ _).trans hPu⟩

end MidpointAndPicard

/-! ### 2. Uniform Boundedness of Fractional-Power Picard Iterates -/

section StepOneBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_le_inv_sqrt_mul_posRpow_half {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) (u : (B.posRpow (1 / 2)).domain) :
    ‖(u : H)‖ ≤ (1 / Real.sqrt mB) * ‖B.posRpow (1 / 2) u‖ := by
  have h := B.norm_le_inv_rpow_mul_norm_posRpow hB hmB_pos hmB (by positivity : (0 : ℝ) ≤ 1 / 2) u
  rwa [Real.rpow_neg hmB_pos.le, ← Real.sqrt_eq_rpow, ← one_div] at h

private lemma geom_affine_iterate_bound {q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hM : 0 ≤ M)
    {a : ℕ → ℝ} (ha : ∀ m, a (m + 1) ≤ q * a m + M) :
    ∀ m, a m ≤ q ^ m * a 0 + M / (1 - q) := fun m ↦ by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  induction m with
  | zero => simp only [pow_zero, one_mul, le_add_iff_nonneg_right]; exact div_nonneg hM h1q.le
  | succ m ih =>
    have hmul : q * a m ≤ q * (q ^ m * a 0 + M / (1 - q)) := mul_le_mul_of_nonneg_left ih hq0
    have hcomb : q * (q ^ m * a 0 + M / (1 - q)) + M = q ^ (m + 1) * a 0 + M / (1 - q) := by
      have hne : 1 - q ≠ 0 := h1q.ne'; field_simp [hne]; ring
    linarith [ha m]

/-- Single-application affine $B^{1/2}$-norm bound for `picardIterStep`: there exist constants
$M_3 > 0$ and $M_6 > 0$ independent of $\tau \in (0, \bar{t}]$, $u_{\mathrm{prev}},
u_{\mathrm{curr}}$, $f_k$, and $v \in D(B^{1/2})$ such that
$\|B^{1/2}(\mathrm{picardIterStep}(v))\| \le \sqrt{\tau} M_3 \|B^{1/2} v\| + M_6$. -/
theorem picard_step_one_single {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {K_M : ℝ≥0} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hdom_eq : A.domain = (B.posRpow (1 / 2)).domain) (hM : LipschitzWith K_M M)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar)
    (hψ₁_cont : ContinuousOn ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂_cont : ContinuousOn ψ₂ (Ici 0)) (hψ₂_nn : ∀ s ≥ 0, 0 ≤ ψ₂ s)
    (hψ₃_cont : ContinuousOn ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (R_B R_f : ℝ) :
    ∃ M₃ > 0, ∃ M₆ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ t_bar →
      ∀ (u_prev u_curr : B.domain) (f_k : H),
        ‖B.posRpow (1 / 2) ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩‖ ≤
          R_B →
        ‖B.posRpow (1 / 2) ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩‖ ≤
          R_B →
        ‖f_k‖ ≤ R_f →
        ∀ (v : (B.posRpow (1 / 2)).domain),
          let v' := picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
            (A.domain_le_posRpow_half hA hmA_pos hmA) u_prev u_curr f_k (v : H)
          ∃ hv' : v' ∈ B.domain,
            ‖B.posRpow (1 / 2) ⟨v', B.domain_le_posRpow_half hB hmB_pos hmB hv'⟩‖ ≤
              Real.sqrt τ * M₃ * ‖B.posRpow (1 / 2) v‖ + M₆ := by
  let RB : ℝ := max R_B 0; let Rf : ℝ := max R_f 0
  have hRB : 0 ≤ RB := le_max_right _ _; have hRf : 0 ≤ Rf := le_max_right _ _
  let Γ_max : ℝ := ((b₀ / Real.sqrt mA) * RB) ^ 2
  obtain ⟨M₂_raw, hM₂_bd⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := Γ_max)).exists_bound_of_continuousOn
      (hψ₂_cont.mono Icc_subset_Ici_self)
  let M₂ : ℝ := max M₂_raw 0; have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  let ν₀ : ℝ := 1 / Real.sqrt (2 * a₁); have hν₀_pos : 0 < ν₀ := by positivity
  let M₃ : ℝ := ν₀ * ((1 / 2) * M₂ * b₀ + ‖N‖ * (1 / Real.sqrt mB)) + 1
  let G_bd : ℝ := t_bar * Rf + t_bar * ((K_M : ℝ) * ((1 / Real.sqrt mB) * RB) + ‖M 0‖) +
    ‖N‖ * ((1 / Real.sqrt mB) * RB) + t_bar * (a₀ * (b₀ * RB))
  let M₆ : ℝ := Real.sqrt t_bar * (ν₀ * G_bd) + RB + 2 * ‖baInvHalf A B‖ * (b₀ * RB) + 1
  refine ⟨M₃, by positivity, M₆, by positivity,
    fun {τ} hτ hτ_le u_prev u_curr f_k hup huc hf v ↦ ?_⟩
  have hβ_ge : τ * a₁ ≤ τ * (a₁ + τ * a₂) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hτ.le ha₂.le)) hτ.le
  have hβ : 0 < τ * (a₁ + τ * a₂) := lt_of_lt_of_le (mul_pos hτ ha₁) hβ_ge
  have hdom_A_Ah := A.domain_le_posRpow_half hA hmA_pos hmA
  obtain ⟨hv', hB_eq⟩ := picardHalfMap_step_eq N M hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB
    hdom_AC hdom_A_Ah hψ₁_cont hψ₁_nn hψ₂_nn hψ₃_cont hψ₃_nn hτ hβ u_prev u_curr f_k v
  refine ⟨hv', ?_⟩; rw [hB_eq]
  let hvA := posRpow_half_domain_le_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hAB v.2
  let up_Ah : (A.posRpow (1 / 2)).domain := ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
  let v_Ah : (A.posRpow (1 / 2)).domain := ⟨(v : H), hdom_A_Ah hvA⟩
  let α := picardAlpha ψ₃ τ (u_prev : H) (v : H); let β := τ * (a₁ + τ * a₂)
  let γ := picardGamma A ψ₁ ψ₂ τ up_Ah v_Ah
  have hα_ge : 2 ≤ α := two_le_picardAlpha hψ₃_cont hψ₃_nn τ (u_prev : H) (v : H)
  have hα : 0 < α := lt_of_lt_of_le two_pos hα_ge
  have hγ : 0 ≤ γ := picardGamma_nonneg hψ₁_cont hψ₁_nn hψ₂_nn hτ.le up_Ah v_Ah
  have hL_norm : ‖abInvHalf A B‖ ≤ b₀ := (abInvHalf_spec hA hB hmB_pos hmB hdom_BA hb₀.le hAB).1
  have h2a₁τ : 2 * a₁ * τ ≤ α * β := by
    calc 2 * a₁ * τ = 2 * (τ * a₁) := by ring
      _ ≤ α * β := mul_le_mul hα_ge hβ_ge (by positivity) hα.le
  have hP_norm : ‖picardP A B α β γ‖ ≤ ν₀ / Real.sqrt τ := by
    have h1 := (isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le
      hAB hα hβ hγ).2.2.2.1
    refine h1.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt h2a₁τ)).trans_eq ?_)
    dsimp only [ν₀]; rw [div_div, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a₁) τ]
  have hup_RB :
      ‖B.posRpow (1 / 2) ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩‖ ≤ RB :=
    hup.trans (le_max_left _ _)
  have huc_RB :
      ‖B.posRpow (1 / 2) ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩‖ ≤ RB :=
    huc.trans (le_max_left _ _)
  have hγp_le : ‖A.posRpow (1 / 2) up_Ah‖ ^ 2 ≤ Γ_max := by
    have h1 := (norm_posRpow_half_le_div_sqrt_mul_posRpow_half hA hmA_pos hmA hB hmB_pos hmB hdom_BA
      hb₀.le hAB ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩).trans
      (mul_le_mul_of_nonneg_left hup_RB (by positivity))
    exact sq_le_sq' (by linarith [norm_nonneg (A.posRpow (1 / 2) up_Ah)]) h1
  have hψ₂_le : ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2) ≤ M₂ := by
    have h1 := hM₂_bd _ ⟨sq_nonneg _, hγp_le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ₂_nn _ (sq_nonneg _))] at h1
    exact h1.trans (le_max_left _ _)
  have hψ₂_nn_val : 0 ≤ ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2) := hψ₂_nn _ (sq_nonneg _)
  let g_k : H := τ • f_k - τ • M (u_curr : H) + N (u_prev : H) -
    τ • C ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩
  have hg_norm : ‖g_k‖ ≤ G_bd := by
    have hup_n := (norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB
      ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩).trans
      (mul_le_mul_of_nonneg_left hup_RB (by positivity))
    have huc_n := (norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB
      ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩).trans
      (mul_le_mul_of_nonneg_left huc_RB (by positivity))
    have hAuc_n := (norm_apply_le_posRpow_half_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hb₀.le hAB
      ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩).trans
      (mul_le_mul_of_nonneg_left huc_RB hb₀.le)
    have hCuc_n := (hCA ⟨(u_curr : H), hdom_BA u_curr.2⟩).trans
      (mul_le_mul_of_nonneg_left hAuc_n ha₀.le)
    have hMuc_n : ‖M (u_curr : H)‖ ≤ (K_M : ℝ) * ((1 / Real.sqrt mB) * RB) + ‖M 0‖ := by
      have hlip := hM.dist_le_mul (u_curr : H) 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
      have htri := norm_add_le (M (u_curr : H) - M 0) (M 0); rw [sub_add_cancel] at htri
      linarith [mul_le_mul_of_nonneg_left huc_n (NNReal.coe_nonneg K_M)]
    have hNup_n :=
      (N.le_opNorm (u_prev : H)).trans (mul_le_mul_of_nonneg_left hup_n (norm_nonneg N))
    have hf_Rf : ‖f_k‖ ≤ Rf := hf.trans (le_max_left _ _)
    have h1 : ‖g_k‖ ≤ τ * ‖f_k‖ + τ * ‖M (u_curr : H)‖ + ‖N (u_prev : H)‖ +
        τ * ‖C ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩‖ := by
      dsimp only [g_k]
      have h_sub := norm_sub_le (τ • f_k - τ • M (u_curr : H) + N (u_prev : H))
        (τ • C ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩)
      have h_add := norm_add_le (τ • f_k - τ • M (u_curr : H)) (N (u_prev : H))
      have h_sub2 := norm_sub_le (τ • f_k) (τ • M (u_curr : H))
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hτ] at h_sub h_add h_sub2; linarith
    have hm1 := mul_le_mul hτ_le hf_Rf (norm_nonneg _) ht_bar.le
    have hm2 := mul_le_mul hτ_le hMuc_n (norm_nonneg _) ht_bar.le
    have hm3 := mul_le_mul hτ_le hCuc_n (norm_nonneg _) ht_bar.le
    dsimp only [G_bd]; linarith
  have hrhs_split :
      picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k =
        τ • g_k + (τ * a₁) • B u_prev + (2 : ℝ) • (u_curr : H) := rfl
  rw [hrhs_split, _root_.map_add, _root_.map_sub, _root_.map_add, _root_.map_add,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  have hsq_τ : τ * (ν₀ / Real.sqrt τ) = Real.sqrt τ * ν₀ := by
    have hst : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
    field_simp [hst]; rw [Real.sq_sqrt hτ.le]
  have ht1 : ‖((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
      picardP A B α β γ (abInvHalf A B (B.posRpow (1 / 2) v))‖ ≤
      Real.sqrt τ * (ν₀ * ((1 / 2) * M₂ * b₀)) * ‖B.posRpow (1 / 2) v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hL1 := (abInvHalf A B).le_opNorm (B.posRpow (1 / 2) v) |>.trans
      (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))
    have hP1 := (picardP A B α β γ).le_opNorm _ |>.trans
      (mul_le_mul hP_norm hL1 (norm_nonneg _) (by positivity))
    have h2 := mul_le_mul_of_nonneg_left hP1 (by positivity : 0 ≤ (1 / 2 : ℝ) * τ *
      ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2))
    refine h2.trans ?_
    have h3 : (1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2) *
        (ν₀ / Real.sqrt τ * (b₀ * ‖B.posRpow (1 / 2) v‖)) =
        Real.sqrt τ * (ν₀ * ((1 / 2) * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2) * b₀)) *
          ‖B.posRpow (1 / 2) v‖ := by
      have hst : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
      field_simp [hst]; rw [Real.sq_sqrt hτ.le]; ring
    rw [h3]; gcongr
  have ht2 : ‖τ • picardP A B α β γ (N (v : H))‖ ≤
      Real.sqrt τ * (ν₀ * (‖N‖ * (1 / Real.sqrt mB))) * ‖B.posRpow (1 / 2) v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
    have hNv := (N.le_opNorm (v : H)).trans (mul_le_mul_of_nonneg_left
      (norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB v) (norm_nonneg N))
    have hPN := (picardP A B α β γ).le_opNorm (N (v : H)) |>.trans
      (mul_le_mul hP_norm hNv (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hPN hτ.le).trans_eq (by
      rw [← mul_assoc, ← mul_assoc, hsq_τ]; ring)
  have ht3 : ‖τ • picardP A B α β γ g_k‖ ≤ Real.sqrt t_bar * (ν₀ * G_bd) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
    have hPg := (picardP A B α β γ).le_opNorm g_k |>.trans
      (mul_le_mul hP_norm hg_norm (norm_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left hPg hτ.le).trans ?_
    rw [← mul_assoc, hsq_τ, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hτ_le) (by positivity)
  have ht4 : ‖(τ * a₁) • picardP A B α β γ (B u_prev)‖ ≤ RB := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hτ ha₁)]
    have hPB := (picardP_apply_B_and_norm_le hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB hα hβ
      hγ u_prev).2.1
    have h1 := (mul_le_mul_of_nonneg_left (hPB.trans (mul_le_mul_of_nonneg_left hup_RB
      (by positivity))) (mul_pos hτ ha₁).le)
    refine h1.trans ?_
    rw [← mul_assoc, mul_one_div]
    exact mul_le_of_le_one_left hRB ((div_le_one hβ).mpr hβ_ge)
  have ht5 : ‖(2 : ℝ) • picardP A B α β γ (u_curr : H)‖ ≤ 2 * ‖baInvHalf A B‖ * (b₀ * RB) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    have hPu := (picardP_and_apply_A_mem_domain_A hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB
      hdom_eq hα hβ hγ ⟨(u_curr : H), hdom_BA u_curr.2⟩).2.1
    have hAuc := (norm_apply_le_posRpow_half_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hb₀.le hAB
      ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩).trans
      (mul_le_mul_of_nonneg_left huc_RB hb₀.le)
    have h2α : 2 / α ≤ 1 := (div_le_one hα).mpr hα_ge
    have hPu' : ‖picardP A B α β γ (u_curr : H)‖ ≤ ‖baInvHalf A B‖ * (b₀ * RB) :=
      hPu.trans (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) h2α) hAuc (norm_nonneg _)
        (norm_nonneg _))
    linarith
  have htri : ‖((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
        picardP A B α β γ (abInvHalf A B (B.posRpow (1 / 2) v)) -
      τ • picardP A B α β γ (N (v : H)) +
      (τ • picardP A B α β γ g_k + (τ * a₁) • picardP A B α β γ (B u_prev) +
        (2 : ℝ) • picardP A B α β γ (u_curr : H))‖ ≤
      ‖((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
        picardP A B α β γ (abInvHalf A B (B.posRpow (1 / 2) v))‖ +
      ‖τ • picardP A B α β γ (N (v : H))‖ + ‖τ • picardP A B α β γ g_k‖ +
      ‖(τ * a₁) • picardP A B α β γ (B u_prev)‖ +
      ‖(2 : ℝ) • picardP A B α β γ (u_curr : H)‖ := by
    have h1 := norm_add_le (((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
      picardP A B α β γ (abInvHalf A B (B.posRpow (1 / 2) v)) -
      τ • picardP A B α β γ (N (v : H)))
      (τ • picardP A B α β γ g_k + (τ * a₁) • picardP A B α β γ (B u_prev) +
        (2 : ℝ) • picardP A B α β γ (u_curr : H))
    have h2 := norm_sub_le (((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
      picardP A B α β γ (abInvHalf A B (B.posRpow (1 / 2) v)))
      (τ • picardP A B α β γ (N (v : H)))
    have h3 := norm_add_le (τ • picardP A B α β γ g_k + (τ * a₁) • picardP A B α β γ (B u_prev))
      ((2 : ℝ) • picardP A B α β γ (u_curr : H))
    have h4 := norm_add_le (τ • picardP A B α β γ g_k) ((τ * a₁) • picardP A B α β γ (B u_prev))
    linarith
  have hM3_ex : Real.sqrt τ * (ν₀ * ((1 / 2) * M₂ * b₀)) * ‖B.posRpow (1 / 2) v‖ +
      Real.sqrt τ * (ν₀ * (‖N‖ * (1 / Real.sqrt mB))) * ‖B.posRpow (1 / 2) v‖ ≤
      Real.sqrt τ * M₃ * ‖B.posRpow (1 / 2) v‖ := by
    dsimp only [M₃]
    have h0 : 0 ≤ Real.sqrt τ * ‖B.posRpow (1 / 2) v‖ := by positivity
    linarith
  dsimp only [M₆]; linarith

/-- Uniform affine contraction and boundedness of the fractional-power Picard iterates
$w^{(m)} = B^{1/2} v^{(m)}$: there exist constants $M_3 > 0$ and $M_6 > 0$ independent of
$\tau \in (0, \bar{t}]$, $u_{\mathrm{prev}}, u_{\mathrm{curr}}$, $f_k$, and $m$ such that
$\|w^{(m+1)}\| \le \sqrt{\tau} M_3 \|w^{(m)}\| + M_6$ for all $m$, and whenever
$\sqrt{\tau} M_3 \le q < 1$, $\|w^{(m)}\| \le q^m \|w^{(0)}\| + M_6 / (1 - q)$. -/
theorem picard_iter_step_one_bound {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {K_M : ℝ≥0} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hdom_eq : A.domain = (B.posRpow (1 / 2)).domain) (hM : LipschitzWith K_M M)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar)
    (hψ₁_cont : ContinuousOn ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂_cont : ContinuousOn ψ₂ (Ici 0)) (hψ₂_nn : ∀ s ≥ 0, 0 ≤ ψ₂ s)
    (hψ₃_cont : ContinuousOn ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (R_B R_f : ℝ) :
    ∃ M₃ > 0, ∃ M₆ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ t_bar →
      ∀ (u_prev u_curr : B.domain) (f_k : H),
        ‖B.posRpow (1 / 2) ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩‖ ≤
          R_B →
        ‖B.posRpow (1 / 2) ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩‖ ≤
          R_B →
        ‖f_k‖ ≤ R_f →
        let v_seq := picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
          (A.domain_le_posRpow_half hA hmA_pos hmA) u_prev u_curr f_k
        ∃ hvB : ∀ m, v_seq m ∈ B.domain,
          let w : ℕ → H := fun m ↦
            B.posRpow (1 / 2) ⟨v_seq m, B.domain_le_posRpow_half hB hmB_pos hmB (hvB m)⟩
          (∀ m, ‖w (m + 1)‖ ≤ Real.sqrt τ * M₃ * ‖w m‖ + M₆) ∧
            ∀ {q : ℝ}, Real.sqrt τ * M₃ ≤ q → q < 1 →
              ∀ m, ‖w m‖ ≤ q ^ m * ‖w 0‖ + M₆ / (1 - q) := by
  obtain ⟨M₃, hM₃, M₆, hM₆, hsingle⟩ := picard_step_one_single hA hmA_pos hmA hB hmB_pos hmB hdom_BA
    hb₀ hAB hdom_AC ha₀ hCA hdom_eq hM ha₁ ha₂ ht_bar hψ₁_cont hψ₁_nn hψ₂_cont hψ₂_nn hψ₃_cont
    hψ₃_nn R_B R_f
  refine ⟨M₃, hM₃, M₆, hM₆, fun {τ} hτ hτ_le u_prev u_curr f_k hup huc hf ↦ ?_⟩
  have hβ : 0 < τ * (a₁ + τ * a₂) := mul_pos hτ (by positivity)
  have hdom_A_Ah := A.domain_le_posRpow_half hA hmA_pos hmA
  have hvB := (existsUnique_isPicardIterSeq N M hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB
    hdom_AC hdom_A_Ah hψ₁_cont hψ₁_nn hψ₂_nn hψ₃_cont hψ₃_nn hτ hβ u_prev u_curr f_k).1
  refine ⟨hvB, ?_⟩
  have hstep : ∀ m, ‖B.posRpow (1 / 2) ⟨picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
        hdom_A_Ah u_prev u_curr f_k (m + 1),
        B.domain_le_posRpow_half hB hmB_pos hmB (hvB (m + 1))⟩‖ ≤
      Real.sqrt τ * M₃ * ‖B.posRpow (1 / 2) ⟨picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA
        hdom_AC hdom_A_Ah u_prev u_curr f_k m,
        B.domain_le_posRpow_half hB hmB_pos hmB (hvB m)⟩‖ + M₆ := fun m ↦ by
    obtain ⟨hv', hle⟩ := hsingle hτ hτ_le u_prev u_curr f_k hup huc hf
      ⟨picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k m,
        B.domain_le_posRpow_half hB hmB_pos hmB (hvB m)⟩
    have hsucc : picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr
        f_k (m + 1) = picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev
        u_curr f_k (picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev
        u_curr f_k m) := by
      rw [picardIterSeq_def, Function.iterate_succ_apply', ← picardIterSeq_def]
    rwa [pmap_congr_arg hsucc _ (B.domain_le_posRpow_half hB hmB_pos hmB hv')]
  refine ⟨hstep, fun {q} hq_ge hq_lt ↦ geom_affine_iterate_bound
    (le_trans (by positivity) hq_ge) hq_lt hM₆.le fun m ↦
    (hstep m).trans (add_le_add (mul_le_mul_of_nonneg_right hq_ge (norm_nonneg _)) le_rfl)⟩

end StepOneBounds

end Papers.arxiv_2201_12345

end

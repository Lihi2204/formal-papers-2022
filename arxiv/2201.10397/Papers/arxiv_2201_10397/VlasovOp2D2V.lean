module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10397.HTFormatDefs
public import Papers.arxiv_2201_10397.HTInner2D2V
public import Papers.arxiv_2201_10397.VelocitySBP

/-!
# Full-Grid 2D2V Vlasov Operator and Flux-Split Moments (`eq:vp4d`)

Formalizes the full-grid upwind-split 2D2V Vlasov advection operator `vlasovOp2D2V`
(`vlasovOp2D2VLM`, `\label{eq:vp4d}`), 2D spatial flux-split divergence `divX2D`, flux-split
discrete 2D2V current and momentum-flux moments (`discJ1Pos2D`–`discSigma22Neg2D`), and the
discrete mass and momentum moment identities (`vlasovOp2D2V_moments_eq`) from Guo--Qiu
(`arXiv:2201.10397`, Section 4).

## Source Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open scoped BigOperators

/-! ### 1. 2D2V Discrete Upwind-Split Vlasov Operator (`eq:vp4d`) and Flux-Split Moments -/

section VlasovOp2D2V

variable {N1 N2 N3 N4 : ℕ}

/-- Full-grid upwind-split 2D2V Vlasov advection operator (`\label{eq:vp4d}`):
`(v₁⁺ D_{x₁}^+ + v₁⁻ D_{x₁}^- + v₂⁺ D_{x₂}^+ + v₂⁻ D_{x₂}^- +
  E₁⁺ D_{v₁}^+ + E₁⁻ D_{v₁}^- + E₂⁺ D_{v₂}^+ + E₂⁻ D_{v₂}^-) f`. -/
def vlasovOp2D2V
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) → (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) → (Fin N2 → ℝ))
    (Dv1_pos Dv1_neg : (Fin N3 → ℝ) → (Fin N3 → ℝ))
    (Dv2_pos Dv2_neg : (Fin N4 → ℝ) → (Fin N4 → ℝ))
    (v1 : Fin N3 → ℝ) (v2 : Fin N4 → ℝ)
    (E1 E2 : Fin N1 → Fin N2 → ℝ) (f : Tensor4D N1 N2 N3 N4) :
    Tensor4D N1 N2 N3 N4 :=
  fun x ↦
    let i1 := x 0; let i2 := x 1; let j1 := x 2; let j2 := x 3
    max (v1 j1) 0 * Dx1_pos (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1 +
    min (v1 j1) 0 * Dx1_neg (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1 +
    max (v2 j2) 0 * Dx2_pos (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2 +
    min (v2 j2) 0 * Dx2_neg (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2 +
    max (E1 i1 i2) 0 * Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
    min (E1 i1 i2) 0 * Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
    max (E2 i1 i2) 0 * Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 +
    min (E2 i1 i2) 0 * Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2

@[simp, grind =] theorem vlasovOp2D2V_apply
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) → (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) → (Fin N2 → ℝ))
    (Dv1_pos Dv1_neg : (Fin N3 → ℝ) → (Fin N3 → ℝ))
    (Dv2_pos Dv2_neg : (Fin N4 → ℝ) → (Fin N4 → ℝ))
    (v1 : Fin N3 → ℝ) (v2 : Fin N4 → ℝ)
    (E1 E2 : Fin N1 → Fin N2 → ℝ) (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) (j1 : Fin N3) (j2 : Fin N4) :
    vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg Dv1_pos Dv1_neg Dv2_pos Dv2_neg
        v1 v2 E1 E2 f (idx4D i1 i2 j1 j2) =
      max (v1 j1) 0 * Dx1_pos (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1 +
      min (v1 j1) 0 * Dx1_neg (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1 +
      max (v2 j2) 0 * Dx2_pos (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2 +
      min (v2 j2) 0 * Dx2_neg (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2 +
      max (E1 i1 i2) 0 * Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
      min (E1 i1 i2) 0 * Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
      max (E2 i1 i2) 0 * Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 +
      min (E2 i1 i2) 0 * Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 := rfl

private lemma lm_add_fun {α : Type*} (D : (α → ℝ) →ₗ[ℝ] (α → ℝ)) (u v : α → ℝ) (i : α) :
    D (fun t ↦ u t + v t) i = D u i + D v i := by
  change D (u + v) i = (D u + D v) i; exact congr_fun (D.map_add u v) i

private lemma lm_smul_fun {α : Type*} (D : (α → ℝ) →ₗ[ℝ] (α → ℝ)) (c : ℝ) (u : α → ℝ) (i : α) :
    D (fun t ↦ c * u t) i = c * D u i := by
  change D (c • u) i = (c • D u) i; exact congr_fun (D.map_smul c u) i

/-- Additivity of `vlasovOp2D2V` when the 1D spatial and velocity operators are linear maps. -/
theorem vlasovOp2D2V_add
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) →ₗ[ℝ] (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) →ₗ[ℝ] (Fin N2 → ℝ))
    (Dv1_pos Dv1_neg : (Fin N3 → ℝ) →ₗ[ℝ] (Fin N3 → ℝ))
    (Dv2_pos Dv2_neg : (Fin N4 → ℝ) →ₗ[ℝ] (Fin N4 → ℝ))
    (v1 : Fin N3 → ℝ) (v2 : Fin N4 → ℝ) (E1 E2 : Fin N1 → Fin N2 → ℝ)
    (f g : Tensor4D N1 N2 N3 N4) :
    vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg Dv1_pos Dv1_neg Dv2_pos Dv2_neg
        v1 v2 E1 E2 (f + g) =
      vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg Dv1_pos Dv1_neg Dv2_pos Dv2_neg v1 v2 E1 E2 f +
      vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg Dv1_pos Dv1_neg Dv2_pos Dv2_neg
        v1 v2 E1 E2 g := by
  ext x
  have hx : x = idx4D (x 0) (x 1) (x 2) (x 3) := funext fun k ↦ by fin_cases k <;> rfl
  rw [hx, Pi.add_apply, vlasovOp2D2V_apply, vlasovOp2D2V_apply, vlasovOp2D2V_apply]
  simp only [Pi.add_apply, lm_add_fun]; ring

/-- Scalar homogeneity of `vlasovOp2D2V` when the 1D operators are linear maps. -/
theorem vlasovOp2D2V_smul
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) →ₗ[ℝ] (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) →ₗ[ℝ] (Fin N2 → ℝ))
    (Dv1_pos Dv1_neg : (Fin N3 → ℝ) →ₗ[ℝ] (Fin N3 → ℝ))
    (Dv2_pos Dv2_neg : (Fin N4 → ℝ) →ₗ[ℝ] (Fin N4 → ℝ))
    (v1 : Fin N3 → ℝ) (v2 : Fin N4 → ℝ) (E1 E2 : Fin N1 → Fin N2 → ℝ)
    (c : ℝ) (f : Tensor4D N1 N2 N3 N4) :
    vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg Dv1_pos Dv1_neg Dv2_pos Dv2_neg
        v1 v2 E1 E2 (c • f) =
      c • vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg Dv1_pos Dv1_neg Dv2_pos Dv2_neg
        v1 v2 E1 E2 f := by
  ext x
  have hx : x = idx4D (x 0) (x 1) (x 2) (x 3) := funext fun k ↦ by fin_cases k <;> rfl
  rw [hx, Pi.smul_apply, smul_eq_mul, vlasovOp2D2V_apply, vlasovOp2D2V_apply]
  simp only [Pi.smul_apply, smul_eq_mul, lm_smul_fun]; ring

/-- Bundled linear-map version of `vlasovOp2D2V`. -/
def vlasovOp2D2VLM
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) →ₗ[ℝ] (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) →ₗ[ℝ] (Fin N2 → ℝ))
    (Dv1_pos Dv1_neg : (Fin N3 → ℝ) →ₗ[ℝ] (Fin N3 → ℝ))
    (Dv2_pos Dv2_neg : (Fin N4 → ℝ) →ₗ[ℝ] (Fin N4 → ℝ))
    (v1 : Fin N3 → ℝ) (v2 : Fin N4 → ℝ) (E1 E2 : Fin N1 → Fin N2 → ℝ) :
    Tensor4D N1 N2 N3 N4 →ₗ[ℝ] Tensor4D N1 N2 N3 N4 where
  toFun :=
    vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg Dv1_pos Dv1_neg Dv2_pos Dv2_neg v1 v2 E1 E2
  map_add' := vlasovOp2D2V_add Dx1_pos Dx1_neg Dx2_pos Dx2_neg Dv1_pos Dv1_neg Dv2_pos Dv2_neg
    v1 v2 E1 E2
  map_smul' := vlasovOp2D2V_smul Dx1_pos Dx1_neg Dx2_pos Dx2_neg Dv1_pos Dv1_neg Dv2_pos Dv2_neg
    v1 v2 E1 E2

/-- 2D spatial flux-split divergence
`(D_{x₁}^+ F_{1}^+ + D_{x₁}^- F_{1}^-) + (D_{x₂}^+ F_{2}^+ + D_{x₂}^- F_{2}^-)`. -/
def divX2D
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) → (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) → (Fin N2 → ℝ))
    (F1p F1n F2p F2n : Fin N1 → Fin N2 → ℝ) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦
    Dx1_pos (fun k1 ↦ F1p k1 i2) i1 + Dx1_neg (fun k1 ↦ F1n k1 i2) i1 +
    Dx2_pos (fun k2 ↦ F2p i1 k2) i2 + Dx2_neg (fun k2 ↦ F2n i1 k2) i2

@[simp, grind =] theorem divX2D_apply
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) → (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) → (Fin N2 → ℝ))
    (F1p F1n F2p F2n : Fin N1 → Fin N2 → ℝ) (i1 : Fin N1) (i2 : Fin N2) :
    divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg F1p F1n F2p F2n i1 i2 =
      Dx1_pos (fun k1 ↦ F1p k1 i2) i1 + Dx1_neg (fun k1 ↦ F1n k1 i2) i1 +
      Dx2_pos (fun k2 ↦ F2p i1 k2) i2 + Dx2_neg (fun k2 ↦ F2n i1 k2) i2 := rfl

section FluxSplit2D2V

variable (hv1 hv2 : ℝ) (v1 : Fin N3 → ℝ) (v2 : Fin N4 → ℝ)

/-- Positive-$v_1$ split current density `J₁⁺ = ⟨f, max v₁ 0 ⊗ 1⟩`. -/
def discJ1Pos2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 _ ↦ max (v1 j1) 0)
@[simp, grind =] theorem discJ1Pos2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discJ1Pos2D hv1 hv2 v1 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 _ ↦ max (v1 j1) 0) := rfl

/-- Negative-$v_1$ split current density `J₁⁻ = ⟨f, min v₁ 0 ⊗ 1⟩`. -/
def discJ1Neg2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 _ ↦ min (v1 j1) 0)
@[simp, grind =] theorem discJ1Neg2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discJ1Neg2D hv1 hv2 v1 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 _ ↦ min (v1 j1) 0) := rfl

/-- Positive-$v_2$ split current density `J₂⁺ = ⟨f, 1 ⊗ max v₂ 0⟩`. -/
def discJ2Pos2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ j2 ↦ max (v2 j2) 0)
@[simp, grind =] theorem discJ2Pos2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discJ2Pos2D hv1 hv2 v2 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ j2 ↦ max (v2 j2) 0) := rfl

/-- Negative-$v_2$ split current density `J₂⁻ = ⟨f, 1 ⊗ min v₂ 0⟩`. -/
def discJ2Neg2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ j2 ↦ min (v2 j2) 0)
@[simp, grind =] theorem discJ2Neg2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discJ2Neg2D hv1 hv2 v2 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ j2 ↦ min (v2 j2) 0) := rfl

/-- Positive-$v_1$ split `(1, 1)` momentum flux `σ₁₁⁺ = ⟨f, (max v₁ 0 * v₁) ⊗ 1⟩`. -/
def discSigma11Pos2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 _ ↦ max (v1 j1) 0 * v1 j1)
@[simp, grind =] theorem discSigma11Pos2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discSigma11Pos2D hv1 hv2 v1 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 _ ↦ max (v1 j1) 0 * v1 j1) := rfl

/-- Negative-$v_1$ split `(1, 1)` momentum flux `σ₁₁⁻ = ⟨f, (min v₁ 0 * v₁) ⊗ 1⟩`. -/
def discSigma11Neg2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 _ ↦ min (v1 j1) 0 * v1 j1)
@[simp, grind =] theorem discSigma11Neg2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discSigma11Neg2D hv1 hv2 v1 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 _ ↦ min (v1 j1) 0 * v1 j1) := rfl

/-- Positive-$v_2$ split `(1, 2)` momentum flux `σ₁₂⁺ = ⟨f, v₁ ⊗ max v₂ 0⟩`. -/
def discSigma12Pos2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 j2 ↦ v1 j1 * max (v2 j2) 0)
@[simp, grind =] theorem discSigma12Pos2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discSigma12Pos2D hv1 hv2 v1 v2 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 j2 ↦ v1 j1 * max (v2 j2) 0) := rfl

/-- Negative-$v_2$ split `(1, 2)` momentum flux `σ₁₂⁻ = ⟨f, v₁ ⊗ min v₂ 0⟩`. -/
def discSigma12Neg2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 j2 ↦ v1 j1 * min (v2 j2) 0)
@[simp, grind =] theorem discSigma12Neg2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discSigma12Neg2D hv1 hv2 v1 v2 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 j2 ↦ v1 j1 * min (v2 j2) 0) := rfl

/-- Positive-$v_1$ split `(2, 1)` momentum flux `σ₂₁⁺ = ⟨f, max v₁ 0 ⊗ v₂⟩`. -/
def discSigma21Pos2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 j2 ↦ max (v1 j1) 0 * v2 j2)
@[simp, grind =] theorem discSigma21Pos2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discSigma21Pos2D hv1 hv2 v1 v2 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 j2 ↦ max (v1 j1) 0 * v2 j2) := rfl

/-- Negative-$v_1$ split `(2, 1)` momentum flux `σ₂₁⁻ = ⟨f, min v₁ 0 ⊗ v₂⟩`. -/
def discSigma21Neg2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 j2 ↦ min (v1 j1) 0 * v2 j2)
@[simp, grind =] theorem discSigma21Neg2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discSigma21Neg2D hv1 hv2 v1 v2 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 j2 ↦ min (v1 j1) 0 * v2 j2) := rfl

/-- Positive-$v_2$ split `(2, 2)` momentum flux `σ₂₂⁺ = ⟨f, 1 ⊗ (max v₂ 0 * v₂)⟩`. -/
def discSigma22Pos2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ j2 ↦ max (v2 j2) 0 * v2 j2)
@[simp, grind =] theorem discSigma22Pos2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discSigma22Pos2D hv1 hv2 v2 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ j2 ↦ max (v2 j2) 0 * v2 j2) := rfl

/-- Negative-$v_2$ split `(2, 2)` momentum flux `σ₂₂⁻ = ⟨f, 1 ⊗ (min v₂ 0 * v₂)⟩`. -/
def discSigma22Neg2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ j2 ↦ min (v2 j2) 0 * v2 j2)
@[simp, grind =] theorem discSigma22Neg2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discSigma22Neg2D hv1 hv2 v2 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ j2 ↦ min (v2 j2) 0 * v2 j2) := rfl

theorem discJ1Pos2D_add_discJ1Neg2D (f : Tensor4D N1 N2 N3 N4) :
    discJ1Pos2D hv1 hv2 v1 f + discJ1Neg2D hv1 hv2 v1 f = discJ1_2D hv1 hv2 v1 f := by
  ext i1 i2; simp only [Pi.add_apply, discJ1Pos2D_apply, discJ1Neg2D_apply, discJ1_2D_apply]
  rw [← discInner2D_add_right]; congr 1; ext j1 j2; simp only [Pi.add_apply, max_add_min, add_zero]

theorem discJ2Pos2D_add_discJ2Neg2D (f : Tensor4D N1 N2 N3 N4) :
    discJ2Pos2D hv1 hv2 v2 f + discJ2Neg2D hv1 hv2 v2 f = discJ2_2D hv1 hv2 v2 f := by
  ext i1 i2; simp only [Pi.add_apply, discJ2Pos2D_apply, discJ2Neg2D_apply, discJ2_2D_apply]
  rw [← discInner2D_add_right]; congr 1; ext j1 j2; simp only [Pi.add_apply, max_add_min, add_zero]

theorem discSigma11Pos2D_add_discSigma11Neg2D (f : Tensor4D N1 N2 N3 N4) :
    discSigma11Pos2D hv1 hv2 v1 f + discSigma11Neg2D hv1 hv2 v1 f =
      discSigma11_2D hv1 hv2 v1 f := by
  ext i1 i2
  simp only [Pi.add_apply, discSigma11Pos2D_apply, discSigma11Neg2D_apply, discSigma11_2D_apply]
  rw [← discInner2D_add_right]; congr 1; ext j1 j2
  simp only [Pi.add_apply, ← add_mul, max_add_min, add_zero, sq]

theorem discSigma12Pos2D_add_discSigma12Neg2D (f : Tensor4D N1 N2 N3 N4) :
    discSigma12Pos2D hv1 hv2 v1 v2 f + discSigma12Neg2D hv1 hv2 v1 v2 f =
      discSigma12_2D hv1 hv2 v1 v2 f := by
  ext i1 i2
  simp only [Pi.add_apply, discSigma12Pos2D_apply, discSigma12Neg2D_apply, discSigma12_2D_apply]
  rw [← discInner2D_add_right]; congr 1; ext j1 j2
  simp only [Pi.add_apply, ← mul_add, max_add_min, add_zero]

theorem discSigma21Pos2D_add_discSigma21Neg2D (f : Tensor4D N1 N2 N3 N4) :
    discSigma21Pos2D hv1 hv2 v1 v2 f + discSigma21Neg2D hv1 hv2 v1 v2 f =
      discSigma12_2D hv1 hv2 v1 v2 f := by
  ext i1 i2
  simp only [Pi.add_apply, discSigma21Pos2D_apply, discSigma21Neg2D_apply, discSigma12_2D_apply]
  rw [← discInner2D_add_right]; congr 1; ext j1 j2
  simp only [Pi.add_apply, ← add_mul, max_add_min, add_zero]

theorem discSigma22Pos2D_add_discSigma22Neg2D (f : Tensor4D N1 N2 N3 N4) :
    discSigma22Pos2D hv1 hv2 v2 f + discSigma22Neg2D hv1 hv2 v2 f =
      discSigma22_2D hv1 hv2 v2 f := by
  ext i1 i2
  simp only [Pi.add_apply, discSigma22Pos2D_apply, discSigma22Neg2D_apply, discSigma22_2D_apply]
  rw [← discInner2D_add_right]; congr 1; ext j1 j2
  simp only [Pi.add_apply, ← add_mul, max_add_min, add_zero, sq]

end FluxSplit2D2V

private lemma vlasovOp2D2V_x1_expand (hv1 hv2 : ℝ) (D : (Fin N1 → ℝ) →ₗ[ℝ] (Fin N1 → ℝ))
    (f : Tensor4D N1 N2 N3 N4) (g : Fin N3 → Fin N4 → ℝ) (i1 : Fin N1) (i2 : Fin N2) :
    D (fun k1 ↦ discInner2D hv1 hv2 (velSlice4D f k1 i2) g) i1 =
      hv1 * hv2 * ∑ j1 : Fin N3, ∑ j2 : Fin N4,
        g j1 j2 * D (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1 := by
  have hfun : (fun k1 ↦ discInner2D hv1 hv2 (velSlice4D f k1 i2) g) =
      ∑ j1 : Fin N3, ∑ j2 : Fin N4,
        (hv1 * hv2 * g j1 j2) • (fun k1 ↦ f (idx4D k1 i2 j1 j2)) := by
    ext k1
    simp only [discInner2D_def, velSlice4D_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by ring
  rw [hfun, map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j1 _ ↦ ?_
  rw [map_sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j2 _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma vlasovOp2D2V_x2_expand (hv1 hv2 : ℝ) (D : (Fin N2 → ℝ) →ₗ[ℝ] (Fin N2 → ℝ))
    (f : Tensor4D N1 N2 N3 N4) (g : Fin N3 → Fin N4 → ℝ) (i1 : Fin N1) (i2 : Fin N2) :
    D (fun k2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 k2) g) i2 =
      hv1 * hv2 * ∑ j1 : Fin N3, ∑ j2 : Fin N4,
        g j1 j2 * D (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2 := by
  have hfun : (fun k2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 k2) g) =
      ∑ j1 : Fin N3, ∑ j2 : Fin N4,
        (hv1 * hv2 * g j1 j2) • (fun k2 ↦ f (idx4D i1 k2 j1 j2)) := by
    ext k2
    simp only [discInner2D_def, velSlice4D_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by ring
  rw [hfun, map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j1 _ ↦ ?_
  rw [map_sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j2 _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma sum_vel_split_zero_1d {N : ℕ} (h E c : ℝ)
    (Dp Dm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (u : Fin N → ℝ)
    (hp : h * ∑ j, Dp u j = 0) (hm : h * ∑ j, Dm u j = 0) :
    h * ∑ j : Fin N, (max E 0 * Dp u j + min E 0 * Dm u j) * c = 0 := by
  have hlin : ∑ j : Fin N, (max E 0 * Dp u j + min E 0 * Dm u j) * c =
      (max E 0 * c) * ∑ j, Dp u j + (min E 0 * c) * ∑ j, Dm u j := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin]
  linear_combination (max E 0 * c) * hp + (min E 0 * c) * hm

private lemma sum_vel_split_force_1d {N : ℕ} (h E : ℝ)
    (Dp Dm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (u v : Fin N → ℝ)
    (hp : h * ∑ j, Dp u j * v j = -(h * ∑ j, u j))
    (hm : h * ∑ j, Dm u j * v j = -(h * ∑ j, u j)) :
    h * ∑ j : Fin N, (max E 0 * Dp u j + min E 0 * Dm u j) * v j =
      -(h * E * ∑ j : Fin N, u j) := by
  have hpm : max E 0 + min E 0 = E := (max_add_min E 0).trans (add_zero E)
  have hlin : ∑ j : Fin N, (max E 0 * Dp u j + min E 0 * Dm u j) * v j =
      max E 0 * ∑ j, Dp u j * v j + min E 0 * ∑ j, Dm u j * v j := by
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hlin]
  linear_combination max E 0 * hp + min E 0 * hm - (h * ∑ j, u j) * hpm

/-- **Discrete mass and momentum moments of the 2D2V Vlasov operator** (`\label{eq:vp4d}`):
under `HasVelSBP` in both `v₁` and `v₂`, `(discRho2D, discJ1_2D, discJ2_2D)` of `vlasovOp2D2V`
satisfy the exact flux-split conservative divergence equations with Lorentz-force terms
`-ρ * E₁` and `-ρ * E₂`. -/
theorem vlasovOp2D2V_moments_eq {hv1 hv2 : ℝ} {v1 : Fin N3 → ℝ} {v2 : Fin N4 → ℝ}
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) →ₗ[ℝ] (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) →ₗ[ℝ] (Fin N2 → ℝ))
    {Dv1_pos Dv1_neg : (Fin N3 → ℝ) →ₗ[ℝ] (Fin N3 → ℝ)}
    {Dv2_pos Dv2_neg : (Fin N4 → ℝ) →ₗ[ℝ] (Fin N4 → ℝ)}
    {P1 : (Fin N3 → ℝ) → Prop} {P2 : (Fin N4 → ℝ) → Prop}
    (hD1p : HasVelSBP hv1 v1 Dv1_pos P1) (hD1m : HasVelSBP hv1 v1 Dv1_neg P1)
    (hD2p : HasVelSBP hv2 v2 Dv2_pos P2) (hD2m : HasVelSBP hv2 v2 Dv2_neg P2)
    (E1 E2 : Fin N1 → Fin N2 → ℝ) {f : Tensor4D N1 N2 N3 N4}
    (hf1 : ∀ i1 i2 j2, P1 (fun j1 ↦ f (idx4D i1 i2 j1 j2)))
    (hf2 : ∀ i1 i2 j1, P2 (fun j2 ↦ f (idx4D i1 i2 j1 j2))) :
    let Lf := vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg Dv1_pos Dv1_neg Dv2_pos Dv2_neg
      v1 v2 E1 E2 f
    discRho2D hv1 hv2 Lf = divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        (discJ1Pos2D hv1 hv2 v1 f) (discJ1Neg2D hv1 hv2 v1 f)
        (discJ2Pos2D hv1 hv2 v2 f) (discJ2Neg2D hv1 hv2 v2 f) ∧
    discJ1_2D hv1 hv2 v1 Lf = divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        (discSigma11Pos2D hv1 hv2 v1 f) (discSigma11Neg2D hv1 hv2 v1 f)
        (discSigma12Pos2D hv1 hv2 v1 v2 f) (discSigma12Neg2D hv1 hv2 v1 v2 f) -
        (fun i1 i2 ↦ discRho2D hv1 hv2 f i1 i2 * E1 i1 i2) ∧
    discJ2_2D hv1 hv2 v2 Lf = divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        (discSigma21Pos2D hv1 hv2 v1 v2 f) (discSigma21Neg2D hv1 hv2 v1 v2 f)
        (discSigma22Pos2D hv1 hv2 v2 f) (discSigma22Neg2D hv1 hv2 v2 f) -
        (fun i1 i2 ↦ discRho2D hv1 hv2 f i1 i2 * E2 i1 i2) := by
  intro Lf
  have h1p0 : ∀ i1 i2 j2,
      hv1 * ∑ j1 : Fin N3, Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 = 0 :=
    fun i1 i2 j2 ↦ by
      simpa only [dotProduct, Pi.one_apply, mul_one] using (hD1p _ (hf1 i1 i2 j2)).1
  have h1m0 : ∀ i1 i2 j2,
      hv1 * ∑ j1 : Fin N3, Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 = 0 :=
    fun i1 i2 j2 ↦ by
      simpa only [dotProduct, Pi.one_apply, mul_one] using (hD1m _ (hf1 i1 i2 j2)).1
  have h2p0 : ∀ i1 i2 j1,
      hv2 * ∑ j2 : Fin N4, Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 = 0 :=
    fun i1 i2 j1 ↦ by
      simpa only [dotProduct, Pi.one_apply, mul_one] using (hD2p _ (hf2 i1 i2 j1)).1
  have h2m0 : ∀ i1 i2 j1,
      hv2 * ∑ j2 : Fin N4, Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 = 0 :=
    fun i1 i2 j1 ↦ by
      simpa only [dotProduct, Pi.one_apply, mul_one] using (hD2m _ (hf2 i1 i2 j1)).1
  have h1p_sbp : ∀ i1 i2 j2,
      hv1 * ∑ j1 : Fin N3, Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 * v1 j1 =
        -(hv1 * ∑ j1 : Fin N3, f (idx4D i1 i2 j1 j2)) := fun i1 i2 j2 ↦ by
    simpa only [dotProduct, Pi.one_apply, mul_one] using (hD1p _ (hf1 i1 i2 j2)).2
  have h1m_sbp : ∀ i1 i2 j2,
      hv1 * ∑ j1 : Fin N3, Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 * v1 j1 =
        -(hv1 * ∑ j1 : Fin N3, f (idx4D i1 i2 j1 j2)) := fun i1 i2 j2 ↦ by
    simpa only [dotProduct, Pi.one_apply, mul_one] using (hD1m _ (hf1 i1 i2 j2)).2
  have h2p_sbp : ∀ i1 i2 j1,
      hv2 * ∑ j2 : Fin N4, Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 * v2 j2 =
        -(hv2 * ∑ j2 : Fin N4, f (idx4D i1 i2 j1 j2)) := fun i1 i2 j1 ↦ by
    simpa only [dotProduct, Pi.one_apply, mul_one] using (hD2p _ (hf2 i1 i2 j1)).2
  have h2m_sbp : ∀ i1 i2 j1,
      hv2 * ∑ j2 : Fin N4, Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 * v2 j2 =
        -(hv2 * ∑ j2 : Fin N4, f (idx4D i1 i2 j1 j2)) := fun i1 i2 j1 ↦ by
    simpa only [dotProduct, Pi.one_apply, mul_one] using (hD2m _ (hf2 i1 i2 j1)).2
  refine ⟨funext fun i1 ↦ funext fun i2 ↦ ?_, funext fun i1 ↦ funext fun i2 ↦ ?_,
    funext fun i1 ↦ funext fun i2 ↦ ?_⟩
  · have hx1p := vlasovOp2D2V_x1_expand hv1 hv2 Dx1_pos f (fun j1 _ ↦ max (v1 j1) 0) i1 i2
    have hx1n := vlasovOp2D2V_x1_expand hv1 hv2 Dx1_neg f (fun j1 _ ↦ min (v1 j1) 0) i1 i2
    have hx2p := vlasovOp2D2V_x2_expand hv1 hv2 Dx2_pos f (fun _ j2 ↦ max (v2 j2) 0) i1 i2
    have hx2n := vlasovOp2D2V_x2_expand hv1 hv2 Dx2_neg f (fun _ j2 ↦ min (v2 j2) 0) i1 i2
    have hv1_zero : hv1 * hv2 * ∑ j1 : Fin N3, ∑ j2 : Fin N4,
        (max (E1 i1 i2) 0 * Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
          min (E1 i1 i2) 0 * Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1) = 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_eq_zero fun j2 _ ↦ ?_
      rw [mul_comm hv1 hv2, mul_assoc]
      have hz := sum_vel_split_zero_1d hv1 (E1 i1 i2) 1 Dv1_pos Dv1_neg
        (fun l1 ↦ f (idx4D i1 i2 l1 j2)) (h1p0 i1 i2 j2) (h1m0 i1 i2 j2)
      simp only [mul_one] at hz; rw [hz, mul_zero]
    have hv2_zero : hv1 * hv2 * ∑ j1 : Fin N3, ∑ j2 : Fin N4,
        (max (E2 i1 i2) 0 * Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 +
          min (E2 i1 i2) 0 * Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j1 _ ↦ ?_
      rw [mul_assoc]
      have hz := sum_vel_split_zero_1d hv2 (E2 i1 i2) 1 Dv2_pos Dv2_neg
        (fun l2 ↦ f (idx4D i1 i2 j1 l2)) (h2p0 i1 i2 j1) (h2m0 i1 i2 j1)
      simp only [mul_one] at hz; rw [hz, mul_zero]
    simp only [divX2D_apply, discJ1Pos2D_apply, discJ1Neg2D_apply, discJ2Pos2D_apply,
      discJ2Neg2D_apply, hx1p, hx1n, hx2p, hx2n]
    simp only [discRho2D_apply, discInner2D_def, velSlice4D_apply, Lf, vlasovOp2D2V_apply,
      mul_one]
    have hsplit : ∑ j1 : Fin N3, ∑ j2 : Fin N4,
        (max (v1 j1) 0 * Dx1_pos (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1 +
          min (v1 j1) 0 * Dx1_neg (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1 +
          max (v2 j2) 0 * Dx2_pos (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2 +
          min (v2 j2) 0 * Dx2_neg (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2 +
          max (E1 i1 i2) 0 * Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
          min (E1 i1 i2) 0 * Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
          max (E2 i1 i2) 0 * Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 +
          min (E2 i1 i2) 0 * Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2) =
        (∑ j1, ∑ j2, max (v1 j1) 0 * Dx1_pos (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1) +
        (∑ j1, ∑ j2, min (v1 j1) 0 * Dx1_neg (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1) +
        (∑ j1, ∑ j2, max (v2 j2) 0 * Dx2_pos (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2) +
        (∑ j1, ∑ j2, min (v2 j2) 0 * Dx2_neg (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2) +
        (∑ j1, ∑ j2, (max (E1 i1 i2) 0 * Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
          min (E1 i1 i2) 0 * Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1)) +
        (∑ j1, ∑ j2, (max (E2 i1 i2) 0 * Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 +
          min (E2 i1 i2) 0 * Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2)) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by ring
    rw [hsplit, mul_add, mul_add, mul_add, mul_add, mul_add, hv1_zero, hv2_zero, add_zero,
      add_zero]
  · have hx1p :=
      vlasovOp2D2V_x1_expand hv1 hv2 Dx1_pos f (fun j1 _ ↦ max (v1 j1) 0 * v1 j1) i1 i2
    have hx1n :=
      vlasovOp2D2V_x1_expand hv1 hv2 Dx1_neg f (fun j1 _ ↦ min (v1 j1) 0 * v1 j1) i1 i2
    have hx2p :=
      vlasovOp2D2V_x2_expand hv1 hv2 Dx2_pos f (fun j1 j2 ↦ v1 j1 * max (v2 j2) 0) i1 i2
    have hx2n :=
      vlasovOp2D2V_x2_expand hv1 hv2 Dx2_neg f (fun j1 j2 ↦ v1 j1 * min (v2 j2) 0) i1 i2
    have hv1_force : hv1 * hv2 * ∑ j1 : Fin N3, ∑ j2 : Fin N4,
        (max (E1 i1 i2) 0 * Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
          min (E1 i1 i2) 0 * Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1) * v1 j1 =
        -(discRho2D hv1 hv2 f i1 i2 * E1 i1 i2) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ j2 : Fin N4, hv1 * hv2 * ∑ j1 : Fin N3,
          (max (E1 i1 i2) 0 * Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
            min (E1 i1 i2) 0 * Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1) * v1 j1 =
          -(hv1 * hv2 * E1 i1 i2 * ∑ j1 : Fin N3, f (idx4D i1 i2 j1 j2)) := fun j2 ↦ by
        rw [mul_comm hv1 hv2, mul_assoc, sum_vel_split_force_1d hv1 (E1 i1 i2) Dv1_pos Dv1_neg
          (fun l1 ↦ f (idx4D i1 i2 l1 j2)) v1 (h1p_sbp i1 i2 j2) (h1m_sbp i1 i2 j2)]
        ring
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum, discRho2D_apply, discInner2D_def,
        velSlice4D_apply, mul_one]
      rw [Finset.sum_comm]; ring
    have hv2_zero : hv1 * hv2 * ∑ j1 : Fin N3, ∑ j2 : Fin N4,
        (max (E2 i1 i2) 0 * Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 +
          min (E2 i1 i2) 0 * Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2) * v1 j1 = 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun j1 _ ↦ ?_
      rw [mul_assoc, sum_vel_split_zero_1d hv2 (E2 i1 i2) (v1 j1) Dv2_pos Dv2_neg
        (fun l2 ↦ f (idx4D i1 i2 j1 l2)) (h2p0 i1 i2 j1) (h2m0 i1 i2 j1), mul_zero]
    simp only [Pi.sub_apply, divX2D_apply, discSigma11Pos2D_apply, discSigma11Neg2D_apply,
      discSigma12Pos2D_apply, discSigma12Neg2D_apply, hx1p, hx1n, hx2p, hx2n]
    simp only [discJ1_2D_apply, discInner2D_def, velSlice4D_apply, Lf, vlasovOp2D2V_apply]
    have hsplit : ∑ j1 : Fin N3, ∑ j2 : Fin N4,
        (max (v1 j1) 0 * Dx1_pos (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1 +
          min (v1 j1) 0 * Dx1_neg (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1 +
          max (v2 j2) 0 * Dx2_pos (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2 +
          min (v2 j2) 0 * Dx2_neg (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2 +
          max (E1 i1 i2) 0 * Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
          min (E1 i1 i2) 0 * Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
          max (E2 i1 i2) 0 * Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 +
          min (E2 i1 i2) 0 * Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2) * v1 j1 =
        (∑ j1, ∑ j2, (max (v1 j1) 0 * v1 j1) * Dx1_pos (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1) +
        (∑ j1, ∑ j2, (min (v1 j1) 0 * v1 j1) * Dx1_neg (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1) +
        (∑ j1, ∑ j2, (v1 j1 * max (v2 j2) 0) * Dx2_pos (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2) +
        (∑ j1, ∑ j2, (v1 j1 * min (v2 j2) 0) * Dx2_neg (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2) +
        (∑ j1, ∑ j2, (max (E1 i1 i2) 0 * Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
          min (E1 i1 i2) 0 * Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1) * v1 j1) +
        (∑ j1, ∑ j2, (max (E2 i1 i2) 0 * Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 +
          min (E2 i1 i2) 0 * Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2) * v1 j1) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by ring
    rw [hsplit, mul_add, mul_add, mul_add, mul_add, mul_add, hv1_force, hv2_zero, add_zero,
      ← sub_eq_add_neg]
  · have hx1p :=
      vlasovOp2D2V_x1_expand hv1 hv2 Dx1_pos f (fun j1 j2 ↦ max (v1 j1) 0 * v2 j2) i1 i2
    have hx1n :=
      vlasovOp2D2V_x1_expand hv1 hv2 Dx1_neg f (fun j1 j2 ↦ min (v1 j1) 0 * v2 j2) i1 i2
    have hx2p :=
      vlasovOp2D2V_x2_expand hv1 hv2 Dx2_pos f (fun _ j2 ↦ max (v2 j2) 0 * v2 j2) i1 i2
    have hx2n :=
      vlasovOp2D2V_x2_expand hv1 hv2 Dx2_neg f (fun _ j2 ↦ min (v2 j2) 0 * v2 j2) i1 i2
    have hv1_zero : hv1 * hv2 * ∑ j1 : Fin N3, ∑ j2 : Fin N4,
        (max (E1 i1 i2) 0 * Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
          min (E1 i1 i2) 0 * Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1) * v2 j2 = 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_eq_zero fun j2 _ ↦ ?_
      rw [mul_comm hv1 hv2, mul_assoc, sum_vel_split_zero_1d hv1 (E1 i1 i2) (v2 j2)
        Dv1_pos Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) (h1p0 i1 i2 j2) (h1m0 i1 i2 j2),
        mul_zero]
    have hv2_force : hv1 * hv2 * ∑ j1 : Fin N3, ∑ j2 : Fin N4,
        (max (E2 i1 i2) 0 * Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 +
          min (E2 i1 i2) 0 * Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2) * v2 j2 =
        -(discRho2D hv1 hv2 f i1 i2 * E2 i1 i2) := by
      rw [Finset.mul_sum]
      have hterm : ∀ j1 : Fin N3, hv1 * hv2 * ∑ j2 : Fin N4,
          (max (E2 i1 i2) 0 * Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 +
            min (E2 i1 i2) 0 * Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2) * v2 j2 =
          -(hv1 * hv2 * E2 i1 i2 * ∑ j2 : Fin N4, f (idx4D i1 i2 j1 j2)) := fun j1 ↦ by
        rw [mul_assoc, sum_vel_split_force_1d hv2 (E2 i1 i2) Dv2_pos Dv2_neg
          (fun l2 ↦ f (idx4D i1 i2 j1 l2)) v2 (h2p_sbp i1 i2 j1) (h2m_sbp i1 i2 j1)]
        ring
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum, discRho2D_apply, discInner2D_def,
        velSlice4D_apply, mul_one]; ring
    simp only [Pi.sub_apply, divX2D_apply, discSigma21Pos2D_apply, discSigma21Neg2D_apply,
      discSigma22Pos2D_apply, discSigma22Neg2D_apply, hx1p, hx1n, hx2p, hx2n]
    simp only [discJ2_2D_apply, discInner2D_def, velSlice4D_apply, Lf, vlasovOp2D2V_apply]
    have hsplit : ∑ j1 : Fin N3, ∑ j2 : Fin N4,
        (max (v1 j1) 0 * Dx1_pos (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1 +
          min (v1 j1) 0 * Dx1_neg (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1 +
          max (v2 j2) 0 * Dx2_pos (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2 +
          min (v2 j2) 0 * Dx2_neg (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2 +
          max (E1 i1 i2) 0 * Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
          min (E1 i1 i2) 0 * Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
          max (E2 i1 i2) 0 * Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 +
          min (E2 i1 i2) 0 * Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2) * v2 j2 =
        (∑ j1, ∑ j2, (max (v1 j1) 0 * v2 j2) * Dx1_pos (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1) +
        (∑ j1, ∑ j2, (min (v1 j1) 0 * v2 j2) * Dx1_neg (fun k1 ↦ f (idx4D k1 i2 j1 j2)) i1) +
        (∑ j1, ∑ j2, (max (v2 j2) 0 * v2 j2) * Dx2_pos (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2) +
        (∑ j1, ∑ j2, (min (v2 j2) 0 * v2 j2) * Dx2_neg (fun k2 ↦ f (idx4D i1 k2 j1 j2)) i2) +
        (∑ j1, ∑ j2, (max (E1 i1 i2) 0 * Dv1_pos (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1 +
          min (E1 i1 i2) 0 * Dv1_neg (fun l1 ↦ f (idx4D i1 i2 l1 j2)) j1) * v2 j2) +
        (∑ j1, ∑ j2, (max (E2 i1 i2) 0 * Dv2_pos (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2 +
          min (E2 i1 i2) 0 * Dv2_neg (fun l2 ↦ f (idx4D i1 i2 j1 l2)) j2) * v2 j2) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by ring
    rw [hsplit, mul_add, mul_add, mul_add, mul_add, mul_add, hv1_zero, add_zero, hv2_force,
      ← sub_eq_add_neg]

end VlasovOp2D2V

end Papers.arxiv_2201_10397

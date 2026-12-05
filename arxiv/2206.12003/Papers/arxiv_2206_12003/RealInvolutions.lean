module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Smeenk, "Geometry of the discrete time
   Euler top and related 3-dimensional birational maps", arXiv:2206.12003 (v1),
   https://arxiv.org/abs/2206.12003. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12003.PencilRulings
public import Papers.arxiv_2206_12003.SquareRootMap
public import Mathlib.Basic.Real.Sign
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Hyperboloid–Cylinder Involutions for the Discrete Time Euler Top

This module formalizes the specialized real hyperboloid–cylinder involutions `ι^a_{(ν_i, ±δ)}`
and `ι^b_{(ν_i, ±δ)}` on the intersection `H_i ∩ C_2`, their sign-scaling symmetries, invariance
and involutivity on the intersection curve, their identification with the elliptic ruling maps
`τ^a_{±ν_i}` and `τ^b_{±ν_i}` via connectedness, the main composition theorem representing both
the forward and inverse Hirota–Kimura discrete time Euler top maps as compositions of two real
involutions, and a concrete non-vacuity witness for Cases (a) and (b).

All results are proved under standard Lean axioms.

## Main declarations

* **Specialized real involutions and scaling properties**:
  `realInvA`, `realInvB`, `realInvB_eq_hypCylInvolution`, `realInvA_smul_eq`, `realInvB_smul_eq`,
  `realInvA_neg_eq`, `realInvB_neg_eq`.
* **Invariance and involutivity on `H_i ∩ C_2`**:
  `realInvA_mem_inter`, `realInvA_involutive`, `realInvB_mem_inter`, `realInvB_involutive`.
* **Identification with elliptic ruling maps**:
  `realInvA_paramA_eq_tauA`, `realInvA_neg_paramA_eq_tauA`, `realInvB_paramB_eq_tauB`,
  `realInvB_pos_paramB_eq_tauB`.
* **Main composition theorem (`Thm:real_involution`) and non-vacuity**:
  `thm_real_involution_a_param`, `thm_real_involution_b_param`, `thm_real_involution_a`,
  `thm_real_involution_b`, `nonvacuity_thm_real_involution`.

## Source correspondence

Formalizes Section 4.2 (`\label{Sec:real_inv}`) of `Masterarbeit.tex` (`arXiv:2206.12003v1`):
- Specialized real hyperboloid–cylinder involutions `ι_{(ν_i, ±δ)} := ι^{±δ}_{H_i, C_2}` on
  `H_i ∩ C_2`, using the globally non-vanishing cyclic direction `dirVec1` in Case (b) (agreeing
  with `dirVec` wherever `A x_0^2 + B x_1^2 ≠ 0`).
- Theorem `\ref{Thm:real_involution}` (`\ref{iotainversion}`): for `ν_1 + ν_2 = ν` with
  `ν_i ∈ (-2 K_σ, 2 K_σ) \ {0}`, the compositions
  `ι^a_{(ν_2, -sgn(ν_2) δ)} ∘ ι^a_{(ν_1, sgn(ν_1) δ)}` in Case (a) and
  `ι^b_{(ν_2, sgn(ν_2) δ)} ∘ ι^b_{(ν_1, -sgn(ν_1) δ)}` in Case (b) coincide with `f(·, δ)`, and
  inverting both signs yields the inverse `f(·, -δ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_12003

open Matrix Real TauCeti.Real JacobiElliptic

/-! ### Specialized real involutions `realInvA` and `realInvB` -/

/-- Specialized Case (a) real hyperboloid–cylinder involution `ι^a_{(ν_i, δ)}` on `H_i ∩ C_2`. -/
def realInvA (δ : Fin 3 → ℝ) (F1 F3 νi : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let lam := lambdaA F1 F3 νi
  hypCylInvolution (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilS δ F1 F3 lam)
    (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) x

/-- Definitional equality for `realInvA`. -/
theorem realInvA_def :
    realInvA = fun δ F1 F3 νi x ↦
      let lam := lambdaA F1 F3 νi
      hypCylInvolution (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilS δ F1 F3 lam)
        (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) x := by rfl

/-- Evaluation formula for `realInvA`. -/
@[simp]
theorem realInvA_apply (δ : Fin 3 → ℝ) (F1 F3 νi : ℝ) (x : Fin 3 → ℝ) :
    realInvA δ F1 F3 νi x =
      hypCylInvolution (pencilA δ (lambdaA F1 F3 νi)) (pencilB δ F3 (lambdaA F1 F3 νi))
        (pencilC δ F1) (pencilS δ F1 F3 (lambdaA F1 F3 νi))
        (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) x := by rfl

/-- Specialized Case (b) real hyperboloid–cylinder involution `ι^b_{(ν_i, δ)}` on `H_i ∩ C_2`,
defined using the globally non-vanishing cyclic direction vector `dirVec1`. -/
def realInvB (δ : Fin 3 → ℝ) (F1 F3 νi : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let lam := lambdaB F1 F3 νi
  hypCylInvolution1 (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilS δ F1 F3 lam)
    (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) x

/-- Definitional equality for `realInvB`. -/
theorem realInvB_def :
    realInvB = fun δ F1 F3 νi x ↦
      let lam := lambdaB F1 F3 νi
      hypCylInvolution1 (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilS δ F1 F3 lam)
        (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) x := by rfl

/-- Evaluation formula for `realInvB`. -/
@[simp]
theorem realInvB_apply (δ : Fin 3 → ℝ) (F1 F3 νi : ℝ) (x : Fin 3 → ℝ) :
    realInvB δ F1 F3 νi x =
      hypCylInvolution1 (pencilA δ (lambdaB F1 F3 νi)) (pencilB δ F3 (lambdaB F1 F3 νi))
        (pencilC δ F1) (pencilS δ F1 F3 (lambdaB F1 F3 νi))
        (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) x := by rfl

/-- Wherever `dirVec ... x ≠ 0` on the Case (b) hyperboloid `H_i`, `realInvB` coincides with
the primary `hypCylInvolution` formula. -/
theorem realInvB_eq_hypCylInvolution {δ : Fin 3 → ℝ} {F1 F3 νi : ℝ} {x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ ∨ HasOppositeSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1)
    (hν : νi ∈ Set.Ioo (-(2 * legendreK (modB F1 F3))) (2 * legendreK (modB F1 F3)))
    (hν0 : νi ≠ 0) (hx : x ∈ pencilQuadric δ F1 F3 (lambdaB F1 F3 νi))
    (hd : dirVec (pencilA δ (lambdaB F1 F3 νi)) (pencilB δ F3 (lambdaB F1 F3 νi)) (pencilC δ F1)
      (pencilS δ F1 F3 (lambdaB F1 F3 νi)) x ≠ 0) :
    realInvB δ F1 F3 νi x =
      hypCylInvolution (pencilA δ (lambdaB F1 F3 νi)) (pencilB δ F3 (lambdaB F1 F3 νi))
        (pencilC δ F1) (pencilS δ F1 F3 (lambdaB F1 F3 νi))
        (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) x := by
  have hIcc : νi ∈ Set.Icc (-(2 * legendreK (modB F1 F3))) (2 * legendreK (modB F1 F3)) :=
    ⟨hν.1.le, hν.2.le⟩
  have hS := (pencilS_spec_b (δ := δ) hF10 hF11 hF3 hcase hIcc).1
  have hs := pencil_signs_b hδ hF10 hF11 hF3 hcase hIcc
  have hA : pencilA δ (lambdaB F1 F3 νi) < 0 := hs.2.1 hν0
  have hB : 0 < pencilB δ F3 (lambdaB F1 F3 νi) := hs.2.2.1
  have hC : 0 < pencilC δ F1 := hs.2.2.2.1
  have hD : pencilD F1 F3 (lambdaB F1 F3 νi) < 0 := hs.2.2.2.2.2.1 hν
  rw [pencilQuadric_eq_quadric] at hx
  have hd1 := dirVec1_ne_zero_of_pos (S := pencilS δ F1 F3 (lambdaB F1 F3 νi)) hx
    (mul_pos hB hC) (mul_pos_of_neg_of_neg hA hD)
  rw [realInvB_apply]
  exact (hypCylInvolution_eq_hypCylInvolution1 hx hS hd hd1).symm

/-! ### Sign-scaling symmetries of pencil coefficients and real involutions -/

private theorem pencilA_smul_sign (δ : Fin 3 → ℝ) (lam : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    pencilA (s • δ) lam = pencilA δ lam := by
  rcases hs with rfl | rfl <;> simp [pencilA_apply]

private theorem pencilB_smul_sign (δ : Fin 3 → ℝ) (F3 lam : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    pencilB (s • δ) F3 lam = pencilB δ F3 lam := by
  rcases hs with rfl | rfl <;> simp [pencilB_apply]

private theorem pencilC_smul_sign (δ : Fin 3 → ℝ) (F1 : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    pencilC (s • δ) F1 = pencilC δ F1 := by
  rcases hs with rfl | rfl <;> simp [pencilC_apply]

private theorem pencilS_smul_sign (δ : Fin 3 → ℝ) (F1 F3 lam : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    pencilS (s • δ) F1 F3 lam = s * pencilS δ F1 F3 lam := by
  rcases hs with rfl | rfl <;> simp [pencilS_apply]

/-- Scaling `δ` by `s ∈ {1, -1}` preserves the hyperboloid and cylinder coefficients of `realInvA`
and multiplies `pencilS` by `s`. -/
theorem realInvA_smul_eq (δ : Fin 3 → ℝ) (F1 F3 νi : ℝ) (x : Fin 3 → ℝ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    realInvA (s • δ) F1 F3 νi x =
      hypCylInvolution (pencilA δ (lambdaA F1 F3 νi)) (pencilB δ F3 (lambdaA F1 F3 νi))
        (pencilC δ F1) (s * pencilS δ F1 F3 (lambdaA F1 F3 νi))
        (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) x := by
  rw [realInvA_apply, pencilA_smul_sign δ _ hs, pencilB_smul_sign δ _ _ hs,
    pencilC_smul_sign δ _ hs, pencilS_smul_sign δ _ _ _ hs]
  rcases hs with rfl | rfl <;> simp

/-- Scaling `δ` by `s ∈ {1, -1}` preserves the hyperboloid and cylinder coefficients of `realInvB`
and multiplies `pencilS` by `s`. -/
theorem realInvB_smul_eq (δ : Fin 3 → ℝ) (F1 F3 νi : ℝ) (x : Fin 3 → ℝ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    realInvB (s • δ) F1 F3 νi x =
      hypCylInvolution1 (pencilA δ (lambdaB F1 F3 νi)) (pencilB δ F3 (lambdaB F1 F3 νi))
        (pencilC δ F1) (s * pencilS δ F1 F3 (lambdaB F1 F3 νi))
        (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) x := by
  rw [realInvB_apply, pencilA_smul_sign δ _ hs, pencilB_smul_sign δ _ _ hs,
    pencilC_smul_sign δ _ hs, pencilS_smul_sign δ _ _ _ hs]
  rcases hs with rfl | rfl <;> simp

/-- Negating `δ` flips the sign of `pencilS` in `realInvA`. -/
theorem realInvA_neg_eq (δ : Fin 3 → ℝ) (F1 F3 νi : ℝ) (x : Fin 3 → ℝ) :
    realInvA (-δ) F1 F3 νi x =
      hypCylInvolution (pencilA δ (lambdaA F1 F3 νi)) (pencilB δ F3 (lambdaA F1 F3 νi))
        (pencilC δ F1) (-pencilS δ F1 F3 (lambdaA F1 F3 νi))
        (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) x := by
  have h := realInvA_smul_eq δ F1 F3 νi x (s := -1) (Or.inr rfl)
  rw [neg_one_smul, neg_one_mul] at h
  exact h

/-- Negating `δ` flips the sign of `pencilS` in `realInvB`. -/
theorem realInvB_neg_eq (δ : Fin 3 → ℝ) (F1 F3 νi : ℝ) (x : Fin 3 → ℝ) :
    realInvB (-δ) F1 F3 νi x =
      hypCylInvolution1 (pencilA δ (lambdaB F1 F3 νi)) (pencilB δ F3 (lambdaB F1 F3 νi))
        (pencilC δ F1) (-pencilS δ F1 F3 (lambdaB F1 F3 νi))
        (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) x := by
  have h := realInvB_smul_eq δ F1 F3 νi x (s := -1) (Or.inr rfl)
  rw [neg_one_smul, neg_one_mul] at h
  exact h

/-! ### Connectedness helpers and ruling identification (`Step 1` and `Step 2`) -/

private theorem jacobiSn_half_ne_zero_of_Ioo {k νi : ℝ} (hk : k ^ 2 < 1)
    (hν : νi ∈ Set.Ioo (-(2 * legendreK k)) (2 * legendreK k)) (hν0 : νi ≠ 0) :
    jacobiSn k (νi / 2) ≠ 0 := by
  rcases lt_or_gt_of_ne hν0 with hlt | hgt
  · exact (jacobiSn_neg_of_mem_Ioo hk (by linarith [hν.1]) (by linarith)).ne
  · exact (jacobiSn_pos_of_mem_Ioo hk (by linarith) (by linarith [hν.2])).ne'

private theorem crossProduct_eq_zero_of_crossProduct_both {u v w : Fin 3 → ℝ}
    (hw : w ≠ 0) (hu : crossProduct u w = 0) (hv : crossProduct v w = 0) :
    crossProduct u v = 0 := by
  have hu' : crossProduct w u = 0 := by rw [← cross_anticomm, hu, neg_zero]
  have hv' : crossProduct w v = 0 := by rw [← cross_anticomm, hv, neg_zero]
  obtain ⟨a, ha⟩ := exists_smul_eq_of_crossProduct_eq_zero hu' hw
  obtain ⟨b, hb⟩ := exists_smul_eq_of_crossProduct_eq_zero hv' hw
  rw [ha, hb, map_smul, map_smul, LinearMap.smul_apply, cross_self, smul_zero, smul_zero]

private theorem continuous_paramA (A1 A2 A3 k : ℝ) (comp : Bool) :
    Continuous (paramA A1 A2 A3 k comp) := by
  have hc := continuous_jacobiCn k
  have hs := continuous_jacobiSn k
  have hd := continuous_jacobiDn k
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, paramA_zero]
    exact continuous_const.mul hc
  · cases comp <;> simp only [Fin.mk_one, Fin.isValue, paramA_one, ↓reduceIte, Bool.false_eq_true]
    · exact continuous_const.mul hs
    · exact continuous_const.mul hs
  · cases comp <;> simp only [Fin.reduceFinMk, paramA_two, ↓reduceIte,
      Bool.false_eq_true]
    · exact continuous_const.mul hd
    · exact continuous_const.mul hd

private theorem continuous_paramB (B1 B2 B3 k : ℝ) (comp : Bool) :
    Continuous (paramB B1 B2 B3 k comp) := by
  have hc := continuous_jacobiCn k
  have hs := continuous_jacobiSn k
  have hd := continuous_jacobiDn k
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · cases comp <;> simp only [Fin.zero_eta, Fin.isValue, paramB_zero, ↓reduceIte,
      Bool.false_eq_true]
    · exact continuous_const.mul hd
    · exact continuous_const.mul hd
  · cases comp <;> simp only [Fin.mk_one, Fin.isValue, paramB_one, ↓reduceIte, Bool.false_eq_true]
    · exact continuous_const.mul hs
    · exact continuous_const.mul hs
  · simp only [Fin.reduceFinMk, paramB_two]
    exact continuous_const.mul hc

private theorem continuous_dirVec_comp {A B C S : ℝ} {X : ℝ → Fin 3 → ℝ} (hX : Continuous X) :
    Continuous (fun u ↦ dirVec A B C S (X u)) := by
  have h0 : Continuous (fun u ↦ X u 0) := (continuous_apply 0).comp hX
  have h1 : Continuous (fun u ↦ X u 1) := (continuous_apply 1).comp hX
  have h2 : Continuous (fun u ↦ X u 2) := (continuous_apply 2).comp hX
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, dirVec_zero]
    exact ((continuous_const.mul h0).mul h2).sub (continuous_const.mul h1)
  · simp only [Fin.mk_one, Fin.isValue, dirVec_one]
    exact ((continuous_const.mul h1).mul h2).add (continuous_const.mul h0)
  · simp only [Fin.reduceFinMk, Fin.isValue, dirVec_two]
    exact continuous_const.mul
      ((continuous_const.mul (h0.pow 2)).add (continuous_const.mul (h1.pow 2)))

private theorem continuous_dirVec1_comp {A B C S : ℝ} {X : ℝ → Fin 3 → ℝ} (hX : Continuous X) :
    Continuous (fun u ↦ dirVec1 A B C S (X u)) := by
  have h0 : Continuous (fun u ↦ X u 0) := (continuous_apply 0).comp hX
  have h1 : Continuous (fun u ↦ X u 1) := (continuous_apply 1).comp hX
  have h2 : Continuous (fun u ↦ X u 2) := (continuous_apply 2).comp hX
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, dirVec1_zero]
    exact continuous_const.mul
      ((continuous_const.mul (h1.pow 2)).add (continuous_const.mul (h2.pow 2)))
  · simp only [Fin.mk_one, Fin.isValue, dirVec1_one]
    exact ((continuous_const.mul h0).mul h1).sub (continuous_const.mul h2)
  · simp only [Fin.reduceFinMk, Fin.isValue, dirVec1_two]
    exact ((continuous_const.mul h0).mul h2).add (continuous_const.mul h1)

private theorem continuous_crossProduct_comp {U V : ℝ → Fin 3 → ℝ}
    (hU : Continuous U) (hV : Continuous V) :
    Continuous (fun u ↦ crossProduct (U u) (V u)) := by
  have hu0 : Continuous (fun u ↦ U u 0) := (continuous_apply 0).comp hU
  have hu1 : Continuous (fun u ↦ U u 1) := (continuous_apply 1).comp hU
  have hu2 : Continuous (fun u ↦ U u 2) := (continuous_apply 2).comp hU
  have hv0 : Continuous (fun u ↦ V u 0) := (continuous_apply 0).comp hV
  have hv1 : Continuous (fun u ↦ V u 1) := (continuous_apply 1).comp hV
  have hv2 : Continuous (fun u ↦ V u 2) := (continuous_apply 2).comp hV
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · change Continuous (fun u ↦ U u 1 * V u 2 - U u 2 * V u 1)
    exact (hu1.mul hv2).sub (hu2.mul hv1)
  · change Continuous (fun u ↦ U u 2 * V u 0 - U u 0 * V u 2)
    exact (hu2.mul hv0).sub (hu0.mul hv2)
  · change Continuous (fun u ↦ U u 0 * V u 1 - U u 1 * V u 0)
    exact (hu0.mul hv1).sub (hu1.mul hv0)

private theorem closed_disjoint_cover_left {U V : Set ℝ}
    (hU : IsClosed U) (hV : IsClosed V) (hdisj : Disjoint U V)
    (hcov : ∀ u : ℝ, u ∈ U ∨ u ∈ V) (h0 : (0 : ℝ) ∈ U) (u0 : ℝ) : u0 ∈ U := by
  by_contra hu0
  have hu0V : u0 ∈ V := (hcov u0).resolve_left hu0
  have hpre : IsPreconnected (Set.univ : Set ℝ) := isPreconnected_univ
  have hsub : (Set.univ : Set ℝ) ⊆ U ∪ V := fun u _ ↦ hcov u
  obtain ⟨z, _, hzU, hzV⟩ :=
    isPreconnected_closed_iff.1 hpre U V hU hV hsub ⟨0, trivial, h0⟩ ⟨u0, trivial, hu0V⟩
  exact Set.disjoint_left.1 hdisj hzU hzV

private theorem crossProduct_dirVec_pos_neg_ne_zero {A B C S : ℝ} {x : Fin 3 → ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hS : S ≠ 0) (hAB : A * x 0 ^ 2 + B * x 1 ^ 2 ≠ 0) :
    crossProduct (dirVec A B C S x) (dirVec A B C (-S) x) ≠ 0 := by
  intro hcr
  have h0 : crossProduct (dirVec A B C S x) (dirVec A B C (-S) x) 0 = 0 := congrFun hcr 0
  have h1 : crossProduct (dirVec A B C S x) (dirVec A B C (-S) x) 1 = 0 := congrFun hcr 1
  simp only [cross_apply, cons_val_zero, cons_val_one, dirVec_zero, dirVec_one,
    dirVec_two] at h0 h1
  have hcomb : 2 * A * B * S * (A * x 0 ^ 2 + B * x 1 ^ 2) ^ 2 = 0 := by
    linear_combination -x 0 * h0 - x 1 * h1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA) hB) hS)
    (pow_ne_zero 2 hAB) hcomb

private theorem crossProduct_dirVec1_pos_neg_ne_zero {A B C S : ℝ} {x : Fin 3 → ℝ}
    (hB : B ≠ 0) (hC : C ≠ 0) (hS : S ≠ 0) (hBC : B * x 1 ^ 2 + C * x 2 ^ 2 ≠ 0) :
    crossProduct (dirVec1 A B C S x) (dirVec1 A B C (-S) x) ≠ 0 := by
  intro hcr
  have h1 : crossProduct (dirVec1 A B C S x) (dirVec1 A B C (-S) x) 1 = 0 := congrFun hcr 1
  have h2 : crossProduct (dirVec1 A B C S x) (dirVec1 A B C (-S) x) 2 = 0 := congrFun hcr 2
  simp only [cross_apply, cons_val_zero, cons_val_one, cons_val, dirVec1_zero, dirVec1_one,
    dirVec1_two] at h1 h2
  have hcomb : 2 * B * C * S * (B * x 1 ^ 2 + C * x 2 ^ 2) ^ 2 = 0 := by
    linear_combination -x 1 * h1 - x 2 * h2
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hB) hC) hS)
    (pow_ne_zero 2 hBC) hcomb

private theorem paramA_sub_two_ne_zero {A1 A2 A3 k : ℝ} (hk : k ^ 2 < 1) (hA3 : A3 ≠ 0)
    (comp : Bool) (u v : ℝ) :
    paramA A1 A2 A3 k (!comp) v 2 ≠ paramA A1 A2 A3 k comp u 2 := by
  have hdn : 0 < jacobiDn k v + jacobiDn k u := add_pos (jacobiDn_pos hk v) (jacobiDn_pos hk u)
  cases comp <;> simp only [paramA_two, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true] <;> intro h
  · exact mul_ne_zero hA3 hdn.ne' (by linarith)
  · exact mul_ne_zero hA3 hdn.ne' (by linarith)

private theorem paramB_sub_zero_ne_zero {B1 B2 B3 k : ℝ} (hk : k ^ 2 < 1) (hB1 : B1 ≠ 0)
    (comp : Bool) (u v : ℝ) :
    paramB B1 B2 B3 k (!comp) v 0 ≠ paramB B1 B2 B3 k comp u 0 := by
  have hdn : 0 < jacobiDn k v + jacobiDn k u := add_pos (jacobiDn_pos hk v) (jacobiDn_pos hk u)
  cases comp <;> simp only [paramB_zero, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true] <;> intro h
  · exact mul_ne_zero hB1 hdn.ne' (by linarith)
  · exact mul_ne_zero hB1 hdn.ne' (by linarith)

/-- Core Case (a) collinearity along the full curve `u ↦ paramA ... comp u` via connectedness. -/
private theorem crossProduct_dirVec_paramA_eq_zero {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 νi : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsign : 0 < A1 * A2 * A3)
    (hν : νi ∈ Set.Ioo (-(2 * legendreK (modA F1 F3))) (2 * legendreK (modA F1 F3)))
    (hν0 : νi ≠ 0) (comp : Bool) (u0 : ℝ) :
    let k := modA F1 F3
    let lam := lambdaA F1 F3 νi
    let S := Real.sign νi * pencilS δ F1 F3 lam
    crossProduct (dirVec (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) S
        (paramA A1 A2 A3 k comp u0))
      (paramA A1 A2 A3 k (!comp) (-u0 - νi) - paramA A1 A2 A3 k comp u0) = 0 := by
  intro k lam S
  have hk := modA_sq_lt_one hF11 hF3 hcase
  have hIcc : νi ∈ Set.Icc (-(2 * legendreK k)) (2 * legendreK k) := ⟨hν.1.le, hν.2.le⟩
  have hsn_half := jacobiSn_half_ne_zero_of_Ioo hk hν hν0
  have hsigns := pencil_signs_a (Or.inl hδ) hF10 hF11 hF3 hcase hIcc hν0
  have hA_neg : pencilA δ lam < 0 := hsigns.1
  have hB_neg : pencilB δ F3 lam < 0 := hsigns.2.1
  have hC_pos : 0 < pencilC δ F1 := hsigns.2.2.1
  have hD_pos : 0 < pencilD F1 F3 lam := hsigns.2.2.2.2.1 hν
  have hSspec := pencilS_spec_a (δ := δ) hF10 hF11 hF3 hcase hIcc hν0
  have hS0_pos : 0 < pencilS δ F1 F3 lam := (hSspec.2 hν).1 hδ
  have hsgn_or : Real.sign νi = 1 ∨ Real.sign νi = -1 :=
    (Real.sign_apply_eq_of_ne_zero νi hν0).symm
  have hS_sq : S ^ 2 = pencilA δ lam * pencilB δ F3 lam * pencilC δ F1 * pencilD F1 F3 lam := by
    dsimp only [S]
    rw [mul_pow, show Real.sign νi ^ 2 = 1 by rcases hsgn_or with h | h <;> rw [h] <;> norm_num,
      one_mul]
    exact hSspec.1
  have hS_ne : S ≠ 0 :=
    mul_ne_zero (by rcases hsgn_or with h | h <;> rw [h] <;> norm_num) hS0_pos.ne'
  have hA1 : A1 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hA3 : A3 ≠ 0 := fun h ↦ by simp [h] at hsign
  let X : ℝ → Fin 3 → ℝ := paramA A1 A2 A3 k comp
  let Y : ℝ → Fin 3 → ℝ := fun u ↦ paramA A1 A2 A3 k (!comp) (-u - νi)
  let U : Set ℝ := {u | crossProduct (dirVec (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) S
      (X u)) (Y u - X u) = 0}
  let V : Set ℝ := {u | crossProduct (dirVec (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (-S)
      (X u)) (Y u - X u) = 0}
  have hX_cont : Continuous X := continuous_paramA A1 A2 A3 k comp
  have hY_cont : Continuous Y :=
    (continuous_paramA A1 A2 A3 k (!comp)).comp (continuous_neg.sub continuous_const)
  have hU_cl : IsClosed U := isClosed_eq
    (continuous_crossProduct_comp (continuous_dirVec_comp hX_cont) (hY_cont.sub hX_cont))
    continuous_const
  have hV_cl : IsClosed V := isClosed_eq
    (continuous_crossProduct_comp (continuous_dirVec_comp hX_cont) (hY_cont.sub hX_cont))
    continuous_const
  have hX_memQ : ∀ u : ℝ, X u ∈ quadric (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1)
      (pencilD F1 F3 lam) := fun u ↦ by
    rw [← pencilQuadric_eq_quadric]
    exact cylinder1_inter_cylinder3_subset_pencilQuadric δ F1 F3 lam
      ⟨paramA_mem_cylinder1 hP hk.le hF10.ne' comp u,
       paramA_mem_cylinder3 hP (by linarith) comp u⟩
  have hcov : ∀ u : ℝ, u ∈ U ∨ u ∈ V := fun u ↦ by
    have hline : ∀ t : ℝ, X u + t • (Y u - X u) ∈
        quadric (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilD F1 F3 lam) := fun t ↦ by
      have hrewrite : X u + t • (Y u - X u) = (1 - t) • X u + t • Y u := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [hrewrite, ← pencilQuadric_eq_quadric]
      exact (line_paramA_mem_pencilQuadric hF10 hF11 hF3 hcase hP hsn_half comp u t).1
    have hgen : IsGeneratingDir (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1)
        (X u) (Y u - X u) := (line_subset_quadric_iff (hX_memQ u)).1 hline
    rcases generatingDir_collinear_dirVec (hX_memQ u) hS_sq hgen with h | h
    · left; change crossProduct (dirVec _ _ _ S (X u)) (Y u - X u) = 0
      rw [← cross_anticomm, h, neg_zero]
    · right; change crossProduct (dirVec _ _ _ (-S) (X u)) (Y u - X u) = 0
      rw [← cross_anticomm, h, neg_zero]
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro u huU huV
    have hYX_ne : Y u - X u ≠ 0 := fun h ↦ by
      have h2 : Y u 2 - X u 2 = 0 := congrFun h 2
      exact paramA_sub_two_ne_zero hk hA3 comp u (-u - νi) (sub_eq_zero.1 h2)
    have hAB_ne : pencilA δ lam * X u 0 ^ 2 + pencilB δ F3 lam * X u 1 ^ 2 ≠ 0 := fun hsum ↦ by
      have hq := (mem_quadric_iff ..).1 (hX_memQ u)
      have hCD : 0 < pencilC δ F1 * pencilD F1 F3 lam := mul_pos hC_pos hD_pos
      have hsq : (pencilC δ F1 * X u 2) ^ 2 + pencilC δ F1 * pencilD F1 F3 lam = 0 := by
        linear_combination pencilC δ F1 * hq - pencilC δ F1 * hsum
      nlinarith [sq_nonneg (pencilC δ F1 * X u 2)]
    exact crossProduct_dirVec_pos_neg_ne_zero hA_neg.ne hB_neg.ne hS_ne hAB_ne
      (crossProduct_eq_zero_of_crossProduct_both hYX_ne huU huV)
  have h0_not_V : (0 : ℝ) ∉ V := by
    intro h0V
    have h0comp : crossProduct (dirVec (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (-S)
        (X 0)) (Y 0 - X 0) 0 = 0 := congrFun h0V 0
    have hsn_S : 0 < S * jacobiSn k νi := by
      dsimp only [S]
      rcases lt_or_gt_of_ne hν0 with hlt | hgt
      · rw [Real.sign_of_neg hlt, neg_one_mul]
        exact mul_pos_of_neg_of_neg (neg_lt_zero.2 hS0_pos)
          (jacobiSn_neg_of_mem_Ioo hk hν.1 hlt)
      · rw [Real.sign_of_pos hgt, one_mul]
        exact mul_pos hS0_pos (jacobiSn_pos_of_mem_Ioo hk hgt hν.2)
    have hdn_pos : 0 < jacobiDn k νi + 1 := by linarith [jacobiDn_pos hk νi]
    have hAB_pos : 0 < pencilA δ lam * pencilB δ F3 lam := mul_pos_of_neg_of_neg hA_neg hB_neg
    have hsum_pos : 0 < S * (pencilA δ lam * pencilB δ F3 lam * (A1 * A2 * A3) * jacobiSn k νi +
        S * A3 ^ 2 * (jacobiDn k νi + 1)) := by
      have h1 : 0 < pencilA δ lam * pencilB δ F3 lam * (A1 * A2 * A3) * (S * jacobiSn k νi) :=
        mul_pos (mul_pos hAB_pos hsign) hsn_S
      have h2 : 0 < S ^ 2 * A3 ^ 2 * (jacobiDn k νi + 1) :=
        mul_pos (mul_pos (sq_pos_of_ne_zero hS_ne) (sq_pos_of_ne_zero hA3)) hdn_pos
      linarith
    have hval : pencilA δ lam * pencilB δ F3 lam * (A1 * A2 * A3) * jacobiSn k νi +
        S * A3 ^ 2 * (jacobiDn k νi + 1) ≠ 0 := fun hz ↦ by
      rw [hz, mul_zero] at hsum_pos; exact lt_irrefl 0 hsum_pos
    have hprod_ne : pencilA δ lam * A1 * (pencilA δ lam * pencilB δ F3 lam * (A1 * A2 * A3) *
        jacobiSn k νi + S * A3 ^ 2 * (jacobiDn k νi + 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hA_neg.ne hA1) hval
    have hmul : A3 * crossProduct (dirVec (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (-S)
        (X 0)) (Y 0 - X 0) 0 = 0 := by rw [h0comp, mul_zero]
    cases comp
    · simp only [X, Y, cross_apply, cons_val_zero, Pi.sub_apply, dirVec_one, dirVec_two,
        paramA_zero, paramA_one, paramA_two, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        jacobiCn_zero, jacobiSn_zero, jacobiDn_zero, neg_zero, zero_sub, jacobiSn_neg,
        jacobiDn_neg] at hmul
      exact hprod_ne (by linear_combination -hmul)
    · simp only [X, Y, cross_apply, cons_val_zero, Pi.sub_apply, dirVec_one, dirVec_two,
        paramA_zero, paramA_one, paramA_two, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        jacobiCn_zero, jacobiSn_zero, jacobiDn_zero, neg_zero, zero_sub, jacobiSn_neg,
        jacobiDn_neg] at hmul
      exact hprod_ne (by linear_combination hmul)
  have h0_U : (0 : ℝ) ∈ U := (hcov 0).resolve_right h0_not_V
  exact closed_disjoint_cover_left hU_cl hV_cl hdisj hcov h0_U u0

/-- Core Case (b) collinearity along the full curve `u ↦ paramB ... comp u` via connectedness. -/
private theorem crossProduct_dirVec1_paramB_eq_zero {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 νi : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3))
    (hsign : 0 < B1 * B2 * B3)
    (hν : νi ∈ Set.Ioo (-(2 * legendreK (modB F1 F3))) (2 * legendreK (modB F1 F3)))
    (hν0 : νi ≠ 0) (comp : Bool) (u0 : ℝ) :
    let k := modB F1 F3
    let lam := lambdaB F1 F3 νi
    let S := (-(Real.sign νi)) * pencilS δ F1 F3 lam
    crossProduct (dirVec1 (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) S
        (paramB B1 B2 B3 k comp u0))
      (paramB B1 B2 B3 k (!comp) (-u0 - νi) - paramB B1 B2 B3 k comp u0) = 0 := by
  intro k lam S
  have hk := modB_sq_lt_one hF11 hF3 hcase
  have hIcc : νi ∈ Set.Icc (-(2 * legendreK k)) (2 * legendreK k) := ⟨hν.1.le, hν.2.le⟩
  have hsigns := pencil_signs_b (Or.inl hδ) hF10 hF11 hF3 hcase hIcc
  have hA_neg : pencilA δ lam < 0 := hsigns.2.1 hν0
  have hB_pos : 0 < pencilB δ F3 lam := hsigns.2.2.1
  have hC_pos : 0 < pencilC δ F1 := hsigns.2.2.2.1
  have hD_neg : pencilD F1 F3 lam < 0 := hsigns.2.2.2.2.2.1 hν
  have hSspec := pencilS_spec_b (δ := δ) hF10 hF11 hF3 hcase hIcc
  have hS0_pos : 0 < pencilS δ F1 F3 lam := (hSspec.2 hν hν0).1 hδ
  have hsgn_or : Real.sign νi = 1 ∨ Real.sign νi = -1 :=
    (Real.sign_apply_eq_of_ne_zero νi hν0).symm
  have hS_sq : S ^ 2 = pencilA δ lam * pencilB δ F3 lam * pencilC δ F1 * pencilD F1 F3 lam := by
    dsimp only [S]
    rw [mul_pow,
      show (-(Real.sign νi)) ^ 2 = 1 by rcases hsgn_or with h | h <;> rw [h] <;> norm_num,
      one_mul]
    exact hSspec.1
  have hS_ne : S ≠ 0 :=
    mul_ne_zero (by rcases hsgn_or with h | h <;> rw [h] <;> norm_num) hS0_pos.ne'
  have hB1 : B1 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hB3 : B3 ≠ 0 := fun h ↦ by simp [h] at hsign
  let X : ℝ → Fin 3 → ℝ := paramB B1 B2 B3 k comp
  let Y : ℝ → Fin 3 → ℝ := fun u ↦ paramB B1 B2 B3 k (!comp) (-u - νi)
  let U : Set ℝ := {u | crossProduct (dirVec1 (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) S
      (X u)) (Y u - X u) = 0}
  let V : Set ℝ := {u | crossProduct (dirVec1 (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (-S)
      (X u)) (Y u - X u) = 0}
  have hX_cont : Continuous X := continuous_paramB B1 B2 B3 k comp
  have hY_cont : Continuous Y :=
    (continuous_paramB B1 B2 B3 k (!comp)).comp (continuous_neg.sub continuous_const)
  have hU_cl : IsClosed U := isClosed_eq
    (continuous_crossProduct_comp (continuous_dirVec1_comp hX_cont) (hY_cont.sub hX_cont))
    continuous_const
  have hV_cl : IsClosed V := isClosed_eq
    (continuous_crossProduct_comp (continuous_dirVec1_comp hX_cont) (hY_cont.sub hX_cont))
    continuous_const
  have hX_memQ : ∀ u : ℝ, X u ∈ quadric (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1)
      (pencilD F1 F3 lam) := fun u ↦ by
    rw [← pencilQuadric_eq_quadric]
    exact cylinder1_inter_cylinder3_subset_pencilQuadric δ F1 F3 lam
      ⟨paramB_mem_cylinder1 hP hF10.ne' comp u,
       paramB_mem_cylinder3 hP hk.le (by linarith) comp u⟩
  have hcov : ∀ u : ℝ, u ∈ U ∨ u ∈ V := fun u ↦ by
    have hline : ∀ t : ℝ, X u + t • (Y u - X u) ∈
        quadric (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilD F1 F3 lam) := fun t ↦ by
      have hrewrite : X u + t • (Y u - X u) = (1 - t) • X u + t • Y u := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [hrewrite, ← pencilQuadric_eq_quadric]
      exact (line_paramB_mem_pencilQuadric hF10 hF11 hF3 hcase hP comp u t).1
    have hgen : IsGeneratingDir (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1)
        (X u) (Y u - X u) := (line_subset_quadric_iff (hX_memQ u)).1 hline
    rcases generatingDir_collinear_dirVec1 (hX_memQ u) hS_sq hgen with h | h
    · left; change crossProduct (dirVec1 _ _ _ S (X u)) (Y u - X u) = 0
      rw [← cross_anticomm, h, neg_zero]
    · right; change crossProduct (dirVec1 _ _ _ (-S) (X u)) (Y u - X u) = 0
      rw [← cross_anticomm, h, neg_zero]
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro u huU huV
    have hYX_ne : Y u - X u ≠ 0 := fun h ↦ by
      have h0 : Y u 0 - X u 0 = 0 := congrFun h 0
      exact paramB_sub_zero_ne_zero hk hB1 comp u (-u - νi) (sub_eq_zero.1 h0)
    have hBC_ne : pencilB δ F3 lam * X u 1 ^ 2 + pencilC δ F1 * X u 2 ^ 2 ≠ 0 := fun hsum ↦ by
      have hq := (mem_quadric_iff ..).1 (hX_memQ u)
      have hAD : 0 < pencilA δ lam * pencilD F1 F3 lam := mul_pos_of_neg_of_neg hA_neg hD_neg
      have hsq : (pencilA δ lam * X u 0) ^ 2 + pencilA δ lam * pencilD F1 F3 lam = 0 := by
        linear_combination pencilA δ lam * hq - pencilA δ lam * hsum
      nlinarith [sq_nonneg (pencilA δ lam * X u 0)]
    exact crossProduct_dirVec1_pos_neg_ne_zero hB_pos.ne' hC_pos.ne' hS_ne hBC_ne
      (crossProduct_eq_zero_of_crossProduct_both hYX_ne huU huV)
  have h0_not_V : (0 : ℝ) ∉ V := by
    intro h0V
    have h2comp : crossProduct (dirVec1 (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (-S)
        (X 0)) (Y 0 - X 0) 2 = 0 := congrFun h0V 2
    have hsn_S : S * jacobiSn k νi < 0 := by
      dsimp only [S]
      rcases lt_or_gt_of_ne hν0 with hlt | hgt
      · rw [Real.sign_of_neg hlt, neg_neg, one_mul]
        exact mul_neg_of_pos_of_neg hS0_pos (jacobiSn_neg_of_mem_Ioo hk hν.1 hlt)
      · rw [Real.sign_of_pos hgt, neg_one_mul]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.2 hS0_pos) (jacobiSn_pos_of_mem_Ioo hk hgt hν.2)
    have hdn_pos : 0 < jacobiDn k νi + 1 := by linarith [jacobiDn_pos hk νi]
    have hBC_pos : 0 < pencilB δ F3 lam * pencilC δ F1 := mul_pos hB_pos hC_pos
    have hsum_pos : 0 < (-S) * (pencilB δ F3 lam * pencilC δ F1 * (B1 * B2 * B3) * jacobiSn k νi -
        S * B1 ^ 2 * (jacobiDn k νi + 1)) := by
      have h1 : 0 < pencilB δ F3 lam * pencilC δ F1 * (B1 * B2 * B3) * ((-S) * jacobiSn k νi) :=
        mul_pos (mul_pos hBC_pos hsign) (by linarith)
      have h2 : 0 < S ^ 2 * B1 ^ 2 * (jacobiDn k νi + 1) :=
        mul_pos (mul_pos (sq_pos_of_ne_zero hS_ne) (sq_pos_of_ne_zero hB1)) hdn_pos
      linarith
    have hval : pencilB δ F3 lam * pencilC δ F1 * (B1 * B2 * B3) * jacobiSn k νi -
        S * B1 ^ 2 * (jacobiDn k νi + 1) ≠ 0 := fun hz ↦ by
      rw [hz, mul_zero] at hsum_pos; exact lt_irrefl 0 hsum_pos
    have hprod_ne : pencilC δ F1 * B3 * (pencilB δ F3 lam * pencilC δ F1 * (B1 * B2 * B3) *
        jacobiSn k νi - S * B1 ^ 2 * (jacobiDn k νi + 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hC_pos.ne' hB3) hval
    have hmul : B1 * crossProduct (dirVec1 (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (-S)
        (X 0)) (Y 0 - X 0) 2 = 0 := by rw [h2comp, mul_zero]
    cases comp
    · simp only [X, Y, cross_apply, cons_val, Pi.sub_apply, dirVec1_zero, dirVec1_one,
        paramB_zero, paramB_one, paramB_two, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        jacobiCn_zero, jacobiSn_zero, jacobiDn_zero, neg_zero, zero_sub, jacobiSn_neg,
        jacobiDn_neg] at hmul
      exact hprod_ne (by linear_combination hmul)
    · simp only [X, Y, cross_apply, cons_val, Pi.sub_apply, dirVec1_zero, dirVec1_one,
        paramB_zero, paramB_one, paramB_two, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        jacobiCn_zero, jacobiSn_zero, jacobiDn_zero, neg_zero, zero_sub, jacobiSn_neg,
        jacobiDn_neg] at hmul
      exact hprod_ne (by linear_combination -hmul)
  have h0_U : (0 : ℝ) ∈ U := (hcov 0).resolve_right h0_not_V
  exact closed_disjoint_cover_left hU_cl hV_cl hdisj hcov h0_U u0

/-! ### Identification with elliptic ruling maps `tauA` and `tauB` -/

/-- Step 1 (Case a): on the parametrized intersection curve `paramA`, `realInvA (sgn(ν_i) • δ)`
coincides with the elliptic ruling involution `tauA ... ν_i`. -/
theorem realInvA_paramA_eq_tauA {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 νi : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsign : 0 < A1 * A2 * A3)
    (hν : νi ∈ Set.Ioo (-(2 * legendreK (modA F1 F3))) (2 * legendreK (modA F1 F3)))
    (hν0 : νi ≠ 0) (comp : Bool) (u0 : ℝ) :
    let k := modA F1 F3
    realInvA (Real.sign νi • δ) F1 F3 νi (paramA A1 A2 A3 k comp u0) =
      tauA A1 A2 A3 k νi (paramA A1 A2 A3 k comp u0) := by
  intro k
  have hk := modA_sq_lt_one hF11 hF3 hcase
  have hIcc : νi ∈ Set.Icc (-(2 * legendreK k)) (2 * legendreK k) := ⟨hν.1.le, hν.2.le⟩
  have hsgn_or : Real.sign νi = 1 ∨ Real.sign νi = -1 :=
    (Real.sign_apply_eq_of_ne_zero νi hν0).symm
  have hA1 : A1 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hA2 : A2 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hA3 : A3 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hF1F3 : F1 * F3 ≠ 0 := mul_ne_zero hF10.ne' (by linarith)
  have hprod : F1 * (F1 * F3)⁻¹ * F3 = 1 := by field_simp [hF10.ne', show F3 ≠ 0 by linarith]
  have h1F2 : 1 - (F1 * F3)⁻¹ ≠ 0 := by
    have hlt : F1 * F3 < 1 := by
      have := mul_lt_mul_of_pos_right hcase (by linarith : 0 < F3)
      rwa [inv_mul_cancel₀ (by linarith)] at this
    have hgt : 1 < (F1 * F3)⁻¹ := (one_lt_inv₀ (mul_pos hF10 (by linarith))).2 hlt
    linarith
  have ⟨_, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have hsigns := pencil_signs_a (Or.inl hδ) hF10 hF11 hF3 hcase hIcc hν0
  have hxC : paramA A1 A2 A3 k comp u0 ∈
      genCylinder (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) (-(1 - (F1 * F3)⁻¹)) := by
    rw [← cylinder2_eq_genCylinder]
    exact (paramA_mem_inter_cylinders hP hk.le hprod comp u0).1.2
  have hyC : paramA A1 A2 A3 k (!comp) (-u0 - νi) ∈
      genCylinder (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) (-(1 - (F1 * F3)⁻¹)) := by
    rw [← cylinder2_eq_genCylinder]
    exact (paramA_mem_inter_cylinders hP hk.le hprod (!comp) (-u0 - νi)).1.2
  have hxQ : paramA A1 A2 A3 k comp u0 ∈
      quadric (pencilA δ (lambdaA F1 F3 νi)) (pencilB δ F3 (lambdaA F1 F3 νi)) (pencilC δ F1)
        (pencilD F1 F3 (lambdaA F1 F3 νi)) := by
    rw [← pencilQuadric_eq_quadric]
    exact cylinder1_inter_cylinder3_subset_pencilQuadric δ F1 F3 _
      ⟨paramA_mem_cylinder1 hP hk.le hF10.ne' comp u0,
       paramA_mem_cylinder3 hP (by linarith) comp u0⟩
  have hα : -(F1 * F3)⁻¹ * δ 1 * δ 2 ≠ 0 := by
    rw [mul_assoc]
    exact mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hF1F3)) h12.ne
  rw [tauA_paramA hk hA1 hA2 hA3, realInvA_smul_eq δ F1 F3 νi _ hsgn_or]
  exact hypCylInvolution_eq_of_crossProduct_of_ne hxC hyC hα h01.ne (neg_ne_zero.2 h1F2)
    (Or.inr (paramA_sub_two_ne_zero hk hA3 comp u0 (-u0 - νi)))
    (dirVec_ne_zero_of_pos hxQ (mul_pos_of_neg_of_neg hsigns.1 hsigns.2.1)
      (mul_pos hsigns.2.2.1 (hsigns.2.2.2.2.1 hν)))
    (crossProduct_dirVec_paramA_eq_zero hδ hF10 hF11 hF3 hcase hP hsign hν hν0 comp u0)

/-- Step 2 (Case a): reversing the sign of `δ` in `realInvA` gives `tauA ... (-ν_i)`. -/
theorem realInvA_neg_paramA_eq_tauA {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 νi : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsign : 0 < A1 * A2 * A3)
    (hν : νi ∈ Set.Ioo (-(2 * legendreK (modA F1 F3))) (2 * legendreK (modA F1 F3)))
    (hν0 : νi ≠ 0) (comp : Bool) (u0 : ℝ) :
    let k := modA F1 F3
    realInvA ((-(Real.sign νi)) • δ) F1 F3 νi (paramA A1 A2 A3 k comp u0) =
      tauA A1 A2 A3 k (-νi) (paramA A1 A2 A3 k comp u0) := by
  intro k
  have hν_neg : -νi ∈ Set.Ioo (-(2 * legendreK k)) (2 * legendreK k) :=
    ⟨by linarith [hν.2], by linarith [hν.1]⟩
  have h := realInvA_paramA_eq_tauA hδ hF10 hF11 hF3 hcase hP hsign hν_neg (neg_ne_zero.2 hν0)
    comp u0
  dsimp only at h
  simp only [realInvA_apply, lambdaA_neg, Real.sign_neg] at h ⊢
  exact h

/-- Step 1 (Case b): on the parametrized intersection curve `paramB`, `realInvB (-sgn(ν_i) • δ)`
coincides with the elliptic ruling involution `tauB ... ν_i`. -/
theorem realInvB_paramB_eq_tauB {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 νi : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3))
    (hsign : 0 < B1 * B2 * B3)
    (hν : νi ∈ Set.Ioo (-(2 * legendreK (modB F1 F3))) (2 * legendreK (modB F1 F3)))
    (hν0 : νi ≠ 0) (comp : Bool) (u0 : ℝ) :
    let k := modB F1 F3
    realInvB ((-(Real.sign νi)) • δ) F1 F3 νi (paramB B1 B2 B3 k comp u0) =
      tauB B1 B2 B3 k νi (paramB B1 B2 B3 k comp u0) := by
  intro k
  have hk := modB_sq_lt_one hF11 hF3 hcase
  have hIcc : νi ∈ Set.Icc (-(2 * legendreK k)) (2 * legendreK k) := ⟨hν.1.le, hν.2.le⟩
  have hsgn_or : -(Real.sign νi) = 1 ∨ -(Real.sign νi) = -1 := by
    rcases Real.sign_apply_eq_of_ne_zero νi hν0 with h | h <;> simp [h]
  have hB1 : B1 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hB2 : B2 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hB3 : B3 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hF1F3 : F1 * F3 ≠ 0 := mul_ne_zero hF10.ne' (by linarith)
  have hprod : F1 * (F1 * F3)⁻¹ * F3 = 1 := by field_simp [hF10.ne', show F3 ≠ 0 by linarith]
  have h1F2 : 1 - (F1 * F3)⁻¹ ≠ 0 := by
    have hgt : 1 < F1 * F3 := by
      have := mul_lt_mul_of_pos_right hcase (by linarith : 0 < F3)
      rwa [inv_mul_cancel₀ (by linarith)] at this
    have hlt : (F1 * F3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    linarith
  have ⟨_, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have hsigns := pencil_signs_b (Or.inl hδ) hF10 hF11 hF3 hcase hIcc
  have hxC : paramB B1 B2 B3 k comp u0 ∈
      genCylinder (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) (-(1 - (F1 * F3)⁻¹)) := by
    rw [← cylinder2_eq_genCylinder]
    exact (paramB_mem_inter_cylinders hP hk.le hprod comp u0).1.2
  have hyC : paramB B1 B2 B3 k (!comp) (-u0 - νi) ∈
      genCylinder (-(F1 * F3)⁻¹ * δ 1 * δ 2) (δ 0 * δ 1) (-(1 - (F1 * F3)⁻¹)) := by
    rw [← cylinder2_eq_genCylinder]
    exact (paramB_mem_inter_cylinders hP hk.le hprod (!comp) (-u0 - νi)).1.2
  have hxQ : paramB B1 B2 B3 k comp u0 ∈
      quadric (pencilA δ (lambdaB F1 F3 νi)) (pencilB δ F3 (lambdaB F1 F3 νi)) (pencilC δ F1)
        (pencilD F1 F3 (lambdaB F1 F3 νi)) := by
    rw [← pencilQuadric_eq_quadric]
    exact cylinder1_inter_cylinder3_subset_pencilQuadric δ F1 F3 _
      ⟨paramB_mem_cylinder1 hP hF10.ne' comp u0,
       paramB_mem_cylinder3 hP hk.le (by linarith) comp u0⟩
  have hα : -(F1 * F3)⁻¹ * δ 1 * δ 2 ≠ 0 := by
    rw [mul_assoc]
    exact mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hF1F3)) h12.ne
  rw [tauB_paramB hk hB1 hB2 hB3, realInvB_smul_eq δ F1 F3 νi _ hsgn_or]
  exact hypCylInvolution1_eq_of_crossProduct_of_ne hxC hyC hα h01.ne (neg_ne_zero.2 h1F2)
    (Or.inl (paramB_sub_zero_ne_zero hk hB1 comp u0 (-u0 - νi)))
    (dirVec1_ne_zero_of_pos hxQ (mul_pos hsigns.2.2.1 hsigns.2.2.2.1)
      (mul_pos_of_neg_of_neg (hsigns.2.1 hν0) (hsigns.2.2.2.2.2.1 hν)))
    (crossProduct_dirVec1_paramB_eq_zero hδ hF10 hF11 hF3 hcase hP hsign hν hν0 comp u0)

/-- Step 2 (Case b): reversing the sign of `δ` in `realInvB` gives `tauB ... (-ν_i)`. -/
theorem realInvB_pos_paramB_eq_tauB {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 νi : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3))
    (hsign : 0 < B1 * B2 * B3)
    (hν : νi ∈ Set.Ioo (-(2 * legendreK (modB F1 F3))) (2 * legendreK (modB F1 F3)))
    (hν0 : νi ≠ 0) (comp : Bool) (u0 : ℝ) :
    let k := modB F1 F3
    realInvB (Real.sign νi • δ) F1 F3 νi (paramB B1 B2 B3 k comp u0) =
      tauB B1 B2 B3 k (-νi) (paramB B1 B2 B3 k comp u0) := by
  intro k
  have hν_neg : -νi ∈ Set.Ioo (-(2 * legendreK k)) (2 * legendreK k) :=
    ⟨by linarith [hν.2], by linarith [hν.1]⟩
  have h := realInvB_paramB_eq_tauB hδ hF10 hF11 hF3 hcase hP hsign hν_neg (neg_ne_zero.2 hν0)
    comp u0
  dsimp only at h
  simp only [realInvB_apply, lambdaB_neg, Real.sign_neg, neg_neg] at h ⊢
  exact h

/-! ### Invariance and involutivity of `realInvA` and `realInvB` on `H_i ∩ C_2` -/

/-- `realInvA (±δ)` maps `C_1 ∩ C_3` into `H_i ∩ C_2` (and in fact preserves `C_1 ∩ C_3`). -/
theorem realInvA_mem_inter {δ : Fin 3 → ℝ} {F1 F3 νi : ℝ} {x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹)
    (hν : νi ∈ Set.Ioo (-(2 * legendreK (modA F1 F3))) (2 * legendreK (modA F1 F3)))
    (hν0 : νi ≠ 0) (hx : x ∈ cylinder1 δ F1 ∩ cylinder3 δ F3) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    realInvA (s • δ) F1 F3 νi x ∈
      pencilQuadric δ F1 F3 (lambdaA F1 F3 νi) ∩ cylinder2 δ (F1 * F3)⁻¹ := by
  obtain ⟨A1, A2, A3, hP, hsign, u0, _, rfl⟩ :=
    exists_mem_Icc_paramA_true_eq hδ hF10 hF11 hF3 hcase hx
  have hk := modA_sq_lt_one hF11 hF3 hcase
  have hA1 : A1 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hA2 : A2 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hA3 : A3 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hprod : F1 * (F1 * F3)⁻¹ * F3 = 1 := by field_simp [hF10.ne', show F3 ≠ 0 by linarith]
  have hmem : ∀ c u, paramA A1 A2 A3 (modA F1 F3) c u ∈
      pencilQuadric δ F1 F3 (lambdaA F1 F3 νi) ∩ cylinder2 δ (F1 * F3)⁻¹ := fun c u ↦
    ⟨cylinder1_inter_cylinder3_subset_pencilQuadric δ F1 F3 _
      ⟨paramA_mem_cylinder1 hP hk.le hF10.ne' c u,
       paramA_mem_cylinder3 hP (by linarith) c u⟩,
     (paramA_mem_inter_cylinders hP hk.le hprod c u).1.2⟩
  have hsign_eq : s = Real.sign νi ∨ s = -(Real.sign νi) := by
    rcases hs with rfl | rfl <;> rcases Real.sign_apply_eq_of_ne_zero νi hν0 with h | h <;>
      simp [h]
  rcases hsign_eq with rfl | rfl
  · rw [realInvA_paramA_eq_tauA hδ hF10 hF11 hF3 hcase hP hsign hν hν0,
      tauA_paramA hk hA1 hA2 hA3]
    exact hmem _ _
  · rw [realInvA_neg_paramA_eq_tauA hδ hF10 hF11 hF3 hcase hP hsign hν hν0,
      tauA_paramA hk hA1 hA2 hA3]
    exact hmem _ _

/-- `realInvA (±δ)` is an involution on `C_1 ∩ C_3` in Case (a). -/
theorem realInvA_involutive {δ : Fin 3 → ℝ} {F1 F3 νi : ℝ} {x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹)
    (hν : νi ∈ Set.Ioo (-(2 * legendreK (modA F1 F3))) (2 * legendreK (modA F1 F3)))
    (hν0 : νi ≠ 0) (hx : x ∈ cylinder1 δ F1 ∩ cylinder3 δ F3) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    realInvA (s • δ) F1 F3 νi (realInvA (s • δ) F1 F3 νi x) = x := by
  obtain ⟨A1, A2, A3, hP, hsign, u0, _, rfl⟩ :=
    exists_mem_Icc_paramA_true_eq hδ hF10 hF11 hF3 hcase hx
  have hk := modA_sq_lt_one hF11 hF3 hcase
  have hA1 : A1 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hA2 : A2 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hA3 : A3 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hsign_eq : s = Real.sign νi ∨ s = -(Real.sign νi) := by
    rcases hs with rfl | rfl <;> rcases Real.sign_apply_eq_of_ne_zero νi hν0 with h | h <;>
      simp [h]
  rcases hsign_eq with rfl | rfl
  · rw [realInvA_paramA_eq_tauA hδ hF10 hF11 hF3 hcase hP hsign hν hν0,
      tauA_paramA hk hA1 hA2 hA3,
      realInvA_paramA_eq_tauA hδ hF10 hF11 hF3 hcase hP hsign hν hν0,
      tauA_paramA hk hA1 hA2 hA3, Bool.not_not]
    congr 1; ring
  · rw [realInvA_neg_paramA_eq_tauA hδ hF10 hF11 hF3 hcase hP hsign hν hν0,
      tauA_paramA hk hA1 hA2 hA3,
      realInvA_neg_paramA_eq_tauA hδ hF10 hF11 hF3 hcase hP hsign hν hν0,
      tauA_paramA hk hA1 hA2 hA3, Bool.not_not]
    congr 1; ring

/-- `realInvB (±δ)` maps `C_1 ∩ C_3` into `H_i ∩ C_2` (and in fact preserves `C_1 ∩ C_3`). -/
theorem realInvB_mem_inter {δ : Fin 3 → ℝ} {F1 F3 νi : ℝ} {x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1)
    (hν : νi ∈ Set.Ioo (-(2 * legendreK (modB F1 F3))) (2 * legendreK (modB F1 F3)))
    (hν0 : νi ≠ 0) (hx : x ∈ cylinder1 δ F1 ∩ cylinder3 δ F3) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    realInvB (s • δ) F1 F3 νi x ∈
      pencilQuadric δ F1 F3 (lambdaB F1 F3 νi) ∩ cylinder2 δ (F1 * F3)⁻¹ := by
  obtain ⟨B1, B2, B3, hP, hsign, u0, _, rfl⟩ :=
    exists_mem_Icc_paramB_true_eq hδ hF10 hF11 hF3 hcase hx
  have hk := modB_sq_lt_one hF11 hF3 hcase
  have hB1 : B1 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hB2 : B2 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hB3 : B3 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hprod : F1 * (F1 * F3)⁻¹ * F3 = 1 := by field_simp [hF10.ne', show F3 ≠ 0 by linarith]
  have hmem : ∀ c u, paramB B1 B2 B3 (modB F1 F3) c u ∈
      pencilQuadric δ F1 F3 (lambdaB F1 F3 νi) ∩ cylinder2 δ (F1 * F3)⁻¹ := fun c u ↦
    ⟨cylinder1_inter_cylinder3_subset_pencilQuadric δ F1 F3 _
      ⟨paramB_mem_cylinder1 hP hF10.ne' c u,
       paramB_mem_cylinder3 hP hk.le (by linarith) c u⟩,
     (paramB_mem_inter_cylinders hP hk.le hprod c u).1.2⟩
  have hsign_eq : s = -(Real.sign νi) ∨ s = Real.sign νi := by
    rcases hs with rfl | rfl <;> rcases Real.sign_apply_eq_of_ne_zero νi hν0 with h | h <;>
      simp [h]
  rcases hsign_eq with rfl | rfl
  · rw [realInvB_paramB_eq_tauB hδ hF10 hF11 hF3 hcase hP hsign hν hν0,
      tauB_paramB hk hB1 hB2 hB3]
    exact hmem _ _
  · rw [realInvB_pos_paramB_eq_tauB hδ hF10 hF11 hF3 hcase hP hsign hν hν0,
      tauB_paramB hk hB1 hB2 hB3]
    exact hmem _ _

/-- `realInvB (±δ)` is an involution on `C_1 ∩ C_3` in Case (b). -/
theorem realInvB_involutive {δ : Fin 3 → ℝ} {F1 F3 νi : ℝ} {x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1)
    (hν : νi ∈ Set.Ioo (-(2 * legendreK (modB F1 F3))) (2 * legendreK (modB F1 F3)))
    (hν0 : νi ≠ 0) (hx : x ∈ cylinder1 δ F1 ∩ cylinder3 δ F3) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    realInvB (s • δ) F1 F3 νi (realInvB (s • δ) F1 F3 νi x) = x := by
  obtain ⟨B1, B2, B3, hP, hsign, u0, _, rfl⟩ :=
    exists_mem_Icc_paramB_true_eq hδ hF10 hF11 hF3 hcase hx
  have hk := modB_sq_lt_one hF11 hF3 hcase
  have hB1 : B1 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hB2 : B2 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hB3 : B3 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hsign_eq : s = -(Real.sign νi) ∨ s = Real.sign νi := by
    rcases hs with rfl | rfl <;> rcases Real.sign_apply_eq_of_ne_zero νi hν0 with h | h <;>
      simp [h]
  rcases hsign_eq with rfl | rfl
  · rw [realInvB_paramB_eq_tauB hδ hF10 hF11 hF3 hcase hP hsign hν hν0,
      tauB_paramB hk hB1 hB2 hB3,
      realInvB_paramB_eq_tauB hδ hF10 hF11 hF3 hcase hP hsign hν hν0,
      tauB_paramB hk hB1 hB2 hB3, Bool.not_not]
    congr 1; ring
  · rw [realInvB_pos_paramB_eq_tauB hδ hF10 hF11 hF3 hcase hP hsign hν hν0,
      tauB_paramB hk hB1 hB2 hB3,
      realInvB_pos_paramB_eq_tauB hδ hF10 hF11 hF3 hcase hP hsign hν hν0,
      tauB_paramB hk hB1 hB2 hB3, Bool.not_not]
    congr 1; ring

/-! ### Main Theorem (`Thm:real_involution`): forward and inverse compositions -/

private theorem discreteEulerTop_neg_paramA {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsign : 0 < A1 * A2 * A3) (comp : Bool) (u0 : ℝ) :
    discreteEulerTop (-δ) (paramA A1 A2 A3 (modA F1 F3) comp u0) =
      paramA A1 A2 A3 (modA F1 F3) comp (u0 - ellipticStepA F1 F3) := by
  have hstep := isDETStep_paramA hδ hF10 hF11 hF3 hcase hP hsign comp (u0 - ellipticStepA F1 F3)
  rw [sub_add_cancel] at hstep
  have hback := (isDETStep_symm_neg δ _ _).1 hstep
  have hD : detDenom (-δ) (paramA A1 A2 A3 (modA F1 F3) comp u0) ≠ 0 := by
    have hD' := detDenom_paramA_pos hδ hF3 hP (!comp) (-u0)
    have hsym := (paramA_neg_not_and_discreteEulerTop δ A1 A2 A3 (modA F1 F3) comp u0).1
    rw [hsym, detDenom_reflect_z] at hD'
    exact hD'.ne'
  exact ((isDETStep_iff_eq_discreteEulerTop hD).1 hback).symm

private theorem discreteEulerTop_neg_paramB {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3))
    (hsign : 0 < B1 * B2 * B3) (comp : Bool) (u0 : ℝ) :
    discreteEulerTop (-δ) (paramB B1 B2 B3 (modB F1 F3) comp u0) =
      paramB B1 B2 B3 (modB F1 F3) comp (u0 - ellipticStepB F1 F3) := by
  have hstep := isDETStep_paramB hδ hF10 hF11 hF3 hcase hP hsign comp (u0 - ellipticStepB F1 F3)
  rw [sub_add_cancel] at hstep
  have hback := (isDETStep_symm_neg δ _ _).1 hstep
  have hD : detDenom (-δ) (paramB B1 B2 B3 (modB F1 F3) comp u0) ≠ 0 := by
    have hD' := detDenom_paramB_pos hδ hF10 hF11 hP (!comp) (-u0)
    have hsym := (paramB_neg_not_and_discreteEulerTop δ B1 B2 B3 (modB F1 F3) comp u0).1
    rw [hsym, detDenom_reflect_x] at hD'
    exact hD'.ne'
  exact ((isDETStep_iff_eq_discreteEulerTop hD).1 hback).symm

/-- Parametrized Case (a) version of `Thm:real_involution`: composing `realInvA (-sgn(ν_2) • δ)`
after `realInvA (sgn(ν_1) • δ)` equals `discreteEulerTop δ`, and inverting both signs gives
`discreteEulerTop (-δ)`. -/
theorem thm_real_involution_a_param {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 ν1 ν2 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsign : 0 < A1 * A2 * A3) (hsum : ν1 + ν2 = ellipticStepA F1 F3)
    (hν1 : ν1 ∈ Set.Ioo (-(2 * legendreK (modA F1 F3))) (2 * legendreK (modA F1 F3)))
    (hν10 : ν1 ≠ 0)
    (hν2 : ν2 ∈ Set.Ioo (-(2 * legendreK (modA F1 F3))) (2 * legendreK (modA F1 F3)))
    (hν20 : ν2 ≠ 0) (comp : Bool) (u0 : ℝ) :
    let X := paramA A1 A2 A3 (modA F1 F3) comp u0
    realInvA ((-(Real.sign ν2)) • δ) F1 F3 ν2
        (realInvA (Real.sign ν1 • δ) F1 F3 ν1 X) = discreteEulerTop δ X ∧
    realInvA (Real.sign ν2 • δ) F1 F3 ν2
        (realInvA ((-(Real.sign ν1)) • δ) F1 F3 ν1 X) = discreteEulerTop (-δ) X := by
  intro X
  have hk := modA_sq_lt_one hF11 hF3 hcase
  have hA1 : A1 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hA2 : A2 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hA3 : A3 ≠ 0 := fun h ↦ by simp [h] at hsign
  constructor
  · rw [realInvA_paramA_eq_tauA hδ hF10 hF11 hF3 hcase hP hsign hν1 hν10,
      tauA_paramA hk hA1 hA2 hA3,
      realInvA_neg_paramA_eq_tauA hδ hF10 hF11 hF3 hcase hP hsign hν2 hν20,
      tauA_paramA hk hA1 hA2 hA3, Bool.not_not,
      discreteEulerTop_paramA hδ hF10 hF11 hF3 hcase hP hsign comp u0]
    congr 1; linarith
  · rw [realInvA_neg_paramA_eq_tauA hδ hF10 hF11 hF3 hcase hP hsign hν1 hν10,
      tauA_paramA hk hA1 hA2 hA3,
      realInvA_paramA_eq_tauA hδ hF10 hF11 hF3 hcase hP hsign hν2 hν20,
      tauA_paramA hk hA1 hA2 hA3, Bool.not_not,
      discreteEulerTop_neg_paramA hδ hF10 hF11 hF3 hcase hP hsign comp u0]
    congr 1; linarith

/-- Parametrized Case (b) version of `Thm:real_involution`: composing `realInvB (sgn(ν_2) • δ)`
after `realInvB (-sgn(ν_1) • δ)` equals `discreteEulerTop δ`, and inverting both signs gives
`discreteEulerTop (-δ)`. -/
theorem thm_real_involution_b_param {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 ν1 ν2 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3))
    (hsign : 0 < B1 * B2 * B3) (hsum : ν1 + ν2 = ellipticStepB F1 F3)
    (hν1 : ν1 ∈ Set.Ioo (-(2 * legendreK (modB F1 F3))) (2 * legendreK (modB F1 F3)))
    (hν10 : ν1 ≠ 0)
    (hν2 : ν2 ∈ Set.Ioo (-(2 * legendreK (modB F1 F3))) (2 * legendreK (modB F1 F3)))
    (hν20 : ν2 ≠ 0) (comp : Bool) (u0 : ℝ) :
    let X := paramB B1 B2 B3 (modB F1 F3) comp u0
    realInvB (Real.sign ν2 • δ) F1 F3 ν2
        (realInvB ((-(Real.sign ν1)) • δ) F1 F3 ν1 X) = discreteEulerTop δ X ∧
    realInvB ((-(Real.sign ν2)) • δ) F1 F3 ν2
        (realInvB (Real.sign ν1 • δ) F1 F3 ν1 X) = discreteEulerTop (-δ) X := by
  intro X
  have hk := modB_sq_lt_one hF11 hF3 hcase
  have hB1 : B1 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hB2 : B2 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hB3 : B3 ≠ 0 := fun h ↦ by simp [h] at hsign
  constructor
  · rw [realInvB_paramB_eq_tauB hδ hF10 hF11 hF3 hcase hP hsign hν1 hν10,
      tauB_paramB hk hB1 hB2 hB3,
      realInvB_pos_paramB_eq_tauB hδ hF10 hF11 hF3 hcase hP hsign hν2 hν20,
      tauB_paramB hk hB1 hB2 hB3, Bool.not_not,
      discreteEulerTop_paramB hδ hF10 hF11 hF3 hcase hP hsign comp u0]
    congr 1; linarith
  · rw [realInvB_pos_paramB_eq_tauB hδ hF10 hF11 hF3 hcase hP hsign hν1 hν10,
      tauB_paramB hk hB1 hB2 hB3,
      realInvB_paramB_eq_tauB hδ hF10 hF11 hF3 hcase hP hsign hν2 hν20,
      tauB_paramB hk hB1 hB2 hB3, Bool.not_not,
      discreteEulerTop_neg_paramB hδ hF10 hF11 hF3 hcase hP hsign comp u0]
    congr 1; linarith

/-- Coordinate-free pointwise Case (a) version of `Thm:real_involution`: for any Case (a) point
`x ∈ ℝ^3` (`1 < conservedF2 δ x` and `1 < conservedF3 δ x`) and `ν_1 + ν_2 = ellipticStepA F1 F3`
with `ν_i ∈ (-2 K_a, 2 K_a) \ {0}`, `realInvA (-sgn(ν_2) • δ) ∘ realInvA (sgn(ν_1) • δ)` equals
`discreteEulerTop δ` at `x`, and inverting both signs gives `discreteEulerTop (-δ) x`. -/
theorem thm_real_involution_a {δ x : Fin 3 → ℝ} {ν1 ν2 : ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF2 : 1 < conservedF2 δ x) (hF3 : 1 < conservedF3 δ x)
    (hsum : ν1 + ν2 = ellipticStepA (conservedF1 δ x) (conservedF3 δ x))
    (hν1 : ν1 ∈ Set.Ioo (-(2 * legendreK (modA (conservedF1 δ x) (conservedF3 δ x))))
      (2 * legendreK (modA (conservedF1 δ x) (conservedF3 δ x))))
    (hν10 : ν1 ≠ 0)
    (hν2 : ν2 ∈ Set.Ioo (-(2 * legendreK (modA (conservedF1 δ x) (conservedF3 δ x))))
      (2 * legendreK (modA (conservedF1 δ x) (conservedF3 δ x))))
    (hν20 : ν2 ≠ 0) :
    let F1 := conservedF1 δ x; let F3 := conservedF3 δ x
    realInvA ((-(Real.sign ν2)) • δ) F1 F3 ν2
        (realInvA (Real.sign ν1 • δ) F1 F3 ν1 x) = discreteEulerTop δ x ∧
    realInvA (Real.sign ν2 • δ) F1 F3 ν2
        (realInvA ((-(Real.sign ν1)) • δ) F1 F3 ν1 x) = discreteEulerTop (-δ) x := by
  intro F1 F3
  have ⟨_, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, hd2, hF10, _, _, _⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hbounds := conservedF_bounds_of_standardSigns hδ h1
  have hcase : F1 < F3⁻¹ := hbounds.2.2.2.2.2.2.1.1 hF2
  have hF11 : F1 < 1 := hcase.trans (inv_lt_one_of_one_lt₀ hF3)
  have hx : x ∈ cylinder1 δ F1 ∩ cylinder3 δ F3 :=
    ⟨mem_cylinder1_of_conserved hd2.ne', mem_cylinder3_of_conserved (by linarith)⟩
  obtain ⟨A1, A2, A3, hP, hsign, u0, _, hu0⟩ :=
    exists_mem_Icc_paramA_true_eq hδ hF10 hF11 hF3 hcase hx
  rw [← hu0]
  exact thm_real_involution_a_param hδ hF10 hF11 hF3 hcase hP hsign hsum hν1 hν10 hν2 hν20 true u0

/-- Coordinate-free pointwise Case (b) version of `Thm:real_involution`: for any Case (b) point
`x ∈ ℝ^3` (`conservedF1 δ x < 1` and `conservedF2 δ x < 1`) and `ν_1 + ν_2 = ellipticStepB F1 F3`
with `ν_i ∈ (-2 K_b, 2 K_b) \ {0}`, `realInvB (sgn(ν_2) • δ) ∘ realInvB (-sgn(ν_1) • δ)` equals
`discreteEulerTop δ` at `x`, and inverting both signs gives `discreteEulerTop (-δ) x`. -/
theorem thm_real_involution_b {δ x : Fin 3 → ℝ} {ν1 ν2 : ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF1 : conservedF1 δ x < 1) (hF2 : conservedF2 δ x < 1)
    (hsum : ν1 + ν2 = ellipticStepB (conservedF1 δ x) (conservedF3 δ x))
    (hν1 : ν1 ∈ Set.Ioo (-(2 * legendreK (modB (conservedF1 δ x) (conservedF3 δ x))))
      (2 * legendreK (modB (conservedF1 δ x) (conservedF3 δ x))))
    (hν10 : ν1 ≠ 0)
    (hν2 : ν2 ∈ Set.Ioo (-(2 * legendreK (modB (conservedF1 δ x) (conservedF3 δ x))))
      (2 * legendreK (modB (conservedF1 δ x) (conservedF3 δ x))))
    (hν20 : ν2 ≠ 0) :
    let F1 := conservedF1 δ x; let F3 := conservedF3 δ x
    realInvB (Real.sign ν2 • δ) F1 F3 ν2
        (realInvB ((-(Real.sign ν1)) • δ) F1 F3 ν1 x) = discreteEulerTop δ x ∧
    realInvB ((-(Real.sign ν2)) • δ) F1 F3 ν2
        (realInvB (Real.sign ν1 • δ) F1 F3 ν1 x) = discreteEulerTop (-δ) x := by
  intro F1 F3
  have ⟨_, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, hd2, hF10, hF20, _, hprod⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hF3 : 1 < F3 := one_lt_F3_of_caseB hF10 hF1 hF20 hF2 hprod
  have hbounds := conservedF_bounds_of_standardSigns hδ h1
  have hcase : F3⁻¹ < F1 := hbounds.2.2.2.2.2.2.2.1 hF2
  have hx : x ∈ cylinder1 δ F1 ∩ cylinder3 δ F3 :=
    ⟨mem_cylinder1_of_conserved hd2.ne', mem_cylinder3_of_conserved (by linarith)⟩
  obtain ⟨B1, B2, B3, hP, hsign, u0, _, hu0⟩ :=
    exists_mem_Icc_paramB_true_eq hδ hF10 hF1 hF3 hcase hx
  rw [← hu0]
  exact thm_real_involution_b_param hδ hF10 hF1 hF3 hcase hP hsign hsum hν1 hν10 hν2 hν20 true u0

/-! ### Concrete non-vacuity witness -/

/-- Joint non-vacuity witness instantiating all hypotheses and conclusions of both
`thm_real_involution_a` and `thm_real_involution_b` on concrete non-degenerate points in `ℝ^3`. -/
theorem nonvacuity_thm_real_involution :
    let δ : Fin 3 → ℝ := ![-1 / 5, 3 / 10, -1 / 4]
    let Xa : Fin 3 → ℝ := ![1 / 2, 7 / 10, 2]
    let Xb : Fin 3 → ℝ := ![2, 7 / 10, 1 / 2]
    let F1a := conservedF1 δ Xa; let F3a := conservedF3 δ Xa
    let F1b := conservedF1 δ Xb; let F3b := conservedF3 δ Xb
    let νa := ellipticStepA F1a F3a / 2
    let νb := ellipticStepB F1b F3b / 2
    HasStandardSigns δ ∧
    (0 < 1 - δ 0 * δ 2 * Xa 1 ^ 2 ∧ 1 < conservedF2 δ Xa ∧ 1 < F3a ∧
      νa + νa = ellipticStepA F1a F3a ∧
      νa ∈ Set.Ioo (-(2 * legendreK (modA F1a F3a))) (2 * legendreK (modA F1a F3a)) ∧ νa ≠ 0 ∧
      realInvA ((-(Real.sign νa)) • δ) F1a F3a νa
        (realInvA (Real.sign νa • δ) F1a F3a νa Xa) = discreteEulerTop δ Xa ∧
      realInvA (Real.sign νa • δ) F1a F3a νa
        (realInvA ((-(Real.sign νa)) • δ) F1a F3a νa Xa) = discreteEulerTop (-δ) Xa) ∧
    (0 < 1 - δ 0 * δ 2 * Xb 1 ^ 2 ∧ F1b < 1 ∧ conservedF2 δ Xb < 1 ∧
      νb + νb = ellipticStepB F1b F3b ∧
      νb ∈ Set.Ioo (-(2 * legendreK (modB F1b F3b))) (2 * legendreK (modB F1b F3b)) ∧ νb ≠ 0 ∧
      realInvB (Real.sign νb • δ) F1b F3b νb
        (realInvB ((-(Real.sign νb)) • δ) F1b F3b νb Xb) = discreteEulerTop δ Xb ∧
      realInvB ((-(Real.sign νb)) • δ) F1b F3b νb
        (realInvB (Real.sign νb • δ) F1b F3b νb Xb) = discreteEulerTop (-δ) Xb) := by
  intro δ Xa Xb F1a F3a F1b F3b νa νb
  have hnw := nonvacuity_case_a_and_b
  have hδ : HasStandardSigns δ := hnw.1
  have h1a : 0 < 1 - δ 0 * δ 2 * Xa 1 ^ 2 := by
    norm_num [δ, Xa, cons_val_zero, cons_val_one, cons_val]
  have h1b : 0 < 1 - δ 0 * δ 2 * Xb 1 ^ 2 := by
    norm_num [δ, Xb, cons_val_zero, cons_val_one, cons_val]
  have hF1a0 : 0 < conservedF1 δ Xa := hnw.2.1.1
  have hF1a1 : conservedF1 δ Xa < 1 := hnw.2.1.2.1
  have hF3a : 1 < conservedF3 δ Xa := hnw.2.1.2.2.1
  have hcaseA : conservedF1 δ Xa < (conservedF3 δ Xa)⁻¹ := hnw.2.1.2.2.2.1
  have hF2a : 1 < conservedF2 δ Xa := hnw.2.1.2.2.2.2.1
  have hF1b0 : 0 < conservedF1 δ Xb := hnw.2.2.1
  have hF1b1 : conservedF1 δ Xb < 1 := hnw.2.2.2.1
  have hF3b : 1 < conservedF3 δ Xb := hnw.2.2.2.2.1
  have hcaseB : (conservedF3 δ Xb)⁻¹ < conservedF1 δ Xb := hnw.2.2.2.2.2.1
  have hF2b : conservedF2 δ Xb < 1 := hnw.2.2.2.2.2.2.1
  have hspecA := (ellipticStepA_spec hF1a0 hF1a1 hF3a hcaseA).1
  have hspecB := (ellipticStepB_spec hF1b0 hF1b1 hF3b hcaseB).1
  have hνa_Ioo : νa ∈ Set.Ioo (-(2 * legendreK (modA F1a F3a))) (2 * legendreK (modA F1a F3a)) :=
    ⟨by dsimp only [νa, F1a, F3a]; linarith [hspecA.1, hspecA.2],
     by dsimp only [νa, F1a, F3a]; linarith [hspecA.1, hspecA.2]⟩
  have hνa_ne : νa ≠ 0 := by dsimp only [νa, F1a, F3a]; linarith [hspecA.1]
  have hνb_Ioo : νb ∈ Set.Ioo (-(2 * legendreK (modB F1b F3b))) (2 * legendreK (modB F1b F3b)) :=
    ⟨by dsimp only [νb, F1b, F3b]; linarith [hspecB.1, hspecB.2],
     by dsimp only [νb, F1b, F3b]; linarith [hspecB.1, hspecB.2]⟩
  have hνb_ne : νb ≠ 0 := by dsimp only [νb, F1b, F3b]; linarith [hspecB.1]
  have hsuma : νa + νa = ellipticStepA F1a F3a := by dsimp only [νa]; ring
  have hsumb : νb + νb = ellipticStepB F1b F3b := by dsimp only [νb]; ring
  have hthmA := thm_real_involution_a hδ h1a hF2a hF3a hsuma hνa_Ioo hνa_ne hνa_Ioo hνa_ne
  have hthmB := thm_real_involution_b hδ h1b hF1b1 hF2b hsumb hνb_Ioo hνb_ne hνb_Ioo hνb_ne
  exact ⟨hδ, ⟨h1a, hF2a, hF3a, hsuma, hνa_Ioo, hνa_ne, hthmA.1, hthmA.2⟩,
    ⟨h1b, hF1b1, hF2b, hsumb, hνb_Ioo, hνb_ne, hthmB.1, hthmB.2⟩⟩

end Papers.arxiv_2206_12003

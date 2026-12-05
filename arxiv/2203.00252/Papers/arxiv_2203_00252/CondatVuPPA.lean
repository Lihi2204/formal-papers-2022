module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v1), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00252.CondatVuKernels

/-!
# Derivation of Bregman Condat–Vũ from the Bregman Proximal Point Method (Section 5.1.2)

Formalizes Section 5.1.2 of Xin Jiang and Lieven Vandenberghe,
*"Bregman three-operator splitting methods"* (`arXiv:2203.00252`), proved under standard Lean
axioms:

* Bregman proximal point method step `IsBregmanPPAStep` and sequence `IsBregmanPPASeq` `(e-bcv-ppa)`
  applied to the primal–dual optimality inclusion `(e-opt-cond)`, together with stationary-point
  equivalence `isBregmanPPAStep_self_iff_isOptimalPair`.
* Exact equivalence between one step of the Bregman proximal point method with `pdKernelPrimalCV`
  (resp. `pdKernelDualCV`) and `IsBregmanPrimalCVStep` `(e-bcv)` (resp. `IsBregmanDualCVStep`
  `(e-bcv-dual)`), unified in `isBregmanPPAStep_pdTildeKernelVariant_iff` `(e-bcv-fejer-prf)` and
  lifted to full iterate sequences in `isBregmanPPASeq_pdTildeKernelVariant_iff`.
-/

public section

noncomputable section

open Set
open TauCeti (fenchelConjugate subdifferential)
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00252

/-! ### Private Convex and Subdifferential Scaling Helpers -/

section PrivateHelpers

private lemma coe_mul_ne_bot' {X : Type*} {f : X → EReal} (hf_bot : ∀ z, f z ≠ ⊥)
    {c : ℝ} (hc : 0 < c) (z : X) : (c : EReal) * f z ≠ ⊥ := by
  cases hfz : f z with
  | bot => exact absurd hfz (hf_bot z)
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => rw [EReal.coe_mul_top_of_pos hc]; simp

private lemma convex_epigraph_coe_mul' {X : Type*} [AddCommMonoid X] [SMul ℝ X]
    {f : X → EReal} (hf_bot : ∀ z, f z ≠ ⊥)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) {c : ℝ} (hc : 0 < c) :
    Convex ℝ {p : X × ℝ | (c : EReal) * f p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a₁ a₂ ha₁ ha₂ hsum
  change (c : EReal) * f p₁.1 ≤ (p₁.2 : EReal) at hp₁
  change (c : EReal) * f p₂.1 ≤ (p₂.2 : EReal) at hp₂
  change (c : EReal) * f (a₁ • p₁ + a₂ • p₂).1 ≤ ((a₁ • p₁ + a₂ • p₂).2 : EReal)
  have hdiv {x : X} {r : ℝ} (hr : (c : EReal) * f x ≤ (r : EReal)) :
      ((x, r / c) : X × ℝ) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    change f x ≤ ((r / c : ℝ) : EReal)
    cases hfx : f x with
    | bot => exact absurd hfx (hf_bot x)
    | top => rw [hfx, EReal.coe_mul_top_of_pos hc] at hr; exact absurd hr (by simp)
    | coe s =>
      rw [hfx, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hr
      rw [EReal.coe_le_coe_iff, le_div_iff₀ hc]
      linarith
  have hconv := hf_conv (hdiv hp₁) (hdiv hp₂) ha₁ ha₂ hsum
  change f (a₁ • p₁.1 + a₂ • p₂.1) ≤ ((a₁ * (p₁.2 / c) + a₂ * (p₂.2 / c) : ℝ) : EReal) at hconv
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  cases hfc : f (a₁ • p₁.1 + a₂ • p₂.1) with
  | bot => exact absurd hfc (hf_bot _)
  | top => rw [hfc] at hconv; exact absurd hconv (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    rw [hfc, EReal.coe_le_coe_iff] at hconv
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hmul := mul_le_mul_of_nonneg_left hconv hc.le
    have halg : c * (a₁ * (p₁.2 / c) + a₂ * (p₂.2 / c)) = a₁ * p₁.2 + a₂ * p₂.2 := by
      field_simp [hc.ne']
    linarith

private lemma mem_subdifferential_smul_pos_iff' {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {f : X → EReal} {c : ℝ} (hc : 0 < c) {x g : X} :
    g ∈ subdifferential (innerₗ X) (fun z ↦ (c : EReal) * f z) x ↔
      c⁻¹ • g ∈ subdifferential (innerₗ X) f x := by
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  cases hfx : f x with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe rx =>
    simp only [← EReal.coe_mul, ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top,
      true_and]
    refine forall_congr' fun x' ↦ ?_
    cases hfx' : f x' with
    | top => simp [EReal.coe_mul_top_of_pos hc]
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_add, ← EReal.coe_add]
      exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _)),
        fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _))⟩
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        EReal.coe_le_coe_iff, innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right]
      have hne : c ≠ 0 := hc.ne'
      exact ⟨fun h ↦ by
          have := mul_le_mul_of_nonneg_left h (inv_pos.2 hc).le
          field_simp at this ⊢; linarith,
        fun h ↦ by
          have := mul_le_mul_of_nonneg_left h hc.le
          field_simp at this ⊢; linarith⟩

end PrivateHelpers

/-! ### Bregman Proximal Point Method and Primal/Dual Condat–Vũ Derivation -/

section BregmanPPADerivation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- One iteration of the Bregman proximal point method applied to the primal–dual monotone
optimality inclusion with primal–dual kernel `φPD : WithLp 2 (E × F) → EReal`:
`(∇φPD(x₀, z₀) - ∇φPD(x₁, z₁)).fst - Aᵀ z₁ - ∇h(x₁) ∈ ∂f(x₁)` and
`(∇φPD(x₀, z₀) - ∇φPD(x₁, z₁)).snd + A x₁ ∈ ∂g⋆(z₁)`. -/
def IsBregmanPPAStep (φPD : WithLp 2 (E × F) → EReal) (f : E → EReal) (g : F → EReal)
    (h : E → ℝ) (A : E →L[ℝ] F) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) : Prop :=
  let gdiff :=
    gradient (fun w : WithLp 2 (E × F) ↦ (φPD w).toReal) (WithLp.toLp 2 (x₀, z₀)) -
      gradient (fun w : WithLp 2 (E × F) ↦ (φPD w).toReal) (WithLp.toLp 2 (x₁, z₁))
  gdiff.fst - ContinuousLinearMap.adjoint A z₁ - gradient h x₁ ∈
      subdifferential (innerₗ E) f x₁ ∧
    gdiff.snd + A x₁ ∈ subdifferential (innerₗ F) (fenchelConjugate (innerₗ F) g) z₁

theorem isBregmanPPAStep_def (φPD : WithLp 2 (E × F) → EReal) (f : E → EReal) (g : F → EReal)
    (h : E → ℝ) (A : E →L[ℝ] F) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanPPAStep φPD f g h A x₀ z₀ x₁ z₁ ↔
      (gradient (fun w : WithLp 2 (E × F) ↦ (φPD w).toReal) (WithLp.toLp 2 (x₀, z₀)) -
          gradient (fun w : WithLp 2 (E × F) ↦ (φPD w).toReal) (WithLp.toLp 2 (x₁, z₁))).fst -
          ContinuousLinearMap.adjoint A z₁ - gradient h x₁ ∈
          subdifferential (innerₗ E) f x₁ ∧
        (gradient (fun w : WithLp 2 (E × F) ↦ (φPD w).toReal) (WithLp.toLp 2 (x₀, z₀)) -
            gradient (fun w : WithLp 2 (E × F) ↦ (φPD w).toReal) (WithLp.toLp 2 (x₁, z₁))).snd +
            A x₁ ∈
          subdifferential (innerₗ F) (fenchelConjugate (innerₗ F) g) z₁ :=
  (Iff.rfl)

@[simp, grind =] theorem isBregmanPPAStep_iff {φPD : WithLp 2 (E × F) → EReal}
    {f : E → EReal} {g : F → EReal} {h : E → ℝ} {A : E →L[ℝ] F}
    {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F} :
    IsBregmanPPAStep φPD f g h A x₀ z₀ x₁ z₁ ↔
      (gradient (fun w : WithLp 2 (E × F) ↦ (φPD w).toReal) (WithLp.toLp 2 (x₀, z₀)) -
          gradient (fun w : WithLp 2 (E × F) ↦ (φPD w).toReal) (WithLp.toLp 2 (x₁, z₁))).fst -
          ContinuousLinearMap.adjoint A z₁ - gradient h x₁ ∈
          subdifferential (innerₗ E) f x₁ ∧
        (gradient (fun w : WithLp 2 (E × F) ↦ (φPD w).toReal) (WithLp.toLp 2 (x₀, z₀)) -
            gradient (fun w : WithLp 2 (E × F) ↦ (φPD w).toReal) (WithLp.toLp 2 (x₁, z₁))).snd +
            A x₁ ∈
          subdifferential (innerₗ F) (fenchelConjugate (innerₗ F) g) z₁ :=
  (Iff.rfl)

/-- A pair `(x, z)` with `x ∈ D` is a fixed point of `IsBregmanPPAStep` if and only if it
satisfies the primal–dual optimality conditions `IsOptimalPair`. -/
theorem isBregmanPPAStep_self_iff_isOptimalPair (φPD : WithLp 2 (E × F) → EReal)
    {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F}
    {x : E} (hx : x ∈ D) (z : F) :
    IsBregmanPPAStep φPD f g h A x z x z ↔ IsOptimalPair f g D h A x z := by
  rw [isBregmanPPAStep_iff, isOptimalPair_iff, sub_self, WithLp.zero_fst, WithLp.zero_snd,
    zero_sub, zero_add, show -ContinuousLinearMap.adjoint A z - gradient h x =
      -(ContinuousLinearMap.adjoint A z + gradient h x) by abel]
  exact ⟨fun hsub ↦ ⟨hx, hsub⟩, fun hopt ↦ hopt.2⟩

/-- Sequence of Bregman proximal point iterates on the product interior domain with starting
point `x 0 ∈ interior (effDom φP) ∩ D` and `z 0 ∈ interior (effDom φD)`. -/
def IsBregmanPPASeq (φP : E → EReal) (φD : F → EReal) (φPD : WithLp 2 (E × F) → EReal)
    (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (x : ℕ → E) (z : ℕ → F) : Prop :=
  x 0 ∈ interior (effDom φP) ∩ D ∧ z 0 ∈ interior (effDom φD) ∧
    ∀ k : ℕ, x (k + 1) ∈ interior (effDom φP) ∧ z (k + 1) ∈ interior (effDom φD) ∧
      IsBregmanPPAStep φPD f g h A (x k) (z k) (x (k + 1)) (z (k + 1))

theorem isBregmanPPASeq_def (φP : E → EReal) (φD : F → EReal) (φPD : WithLp 2 (E × F) → EReal)
    (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (x : ℕ → E) (z : ℕ → F) :
    IsBregmanPPASeq φP φD φPD f g D h A x z ↔
      x 0 ∈ interior (effDom φP) ∩ D ∧ z 0 ∈ interior (effDom φD) ∧
        ∀ k : ℕ, x (k + 1) ∈ interior (effDom φP) ∧ z (k + 1) ∈ interior (effDom φD) ∧
          IsBregmanPPAStep φPD f g h A (x k) (z k) (x (k + 1)) (z (k + 1)) :=
  (Iff.rfl)

@[simp, grind =] theorem isBregmanPPASeq_iff {φP : E → EReal} {φD : F → EReal}
    {φPD : WithLp 2 (E × F) → EReal} {f : E → EReal} {g : F → EReal}
    {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F} {x : ℕ → E} {z : ℕ → F} :
    IsBregmanPPASeq φP φD φPD f g D h A x z ↔
      x 0 ∈ interior (effDom φP) ∩ D ∧ z 0 ∈ interior (effDom φD) ∧
        ∀ k : ℕ, x (k + 1) ∈ interior (effDom φP) ∧ z (k + 1) ∈ interior (effDom φD) ∧
          IsBregmanPPAStep φPD f g h A (x k) (z k) (x (k + 1)) (z (k + 1)) :=
  (Iff.rfl)

/-- Derivation of the Bregman primal Condat–Vũ step from the Bregman proximal point method:
with primal–dual kernel `pdKernelPrimalCV`, a Bregman proximal point step with interior iterate
membership is equivalent to `IsBregmanPrimalCVStep`. -/
theorem isBregmanPPAStep_pdKernelPrimalCV_iff {φP : E → EReal} {φD : F → EReal}
    {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hφP_bot : ∀ x, φP x ≠ ⊥) (hφD_bot : ∀ z, φD z ≠ ⊥)
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun x ↦ (φP x).toReal))
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun z ↦ (φD z).toReal))
    (hφP_diff : ∀ x ∈ interior (effDom φP), DifferentiableAt ℝ (fun u ↦ (φP u).toReal) x)
    (hφD_diff : ∀ z ∈ interior (effDom φD), DifferentiableAt ℝ (fun v ↦ (φD v).toReal) z)
    (hdom : effDom φP ⊆ D) (hh_diff : ∀ x ∈ D, DifferentiableAt ℝ h x)
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤)
    {x₀ : E} {z₀ : F} (hx₀ : x₀ ∈ interior (effDom φP)) (hz₀ : z₀ ∈ interior (effDom φD))
    (x₁ : E) (z₁ : F) :
    (x₁ ∈ interior (effDom φP) ∧ z₁ ∈ interior (effDom φD) ∧
      IsBregmanPPAStep (pdKernelPrimalCV φP φD h A τ σ) f g h A x₀ z₀ x₁ z₁) ↔
      IsBregmanPrimalCVStep φP φD f g h A τ σ x₀ z₀ x₁ z₁ := by
  obtain ⟨y₀, hy₀⟩ := hg_prop
  have hgs_bot : ∀ z, fenchelConjugate (innerₗ F) g z ≠ ⊥ := fun z ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ z
  have hgs_conv : Convex ℝ {p : F × ℝ | fenchelConjugate (innerₗ F) g p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ F) g
  have hpx := isBregmanProx_iff_mem_subdifferential hφP_conv hφP_diff
    (coe_mul_ne_bot' hf_bot hτ) (convex_epigraph_coe_mul' hf_bot hf_conv hτ) hx₀
    (τ • (ContinuousLinearMap.adjoint A z₀ + gradient h x₀)) x₁
  have hpz := isBregmanProx_iff_mem_subdifferential hφD_conv hφD_diff
    (coe_mul_ne_bot' hgs_bot hσ) (convex_epigraph_coe_mul' hgs_bot hgs_conv hσ) hz₀
    (-(σ • A (2 • x₁ - x₀))) z₁
  rw [isBregmanPrimalCVStep_def, hpx, hpz, mem_subdifferential_smul_pos_iff' hτ,
    mem_subdifferential_smul_pos_iff' hσ]
  have hgrad₀ := (hasGradientAt_pdKernelPrimalCV_toReal (h := h) (A := A) (τ := τ) (σ := σ)
    hφP_bot hφD_bot (u := WithLp.toLp 2 (x₀, z₀)) hx₀ hz₀ (hφP_diff _ hx₀) (hφD_diff _ hz₀)
    (hh_diff _ (hdom (interior_subset hx₀)))).gradient
  constructor
  · rintro ⟨hx₁, hz₁, hppa⟩
    have hgrad₁ := (hasGradientAt_pdKernelPrimalCV_toReal (h := h) (A := A) (τ := τ) (σ := σ)
      hφP_bot hφD_bot (u := WithLp.toLp 2 (x₁, z₁)) hx₁ hz₁ (hφP_diff _ hx₁) (hφD_diff _ hz₁)
      (hh_diff _ (hdom (interior_subset hx₁)))).gradient
    rw [isBregmanPPAStep_def, hgrad₀, hgrad₁] at hppa
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd] at hppa
    refine ⟨⟨hx₁, ?_⟩, ⟨hz₁, ?_⟩⟩
    · have hEq₁ : τ⁻¹ • (gradient (fun u ↦ (φP u).toReal) x₀ -
          gradient (fun u ↦ (φP u).toReal) x₁ -
          τ • (ContinuousLinearMap.adjoint A z₀ + gradient h x₀)) =
        τ⁻¹ • gradient (fun u ↦ (φP u).toReal) x₀ - ContinuousLinearMap.adjoint A z₀ -
          gradient h x₀ -
        (τ⁻¹ • gradient (fun u ↦ (φP u).toReal) x₁ - ContinuousLinearMap.adjoint A z₁ -
          gradient h x₁) -
        ContinuousLinearMap.adjoint A z₁ - gradient h x₁ := by
        rw [smul_sub, smul_sub, inv_smul_smul₀ hτ.ne']
        abel
      rw [hEq₁]
      exact hppa.1
    · have hEq₂ : σ⁻¹ • (gradient (fun v ↦ (φD v).toReal) z₀ -
          gradient (fun v ↦ (φD v).toReal) z₁ -
          -(σ • A (2 • x₁ - x₀))) =
        σ⁻¹ • gradient (fun v ↦ (φD v).toReal) z₀ - A x₀ -
        (σ⁻¹ • gradient (fun v ↦ (φD v).toReal) z₁ - A x₁) + A x₁ := by
        rw [sub_neg_eq_add, smul_add, smul_sub, inv_smul_smul₀ hσ.ne', map_sub, map_nsmul,
          two_nsmul]
        abel
      rw [hEq₂]
      exact hppa.2
  · rintro ⟨⟨hx₁, hsub₁⟩, ⟨hz₁, hsub₂⟩⟩
    have hgrad₁ := (hasGradientAt_pdKernelPrimalCV_toReal (h := h) (A := A) (τ := τ) (σ := σ)
      hφP_bot hφD_bot (u := WithLp.toLp 2 (x₁, z₁)) hx₁ hz₁ (hφP_diff _ hx₁) (hφD_diff _ hz₁)
      (hh_diff _ (hdom (interior_subset hx₁)))).gradient
    refine ⟨hx₁, hz₁, ?_⟩
    rw [isBregmanPPAStep_def, hgrad₀, hgrad₁]
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    refine ⟨?_, ?_⟩
    · have hEq₁ : τ⁻¹ • gradient (fun u ↦ (φP u).toReal) x₀ - ContinuousLinearMap.adjoint A z₀ -
          gradient h x₀ -
        (τ⁻¹ • gradient (fun u ↦ (φP u).toReal) x₁ - ContinuousLinearMap.adjoint A z₁ -
          gradient h x₁) -
        ContinuousLinearMap.adjoint A z₁ - gradient h x₁ =
        τ⁻¹ • (gradient (fun u ↦ (φP u).toReal) x₀ -
          gradient (fun u ↦ (φP u).toReal) x₁ -
          τ • (ContinuousLinearMap.adjoint A z₀ + gradient h x₀)) := by
        rw [smul_sub, smul_sub, inv_smul_smul₀ hτ.ne']
        abel
      rw [hEq₁]
      exact hsub₁
    · have hEq₂ : σ⁻¹ • gradient (fun v ↦ (φD v).toReal) z₀ - A x₀ -
        (σ⁻¹ • gradient (fun v ↦ (φD v).toReal) z₁ - A x₁) + A x₁ =
        σ⁻¹ • (gradient (fun v ↦ (φD v).toReal) z₀ -
          gradient (fun v ↦ (φD v).toReal) z₁ -
          -(σ • A (2 • x₁ - x₀))) := by
        rw [sub_neg_eq_add, smul_add, smul_sub, inv_smul_smul₀ hσ.ne', map_sub, map_nsmul,
          two_nsmul]
        abel
      rw [hEq₂]
      exact hsub₂

/-- Derivation of the Bregman dual Condat–Vũ step from the Bregman proximal point method:
with primal–dual kernel `pdKernelDualCV`, a Bregman proximal point step with interior iterate
membership is equivalent to `IsBregmanDualCVStep`. -/
theorem isBregmanPPAStep_pdKernelDualCV_iff {φP : E → EReal} {φD : F → EReal}
    {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hφP_bot : ∀ x, φP x ≠ ⊥) (hφD_bot : ∀ z, φD z ≠ ⊥)
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun x ↦ (φP x).toReal))
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun z ↦ (φD z).toReal))
    (hφP_diff : ∀ x ∈ interior (effDom φP), DifferentiableAt ℝ (fun u ↦ (φP u).toReal) x)
    (hφD_diff : ∀ z ∈ interior (effDom φD), DifferentiableAt ℝ (fun v ↦ (φD v).toReal) z)
    (hdom : effDom φP ⊆ D) (hh_diff : ∀ x ∈ D, DifferentiableAt ℝ h x)
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤)
    {x₀ : E} {z₀ : F} (hx₀ : x₀ ∈ interior (effDom φP)) (hz₀ : z₀ ∈ interior (effDom φD))
    (x₁ : E) (z₁ : F) :
    (x₁ ∈ interior (effDom φP) ∧ z₁ ∈ interior (effDom φD) ∧
      IsBregmanPPAStep (pdKernelDualCV φP φD h A τ σ) f g h A x₀ z₀ x₁ z₁) ↔
      IsBregmanDualCVStep φP φD f g h A τ σ x₀ z₀ x₁ z₁ := by
  obtain ⟨y₀, hy₀⟩ := hg_prop
  have hgs_bot : ∀ z, fenchelConjugate (innerₗ F) g z ≠ ⊥ := fun z ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ z
  have hgs_conv : Convex ℝ {p : F × ℝ | fenchelConjugate (innerₗ F) g p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ F) g
  have hpx := isBregmanProx_iff_mem_subdifferential hφP_conv hφP_diff
    (coe_mul_ne_bot' hf_bot hτ) (convex_epigraph_coe_mul' hf_bot hf_conv hτ) hx₀
    (τ • (ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀)) x₁
  have hpz := isBregmanProx_iff_mem_subdifferential hφD_conv hφD_diff
    (coe_mul_ne_bot' hgs_bot hσ) (convex_epigraph_coe_mul' hgs_bot hgs_conv hσ) hz₀
    (-(σ • A x₀)) z₁
  rw [isBregmanDualCVStep_def, hpz, hpx, mem_subdifferential_smul_pos_iff' hτ,
    mem_subdifferential_smul_pos_iff' hσ]
  have hgrad₀ := (hasGradientAt_pdKernelDualCV_toReal (h := h) (A := A) (τ := τ) (σ := σ)
    hφP_bot hφD_bot (u := WithLp.toLp 2 (x₀, z₀)) hx₀ hz₀ (hφP_diff _ hx₀) (hφD_diff _ hz₀)
    (hh_diff _ (hdom (interior_subset hx₀)))).gradient
  constructor
  · rintro ⟨hx₁, hz₁, hppa⟩
    have hgrad₁ := (hasGradientAt_pdKernelDualCV_toReal (h := h) (A := A) (τ := τ) (σ := σ)
      hφP_bot hφD_bot (u := WithLp.toLp 2 (x₁, z₁)) hx₁ hz₁ (hφP_diff _ hx₁) (hφD_diff _ hz₁)
      (hh_diff _ (hdom (interior_subset hx₁)))).gradient
    rw [isBregmanPPAStep_def, hgrad₀, hgrad₁] at hppa
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd] at hppa
    refine ⟨⟨hz₁, ?_⟩, ⟨hx₁, ?_⟩⟩
    · have hEq₂ : σ⁻¹ • (gradient (fun v ↦ (φD v).toReal) z₀ -
          gradient (fun v ↦ (φD v).toReal) z₁ - -(σ • A x₀)) =
        σ⁻¹ • gradient (fun v ↦ (φD v).toReal) z₀ + A x₀ -
        (σ⁻¹ • gradient (fun v ↦ (φD v).toReal) z₁ + A x₁) + A x₁ := by
        rw [sub_neg_eq_add, smul_add, smul_sub, inv_smul_smul₀ hσ.ne']
        abel
      rw [hEq₂]
      exact hppa.2
    · have hEq₁ : τ⁻¹ • (gradient (fun u ↦ (φP u).toReal) x₀ -
          gradient (fun u ↦ (φP u).toReal) x₁ -
          τ • (ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀)) =
        τ⁻¹ • gradient (fun u ↦ (φP u).toReal) x₀ + ContinuousLinearMap.adjoint A z₀ -
          gradient h x₀ -
        (τ⁻¹ • gradient (fun u ↦ (φP u).toReal) x₁ + ContinuousLinearMap.adjoint A z₁ -
          gradient h x₁) -
        ContinuousLinearMap.adjoint A z₁ - gradient h x₁ := by
        rw [smul_sub, smul_sub, inv_smul_smul₀ hτ.ne', map_sub, map_nsmul, two_nsmul]
        abel
      rw [hEq₁]
      exact hppa.1
  · rintro ⟨⟨hz₁, hsub₂⟩, ⟨hx₁, hsub₁⟩⟩
    have hgrad₁ := (hasGradientAt_pdKernelDualCV_toReal (h := h) (A := A) (τ := τ) (σ := σ)
      hφP_bot hφD_bot (u := WithLp.toLp 2 (x₁, z₁)) hx₁ hz₁ (hφP_diff _ hx₁) (hφD_diff _ hz₁)
      (hh_diff _ (hdom (interior_subset hx₁)))).gradient
    refine ⟨hx₁, hz₁, ?_⟩
    rw [isBregmanPPAStep_def, hgrad₀, hgrad₁]
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    refine ⟨?_, ?_⟩
    · have hEq₁ : τ⁻¹ • gradient (fun u ↦ (φP u).toReal) x₀ + ContinuousLinearMap.adjoint A z₀ -
          gradient h x₀ -
        (τ⁻¹ • gradient (fun u ↦ (φP u).toReal) x₁ + ContinuousLinearMap.adjoint A z₁ -
          gradient h x₁) -
        ContinuousLinearMap.adjoint A z₁ - gradient h x₁ =
        τ⁻¹ • (gradient (fun u ↦ (φP u).toReal) x₀ -
          gradient (fun u ↦ (φP u).toReal) x₁ -
          τ • (ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀)) := by
        rw [smul_sub, smul_sub, inv_smul_smul₀ hτ.ne', map_sub, map_nsmul, two_nsmul]
        abel
      rw [hEq₁]
      exact hsub₁
    · have hEq₂ : σ⁻¹ • gradient (fun v ↦ (φD v).toReal) z₀ + A x₀ -
        (σ⁻¹ • gradient (fun v ↦ (φD v).toReal) z₁ + A x₁) + A x₁ =
        σ⁻¹ • (gradient (fun v ↦ (φD v).toReal) z₀ -
          gradient (fun v ↦ (φD v).toReal) z₁ - -(σ • A x₀)) := by
        rw [sub_neg_eq_add, smul_add, smul_sub, inv_smul_smul₀ hσ.ne']
        abel
      rw [hEq₂]
      exact hsub₂

/-- Unified derivation of `IsUnifiedBregmanCVStep` from `IsBregmanPPAStep` with primal–dual kernel
`pdTildeKernelVariant variant`. -/
theorem isBregmanPPAStep_pdTildeKernelVariant_iff (variant : BregmanCVVariant)
    {φP : E → EReal} {φD : F → EReal}
    {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hφP_bot : ∀ x, φP x ≠ ⊥) (hφD_bot : ∀ z, φD z ≠ ⊥)
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun x ↦ (φP x).toReal))
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun z ↦ (φD z).toReal))
    (hφP_diff : ∀ x ∈ interior (effDom φP), DifferentiableAt ℝ (fun u ↦ (φP u).toReal) x)
    (hφD_diff : ∀ z ∈ interior (effDom φD), DifferentiableAt ℝ (fun v ↦ (φD v).toReal) z)
    (hdom : effDom φP ⊆ D) (hh_diff : ∀ x ∈ D, DifferentiableAt ℝ h x)
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤)
    {x₀ : E} {z₀ : F} (hx₀ : x₀ ∈ interior (effDom φP)) (hz₀ : z₀ ∈ interior (effDom φD))
    (x₁ : E) (z₁ : F) :
    (x₁ ∈ interior (effDom φP) ∧ z₁ ∈ interior (effDom φD) ∧
      IsBregmanPPAStep (pdTildeKernelVariant variant φP φD h A τ σ) f g h A x₀ z₀ x₁ z₁) ↔
      IsUnifiedBregmanCVStep variant φP φD f g h A τ σ x₀ z₀ x₁ z₁ := by
  cases variant with
  | primal =>
    simpa using isBregmanPPAStep_pdKernelPrimalCV_iff hτ hσ hφP_bot hφD_bot hφP_conv hφD_conv
      hφP_diff hφD_diff hdom hh_diff hf_bot hf_conv hg_prop hx₀ hz₀ x₁ z₁
  | dual =>
    simpa using isBregmanPPAStep_pdKernelDualCV_iff hτ hσ hφP_bot hφD_bot hφP_conv hφD_conv
      hφP_diff hφD_diff hdom hh_diff hf_bot hf_conv hg_prop hx₀ hz₀ x₁ z₁

/-- Sequence-level equivalence between `IsBregmanPPASeq` with `pdTildeKernelVariant variant` and
`IsUnifiedBregmanCVSeq variant`. -/
theorem isBregmanPPASeq_pdTildeKernelVariant_iff (variant : BregmanCVVariant)
    {φP : E → EReal} {φD : F → EReal}
    {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hφP_bot : ∀ x, φP x ≠ ⊥) (hφD_bot : ∀ z, φD z ≠ ⊥)
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun x ↦ (φP x).toReal))
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun z ↦ (φD z).toReal))
    (hφP_diff : ∀ x ∈ interior (effDom φP), DifferentiableAt ℝ (fun u ↦ (φP u).toReal) x)
    (hφD_diff : ∀ z ∈ interior (effDom φD), DifferentiableAt ℝ (fun v ↦ (φD v).toReal) z)
    (hdom : effDom φP ⊆ D) (hh_diff : ∀ x ∈ D, DifferentiableAt ℝ h x)
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤)
    (x : ℕ → E) (z : ℕ → F) :
    IsBregmanPPASeq φP φD (pdTildeKernelVariant variant φP φD h A τ σ) f g D h A x z ↔
      IsUnifiedBregmanCVSeq variant φP φD f g D h A τ σ x z := by
  constructor
  · rintro ⟨hx₀, hz₀, hstep⟩
    have hint : ∀ k : ℕ, x k ∈ interior (effDom φP) ∧ z k ∈ interior (effDom φD) := fun k ↦ by
      cases k with
      | zero => exact ⟨hx₀.1, hz₀⟩
      | succ n => exact ⟨(hstep n).1, (hstep n).2.1⟩
    rw [isUnifiedBregmanCVSeq_def]
    refine ⟨hx₀, hz₀, fun k ↦ ?_⟩
    exact (isBregmanPPAStep_pdTildeKernelVariant_iff variant hτ hσ hφP_bot hφD_bot hφP_conv
      hφD_conv hφP_diff hφD_diff hdom hh_diff hf_bot hf_conv hg_prop
      (hint k).1 (hint k).2 (x (k + 1)) (z (k + 1))).1 (hstep k)
  · intro hseq
    have hint := (isUnifiedBregmanCVSeq_mem_interior hseq).1
    rw [isUnifiedBregmanCVSeq_def] at hseq
    obtain ⟨hx₀, hz₀, hstep⟩ := hseq
    refine ⟨hx₀, hz₀, fun k ↦ ?_⟩
    exact (isBregmanPPAStep_pdTildeKernelVariant_iff variant hτ hσ hφP_bot hφD_bot hφP_conv
      hφD_conv hφP_diff hφD_diff hdom hh_diff hf_bot hf_conv hg_prop
      (hint k).1 (hint k).2 (x (k + 1)) (z (k + 1))).2 (hstep k)

end BregmanPPADerivation

end Papers.arxiv_2203_00252

end

end

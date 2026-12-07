module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v4), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00252.BregmanPD3O
public import Papers.arxiv_2203_00252.CondatVuModel

/-!
# Specializations of Bregman Condat–Vũ Splitting and Errata Counterexamples (Section 5.3)

Formalizes all algorithmic reductions in Figures 5 (`t-sum-bcv`) and 6 (`t-sum-bcv-dual`) of
Section 5.3 of Xin Jiang and Lieven Vandenberghe, *"Bregman three-operator splitting methods"*
(`arXiv:2203.00252`), proved under standard Lean axioms, together with a Lean-verified
counterexample for the sign misprint in `(e-bjv)` and `(e-bspg)`:

* **Primal reductions (Figure 5)**: `h = 0` (`isBregmanPrimalCVStep_zero_h_iff` to
  `IsBregmanPDHGStep`), `g = 0` (`isBregmanPrimalCVStep_zero_g_snd` and
  `isBregmanPrimalCVStep_zero_g_iff` to Bregman proximal gradient), `f = 0`
  (`IsBregmanShiftedLVStep`, correcting `(e-bjv)` to `+ Aᵀ z₀`), `A = I`
  (`IsReducedBregmanPrimalCVStep`), general-stepsize Bregman Douglas–Rachford
  `IsBregmanGenDRSStep` (specializing at `σ = 1 / τ` to `IsBregmanDRSStep`), and
  `IsBregmanShiftedPGStep` (correcting `(e-bspg)` to `+ z₀`).
* **Dual reductions (Figure 6)**: `IsBregmanDualPDHGStep` (`h = 0`), `g = 0`
  (`isBregmanDualCVStep_zero_g_snd` and `isBregmanDualCVStep_zero_g_iff`), `f = 0`
  (`IsBregmanDualShiftedLVStep` `(e-bjv-dual)`), `A = I` (`IsReducedBregmanDualCVStep`),
  `IsBregmanDualDRSStep`, and `IsReducedBregmanDualShiftedLVStep` `(e-bspg-dual)`.
* **Errata counterexample (`bregmanShiftedLV_printed_sign_counterexample`)**: shows on `ℝ` under
  all standing assumptions that the printed `- Aᵀ z₀` / `- z₀` sign in `(e-bjv)` and `(e-bspg)`
  moves an optimal primal–dual fixed point `(1, 1)` to `x₁ = 2 ≠ 1` and violates
  `IsBregmanPrimalCVStep`, whereas the corrected `+ Aᵀ z₀` / `+ z₀` updates preserve `(1, 1)`.
-/

public section

noncomputable section

open Set
open TauCeti (fenchelConjugate)
open VariationalAnalysis (InGamma0 halfNormSq charIndicator)
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00252

section PrivateHelpers

private lemma gradient_const_zero' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E) : gradient (fun _ : E ↦ (0 : ℝ)) u = 0 := by
  have hg : HasGradientAt (fun _ : E ↦ (0 : ℝ)) (0 : E) u := by
    rw [hasGradientAt_iff_hasFDerivAt]; simpa using hasFDerivAt_const (0 : ℝ) u
  exact hg.gradient

private lemma isBregmanProx_zero_g_snd {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φD : F → EReal} {σ : ℝ} (hσ : 0 < σ) {z₀ : F} {a : F} {z₁ : F}
    (hprox : IsBregmanProx φD (fun v ↦ (σ : EReal) *
      fenchelConjugate (innerₗ F) (fun _ : F ↦ (0 : EReal)) v) z₀ a z₁) :
    z₁ = 0 := by
  rw [VariationalAnalysis.fenchelConjugate_const_zero, isBregmanProx_iff] at hprox
  have hz_dom := hprox.1.1
  by_contra hne
  rw [mem_effDom_iff, VariationalAnalysis.charIndicator_of_notMem (by simpa using hne),
    EReal.coe_mul_top_of_pos hσ] at hz_dom
  exact hz_dom rfl

private lemma isBregmanProx_zero_g_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φD : F → EReal} {σ : ℝ} (hσ : 0 < σ) (h0_int : (0 : F) ∈ interior (effDom φD))
    (z₀ a z₁ : F) :
    IsBregmanProx φD (fun v ↦ (σ : EReal) *
      fenchelConjugate (innerₗ F) (fun _ : F ↦ (0 : EReal)) v) z₀ a z₁ ↔ z₁ = 0 := by
  rw [VariationalAnalysis.fenchelConjugate_const_zero, isBregmanProx_iff]
  refine ⟨fun ⟨⟨hz_dom, _⟩, _⟩ ↦ ?_, ?_⟩
  · by_contra hne
    rw [mem_effDom_iff, VariationalAnalysis.charIndicator_of_notMem (by simpa using hne),
      EReal.coe_mul_top_of_pos hσ] at hz_dom
    exact hz_dom rfl
  · rintro rfl
    refine ⟨⟨?_, h0_int⟩, fun v hv ↦ ?_⟩
    · rw [mem_effDom_iff, VariationalAnalysis.charIndicator_of_mem (mem_singleton 0), mul_zero]
      exact EReal.coe_ne_top 0
    · have hv0 : v = 0 := by
        by_contra hne
        have hdom := hv.1
        rw [mem_effDom_iff, VariationalAnalysis.charIndicator_of_notMem (by simpa using hne),
          EReal.coe_mul_top_of_pos hσ] at hdom
        exact hdom rfl
      subst hv0
      exact le_rfl

private lemma isBregmanProx_zero_f_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φP : E → EReal} {τ : ℝ} (hτ : 0 < τ) (x₀ a x₁ : E) :
    IsBregmanProx φP (fun _ : E ↦ (τ : EReal) * (0 : EReal)) x₀ (τ • a) x₁ ↔
      x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
        ⟪a, x₁⟫_ℝ + (1 / τ) * bregmanDist φP x₁ x₀ ≤
          ⟪a, x⟫_ℝ + (1 / τ) * bregmanDist φP x x₀ := by
  rw [isBregmanProx_iff]
  have hdom : effDom (fun _ : E ↦ (τ : EReal) * (0 : EReal)) = univ := by
    ext u; simp [mem_effDom_iff]
  rw [hdom, univ_inter, univ_inter]
  refine and_congr Iff.rfl (forall₂_congr fun x _ ↦ ?_)
  simp only [mul_zero, EReal.toReal_zero, zero_add, real_inner_smul_left]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hle (one_div_nonneg.2 hτ.le)
    field_simp [hτ.ne'] at hmul ⊢
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hle hτ.le
    field_simp [hτ.ne'] at hmul ⊢
    linarith

private lemma two_nsmul_eq_two_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (x : V) :
    (2 : ℕ) • x = (2 : ℝ) • x := by
  rw [two_nsmul, two_smul]

end PrivateHelpers

/-! ### Primal Bregman Condat–Vũ Reductions -/

section PrimalReductions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Setting `h = 0` reduces a Bregman primal Condat–Vũ step to a Bregman primal PDHG step. -/
theorem isBregmanPrimalCVStep_zero_h_iff (φP : E → EReal) (φD : F → EReal) (f : E → EReal)
    (g : F → EReal) (A : E →L[ℝ] F) (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanPrimalCVStep φP φD f g (fun _ ↦ (0 : ℝ)) A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanPDHGStep φP f φD g A τ σ x₀ z₀ x₁ z₁ := by
  simp only [isBregmanPrimalCVStep_iff, isBregmanPDHGStep_iff, gradient_const_zero', add_zero,
    two_nsmul_eq_two_smul]

/-- Setting `g = 0` in Bregman primal Condat–Vũ forces the dual iterate `z₁` to be `0` when
`0 < σ`. -/
theorem isBregmanPrimalCVStep_zero_g_snd {φP : E → EReal} {φD : F → EReal} {f : E → EReal}
    {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ} (hσ : 0 < σ) {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F}
    (hstep : IsBregmanPrimalCVStep φP φD f (fun _ ↦ (0 : EReal)) h A τ σ x₀ z₀ x₁ z₁) :
    z₁ = 0 :=
  isBregmanProx_zero_g_snd hσ (isBregmanPrimalCVStep_iff.1 hstep).2

/-- Setting `g = 0` with `z₀ = 0`, `0 < σ`, and `0 ∈ interior (effDom φD)` forces `z₁ = 0` and
reduces Bregman primal Condat–Vũ to the Bregman proximal gradient step. -/
theorem isBregmanPrimalCVStep_zero_g_iff {φP : E → EReal} {φD : F → EReal} {f : E → EReal}
    {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ} (hσ : 0 < σ) (h0_int : (0 : F) ∈ interior (effDom φD))
    (x₀ x₁ : E) (z₁ : F) :
    IsBregmanPrimalCVStep φP φD f (fun _ ↦ (0 : EReal)) h A τ σ x₀ 0 x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • gradient h x₀) x₁ ∧ z₁ = 0 := by
  rw [isBregmanPrimalCVStep_iff, map_zero, zero_add,
    isBregmanProx_zero_g_iff hσ h0_int 0 (-(σ • A (2 • x₁ - x₀))) z₁]

/-- One step of the Bregman Loris–Verhoeven algorithm with shift:
`x₁ ∈ argmin_{x ∈ effDom φP} (⟪∇h(x₀) + Aᵀ z₀, x⟫ + (1/τ) d_p(x, x₀))` with
`x₁ ∈ interior (effDom φP)`, and `z₁ = prox_{σ g⋆}^{φD}(z₀, -σ A(2 x₁ - x₀))`. -/
def IsBregmanShiftedLVStep (φP : E → EReal) (φD g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F)
    (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) : Prop :=
  (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
      ⟪gradient h x₀ + ContinuousLinearMap.adjoint A z₀, x₁⟫_ℝ + (1 / τ) * bregmanDist φP x₁ x₀ ≤
        ⟪gradient h x₀ + ContinuousLinearMap.adjoint A z₀, x⟫_ℝ + (1 / τ) * bregmanDist φP x x₀) ∧
    IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
      (-(σ • A ((2 : ℝ) • x₁ - x₀))) z₁

theorem isBregmanShiftedLVStep_def (φP : E → EReal) (φD g : F → EReal) (h : E → ℝ)
    (A : E →L[ℝ] F) (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanShiftedLVStep φP φD g h A τ σ x₀ z₀ x₁ z₁ ↔
      (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
          ⟪gradient h x₀ + ContinuousLinearMap.adjoint A z₀, x₁⟫_ℝ +
              (1 / τ) * bregmanDist φP x₁ x₀ ≤
            ⟪gradient h x₀ + ContinuousLinearMap.adjoint A z₀, x⟫_ℝ +
              (1 / τ) * bregmanDist φP x x₀) ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A ((2 : ℝ) • x₁ - x₀))) z₁ :=
  (Iff.rfl)

@[simp, grind =] theorem isBregmanShiftedLVStep_iff {φP : E → EReal} {φD g : F → EReal}
    {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ} {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F} :
    IsBregmanShiftedLVStep φP φD g h A τ σ x₀ z₀ x₁ z₁ ↔
      (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
          ⟪gradient h x₀ + ContinuousLinearMap.adjoint A z₀, x₁⟫_ℝ +
              (1 / τ) * bregmanDist φP x₁ x₀ ≤
            ⟪gradient h x₀ + ContinuousLinearMap.adjoint A z₀, x⟫_ℝ +
              (1 / τ) * bregmanDist φP x x₀) ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A ((2 : ℝ) • x₁ - x₀))) z₁ :=
  (Iff.rfl)

/-- Setting `f = 0` for `τ > 0` reduces Bregman primal Condat–Vũ to `IsBregmanShiftedLVStep`. -/
theorem isBregmanPrimalCVStep_zero_f_iff {φP : E → EReal} {φD g : F → EReal} {h : E → ℝ}
    {A : E →L[ℝ] F} {τ σ : ℝ} (hτ : 0 < τ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanPrimalCVStep φP φD (fun _ ↦ (0 : EReal)) g h A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanShiftedLVStep φP φD g h A τ σ x₀ z₀ x₁ z₁ := by
  rw [isBregmanPrimalCVStep_iff, isBregmanShiftedLVStep_iff,
    isBregmanProx_zero_f_iff hτ x₀ _ x₁,
    add_comm (ContinuousLinearMap.adjoint A z₀) (gradient h x₀), two_nsmul_eq_two_smul]

/-- One step of the reduced Bregman primal Condat–Vũ algorithm (`A = id`):
`x₁ = prox_{τ f}^{φP}(x₀, τ (z₀ + ∇h(x₀)))` and `z₁ = prox_{σ g⋆}^{φD}(z₀, -σ(2 x₁ - x₀))`. -/
def IsReducedBregmanPrimalCVStep (φP f φD g : E → EReal) (h : E → ℝ) (τ σ : ℝ)
    (x₀ z₀ x₁ z₁ : E) : Prop :=
  IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • (z₀ + gradient h x₀)) x₁ ∧
    IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
      (-(σ • ((2 : ℝ) • x₁ - x₀))) z₁

theorem isReducedBregmanPrimalCVStep_def (φP f φD g : E → EReal) (h : E → ℝ) (τ σ : ℝ)
    (x₀ z₀ x₁ z₁ : E) :
    IsReducedBregmanPrimalCVStep φP f φD g h τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • (z₀ + gradient h x₀)) x₁ ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-(σ • ((2 : ℝ) • x₁ - x₀))) z₁ :=
  (Iff.rfl)

@[simp, grind =] theorem isReducedBregmanPrimalCVStep_iff {φP f φD g : E → EReal} {h : E → ℝ}
    {τ σ : ℝ} {x₀ z₀ x₁ z₁ : E} :
    IsReducedBregmanPrimalCVStep φP f φD g h τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • (z₀ + gradient h x₀)) x₁ ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-(σ • ((2 : ℝ) • x₁ - x₀))) z₁ :=
  (Iff.rfl)

/-- Setting `A = id` reduces Bregman primal Condat–Vũ to `IsReducedBregmanPrimalCVStep`. -/
theorem isBregmanPrimalCVStep_id_iff (φP f φD g : E → EReal) (h : E → ℝ) (τ σ : ℝ)
    (x₀ z₀ x₁ z₁ : E) :
    IsBregmanPrimalCVStep φP φD f g h (ContinuousLinearMap.id ℝ E) τ σ x₀ z₀ x₁ z₁ ↔
      IsReducedBregmanPrimalCVStep φP f φD g h τ σ x₀ z₀ x₁ z₁ := by
  simp only [isBregmanPrimalCVStep_iff, isReducedBregmanPrimalCVStep_iff,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, two_nsmul_eq_two_smul]

/-- One step of the general-stepsize Bregman primal Douglas–Rachford splitting algorithm:
`x₁ = prox_{τ f}^{φP}(x₀, τ z₀)` and `z₁ = prox_{σ g⋆}^{φD}(z₀, -σ(2 x₁ - x₀))`. -/
def IsBregmanGenDRSStep (φP f φD g : E → EReal) (τ σ : ℝ) (x₀ z₀ x₁ z₁ : E) : Prop :=
  IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • z₀) x₁ ∧
    IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
      (-(σ • ((2 : ℝ) • x₁ - x₀))) z₁

omit [CompleteSpace E] in
theorem isBregmanGenDRSStep_def (φP f φD g : E → EReal) (τ σ : ℝ) (x₀ z₀ x₁ z₁ : E) :
    IsBregmanGenDRSStep φP f φD g τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • z₀) x₁ ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-(σ • ((2 : ℝ) • x₁ - x₀))) z₁ :=
  (Iff.rfl)

omit [CompleteSpace E] in
@[simp, grind =] theorem isBregmanGenDRSStep_iff {φP f φD g : E → EReal} {τ σ : ℝ}
    {x₀ z₀ x₁ z₁ : E} :
    IsBregmanGenDRSStep φP f φD g τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • z₀) x₁ ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-(σ • ((2 : ℝ) • x₁ - x₀))) z₁ :=
  (Iff.rfl)

omit [CompleteSpace E] in
/-- Setting `σ = 1 / τ` specializes `IsBregmanGenDRSStep` to `IsBregmanDRSStep`. -/
theorem isBregmanGenDRSStep_inv_iff (φP f φD g : E → EReal) (τ : ℝ) (x₀ z₀ x₁ z₁ : E) :
    IsBregmanGenDRSStep φP f φD g τ (1 / τ) x₀ z₀ x₁ z₁ ↔
      IsBregmanDRSStep φP f φD g τ x₀ z₀ x₁ z₁ := by
  rw [isBregmanGenDRSStep_iff, isBregmanDRSStep_iff]

/-- Setting `h = 0` reduces `IsReducedBregmanPrimalCVStep` to `IsBregmanGenDRSStep`. -/
theorem isReducedBregmanPrimalCVStep_zero_h_iff (φP f φD g : E → EReal) (τ σ : ℝ)
    (x₀ z₀ x₁ z₁ : E) :
    IsReducedBregmanPrimalCVStep φP f φD g (fun _ ↦ (0 : ℝ)) τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanGenDRSStep φP f φD g τ σ x₀ z₀ x₁ z₁ := by
  simp only [isReducedBregmanPrimalCVStep_iff, isBregmanGenDRSStep_iff, gradient_const_zero',
    add_zero]

/-- Setting `h = 0` and `σ = 1 / τ` reduces `IsReducedBregmanPrimalCVStep` to
`IsBregmanDRSStep`. -/
theorem isReducedBregmanPrimalCVStep_zero_h_inv_iff (φP f φD g : E → EReal) (τ : ℝ)
    (x₀ z₀ x₁ z₁ : E) :
    IsReducedBregmanPrimalCVStep φP f φD g (fun _ ↦ (0 : ℝ)) τ (1 / τ) x₀ z₀ x₁ z₁ ↔
      IsBregmanDRSStep φP f φD g τ x₀ z₀ x₁ z₁ :=
  (isReducedBregmanPrimalCVStep_zero_h_iff φP f φD g τ (1 / τ) x₀ z₀ x₁ z₁).trans
    (isBregmanGenDRSStep_inv_iff φP f φD g τ x₀ z₀ x₁ z₁)

/-- Setting `A = id` reduces `IsBregmanPDHGStep` to `IsBregmanGenDRSStep`. -/
theorem isBregmanPDHGStep_id_gen_iff (φP f φD g : E → EReal) (τ σ : ℝ) (x₀ z₀ x₁ z₁ : E) :
    IsBregmanPDHGStep φP f φD g (ContinuousLinearMap.id ℝ E) τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanGenDRSStep φP f φD g τ σ x₀ z₀ x₁ z₁ := by
  simp only [isBregmanPDHGStep_iff, isBregmanGenDRSStep_iff, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]

/-- One step of the reduced Bregman Loris–Verhoeven (shifted Bregman proximal gradient) algorithm:
`x₁ ∈ argmin_{x ∈ effDom φP} (⟪∇h(x₀) + z₀, x⟫ + (1/τ) d_p(x, x₀))` with
`x₁ ∈ interior (effDom φP)`, and `z₁ = prox_{σ g⋆}^{φD}(z₀, -σ(2 x₁ - x₀))`. -/
def IsBregmanShiftedPGStep (φP φD g : E → EReal) (h : E → ℝ) (τ σ : ℝ) (x₀ z₀ x₁ z₁ : E) :
    Prop :=
  (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
      ⟪gradient h x₀ + z₀, x₁⟫_ℝ + (1 / τ) * bregmanDist φP x₁ x₀ ≤
        ⟪gradient h x₀ + z₀, x⟫_ℝ + (1 / τ) * bregmanDist φP x x₀) ∧
    IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
      (-(σ • ((2 : ℝ) • x₁ - x₀))) z₁

theorem isBregmanShiftedPGStep_def (φP φD g : E → EReal) (h : E → ℝ) (τ σ : ℝ) (x₀ z₀ x₁ z₁ : E) :
    IsBregmanShiftedPGStep φP φD g h τ σ x₀ z₀ x₁ z₁ ↔
      (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
          ⟪gradient h x₀ + z₀, x₁⟫_ℝ + (1 / τ) * bregmanDist φP x₁ x₀ ≤
            ⟪gradient h x₀ + z₀, x⟫_ℝ + (1 / τ) * bregmanDist φP x x₀) ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-(σ • ((2 : ℝ) • x₁ - x₀))) z₁ :=
  (Iff.rfl)

@[simp, grind =] theorem isBregmanShiftedPGStep_iff {φP φD g : E → EReal} {h : E → ℝ} {τ σ : ℝ}
    {x₀ z₀ x₁ z₁ : E} :
    IsBregmanShiftedPGStep φP φD g h τ σ x₀ z₀ x₁ z₁ ↔
      (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
          ⟪gradient h x₀ + z₀, x₁⟫_ℝ + (1 / τ) * bregmanDist φP x₁ x₀ ≤
            ⟪gradient h x₀ + z₀, x⟫_ℝ + (1 / τ) * bregmanDist φP x x₀) ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-(σ • ((2 : ℝ) • x₁ - x₀))) z₁ :=
  (Iff.rfl)

/-- Setting `A = id` reduces `IsBregmanShiftedLVStep` to `IsBregmanShiftedPGStep`. -/
theorem isBregmanShiftedLVStep_id_iff (φP φD g : E → EReal) (h : E → ℝ) (τ σ : ℝ)
    (x₀ z₀ x₁ z₁ : E) :
    IsBregmanShiftedLVStep φP φD g h (ContinuousLinearMap.id ℝ E) τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanShiftedPGStep φP φD g h τ σ x₀ z₀ x₁ z₁ := by
  simp only [isBregmanShiftedLVStep_iff, isBregmanShiftedPGStep_iff,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

/-- Setting `f = 0` for `τ > 0` reduces `IsReducedBregmanPrimalCVStep` to
`IsBregmanShiftedPGStep`. -/
theorem isReducedBregmanPrimalCVStep_zero_f_iff {φP φD g : E → EReal} {h : E → ℝ} {τ σ : ℝ}
    (hτ : 0 < τ) (x₀ z₀ x₁ z₁ : E) :
    IsReducedBregmanPrimalCVStep φP (fun _ ↦ (0 : EReal)) φD g h τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanShiftedPGStep φP φD g h τ σ x₀ z₀ x₁ z₁ := by
  rw [← isBregmanPrimalCVStep_id_iff, isBregmanPrimalCVStep_zero_f_iff hτ,
    isBregmanShiftedLVStep_id_iff]

/-- Setting `f = 0` and `A = id` for `τ > 0` reduces Bregman primal Condat–Vũ directly to
`IsBregmanShiftedPGStep`. -/
theorem isBregmanPrimalCVStep_zero_f_id_iff {φP φD g : E → EReal} {h : E → ℝ} {τ σ : ℝ}
    (hτ : 0 < τ) (x₀ z₀ x₁ z₁ : E) :
    IsBregmanPrimalCVStep φP φD (fun _ ↦ (0 : EReal)) g h (ContinuousLinearMap.id ℝ E) τ σ
        x₀ z₀ x₁ z₁ ↔
      IsBregmanShiftedPGStep φP φD g h τ σ x₀ z₀ x₁ z₁ :=
  (isBregmanPrimalCVStep_id_iff φP (fun _ ↦ 0) φD g h τ σ x₀ z₀ x₁ z₁).trans
    (isReducedBregmanPrimalCVStep_zero_f_iff hτ x₀ z₀ x₁ z₁)

end PrimalReductions

/-! ### Dual Bregman Condat–Vũ Reductions -/

section DualReductions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- One step of the Bregman dual PDHG algorithm:
`z₁ = prox_{σ g⋆}^{φD}(z₀, -σ A x₀)` and `x₁ = prox_{τ f}^{φP}(x₀, τ Aᵀ (2 z₁ - z₀))`. -/
def IsBregmanDualPDHGStep (φP : E → EReal) (φD : F → EReal) (f : E → EReal) (g : F → EReal)
    (A : E →L[ℝ] F) (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) : Prop :=
  IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀ (-(σ • A x₀)) z₁ ∧
    IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀
      (τ • ContinuousLinearMap.adjoint A (2 • z₁ - z₀)) x₁

theorem isBregmanDualPDHGStep_def (φP : E → EReal) (φD : F → EReal) (f : E → EReal)
    (g : F → EReal) (A : E →L[ℝ] F) (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanDualPDHGStep φP φD f g A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A x₀)) z₁ ∧
        IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀
          (τ • ContinuousLinearMap.adjoint A (2 • z₁ - z₀)) x₁ :=
  (Iff.rfl)

@[simp, grind =] theorem isBregmanDualPDHGStep_iff {φP : E → EReal} {φD : F → EReal}
    {f : E → EReal} {g : F → EReal} {A : E →L[ℝ] F} {τ σ : ℝ} {x₀ : E} {z₀ : F} {x₁ : E}
    {z₁ : F} :
    IsBregmanDualPDHGStep φP φD f g A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A x₀)) z₁ ∧
        IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀
          (τ • ContinuousLinearMap.adjoint A (2 • z₁ - z₀)) x₁ :=
  (Iff.rfl)

/-- Setting `h = 0` reduces a Bregman dual Condat–Vũ step to `IsBregmanDualPDHGStep`. -/
theorem isBregmanDualCVStep_zero_h_iff (φP : E → EReal) (φD : F → EReal) (f : E → EReal)
    (g : F → EReal) (A : E →L[ℝ] F) (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanDualCVStep φP φD f g (fun _ ↦ (0 : ℝ)) A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanDualPDHGStep φP φD f g A τ σ x₀ z₀ x₁ z₁ := by
  simp only [isBregmanDualCVStep_iff, isBregmanDualPDHGStep_iff, gradient_const_zero', add_zero]

/-- Setting `g = 0` in Bregman dual Condat–Vũ forces the dual iterate `z₁` to be `0` when
`0 < σ`. -/
theorem isBregmanDualCVStep_zero_g_snd {φP : E → EReal} {φD : F → EReal} {f : E → EReal}
    {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ} (hσ : 0 < σ) {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F}
    (hstep : IsBregmanDualCVStep φP φD f (fun _ ↦ (0 : EReal)) h A τ σ x₀ z₀ x₁ z₁) :
    z₁ = 0 :=
  isBregmanProx_zero_g_snd hσ (isBregmanDualCVStep_iff.1 hstep).1

/-- Setting `g = 0` with `z₀ = 0`, `0 < σ`, and `0 ∈ interior (effDom φD)` forces `z₁ = 0` and
reduces Bregman dual Condat–Vũ to the Bregman proximal gradient step. -/
theorem isBregmanDualCVStep_zero_g_iff {φP : E → EReal} {φD : F → EReal} {f : E → EReal}
    {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ} (hσ : 0 < σ) (h0_int : (0 : F) ∈ interior (effDom φD))
    (x₀ x₁ : E) (z₁ : F) :
    IsBregmanDualCVStep φP φD f (fun _ ↦ (0 : EReal)) h A τ σ x₀ 0 x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • gradient h x₀) x₁ ∧ z₁ = 0 := by
  rw [isBregmanDualCVStep_iff, isBregmanProx_zero_g_iff hσ h0_int 0 (-(σ • A x₀)) z₁]
  refine ⟨fun ⟨hz₁, hx₁⟩ ↦ ?_, fun ⟨hx₁, hz₁⟩ ↦ ?_⟩
  · subst hz₁
    simp only [smul_zero, sub_self, map_zero, zero_add] at hx₁
    exact ⟨hx₁, rfl⟩
  · subst hz₁
    refine ⟨rfl, ?_⟩
    simpa only [smul_zero, sub_self, map_zero, zero_add] using hx₁

/-- One step of the Bregman dual Loris–Verhoeven algorithm with shift:
`z₁ = prox_{σ g⋆}^{φD}(z₀, -σ A x₀)` and
`x₁ ∈ argmin_{x ∈ effDom φP} (⟪Aᵀ (2 z₁ - z₀) + ∇h(x₀), x⟫ + (1/τ) d_p(x, x₀))` with
`x₁ ∈ interior (effDom φP)`. -/
def IsBregmanDualShiftedLVStep (φP : E → EReal) (φD : F → EReal) (g : F → EReal) (h : E → ℝ)
    (A : E →L[ℝ] F) (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) : Prop :=
  IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀ (-(σ • A x₀)) z₁ ∧
    (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
        ⟪ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀, x₁⟫_ℝ +
            (1 / τ) * bregmanDist φP x₁ x₀ ≤
          ⟪ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀, x⟫_ℝ +
            (1 / τ) * bregmanDist φP x x₀)

theorem isBregmanDualShiftedLVStep_def (φP : E → EReal) (φD : F → EReal) (g : F → EReal)
    (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanDualShiftedLVStep φP φD g h A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A x₀)) z₁ ∧
        (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
            ⟪ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀, x₁⟫_ℝ +
                (1 / τ) * bregmanDist φP x₁ x₀ ≤
              ⟪ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀, x⟫_ℝ +
                (1 / τ) * bregmanDist φP x x₀) :=
  (Iff.rfl)

@[simp, grind =] theorem isBregmanDualShiftedLVStep_iff {φP : E → EReal} {φD : F → EReal}
    {g : F → EReal} {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ} {x₀ : E} {z₀ : F} {x₁ : E}
    {z₁ : F} :
    IsBregmanDualShiftedLVStep φP φD g h A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A x₀)) z₁ ∧
        (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
            ⟪ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀, x₁⟫_ℝ +
                (1 / τ) * bregmanDist φP x₁ x₀ ≤
              ⟪ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀, x⟫_ℝ +
                (1 / τ) * bregmanDist φP x x₀) :=
  (Iff.rfl)

/-- Setting `f = 0` for `τ > 0` reduces Bregman dual Condat–Vũ to `IsBregmanDualShiftedLVStep`. -/
theorem isBregmanDualCVStep_zero_f_iff {φP : E → EReal} {φD : F → EReal} {g : F → EReal}
    {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ} (hτ : 0 < τ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanDualCVStep φP φD (fun _ ↦ (0 : EReal)) g h A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanDualShiftedLVStep φP φD g h A τ σ x₀ z₀ x₁ z₁ := by
  rw [isBregmanDualCVStep_iff, isBregmanDualShiftedLVStep_iff,
    isBregmanProx_zero_f_iff hτ x₀ _ x₁]

/-- One step of the reduced Bregman dual Condat–Vũ algorithm (`A = id`):
`z₁ = prox_{σ g⋆}^{φD}(z₀, -σ x₀)` and `x₁ = prox_{τ f}^{φP}(x₀, τ (2 z₁ - z₀ + ∇h(x₀)))`. -/
def IsReducedBregmanDualCVStep (φP φD f g : E → EReal) (h : E → ℝ) (τ σ : ℝ)
    (x₀ z₀ x₁ z₁ : E) : Prop :=
  IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀ (-(σ • x₀)) z₁ ∧
    IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • (2 • z₁ - z₀ + gradient h x₀)) x₁

theorem isReducedBregmanDualCVStep_def (φP φD f g : E → EReal) (h : E → ℝ) (τ σ : ℝ)
    (x₀ z₀ x₁ z₁ : E) :
    IsReducedBregmanDualCVStep φP φD f g h τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-(σ • x₀)) z₁ ∧
        IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀
          (τ • (2 • z₁ - z₀ + gradient h x₀)) x₁ :=
  (Iff.rfl)

@[simp, grind =] theorem isReducedBregmanDualCVStep_iff {φP φD f g : E → EReal} {h : E → ℝ}
    {τ σ : ℝ} {x₀ z₀ x₁ z₁ : E} :
    IsReducedBregmanDualCVStep φP φD f g h τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-(σ • x₀)) z₁ ∧
        IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀
          (τ • (2 • z₁ - z₀ + gradient h x₀)) x₁ :=
  (Iff.rfl)

/-- Setting `A = id` reduces Bregman dual Condat–Vũ to `IsReducedBregmanDualCVStep`. -/
theorem isBregmanDualCVStep_id_iff (φP φD f g : E → EReal) (h : E → ℝ) (τ σ : ℝ)
    (x₀ z₀ x₁ z₁ : E) :
    IsBregmanDualCVStep φP φD f g h (ContinuousLinearMap.id ℝ E) τ σ x₀ z₀ x₁ z₁ ↔
      IsReducedBregmanDualCVStep φP φD f g h τ σ x₀ z₀ x₁ z₁ := by
  simp only [isBregmanDualCVStep_iff, isReducedBregmanDualCVStep_iff,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

/-- One step of the Bregman dual Douglas–Rachford splitting algorithm:
`z₁ = prox_{σ g⋆}^{φD}(z₀, -σ x₀)` and `x₁ = prox_{τ f}^{φP}(x₀, τ (2 z₁ - z₀))`. -/
def IsBregmanDualDRSStep (φP φD f g : E → EReal) (τ σ : ℝ) (x₀ z₀ x₁ z₁ : E) : Prop :=
  IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀ (-(σ • x₀)) z₁ ∧
    IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • (2 • z₁ - z₀)) x₁

omit [CompleteSpace E] in
theorem isBregmanDualDRSStep_def (φP φD f g : E → EReal) (τ σ : ℝ) (x₀ z₀ x₁ z₁ : E) :
    IsBregmanDualDRSStep φP φD f g τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-(σ • x₀)) z₁ ∧
        IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • (2 • z₁ - z₀)) x₁ :=
  (Iff.rfl)

omit [CompleteSpace E] in
@[simp, grind =] theorem isBregmanDualDRSStep_iff {φP φD f g : E → EReal} {τ σ : ℝ}
    {x₀ z₀ x₁ z₁ : E} :
    IsBregmanDualDRSStep φP φD f g τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-(σ • x₀)) z₁ ∧
        IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • (2 • z₁ - z₀)) x₁ :=
  (Iff.rfl)

/-- Setting `h = 0` reduces `IsReducedBregmanDualCVStep` to `IsBregmanDualDRSStep`. -/
theorem isReducedBregmanDualCVStep_zero_h_iff (φP φD f g : E → EReal) (τ σ : ℝ)
    (x₀ z₀ x₁ z₁ : E) :
    IsReducedBregmanDualCVStep φP φD f g (fun _ ↦ (0 : ℝ)) τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanDualDRSStep φP φD f g τ σ x₀ z₀ x₁ z₁ := by
  simp only [isReducedBregmanDualCVStep_iff, isBregmanDualDRSStep_iff, gradient_const_zero',
    add_zero]

/-- Setting `A = id` reduces `IsBregmanDualPDHGStep` to `IsBregmanDualDRSStep`. -/
theorem isBregmanDualPDHGStep_id_iff (φP φD f g : E → EReal) (τ σ : ℝ) (x₀ z₀ x₁ z₁ : E) :
    IsBregmanDualPDHGStep φP φD f g (ContinuousLinearMap.id ℝ E) τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanDualDRSStep φP φD f g τ σ x₀ z₀ x₁ z₁ := by
  simp only [isBregmanDualPDHGStep_iff, isBregmanDualDRSStep_iff,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

/-- One step of the reduced Bregman dual Loris–Verhoeven algorithm with shift:
`z₁ = prox_{σ g⋆}^{φD}(z₀, -σ x₀)` and
`x₁ ∈ argmin_{x ∈ effDom φP} (⟪2 z₁ - z₀ + ∇h(x₀), x⟫ + (1/τ) d_p(x, x₀))` with
`x₁ ∈ interior (effDom φP)`. -/
def IsReducedBregmanDualShiftedLVStep (φP φD g : E → EReal) (h : E → ℝ) (τ σ : ℝ)
    (x₀ z₀ x₁ z₁ : E) : Prop :=
  IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀ (-(σ • x₀)) z₁ ∧
    (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
        ⟪2 • z₁ - z₀ + gradient h x₀, x₁⟫_ℝ + (1 / τ) * bregmanDist φP x₁ x₀ ≤
          ⟪2 • z₁ - z₀ + gradient h x₀, x⟫_ℝ + (1 / τ) * bregmanDist φP x x₀)

theorem isReducedBregmanDualShiftedLVStep_def (φP φD g : E → EReal) (h : E → ℝ) (τ σ : ℝ)
    (x₀ z₀ x₁ z₁ : E) :
    IsReducedBregmanDualShiftedLVStep φP φD g h τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-(σ • x₀)) z₁ ∧
        (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
            ⟪2 • z₁ - z₀ + gradient h x₀, x₁⟫_ℝ + (1 / τ) * bregmanDist φP x₁ x₀ ≤
              ⟪2 • z₁ - z₀ + gradient h x₀, x⟫_ℝ + (1 / τ) * bregmanDist φP x x₀) :=
  (Iff.rfl)

@[simp, grind =] theorem isReducedBregmanDualShiftedLVStep_iff {φP φD g : E → EReal} {h : E → ℝ}
    {τ σ : ℝ} {x₀ z₀ x₁ z₁ : E} :
    IsReducedBregmanDualShiftedLVStep φP φD g h τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-(σ • x₀)) z₁ ∧
        (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
            ⟪2 • z₁ - z₀ + gradient h x₀, x₁⟫_ℝ + (1 / τ) * bregmanDist φP x₁ x₀ ≤
              ⟪2 • z₁ - z₀ + gradient h x₀, x⟫_ℝ + (1 / τ) * bregmanDist φP x x₀) :=
  (Iff.rfl)

/-- Setting `A = id` reduces `IsBregmanDualShiftedLVStep` to
`IsReducedBregmanDualShiftedLVStep`. -/
theorem isBregmanDualShiftedLVStep_id_iff (φP φD g : E → EReal) (h : E → ℝ) (τ σ : ℝ)
    (x₀ z₀ x₁ z₁ : E) :
    IsBregmanDualShiftedLVStep φP φD g h (ContinuousLinearMap.id ℝ E) τ σ x₀ z₀ x₁ z₁ ↔
      IsReducedBregmanDualShiftedLVStep φP φD g h τ σ x₀ z₀ x₁ z₁ := by
  simp only [isBregmanDualShiftedLVStep_iff, isReducedBregmanDualShiftedLVStep_iff,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

/-- Setting `f = 0` for `τ > 0` reduces `IsReducedBregmanDualCVStep` to
`IsReducedBregmanDualShiftedLVStep`. -/
theorem isReducedBregmanDualCVStep_zero_f_iff {φP φD g : E → EReal} {h : E → ℝ} {τ σ : ℝ}
    (hτ : 0 < τ) (x₀ z₀ x₁ z₁ : E) :
    IsReducedBregmanDualCVStep φP φD (fun _ ↦ (0 : EReal)) g h τ σ x₀ z₀ x₁ z₁ ↔
      IsReducedBregmanDualShiftedLVStep φP φD g h τ σ x₀ z₀ x₁ z₁ := by
  rw [← isBregmanDualCVStep_id_iff, isBregmanDualCVStep_zero_f_iff hτ,
    isBregmanDualShiftedLVStep_id_iff]

/-- Setting `f = 0` and `A = id` for `τ > 0` reduces Bregman dual Condat–Vũ directly to
`IsReducedBregmanDualShiftedLVStep`. -/
theorem isBregmanDualCVStep_zero_f_id_iff {φP φD g : E → EReal} {h : E → ℝ} {τ σ : ℝ}
    (hτ : 0 < τ) (x₀ z₀ x₁ z₁ : E) :
    IsBregmanDualCVStep φP φD (fun _ ↦ (0 : EReal)) g h (ContinuousLinearMap.id ℝ E) τ σ
        x₀ z₀ x₁ z₁ ↔
      IsReducedBregmanDualShiftedLVStep φP φD g h τ σ x₀ z₀ x₁ z₁ :=
  (isBregmanDualCVStep_id_iff φP φD (fun _ ↦ 0) g h τ σ x₀ z₀ x₁ z₁).trans
    (isReducedBregmanDualCVStep_zero_f_iff hτ x₀ z₀ x₁ z₁)

end DualReductions

/-! ### Errata Counterexample for the Printed Shifted Primal Equations -/

section ErrataCounterexamples

private lemma real_inner_mul' (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by simp [mul_comm]

private lemma hasGradientAt_half_sq_sub_two' (u : ℝ) :
    HasGradientAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 2) ^ 2) (u - 2) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasDerivAt (fun x : ℝ ↦ x - 2) 1 u := (hasDerivAt_id u).sub_const 2
  have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 2) ^ 2) (u - 2) u := by
    have h2 := (h1.mul h1).const_mul (1 / 2 : ℝ)
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv
      (by ring)
    change (1 / 2 : ℝ) * (x - 2) ^ 2 = (1 / 2 : ℝ) * ((x - 2) * (x - 2))
    ring
  convert hd.hasFDerivAt using 1
  ext
  simp [InnerProductSpace.toDual_apply_apply]

private lemma fenchelConjugate_charIndicator_singleton_one' (z : ℝ) :
    fenchelConjugate (innerₗ ℝ) (charIndicator ({(1 : ℝ)} : Set ℝ)) z = (z : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · by_cases hy : y = 1
    · subst hy; simp [VariationalAnalysis.charIndicator_of_mem, innerₗ_apply_apply]
    · rw [VariationalAnalysis.charIndicator_of_notMem (by simpa using hy), EReal.sub_top]
      exact bot_le
  · refine le_trans ?_ (le_iSup (fun y : ℝ ↦
      ((innerₗ ℝ y z : ℝ) : EReal) - charIndicator ({(1 : ℝ)} : Set ℝ) y) 1)
    simp [VariationalAnalysis.charIndicator_of_mem, innerₗ_apply_apply]

/-- Concrete counterexample on `ℝ` under all standing assumptions refuting the printed
`- Aᵀ z₀` / `- z₀` signs in the shifted Bregman Loris–Verhoeven and shifted Bregman proximal
gradient updates: for `φP = φD = halfNormSq`, `f = 0`, `g = charIndicator {1}`,
`h(x) = (1 / 2) * (x - 2) ^ 2`, `A = id`, `L = 1`, and `τ = σ = 1 / 2`, the strict Condat–Vũ
stepsize condition and relative smoothness hold, `(1, 1)` is an optimal primal–dual pair fixed by
`IsBregmanPrimalCVStep`, `IsBregmanShiftedLVStep`, and `IsBregmanShiftedPGStep`, whereas
minimizing the printed `- Aᵀ z₀` (equivalently `- z₀`) primal objective from `(1, 1)` uniquely
produces `x₁ = 2 ≠ 1` and violates `IsBregmanPrimalCVStep`. -/
theorem bregmanShiftedLV_printed_sign_counterexample :
    let φ : ℝ → EReal := halfNormSq
    let f₀ : ℝ → EReal := fun _ ↦ 0
    let g₁ : ℝ → EReal := charIndicator ({(1 : ℝ)} : Set ℝ)
    let h₂ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (x - 2) ^ 2
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let τ : ℝ := 1 / 2
    let σ : ℝ := 1 / 2
    IsBregmanStrongConvex φ (norm : ℝ → ℝ) ∧
      ConvexOn ℝ univ h₂ ∧
      IsRelativelySmooth φ univ h₂ 1 ∧
      CondatVuStrictStepCond (norm : ℝ → ℝ) (norm : ℝ → ℝ) A 1 τ σ ∧
      IsOptimalPair f₀ g₁ univ h₂ A 1 1 ∧
      IsBregmanPrimalCVStep φ φ f₀ g₁ h₂ A τ σ 1 1 1 1 ∧
      IsBregmanShiftedLVStep φ φ g₁ h₂ A τ σ 1 1 1 1 ∧
      IsBregmanShiftedPGStep φ φ g₁ h₂ τ σ 1 1 1 1 ∧
      (∀ x₁ : ℝ, (∀ x ∈ effDom φ,
          ⟪gradient h₂ 1 - ContinuousLinearMap.adjoint A 1, x₁⟫_ℝ +
              (1 / τ) * bregmanDist φ x₁ 1 ≤
            ⟪gradient h₂ 1 - ContinuousLinearMap.adjoint A 1, x⟫_ℝ +
              (1 / τ) * bregmanDist φ x 1) ↔ x₁ = 2) ∧
      (∀ z₁ : ℝ, ¬ IsBregmanPrimalCVStep φ φ f₀ g₁ h₂ A τ σ 1 1 2 z₁) := by
  intro φ f₀ g₁ h₂ A τ σ
  have hgrad : ∀ u : ℝ, gradient h₂ u = u - 2 :=
    fun u ↦ (hasGradientAt_half_sq_sub_two' u).gradient
  have hdomφ : effDom φ = univ := by
    ext u; simp [φ, mem_effDom_iff, VariationalAnalysis.halfNormSq_ne_top]
  have hadj : ContinuousLinearMap.adjoint A = A := ContinuousLinearMap.adjoint_id
  have hsc : IsBregmanStrongConvex φ (norm : ℝ → ℝ) := isBregmanStrongConvex_halfNormSq
  have hconv_h₂ : ConvexOn ℝ univ h₂ := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    dsimp only [h₂]
    simp only [smul_eq_mul]
    rw [show a * u + b * v - 2 = a * (u - 2) + b * (v - 2) by linarith]
    have hsq : 0 ≤ a * b * ((u - 2) - (v - 2)) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : (a + b) * (a * (u - 2) ^ 2 + b * (v - 2) ^ 2) -
        (a * (u - 2) + b * (v - 2)) ^ 2 = a * b * ((u - 2) - (v - 2)) ^ 2 := by ring
    rw [hab, one_mul] at hid
    linarith
  have hrel : IsRelativelySmooth φ univ h₂ 1 := by
    rw [isRelativelySmooth_iff]
    refine ⟨subset_univ _, fun u _ v _ ↦ ?_⟩
    rw [hgrad v, real_inner_mul']
    dsimp only [φ, h₂]
    rw [bregmanDist_halfNormSq, Real.norm_eq_abs, sq_abs]
    linarith
  have hcond : CondatVuStrictStepCond (norm : ℝ → ℝ) (norm : ℝ → ℝ) A 1 τ σ := by
    rw [condatVuStrictStepCond_iff, dualPairOpNorm_eq_norm]
    dsimp only [A, τ, σ]
    rw [ContinuousLinearMap.norm_id]
    norm_num
  have hopt : IsOptimalPair f₀ g₁ univ h₂ A 1 1 := by
    rw [isOptimalPair_iff, hadj, hgrad 1]
    refine ⟨mem_univ 1, ?_, ?_⟩
    · rw [show -((A 1 : ℝ) + (1 - 2)) = 0 by dsimp [A]; norm_num, TauCeti.mem_subdifferential_iff]
      exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun y ↦ by simp [f₀]⟩
    · rw [TauCeti.mem_subdifferential_iff]
      dsimp only [A, g₁]
      simp only [ContinuousLinearMap.id_apply, fenchelConjugate_charIndicator_singleton_one',
        innerₗ_apply_apply, real_inner_mul', ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ by linarith⟩
  have hτ_pos : 0 < τ := by dsimp [τ]; norm_num
  have hcv : IsBregmanPrimalCVStep φ φ f₀ g₁ h₂ A τ σ 1 1 1 1 := by
    rw [isBregmanPrimalCVStep_zero_f_iff hτ_pos, isBregmanShiftedLVStep_iff, hadj, hgrad 1]
    refine ⟨⟨by rw [hdomφ, interior_univ]; exact mem_univ 1, fun x _ ↦ ?_⟩, ?_⟩
    · simp only [A, ContinuousLinearMap.id_apply, φ, bregmanDist_halfNormSq, real_inner_mul',
        Real.norm_eq_abs, sq_abs, τ]
      nlinarith [sq_nonneg (x - 1)]
    · rw [isBregmanProx_iff]
      have hdom_gs : effDom (fun v : ℝ ↦ (σ : EReal) * fenchelConjugate (innerₗ ℝ) g₁ v) =
          univ := by
        ext v; dsimp only [g₁, σ]
        simp [mem_effDom_iff, fenchelConjugate_charIndicator_singleton_one', ← EReal.coe_mul]
      rw [hdom_gs, hdomφ, univ_inter, interior_univ]
      refine ⟨mem_univ 1, fun z _ ↦ ?_⟩
      dsimp only [A, g₁, φ, σ]
      simp only [ContinuousLinearMap.id_apply, fenchelConjugate_charIndicator_singleton_one',
        ← EReal.coe_mul, EReal.toReal_coe, smul_eq_mul, bregmanDist_halfNormSq, real_inner_mul',
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (z - 1)]
  have hlv : IsBregmanShiftedLVStep φ φ g₁ h₂ A τ σ 1 1 1 1 :=
    (isBregmanPrimalCVStep_zero_f_iff hτ_pos 1 1 1 1).1 hcv
  have hpg : IsBregmanShiftedPGStep φ φ g₁ h₂ τ σ 1 1 1 1 :=
    (isBregmanShiftedLVStep_id_iff φ φ g₁ h₂ τ σ 1 1 1 1).1 hlv
  have hprinted : ∀ x₁ : ℝ, (∀ x ∈ effDom φ,
        ⟪gradient h₂ 1 - ContinuousLinearMap.adjoint A 1, x₁⟫_ℝ +
            (1 / τ) * bregmanDist φ x₁ 1 ≤
          ⟪gradient h₂ 1 - ContinuousLinearMap.adjoint A 1, x⟫_ℝ +
            (1 / τ) * bregmanDist φ x 1) ↔ x₁ = 2 := by
    intro x₁
    rw [hdomφ, hadj, hgrad 1]
    refine ⟨fun hmin ↦ ?_, ?_⟩
    · have h2 := hmin 2 (mem_univ 2)
      simp only [A, ContinuousLinearMap.id_apply, φ, bregmanDist_halfNormSq, real_inner_mul',
        Real.norm_eq_abs, sq_abs, τ] at h2
      nlinarith [sq_nonneg (x₁ - 2)]
    · rintro rfl x _
      simp only [A, ContinuousLinearMap.id_apply, φ, bregmanDist_halfNormSq, real_inner_mul',
        Real.norm_eq_abs, sq_abs, τ]
      nlinarith [sq_nonneg (x - 2)]
  have hnot_cv : ∀ z₁ : ℝ, ¬ IsBregmanPrimalCVStep φ φ f₀ g₁ h₂ A τ σ 1 1 2 z₁ := by
    intro z₁ hstep
    have hlv2 :=
      isBregmanShiftedLVStep_iff.1 ((isBregmanPrimalCVStep_zero_f_iff hτ_pos 1 1 2 z₁).1 hstep)
    have hle := hlv2.1.2 1 (by rw [hdomφ]; exact mem_univ 1)
    rw [hadj, hgrad 1] at hle
    simp only [A, ContinuousLinearMap.id_apply, φ, bregmanDist_halfNormSq, real_inner_mul',
      Real.norm_eq_abs, sq_abs, τ] at hle
    norm_num at hle
  exact ⟨hsc, hconv_h₂, hrel, hcond, hopt, hcv, hlv, hpg, hprinted, hnot_cv⟩

end ErrataCounterexamples

end Papers.arxiv_2203_00252

end

end

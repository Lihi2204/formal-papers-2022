module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar and Elhoucien Elqorachi,
   "A generalization of the cosine addition law on semigroups", arXiv:2210.08133 (v1),
   https://arxiv.org/abs/2210.08133. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/
public import Papers.arxiv_2210_08133.TopologicalCharacters

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2210_08133.MainTheorem

/-!
# Continuous Solutions on `(ℝ, +)` and the Real Heisenberg Group

This module classifies all continuous complex-valued solutions `(g, f)` of the generalized cosine
addition law `g (x * σ y) = g x * g y - f x * f y + α * f (x * σ y)` on `(ℝ, +)` with negation
`σ x = -x` and on the real Heisenberg group `TauCeti.HeisenbergGroup ℝ` with the involution
`⟨x, y, z⟩ ↦ ⟨-x, -y, z⟩`, deducing both classifications directly from the eight-family semigroup
theorem `Papers.arxiv_2210_08133.isGenCosineLaw_iff_families` and the continuous character
classifications in `Papers.arxiv_2210_08133.TopologicalCharacters`, following Section 4 of Youssef
Aserrar and Elhoucien Elqorachi, *A generalization of the cosine addition law on semigroups*
(`arXiv:2210.08133v1`). It also exhibits a concrete witness on `Multiplicative ℝ` clarifying an
algebraic substitution step in Subcase B.2(i) of the proof of the main classification theorem at
`α = 0`.

## Main declarations

- **Continuous solutions on `(ℝ, +)` and `Multiplicative ℝ`**:
  - `Papers.arxiv_2210_08133.multiplicativeReal_continuous_isGenCosineLaw_iff`: complete necessary
    and sufficient classification of continuous solutions `(g, f)` of
    `Papers.arxiv_2210_08133.IsGenCosineLaw Papers.arxiv_2210_08133.realNegInvolution α g f`
    on `Multiplicative ℝ` for every `α : ℂ`.
  - `Papers.arxiv_2210_08133.real_continuous_genCosineLaw_iff`: complete necessary and sufficient
    classification of continuous functions `g, f : ℝ → ℂ` satisfying
    `g (x - y) = g x * g y - f x * f y + α * f (x - y)` for every `α : ℂ`.
- **Continuous solutions on the real Heisenberg group `TauCeti.HeisenbergGroup ℝ`**:
  - `Papers.arxiv_2210_08133.heisenberg_matrix_mul_eq`: matrix multiplication compatibility of
    the twisted product `X * Papers.arxiv_2210_08133.heisenbergInvolution Y` under
    `TauCeti.HeisenbergGroup.toMatrix`.
  - `Papers.arxiv_2210_08133.heisenberg_continuous_isGenCosineLaw_iff`: complete necessary and
    sufficient classification of continuous solutions `(g, f)` of
    `Papers.arxiv_2210_08133.IsGenCosineLaw Papers.arxiv_2210_08133.heisenbergInvolution α g f`
    on `TauCeti.HeisenbergGroup ℝ` for every `α : ℂ`.
  - `Papers.arxiv_2210_08133.heisenberg_not_case_one_and_continuous_witness`: unconditional
    non-vacuity witness on `TauCeti.HeisenbergGroup ℝ` at `α = 0` instantiating
    `Papers.arxiv_2210_08133.IsGenCosineLaw.isAbelian_of_not_case_one` and
    `Papers.arxiv_2210_08133.IsGenCosineLaw.continuous_left_of_continuous_right`.
- **Subcase B.2(i) witness at `α = 0`**:
  - `Papers.arxiv_2210_08133.subcase_B2i_real_witness`: concrete hyperbolic-type witness on
    `Multiplicative ℝ` with `Papers.arxiv_2210_08133.realNegInvolution` and `α = 0` satisfying
    all local hypotheses of Subcase B.2(i) while realizing the eighth solution family rather than
    `g = ±(χ₂ - χ₁) / 2`.

## Source correspondence

- **Section 4, Example 4.1** (, lines 513–528):
  `Papers.arxiv_2210_08133.multiplicativeReal_continuous_isGenCosineLaw_iff`,
  `Papers.arxiv_2210_08133.real_continuous_genCosineLaw_iff` (proved uniformly for all `α : ℂ`,
  including both `α ≠ 0` and the `α = 0` specialization noted on line 519).
- **Section 4, Example 4.2** (lines 529–564):
  `Papers.arxiv_2210_08133.heisenberg_matrix_mul_eq`,
  `Papers.arxiv_2210_08133.heisenberg_continuous_isGenCosineLaw_iff`,
  `Papers.arxiv_2210_08133.heisenberg_not_case_one_and_continuous_witness`.
- **Section 3, Proof of Theorem 3.4, Subcase B.2(i)** (lines 313–327):
  `Papers.arxiv_2210_08133.subcase_B2i_real_witness`.

## Formalization Notes

In the proof of Theorem 3.4, Subcase B.2(i) (lines 323–327), substituting `α = 0` and
`√(1 + q^2 + α^2) = 0` into `g = (χ₁ + χ₂) / 2 ± √(1 + q^2 + α^2) (χ₁ - χ₂) / 2` yields
`g = (χ₁ + χ₂) / 2` rather than `g = ±(χ₂ - χ₁) / 2`.
`Papers.arxiv_2210_08133.subcase_B2i_real_witness` constructs an explicit pair `(g, f)` on
`Multiplicative ℝ` satisfying all local assumptions of Subcase B.2(i) at `α = 0` with
`g ≠ ±(χ₂ - χ₁) / 2`; this pair realizes Family (8) at `α = 0`, so the statement of Theorem 3.4
itself holds without change.
-/

public section

namespace Papers.arxiv_2210_08133

open Semigroup

section GroupContinuousReduction

private lemma mem_sqSet_univ_of_monoid {M : Type*} [Monoid M] (z : M) :
    z ∈ sqSet (Set.univ : Set M) :=
  one_mul z ▸ mul_mem_sqSet_univ 1 z

private lemma isGenCosineLaw_of_const {S : Type*} [Semigroup S] (σ : S ≃* S) {α q c : ℂ}
    {g f : S → ℂ} (hc2 : c ^ 2 = 1 + q ^ 2 - α ^ 2)
    (hf : ∀ x : S, f x = (q + α) / 2) (hg : ∀ x : S, g x = (1 + c) / 2) :
    IsGenCosineLaw σ α g f := by
  rw [isGenCosineLaw_iff]
  intro x y
  rw [hg (x * σ y), hg x, hg y, hf x, hf y, hf (x * σ y)]
  linear_combination -(1 / 4 : ℂ) * hc2

private lemma group_continuous_isGenCosineLaw_cases {G : Type*} [Group G] [TopologicalSpace G]
    (σ : G ≃* G) (hσ : Function.Involutive σ)
    (heven_mul : ∀ χ : G → ℂ, IsMultiplicative χ → χ ≠ 0 → IsInvEven σ χ → χ = fun _ ↦ 1)
    (heven_add : ∀ a : G → ℂ, IsAdditive a → IsInvEven σ a → a = 0)
    {α : ℂ} {g f : G → ℂ}
    (hg : Continuous g) (hf : Continuous f) (hsol : IsGenCosineLaw σ α g f) :
    ((α = 1 ∨ α = -1) ∧ f ≠ 0 ∧ Continuous f ∧ g = α • f) ∨
    (∃ q c : ℂ, c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
      (∀ x : G, f x = (q + α) / 2) ∧ (∀ x : G, g x = (1 + c) / 2)) ∨
    (α ≠ 1 ∧ α ≠ -1 ∧ ∃ χ : G → ℂ, IsMultiplicative χ ∧ χ ≠ 0 ∧ Continuous χ ∧
      ¬ IsInvEven σ χ ∧
      f = ((1 + α) / 2) • χ - ((1 - α) / 2) • invDual σ χ ∧
      g = ((1 + α) / 2) • χ + ((1 - α) / 2) • invDual σ χ) := by
  rcases (isGenCosineLaw_iff_families σ hσ α g f).1 hsol with
    h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · rcases h1 with ⟨hα, hf0, hg_eq⟩
    exact Or.inl ⟨hα, hf0, hf, hg_eq⟩
  · rcases h2 with ⟨_, _, hg0, hsq⟩
    exact False.elim (hg0 (funext fun z ↦ hsq z (mem_sqSet_univ_of_monoid z)))
  · rcases h3 with ⟨_, _, hg0, hsq⟩
    exact False.elim (hg0 (funext fun z ↦ hsq z (mem_sqSet_univ_of_monoid z)))
  · rcases h4 with ⟨q, c, χ, hχ, hχ0, hχe, hc2, rfl, rfl⟩
    have hχ1 : χ = fun _ ↦ 1 := heven_mul χ hχ hχ0 hχe
    refine Or.inr (Or.inl ⟨q, c, hc2, fun x ↦ ?_, fun x ↦ ?_⟩)
    · simp [hχ1]
    · simp [hχ1]
  · rcases h5 with ⟨_, _, χ₁, χ₂, hχ₁, hχ₂, hχ₁0, hχ₂0, hne, hχ₁e, hχ₂e, _⟩
    exact False.elim (hne ((heven_mul χ₁ hχ₁ hχ₁0 hχ₁e).trans (heven_mul χ₂ hχ₂ hχ₂0 hχ₂e).symm))
  · rcases h6 with ⟨_, χ₁, χ₂, hχ₁, hχ₂, hχ₁0, hχ₂0, hne, hχ₁e, hχ₂e, _⟩
    exact False.elim (hne ((heven_mul χ₁ hχ₁ hχ₁0 hχ₁e).trans (heven_mul χ₂ hχ₂ hχ₂0 hχ₂e).symm))
  · rcases h7 with ⟨χ, h, hχ, hχ0, hχe, hhe, hhsine, hf_eq, hg_cases⟩
    have hχ1 : χ = fun _ ↦ 1 := heven_mul χ hχ hχ0 hχe
    have hh_add : IsAdditive h := by
      rw [isAdditive_iff h]
      intro x y
      have hxy := isSpecialSineLaw_iff.1 hhsine x y
      rw [hχ1] at hxy
      simpa using hxy
    have hh0 : h = 0 := heven_add h hh_add hhe
    refine Or.inr (Or.inl ⟨α, 1, by ring, fun x ↦ ?_, fun x ↦ ?_⟩)
    · rw [hf_eq, hχ1, hh0]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      ring
    · rcases hg_cases with rfl | rfl <;>
      · rw [hχ1, hh0]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
        norm_num
  · rcases h8 with ⟨hα1, hαm1, χ, hχ, hne, hf_eq, hg_eq⟩
    have hχ0 : χ ≠ 0 := fun h0 ↦ hne (by rw [h0, invDual_zero])
    have h1α : 1 + α ≠ 0 := fun h0 ↦ hαm1 (by linear_combination h0)
    have hχ_sum : χ = (1 + α)⁻¹ • (f + g) := by
      ext x
      have hfx := congrFun hf_eq x
      have hgx := congrFun hg_eq x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hfx hgx ⊢
      have hfg : f x + g x = (1 + α) * χ x := by linear_combination hfx + hgx
      rw [hfg, inv_mul_cancel_left₀ h1α]
    have hχc : Continuous χ := hχ_sum ▸ continuous_const.smul (hf.add hg)
    have hnot_even : ¬ IsInvEven σ χ := fun he ↦ hne he.invDual_eq.symm
    exact Or.inr (Or.inr ⟨hα1, hαm1, χ, hχ, hχ0, hχc, hnot_even, hf_eq, hg_eq⟩)

end GroupContinuousReduction

section RealExample

/-- Complete necessary and sufficient classification of continuous solutions
`g, f : Multiplicative ℝ → ℂ` of `IsGenCosineLaw realNegInvolution α g f` for an arbitrary complex
parameter `α : ℂ`. -/
theorem multiplicativeReal_continuous_isGenCosineLaw_iff (α : ℂ)
    (g f : Multiplicative ℝ → ℂ) :
    (Continuous g ∧ Continuous f ∧ IsGenCosineLaw realNegInvolution α g f) ↔
      (f = 0 ∧ g = 0) ∨
      ((α = 1 ∨ α = -1) ∧ f ≠ 0 ∧ Continuous f ∧ g = α • f) ∨
      (∃ q c : ℂ, c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
        (∀ x : Multiplicative ℝ, f x = (q + α) / 2) ∧
        (∀ x : Multiplicative ℝ, g x = (1 + c) / 2)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧
        (∀ x : Multiplicative ℝ,
          f x = α * Complex.cos (lam * x.toAdd) + Complex.I * Complex.sin (lam * x.toAdd)) ∧
        (∀ x : Multiplicative ℝ,
          g x = Complex.cos (lam * x.toAdd) + Complex.I * α * Complex.sin (lam * x.toAdd))) := by
  constructor
  · rintro ⟨hg, hf, hsol⟩
    rcases group_continuous_isGenCosineLaw_cases realNegInvolution realNegInvolution_involutive
      (fun _ hχ hne heven ↦
        multiplicativeReal_eq_one_of_isMultiplicative_of_isInvEven hχ hne heven)
      (fun _ ha heven ↦ multiplicativeReal_eq_zero_of_isAdditive_of_isInvEven ha heven)
      hg hf hsol with h1 | h3 | ⟨_, _, χ, hχ, hχ0, hχc, hnot_even, hf_eq, hg_eq⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h3))
    · obtain ⟨lam, hlam⟩ :=
        multiplicativeReal_continuous_isMultiplicative_iff.1 ⟨hχ, hχ0, hχc⟩
      have hlam0 : lam ≠ 0 := by
        intro h0
        apply hnot_even
        rw [funext hlam]
        exact (multiplicativeReal_exp_isInvEven_iff lam).2 h0
      have hexp_pos : ∀ x : Multiplicative ℝ,
          χ x = Complex.cos (lam * x.toAdd) + Complex.sin (lam * x.toAdd) * Complex.I := by
        intro x
        rw [hlam x]
        have hz : Complex.I * lam * (x.toAdd : ℂ) = (lam * x.toAdd) * Complex.I := by ring
        rw [hz, Complex.exp_mul_I]
      have hexp_neg : ∀ x : Multiplicative ℝ,
          invDual realNegInvolution χ x =
            Complex.cos (lam * x.toAdd) - Complex.sin (lam * x.toAdd) * Complex.I := by
        intro x
        rw [invDual_apply, hlam (realNegInvolution x), realNegInvolution_toAdd]
        have hz : Complex.I * lam * ((-x.toAdd : ℝ) : ℂ) = (-(lam * x.toAdd)) * Complex.I := by
          push_cast; ring
        rw [hz, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
        ring
      refine Or.inr (Or.inr (Or.inr ⟨lam, hlam0, fun x ↦ ?_, fun x ↦ ?_⟩))
      · rw [hf_eq]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hexp_pos x, hexp_neg x]
        ring
      · rw [hg_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hexp_pos x, hexp_neg x]
        ring
  · rintro (⟨rfl, rfl⟩ | ⟨hα, hf0, hf, rfl⟩ | ⟨q, c, hc2, hf_eq, hg_eq⟩ | ⟨lam, _, hf_eq, hg_eq⟩)
    · exact ⟨continuous_const, continuous_const, isGenCosineLaw_iff.2 fun _ _ ↦ by simp⟩
    · exact ⟨continuous_const.smul hf, hf,
        (isGenCosineLaw_iff_families realNegInvolution realNegInvolution_involutive α (α • f) f).2
          (Or.inl ⟨hα, hf0, rfl⟩)⟩
    · exact ⟨(funext hg_eq) ▸ continuous_const, (funext hf_eq) ▸ continuous_const,
        isGenCosineLaw_of_const realNegInvolution hc2 hf_eq hg_eq⟩
    · have harg : Continuous (fun x : Multiplicative ℝ ↦ lam * (x.toAdd : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp continuous_toAdd)
      have hg_cont : Continuous g := by
        rw [funext hg_eq]
        exact (Complex.continuous_cos.comp harg).add
          (continuous_const.mul (Complex.continuous_sin.comp harg))
      have hf_cont : Continuous f := by
        rw [funext hf_eq]
        exact (continuous_const.mul (Complex.continuous_cos.comp harg)).add
          (continuous_const.mul (Complex.continuous_sin.comp harg))
      refine ⟨hg_cont, hf_cont, isGenCosineLaw_iff.2 fun x y ↦ ?_⟩
      have hsub : lam * ((x * realNegInvolution y).toAdd : ℂ) =
          lam * (x.toAdd : ℂ) - lam * (y.toAdd : ℂ) := by
        rw [toAdd_mul, realNegInvolution_toAdd]
        push_cast; ring
      rw [hg_eq (x * realNegInvolution y), hf_eq (x * realNegInvolution y),
        hg_eq x, hg_eq y, hf_eq x, hf_eq y, hsub, Complex.cos_sub, Complex.sin_sub]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination
        (1 - α ^ 2) * Complex.sin (lam * x.toAdd) * Complex.sin (lam * y.toAdd) * hI2

/-- Complete necessary and sufficient classification of continuous functions `g, f : ℝ → ℂ`
satisfying `g (x - y) = g x * g y - f x * f y + α * f (x - y)` for all `x, y : ℝ` and an arbitrary
complex parameter `α : ℂ`. -/
theorem real_continuous_genCosineLaw_iff (α : ℂ) (g f : ℝ → ℂ) :
    (Continuous g ∧ Continuous f ∧
      ∀ x y : ℝ, g (x - y) = g x * g y - f x * f y + α * f (x - y)) ↔
      (f = 0 ∧ g = 0) ∨
      ((α = 1 ∨ α = -1) ∧ f ≠ 0 ∧ Continuous f ∧ g = α • f) ∨
      (∃ q c : ℂ, c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
        (∀ x : ℝ, f x = (q + α) / 2) ∧ (∀ x : ℝ, g x = (1 + c) / 2)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧
        (∀ x : ℝ, f x = α * Complex.cos (lam * x) + Complex.I * Complex.sin (lam * x)) ∧
        (∀ x : ℝ, g x = Complex.cos (lam * x) + Complex.I * α * Complex.sin (lam * x))) := by
  let gM : Multiplicative ℝ → ℂ := fun x ↦ g x.toAdd
  let fM : Multiplicative ℝ → ℂ := fun x ↦ f x.toAdd
  have hcont_iff : ∀ k : ℝ → ℂ, Continuous (fun x : Multiplicative ℝ ↦ k x.toAdd) ↔
      Continuous k := fun k ↦
    ⟨fun hk ↦ by simpa [Function.comp_def] using hk.comp continuous_ofAdd,
      fun hk ↦ hk.comp continuous_toAdd⟩
  have hzero_iff : ∀ k : ℝ → ℂ, (fun x : Multiplicative ℝ ↦ k x.toAdd) = 0 ↔ k = 0 :=
    fun k ↦ ⟨fun h ↦ funext fun x ↦ by simpa using congrFun h (Multiplicative.ofAdd x),
      fun h ↦ by subst h; rfl⟩
  have hsmul_iff : gM = α • fM ↔ g = α • f :=
    ⟨fun h ↦ funext fun x ↦ by simpa [gM, fM] using congrFun h (Multiplicative.ofAdd x),
      fun h ↦ funext fun x ↦ by simpa [gM, fM] using congrFun h x.toAdd⟩
  have hlaw_iff :
      (∀ x y : ℝ, g (x - y) = g x * g y - f x * f y + α * f (x - y)) ↔
        IsGenCosineLaw realNegInvolution α gM fM := by
    rw [isGenCosineLaw_iff]
    constructor
    · intro h x y
      dsimp only [gM, fM]
      rw [toAdd_mul, realNegInvolution_toAdd, ← sub_eq_add_neg]
      exact h x.toAdd y.toAdd
    · intro h x y
      have hxy := h (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
      dsimp only [gM, fM] at hxy
      rwa [realNegInvolution_ofAdd, ← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd,
        ← sub_eq_add_neg] at hxy
  rw [← hcont_iff g, ← hcont_iff f, hlaw_iff,
    multiplicativeReal_continuous_isGenCosineLaw_iff α gM fM]
  refine or_congr ⟨fun h ↦ ⟨(hzero_iff f).1 h.1, (hzero_iff g).1 h.2⟩,
      fun h ↦ ⟨(hzero_iff f).2 h.1, (hzero_iff g).2 h.2⟩⟩
    (or_congr ⟨fun ⟨hα, hf0, hfc, hsm⟩ ↦
        ⟨hα, mt (hzero_iff f).2 hf0, (hcont_iff f).1 hfc, hsmul_iff.1 hsm⟩,
      fun ⟨hα, hf0, hfc, hsm⟩ ↦
        ⟨hα, mt (hzero_iff f).1 hf0, (hcont_iff f).2 hfc, hsmul_iff.2 hsm⟩⟩
      (or_congr (exists_congr fun q ↦ exists_congr fun c ↦ and_congr_right fun _ ↦
        ⟨fun ⟨hfq, hgq⟩ ↦ ⟨fun x ↦ hfq (Multiplicative.ofAdd x),
            fun x ↦ hgq (Multiplicative.ofAdd x)⟩,
          fun ⟨hfq, hgq⟩ ↦ ⟨fun x ↦ hfq x.toAdd, fun x ↦ hgq x.toAdd⟩⟩)
        (exists_congr fun lam ↦ and_congr_right fun _ ↦
          ⟨fun ⟨hfl, hgl⟩ ↦ ⟨fun x ↦ hfl (Multiplicative.ofAdd x),
              fun x ↦ hgl (Multiplicative.ofAdd x)⟩,
            fun ⟨hfl, hgl⟩ ↦ ⟨fun x ↦ hfl x.toAdd, fun x ↦ hgl x.toAdd⟩⟩)))

end RealExample

section HeisenbergExample

/-- Under `TauCeti.HeisenbergGroup.toMatrix`, the twisted product `X * heisenbergInvolution Y`
maps to the matrix product of `X` and `heisenbergInvolution Y`. -/
theorem heisenberg_matrix_mul_eq (X Y : TauCeti.HeisenbergGroup ℝ) :
    (X * heisenbergInvolution Y).toMatrix = X.toMatrix * (heisenbergInvolution Y).toMatrix :=
  map_mul TauCeti.HeisenbergGroup.toMatrix X (heisenbergInvolution Y)

/-- Complete necessary and sufficient classification of continuous solutions
`g, f : TauCeti.HeisenbergGroup ℝ → ℂ` of `IsGenCosineLaw heisenbergInvolution α g f` on the real
Heisenberg group for an arbitrary complex parameter `α : ℂ`. -/
theorem heisenberg_continuous_isGenCosineLaw_iff (α : ℂ)
    (g f : TauCeti.HeisenbergGroup ℝ → ℂ) :
    (Continuous g ∧ Continuous f ∧ IsGenCosineLaw heisenbergInvolution α g f) ↔
      (f = 0 ∧ g = 0) ∨
      ((α = 1 ∨ α = -1) ∧ f ≠ 0 ∧ Continuous f ∧ g = α • f) ∨
      (∃ q c : ℂ, c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
        (∀ X : TauCeti.HeisenbergGroup ℝ, f X = (q + α) / 2) ∧
        (∀ X : TauCeti.HeisenbergGroup ℝ, g X = (1 + c) / 2)) ∨
      (α ≠ 1 ∧ α ≠ -1 ∧ ∃ a b : ℂ, (a, b) ≠ (0, 0) ∧
        (∀ X : TauCeti.HeisenbergGroup ℝ,
          f X = (1 + α) / 2 * Complex.exp (a * X.x + b * X.y) -
            (1 - α) / 2 * Complex.exp (-a * X.x - b * X.y)) ∧
        (∀ X : TauCeti.HeisenbergGroup ℝ,
          g X = (1 + α) / 2 * Complex.exp (a * X.x + b * X.y) +
            (1 - α) / 2 * Complex.exp (-a * X.x - b * X.y))) := by
  constructor
  · rintro ⟨hg, hf, hsol⟩
    rcases group_continuous_isGenCosineLaw_cases heisenbergInvolution
      heisenbergInvolution_involutive
      (fun _ hχ hne heven ↦
        heisenberg_eq_one_of_isMultiplicative_of_isInvEven hχ hne heven)
      (fun _ hA heven ↦ heisenberg_eq_zero_of_isAdditive_of_isInvEven hA heven)
      hg hf hsol with h1 | h3 | ⟨hα1, hαm1, χ, hχ, hχ0, hχc, hnot_even, hf_eq, hg_eq⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h3))
    · obtain ⟨a, b, hform⟩ :=
        heisenberg_continuous_isMultiplicative_iff.1 ⟨hχ, hχ0, hχc⟩
      have hab : (a, b) ≠ (0, 0) := by
        intro h0
        rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
        apply hnot_even
        rw [funext hform]
        exact (heisenberg_exp_isInvEven_iff 0 0).2 ⟨rfl, rfl⟩
      have hdual : ∀ X : TauCeti.HeisenbergGroup ℝ,
          invDual heisenbergInvolution χ X = Complex.exp (-a * X.x - b * X.y) := by
        intro X
        rw [invDual_apply, hform (heisenbergInvolution X), heisenbergInvolution_x,
          heisenbergInvolution_y]
        congr 1
        push_cast; ring
      refine Or.inr (Or.inr (Or.inr ⟨hα1, hαm1, a, b, hab, fun X ↦ ?_, fun X ↦ ?_⟩))
      · rw [hf_eq]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hform X, hdual X]
      · rw [hg_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hform X, hdual X]
  · rintro (⟨rfl, rfl⟩ | ⟨hα, hf0, hf, rfl⟩ | ⟨q, c, hc2, hf_eq, hg_eq⟩ |
      ⟨hα1, hαm1, a, b, hab, hf_eq, hg_eq⟩)
    · exact ⟨continuous_const, continuous_const, isGenCosineLaw_iff.2 fun _ _ ↦ by simp⟩
    · exact ⟨continuous_const.smul hf, hf,
        (isGenCosineLaw_iff_families heisenbergInvolution heisenbergInvolution_involutive
          α (α • f) f).2 (Or.inl ⟨hα, hf0, rfl⟩)⟩
    · exact ⟨(funext hg_eq) ▸ continuous_const, (funext hf_eq) ▸ continuous_const,
        isGenCosineLaw_of_const heisenbergInvolution hc2 hf_eq hg_eq⟩
    · let χ : TauCeti.HeisenbergGroup ℝ → ℂ := fun X ↦ Complex.exp (a * X.x + b * X.y)
      obtain ⟨hχ, _, hχc⟩ :=
        heisenberg_continuous_isMultiplicative_iff.2 ⟨a, b, fun _ ↦ rfl⟩
      have hdual_eq : ∀ X : TauCeti.HeisenbergGroup ℝ,
          invDual heisenbergInvolution χ X = Complex.exp (-a * X.x - b * X.y) := by
        intro X
        rw [invDual_apply]
        dsimp only [χ]
        rw [heisenbergInvolution_x, heisenbergInvolution_y]
        congr 1
        push_cast; ring
      have hne : χ ≠ invDual heisenbergInvolution χ := by
        intro heq
        have heven : IsInvEven heisenbergInvolution χ :=
          (isInvEven_def heisenbergInvolution χ).mpr heq
        obtain ⟨ha, hb⟩ := (heisenberg_exp_isInvEven_iff a b).1 heven
        exact hab (Prod.ext ha hb)
      have hf_form :
          f = ((1 + α) / 2) • χ - ((1 - α) / 2) • invDual heisenbergInvolution χ := by
        ext X
        rw [hf_eq X]
        simp only [χ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdual_eq X]
      have hg_form :
          g = ((1 + α) / 2) • χ + ((1 - α) / 2) • invDual heisenbergInvolution χ := by
        ext X
        rw [hg_eq X]
        simp only [χ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdual_eq X]
      have hdual_cont : Continuous (invDual heisenbergInvolution χ) := by
        have hcomp : invDual heisenbergInvolution χ = χ ∘ heisenbergInvolution :=
          funext fun X ↦ invDual_apply heisenbergInvolution χ X
        rw [hcomp]
        exact hχc.comp continuous_heisenbergInvolution
      have hg_cont : Continuous g := by
        rw [hg_form]
        exact (continuous_const.smul hχc).add (continuous_const.smul hdual_cont)
      have hf_cont : Continuous f := by
        rw [hf_form]
        exact (continuous_const.smul hχc).sub (continuous_const.smul hdual_cont)
      refine ⟨hg_cont, hf_cont,
        (isGenCosineLaw_iff_families heisenbergInvolution heisenbergInvolution_involutive α g f).2
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hα1, hαm1, χ, hχ, hne, hf_form, hg_form⟩)))))))⟩

/-- Unconditional non-vacuity witness on `TauCeti.HeisenbergGroup ℝ` with `heisenbergInvolution`
and `α = 0`: the continuous functions `g X = Complex.cos X.x` and
`f X = Complex.I * Complex.sin X.x` satisfy `IsGenCosineLaw heisenbergInvolution 0 g f`, avoid the
proportional family `((0 : ℂ) = 1 ∨ (0 : ℂ) = -1) ∧ f ≠ 0 ∧ g = (0 : ℂ) • f`, and satisfy
`Continuous f` as well as `∀ χ, IsMultiplicative χ → Continuous χ → f ≠ (0 : ℂ) • χ`, yielding
`IsAbelian g ∧ IsAbelian f ∧ Continuous g` via
`IsGenCosineLaw.isAbelian_of_not_case_one` and
`IsGenCosineLaw.continuous_left_of_continuous_right`. -/
theorem heisenberg_not_case_one_and_continuous_witness :
    let g : TauCeti.HeisenbergGroup ℝ → ℂ := fun X ↦ Complex.cos X.x
    let f : TauCeti.HeisenbergGroup ℝ → ℂ := fun X ↦ Complex.I * Complex.sin X.x
    IsGenCosineLaw heisenbergInvolution 0 g f ∧
      ¬ (((0 : ℂ) = 1 ∨ (0 : ℂ) = -1) ∧ f ≠ 0 ∧ g = (0 : ℂ) • f) ∧
      Continuous f ∧
      (∀ χ : TauCeti.HeisenbergGroup ℝ → ℂ,
        IsMultiplicative χ → Continuous χ → f ≠ (0 : ℂ) • χ) ∧
      IsAbelian g ∧ IsAbelian f ∧ Continuous g := by
  intro g f
  have hf_exp : ∀ X : TauCeti.HeisenbergGroup ℝ,
      f X = (1 + (0 : ℂ)) / 2 * Complex.exp (Complex.I * X.x + 0 * X.y) -
        (1 - (0 : ℂ)) / 2 * Complex.exp (-Complex.I * X.x - 0 * X.y) := by
    intro X
    have hpos : Complex.I * (X.x : ℂ) + 0 * (X.y : ℂ) = (X.x : ℂ) * Complex.I := by ring
    have hneg : -Complex.I * (X.x : ℂ) - 0 * (X.y : ℂ) = (-X.x : ℂ) * Complex.I := by ring
    rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    dsimp only [f]
    ring
  have hg_exp : ∀ X : TauCeti.HeisenbergGroup ℝ,
      g X = (1 + (0 : ℂ)) / 2 * Complex.exp (Complex.I * X.x + 0 * X.y) +
        (1 - (0 : ℂ)) / 2 * Complex.exp (-Complex.I * X.x - 0 * X.y) := by
    intro X
    have hpos : Complex.I * (X.x : ℂ) + 0 * (X.y : ℂ) = (X.x : ℂ) * Complex.I := by ring
    have hneg : -Complex.I * (X.x : ℂ) - 0 * (X.y : ℂ) = (-X.x : ℂ) * Complex.I := by ring
    rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    dsimp only [g]
    ring
  have hmain : Continuous g ∧ Continuous f ∧ IsGenCosineLaw heisenbergInvolution 0 g f :=
    (heisenberg_continuous_isGenCosineLaw_iff 0 g f).2
      (Or.inr (Or.inr (Or.inr
        ⟨by norm_num, by norm_num, Complex.I, 0, by simp, hf_exp, hg_exp⟩)))
  rcases hmain with ⟨_, hf_cont, hsol⟩
  have hnot1 : ¬ (((0 : ℂ) = 1 ∨ (0 : ℂ) = -1) ∧ f ≠ 0 ∧ g = (0 : ℂ) • f) := by
    rintro ⟨hα, _⟩
    norm_num at hα
  have hnot : ∀ χ : TauCeti.HeisenbergGroup ℝ → ℂ,
      IsMultiplicative χ → Continuous χ → f ≠ (0 : ℂ) • χ := by
    intro χ _ _ heq
    have hval := congrFun heq (⟨Real.pi / 2, 0, 0⟩ : TauCeti.HeisenbergGroup ℝ)
    dsimp only [f] at hval
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.sin_pi_div_two, mul_one] at hval
    exact Complex.I_ne_zero hval
  have hab : IsAbelian g ∧ IsAbelian f :=
    IsGenCosineLaw.isAbelian_of_not_case_one
      heisenbergInvolution heisenbergInvolution_involutive hsol hnot1
  have hg_cont : Continuous g :=
    IsGenCosineLaw.continuous_left_of_continuous_right
      heisenbergInvolution heisenbergInvolution_involutive hsol hf_cont hnot
  exact ⟨hsol, hnot1, hf_cont, hnot, hab.1, hab.2, hg_cont⟩

end HeisenbergExample

section SubcaseB2iWitness

/-- On `Multiplicative ℝ` with `realNegInvolution` and parameter `α = 0`, there exist linearly
independent functions `g, f : Multiplicative ℝ → ℂ`, distinct non-zero multiplicative functions
`χ₁, χ₂ : Multiplicative ℝ → ℂ`, and a non-zero constant `q : ℂ` satisfying
`IsGenCosineLaw realNegInvolution 0 g f`, `oddPart realNegInvolution g = 0`,
`∃ y z, oddPart realNegInvolution f (y * z) ≠ 0`, `(0 : ℂ) ^ 2 = 1 + q ^ 2 + (0 : ℂ) ^ 2`,
`Complex.I • f = q • ((χ₁ - χ₂) / 2)`, and `g = (χ₁ + χ₂) / 2`, while
`g ≠ (χ₂ - χ₁) / 2 ∧ g ≠ -((χ₂ - χ₁) / 2)` and `(g, f)` realizes the dual-character family
`f = (χ₂ - invDual realNegInvolution χ₂) / 2`, `g = (χ₂ + invDual realNegInvolution χ₂) / 2`. -/
theorem subcase_B2i_real_witness :
    ∃ (g f χ₁ χ₂ : Multiplicative ℝ → ℂ) (q : ℂ),
      IsGenCosineLaw realNegInvolution 0 g f ∧
      LinearIndependent ℂ ![g, f] ∧
      oddPart realNegInvolution g = 0 ∧
      (∃ y z : Multiplicative ℝ, oddPart realNegInvolution f (y * z) ≠ 0) ∧
      IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
      χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧
      q ≠ 0 ∧ (0 : ℂ) ^ 2 = 1 + q ^ 2 + (0 : ℂ) ^ 2 ∧
      Complex.I • f = q • ((χ₁ - χ₂) / 2) ∧
      g = (χ₁ + χ₂) / 2 ∧
      g ≠ (χ₂ - χ₁) / 2 ∧ g ≠ -((χ₂ - χ₁) / 2) ∧
      χ₂ ≠ invDual realNegInvolution χ₂ ∧
      f = ((1 + (0 : ℂ)) / 2) • χ₂ - ((1 - (0 : ℂ)) / 2) • invDual realNegInvolution χ₂ ∧
      g = ((1 + (0 : ℂ)) / 2) • χ₂ + ((1 - (0 : ℂ)) / 2) • invDual realNegInvolution χ₂ := by
  let χ₁ : Multiplicative ℝ → ℂ := fun x ↦ Complex.exp (x.toAdd : ℂ)
  let χ₂ : Multiplicative ℝ → ℂ := fun x ↦ Complex.exp (-(x.toAdd : ℂ))
  let g : Multiplicative ℝ → ℂ := (χ₁ + χ₂) / 2
  let f : Multiplicative ℝ → ℂ := (χ₂ - χ₁) / 2
  let q : ℂ := -Complex.I
  have hχ₁ : IsMultiplicative χ₁ := isMultiplicative_iff.2 fun x y ↦ by
    dsimp only [χ₁]
    rw [toAdd_mul, Complex.ofReal_add, Complex.exp_add]
  have hχ₂ : IsMultiplicative χ₂ := isMultiplicative_iff.2 fun x y ↦ by
    dsimp only [χ₂]
    rw [toAdd_mul, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hχ₁0 : χ₁ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [χ₁] at h1
  have hχ₂0 : χ₂ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [χ₂] at h1
  have hexp_ne : Complex.exp (1 : ℂ) ≠ Complex.exp (-1 : ℂ) := by
    intro heq
    have hre := congrArg Complex.re heq
    have h1 : (Complex.exp ((1 : ℝ) : ℂ)).re = Real.exp 1 := Complex.exp_ofReal_re 1
    have hm1 : (Complex.exp ((-1 : ℝ) : ℂ)).re = Real.exp (-1) := Complex.exp_ofReal_re (-1)
    push_cast at h1 hm1
    rw [h1, hm1] at hre
    exact (ne_of_gt (Real.exp_strictMono (by norm_num : (-1 : ℝ) < 1))) hre
  have hne : χ₁ ≠ χ₂ := by
    intro heq
    have h1 := congrFun heq (Multiplicative.ofAdd 1)
    dsimp only [χ₁, χ₂] at h1
    simp only [toAdd_ofAdd, Complex.ofReal_one] at h1
    exact hexp_ne h1
  have hdual₂ : invDual realNegInvolution χ₂ = χ₁ := by
    ext x
    rw [invDual_apply]
    dsimp only [χ₁, χ₂]
    rw [realNegInvolution_toAdd, Complex.ofReal_neg, neg_neg]
  have hdual₁ : invDual realNegInvolution χ₁ = χ₂ := by
    ext x
    rw [invDual_apply]
    dsimp only [χ₁, χ₂]
    rw [realNegInvolution_toAdd, Complex.ofReal_neg]
  have hχ₂_ne_dual : χ₂ ≠ invDual realNegInvolution χ₂ := by
    rw [hdual₂]
    exact hne.symm
  have hf_fam8 :
      f = ((1 + (0 : ℂ)) / 2) • χ₂ - ((1 - (0 : ℂ)) / 2) • invDual realNegInvolution χ₂ := by
    rw [hdual₂]
    ext x
    simp only [f, Pi.div_apply, Pi.sub_apply, Pi.smul_apply, Pi.ofNat_apply, smul_eq_mul]
    ring
  have hg_fam8 :
      g = ((1 + (0 : ℂ)) / 2) • χ₂ + ((1 - (0 : ℂ)) / 2) • invDual realNegInvolution χ₂ := by
    rw [hdual₂]
    ext x
    simp only [g, Pi.div_apply, Pi.add_apply, Pi.smul_apply, Pi.ofNat_apply, smul_eq_mul]
    ring
  have hsol : IsGenCosineLaw realNegInvolution 0 g f :=
    (isGenCosineLaw_iff_families realNegInvolution realNegInvolution_involutive 0 g f).2
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by norm_num, by norm_num, χ₂, hχ₂, hχ₂_ne_dual, hf_fam8, hg_fam8⟩)))))))
  have hlin_χ : LinearIndependent ℂ ![χ₁, χ₂] :=
    linearIndependent_pair_of_isMultiplicative_ne_zero hχ₁ hχ₁0 hχ₂ hχ₂0 hne
  have hlin : LinearIndependent ℂ ![g, f] := by
    rw [linearIndependent_pair_iff]
    intro a b hab
    have hcomb : ((a - b) / 2) • χ₁ + ((a + b) / 2) • χ₂ = 0 := by
      ext x
      have hx := congrFun hab x
      simp only [g, f, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.smul_apply,
        Pi.ofNat_apply, smul_eq_mul] at hx ⊢
      linear_combination hx
    obtain ⟨h1, h2⟩ := linearIndependent_pair_iff.1 hlin_χ _ _ hcomb
    exact ⟨by linear_combination h1 + h2, by linear_combination h2 - h1⟩
  have hgo : oddPart realNegInvolution g = 0 := by
    ext x
    rw [oddPart_apply]
    have hgx : g (realNegInvolution x) = g x := by
      simp only [g, Pi.div_apply, Pi.add_apply, Pi.ofNat_apply]
      have h1x := congrFun hdual₁ x
      have h2x := congrFun hdual₂ x
      rw [invDual_apply] at h1x h2x
      rw [h1x, h2x]
      ring
    rw [hgx, sub_self, zero_div, Pi.zero_apply]
  have hfo_sq : ∃ y z : Multiplicative ℝ, oddPart realNegInvolution f (y * z) ≠ 0 := by
    refine ⟨1, Multiplicative.ofAdd 1, ?_⟩
    rw [one_mul, oddPart_apply, realNegInvolution_ofAdd]
    dsimp only [f, χ₁, χ₂]
    simp only [Pi.div_apply, Pi.sub_apply, Pi.ofNat_apply, toAdd_ofAdd,
      Complex.ofReal_one, Complex.ofReal_neg, neg_neg]
    intro h0
    have hdiff : Complex.exp (1 : ℂ) - Complex.exp (-1 : ℂ) = 0 := by
      linear_combination -2 * h0
    exact hexp_ne (sub_eq_zero.1 hdiff)
  have hq0 : q ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have hq2 : (0 : ℂ) ^ 2 = 1 + q ^ 2 + (0 : ℂ) ^ 2 := by
    dsimp only [q]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -hI2
  have hIf : Complex.I • f = q • ((χ₁ - χ₂) / 2) := by
    ext x
    simp only [f, q, Pi.smul_apply, Pi.div_apply, Pi.sub_apply, Pi.ofNat_apply, smul_eq_mul]
    ring
  have hg_ne_pos : g ≠ (χ₂ - χ₁) / 2 := by
    intro heq
    have h1 := congrFun heq 1
    simp [g, χ₁, χ₂] at h1
  have hg_ne_neg : g ≠ -((χ₂ - χ₁) / 2) := by
    intro heq
    have h1 := congrFun heq 1
    simp [g, χ₁, χ₂] at h1
  exact ⟨g, f, χ₁, χ₂, q, hsol, hlin, hgo, hfo_sq, hχ₁, hχ₂, hχ₁0, hχ₂0, hne,
    hq0, hq2, hIf, rfl, hg_ne_pos, hg_ne_neg, hχ₂_ne_dual, hf_fam8, hg_fam8⟩

end SubcaseB2iWitness

end Papers.arxiv_2210_08133

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar and Elhoucien Elqorachi,
   "Five trigonometric addition laws on semigroups", arXiv:2210.06181 (v1),
   https://arxiv.org/abs/2210.06181. Original paper copyright (c) 2022 Youssef Aserrar and
   Elhoucien Elqorachi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2210_06181.PrimeSwapProfiles

import Papers.arxiv_2210_06181.CosineSineDifference
import Papers.arxiv_2210_06181.CosineSubtraction
import Papers.arxiv_2210_06181.ScaledCosineAddition
import Papers.arxiv_2210_06181.ScaledSineSubtraction
import Papers.arxiv_2210_06181.SineAddition

/-!
# Prime-Swap Example: Solutions of Five Addition Laws (`arXiv:2210.06181v1`)

Concrete nonzero solutions on `geTwoSubsemigroup = ℕ \ {1}` with prime-swapping involution `σ`
for all five trigonometric functional equations (`\eqref{E3}`, `\eqref{E1}`, `\eqref{E2}`,
`\eqref{App1}`, `\eqref{App2}`), together with the Case (6) parity obstruction for
`\eqref{App2}` from Section 9, Example 1 of `arXiv:2210.06181v1`.

## Main declarations

- `PrimeSwapExample.example_isCosineSubInv`, `PrimeSwapExample.example_isSineAddInv`,
  `PrimeSwapExample.example_isCosineSineDiffInv`, `PrimeSwapExample.example_isScaledCosineAddInv`,
  `PrimeSwapExample.example_isScaledSineSubInv`.
- `PrimeSwapExample.scaledSineSubInv_case6_obstruction`,
  `PrimeSwapExample.constRho_not_isScaledSineSubInv`.

## Source correspondence

Corresponds to Section 9, Example 1 of
`Levi_Civita_with_involutive.tex` (`arXiv:2210.06181v1`).

All declarations in this module live in `namespace Papers.arxiv_2210_06181.PrimeSwapExample`.

## Formalization notes

In Section 9, Example 1, every additive function `A` on `S \ I` is `σ`-even and `constRho c`
(`c ≠ 0`) is `σ`-even, so Case (6) of `\eqref{App2}` requires `A = 0` and an odd profile such as
`oddRho 1` (`example_isScaledSineSubInv`), while any nonzero `A` or `constRho c` (`c ≠ 0`) fails
(`scaledSineSubInv_case6_obstruction`, `constRho_not_isScaledSineSubInv`).
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom

namespace PrimeSwapExample

section EquationSolutionsAndObstruction

private lemma idealLayerExt_constRho_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (A : ↥(indicatorChar hp hq).nonNullSubsemigroup → ℂ) {c : ℂ} (hc : c ≠ 0) :
    (indicatorChar hp hq).idealLayerExt A (constRho hp hq c) ≠ 0 :=
  (MulHom.idealLayerExt_ne_zero_iff (indicatorChar hp hq) A (constRho hp hq c)).mpr
    (Or.inr (constRho_ne_zero hp hq hpq hc))

/-- Concrete nonzero solution `(f, g)` of the cosine subtraction equation `\eqref{E3}`
(`IsCosineSubInv`) on `↥geTwoSubsemigroup` with `σ = swapEquiv`, `χ = indicatorChar`,
`A = exampleAdditive`, and `ρ = constRho 1`. -/
theorem example_isCosineSubInv {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr : r.Prime) (hrp : r ≠ p) (hrq : r ≠ q) :
    let σ := swapEquiv hp hq hpq
    let χ := indicatorChar hp hq
    let A := exampleAdditive hp hq r
    let ρ := constRho hp hq 1
    let f : ↥geTwoSubsemigroup → ℂ := fun x ↦ -Complex.I * χ.idealLayerExt A ρ x
    let g : ↥geTwoSubsemigroup → ℂ := fun x ↦ χ x + Complex.I * f x
    f ≠ 0 ∧ g ≠ 0 ∧ IsCosineSubInv σ f g := by
  intro σ χ A ρ f g
  have hsol : IsCosineSubInv σ f g := by
    rw [isCosineSubInv_iff_cases (swapEquiv_involutive hp hq hpq)]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    refine ⟨χ, A, ρ, comp_swapEquiv hp hq hpq, indicatorChar_ne_zero hp hq,
      isAdditive_exampleAdditive hp hq r,
      isEvenOnNonNull_of_isAdditive hp hq hpq (isAdditive_exampleAdditive hp hq r),
      isPrimeLayerMultiplier_constRho hp hq 1, isEvenOnPrimeLayer_constRho hp hq hpq 1,
      isNonPrimeAnnihilated_constRho hp hq hpq 1,
      Or.inl (exampleAdditive_ne_zero hp hq hr hrp hrq),
      Or.inl (fun _ ↦ rfl), fun _ ↦ rfl⟩
  have hf_ne : f ≠ 0 := by
    intro h0
    have hp0 := congrFun h0 ⟨p, hp.two_le⟩
    dsimp only [f, ρ] at hp0
    rw [MulHom.idealLayerExt_of_mem_primeLayer _ _ _ (p_mem_primeLayer hp hq hpq),
      constRho_apply, mul_one, Pi.zero_apply, neg_eq_zero] at hp0
    exact Complex.I_ne_zero hp0
  have hg_ne : g ≠ 0 := by
    intro h0
    have hp0 := congrFun h0 ⟨p, hp.two_le⟩
    dsimp only [g, f, ρ] at hp0
    rw [MulHom.idealLayerExt_of_mem_primeLayer _ _ _ (p_mem_primeLayer hp hq hpq),
      constRho_apply, mul_one] at hp0
    have hχp : χ ⟨p, hp.two_le⟩ = 0 :=
      indicatorChar_of_mem hp hq ((mem_primePairIdeal_iff).mpr (Or.inl dvd_rfl))
    rw [hχp, zero_add, mul_neg, ← sq, Complex.I_sq, neg_neg, Pi.zero_apply] at hp0
    exact one_ne_zero hp0
  exact ⟨hf_ne, hg_ne, hsol⟩

/-- Concrete nonzero solution `(f, g)` of the sine addition equation `\eqref{E1}`
(`IsSineAddInv`) on `↥geTwoSubsemigroup` with `σ = swapEquiv`, `χ = indicatorChar`,
`A = exampleAdditive`, and `ρ = constRho 1`. -/
theorem example_isSineAddInv {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr : r.Prime) (hrp : r ≠ p) (hrq : r ≠ q) :
    let σ := swapEquiv hp hq hpq
    let χ := indicatorChar hp hq
    let A := exampleAdditive hp hq r
    let ρ := constRho hp hq 1
    let f : ↥geTwoSubsemigroup → ℂ := χ.idealLayerExt A ρ
    let g : ↥geTwoSubsemigroup → ℂ := χ
    f ≠ 0 ∧ g ≠ 0 ∧ IsSineAddInv σ f g := by
  intro σ χ A ρ f g
  have hsol : IsSineAddInv σ f g := by
    rw [isSineAddInv_iff_cases (swapEquiv_involutive hp hq hpq)]
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    refine ⟨χ, A, ρ, comp_swapEquiv hp hq hpq, indicatorChar_ne_zero hp hq,
      isAdditive_exampleAdditive hp hq r,
      isEvenOnNonNull_of_isAdditive hp hq hpq (isAdditive_exampleAdditive hp hq r),
      isPrimeLayerMultiplier_constRho hp hq 1, isEvenOnPrimeLayer_constRho hp hq hpq 1,
      isNonPrimeAnnihilated_constRho hp hq hpq 1,
      Or.inl (exampleAdditive_ne_zero hp hq hr hrp hrq), rfl, rfl⟩
  exact ⟨idealLayerExt_constRho_ne_zero hp hq hpq A one_ne_zero,
    indicatorChar_ne_zero hp hq, hsol⟩

/-- Concrete nonzero solution `(f, g)` of the cosine–sine difference equation `\eqref{E2}`
(`IsCosineSineDiffInv`) on `↥geTwoSubsemigroup` with `σ = swapEquiv`, `χ = indicatorChar`,
`A = exampleAdditive`, and `ρ = constRho 1`. -/
theorem example_isCosineSineDiffInv {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr : r.Prime) (hrp : r ≠ p) (hrq : r ≠ q) :
    let σ := swapEquiv hp hq hpq
    let χ := indicatorChar hp hq
    let A := exampleAdditive hp hq r
    let ρ := constRho hp hq 1
    let f : ↥geTwoSubsemigroup → ℂ := fun x ↦ χ.idealLayerExt A ρ x + χ x
    let g : ↥geTwoSubsemigroup → ℂ := χ
    f ≠ 0 ∧ g ≠ 0 ∧ IsCosineSineDiffInv σ f g := by
  intro σ χ A ρ f g
  have hsol : IsCosineSineDiffInv σ f g := by
    rw [isCosineSineDiffInv_iff_cases (swapEquiv_involutive hp hq hpq)]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    refine ⟨χ, comp_swapEquiv hp hq hpq, A, ρ, indicatorChar_ne_zero hp hq,
      isAdditive_exampleAdditive hp hq r,
      isEvenOnNonNull_of_isAdditive hp hq hpq (isAdditive_exampleAdditive hp hq r),
      isPrimeLayerMultiplier_constRho hp hq 1, isEvenOnPrimeLayer_constRho hp hq hpq 1,
      isNonPrimeAnnihilated_constRho hp hq hpq 1,
      Or.inl (exampleAdditive_ne_zero hp hq hr hrp hrq), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hf_ne : f ≠ 0 := by
    intro h0
    have hp0 := congrFun h0 ⟨p, hp.two_le⟩
    dsimp only [f, ρ] at hp0
    rw [MulHom.idealLayerExt_of_mem_primeLayer _ _ _ (p_mem_primeLayer hp hq hpq),
      constRho_apply] at hp0
    have hχp : χ ⟨p, hp.two_le⟩ = 0 :=
      indicatorChar_of_mem hp hq ((mem_primePairIdeal_iff).mpr (Or.inl dvd_rfl))
    rw [hχp, add_zero, Pi.zero_apply] at hp0
    exact one_ne_zero hp0
  exact ⟨hf_ne, indicatorChar_ne_zero hp hq, hsol⟩

/-- Concrete nonzero solution `(f, g)` of the scaled cosine-addition equation `\eqref{App1}`
(`IsScaledCosineAddInv`) on `↥geTwoSubsemigroup` for any `α ≠ 0`, with `σ = swapEquiv`,
`χ = indicatorChar`, `A = exampleAdditive`, and `ρ = constRho 1`. -/
theorem example_isScaledCosineAddInv {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr : r.Prime) (hrp : r ≠ p) (hrq : r ≠ q) {α : ℂ} (hα : α ≠ 0) :
    let σ := swapEquiv hp hq hpq
    let χ := indicatorChar hp hq
    let A := exampleAdditive hp hq r
    let ρ := constRho hp hq 1
    let f : ↥geTwoSubsemigroup → ℂ := fun x ↦ -2 * α * χ.idealLayerExt A ρ x - α * χ x
    let g : ↥geTwoSubsemigroup → ℂ := χ
    f ≠ 0 ∧ g ≠ 0 ∧ IsScaledCosineAddInv σ α f g := by
  intro σ χ A ρ f g
  have hsol : IsScaledCosineAddInv σ α f g := by
    rw [isScaledCosineAddInv_iff_cases (swapEquiv_involutive hp hq hpq) hα]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    refine ⟨χ, comp_swapEquiv hp hq hpq, A, ρ, indicatorChar_ne_zero hp hq,
      isAdditive_exampleAdditive hp hq r,
      isEvenOnNonNull_of_isAdditive hp hq hpq (isAdditive_exampleAdditive hp hq r),
      isPrimeLayerMultiplier_constRho hp hq 1, isEvenOnPrimeLayer_constRho hp hq hpq 1,
      isNonPrimeAnnihilated_constRho hp hq hpq 1,
      Or.inl (exampleAdditive_ne_zero hp hq hr hrp hrq), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hf_ne : f ≠ 0 := by
    intro h0
    have hp0 := congrFun h0 ⟨p, hp.two_le⟩
    dsimp only [f, ρ] at hp0
    rw [MulHom.idealLayerExt_of_mem_primeLayer _ _ _ (p_mem_primeLayer hp hq hpq),
      constRho_apply] at hp0
    have hχp : χ ⟨p, hp.two_le⟩ = 0 :=
      indicatorChar_of_mem hp hq ((mem_primePairIdeal_iff).mpr (Or.inl dvd_rfl))
    rw [hχp, mul_one, mul_zero, sub_zero, Pi.zero_apply] at hp0
    have h2α : (-2 : ℂ) * α = 0 := hp0
    exact hα ((mul_eq_zero.mp h2α).resolve_left (by norm_num))
  exact ⟨hf_ne, indicatorChar_ne_zero hp hq, hsol⟩

/-- Concrete nonzero non-proportional solution `(f, g)` of the scaled sine-subtraction equation
`\eqref{App2}` (`IsScaledSineSubInv`) on `↥geTwoSubsemigroup` for any `α ≠ 0`, using `A = 0` and
the odd prime-layer profile `oddRho 1`. -/
theorem example_isScaledSineSubInv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {α : ℂ} (hα : α ≠ 0) :
    let σ := swapEquiv hp hq hpq
    let χ := indicatorChar hp hq
    let ρ := oddRho hp hq 1
    let f : ↥geTwoSubsemigroup → ℂ := fun x ↦ α * χ x + α * χ.idealLayerExt 0 ρ x
    let g : ↥geTwoSubsemigroup → ℂ := χ
    f ≠ 0 ∧ g ≠ 0 ∧ f ≠ α • g ∧ IsScaledSineSubInv σ α f g := by
  intro σ χ ρ f g
  have hsol : IsScaledSineSubInv σ α f g := by
    rw [isScaledSineSubInv_iff_cases (swapEquiv_involutive hp hq hpq) hα]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    refine ⟨χ, 0, ρ, 0, comp_swapEquiv hp hq hpq, indicatorChar_ne_zero hp hq,
      isAdditive_zero, fun _ ↦ by simp, isPrimeLayerMultiplier_oddRho hp hq 1,
      isOddOnPrimeLayer_oddRho hp hq hpq 1, isNonPrimeAnnihilated_oddRho hp hq hpq 1,
      Or.inr (oddRho_ne_zero hp hq hpq one_ne_zero),
      fun x ↦ by dsimp only [f]; simp, fun x ↦ by dsimp only [g]; simp⟩
  have hfp : f ⟨p, hp.two_le⟩ = α := by
    dsimp only [f, ρ]
    have hχp : χ ⟨p, hp.two_le⟩ = 0 :=
      indicatorChar_of_mem hp hq ((mem_primePairIdeal_iff).mpr (Or.inl dvd_rfl))
    rw [hχp, mul_zero, zero_add,
      MulHom.idealLayerExt_of_mem_primeLayer _ _ _ (p_mem_primeLayer hp hq hpq),
      oddRho_p hp hq hpq, mul_one]
  have hf_ne : f ≠ 0 := by
    intro h0
    have hp0 := congrFun h0 ⟨p, hp.two_le⟩
    rw [hfp, Pi.zero_apply] at hp0
    exact hα hp0
  have hfg : f ≠ α • g := by
    intro h0
    have hp0 := congrFun h0 ⟨p, hp.two_le⟩
    have hχp : χ ⟨p, hp.two_le⟩ = 0 :=
      indicatorChar_of_mem hp hq ((mem_primePairIdeal_iff).mpr (Or.inl dvd_rfl))
    simp only [Pi.smul_apply, smul_eq_mul, g, hχp, mul_zero, hfp] at hp0
    exact hα hp0
  exact ⟨hf_ne, indicatorChar_ne_zero hp hq, hfg, hsol⟩

/-- Case (6) parity obstruction for `\eqref{App2}` on `↥geTwoSubsemigroup` with `σ = swapEquiv`
and `χ = indicatorChar`: every odd additive `A` on `S \ I` must vanish identically, and
`constRho c` (`c ≠ 0`) cannot be odd on `P_χ`. -/
theorem scaledSineSubInv_case6_obstruction {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (∀ (A : ↥(indicatorChar hp hq).nonNullSubsemigroup → ℂ),
      IsAdditive A →
      IsOddOnNonNull (indicatorChar hp hq) (swapEquiv hp hq hpq)
        (comp_swapEquiv hp hq hpq) A → A = 0) ∧
    (∀ c : ℂ, c ≠ 0 →
      ¬ IsOddOnPrimeLayer (indicatorChar hp hq) (swapEquiv hp hq hpq)
          (comp_swapEquiv hp hq hpq) (constRho hp hq c)) := by
  refine ⟨fun A hA hOddA ↦ ?_, fun c hc hOddρ ↦ ?_⟩
  · have hEvenA := isEvenOnNonNull_of_isAdditive hp hq hpq hA
    ext u
    have h1 := (isEvenOnNonNull_iff (indicatorChar hp hq) (swapEquiv hp hq hpq)
      (comp_swapEquiv hp hq hpq) A).mp hEvenA u
    have h2 := (isOddOnNonNull_iff (indicatorChar hp hq) (swapEquiv hp hq hpq)
      (comp_swapEquiv hp hq hpq) A).mp hOddA u
    rw [Pi.zero_apply]
    linear_combination (h2 - h1) / 2
  · have h := (isOddOnPrimeLayer_iff (indicatorChar hp hq) (swapEquiv hp hq hpq)
      (comp_swapEquiv hp hq hpq) (constRho hp hq c)).mp hOddρ
      ⟨⟨p, hp.two_le⟩, p_mem_primeLayer hp hq hpq⟩
    simp only [constRho_apply] at h
    exact hc (by linear_combination h / 2)

/-- Plugging `constRho hp hq c` (`c ≠ 0`) or a nonzero additive `A` on `S \ I` into `\eqref{App2}`
Case (6) with `χ = indicatorChar` and `σ = swapEquiv` never solves `IsScaledSineSubInv`. -/
theorem constRho_not_isScaledSineSubInv {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {α c d : ℂ} (hα : α ≠ 0)
    {A : ↥(indicatorChar hp hq).nonNullSubsemigroup → ℂ} (hA : IsAdditive A)
    (hne : A ≠ 0 ∨ c ≠ 0) :
    let σ := swapEquiv hp hq hpq
    let χ := indicatorChar hp hq
    let f : ↥geTwoSubsemigroup → ℂ :=
      fun x ↦ α * χ x + α * (1 + d) * χ.idealLayerExt A (constRho hp hq c) x
    let g : ↥geTwoSubsemigroup → ℂ :=
      fun x ↦ χ x + d * χ.idealLayerExt A (constRho hp hq c) x
    ¬ IsScaledSineSubInv σ α f g := by
  intro σ χ f g hsol
  rw [isScaledSineSubInv_iff_isSineSubInv hα, isSineSubInv_iff] at hsol
  let ϕ : ↥geTwoSubsemigroup → ℂ := χ.idealLayerExt A (constRho hp hq c)
  have hF : ∀ x, (α⁻¹ • f - g) x = ϕ x := fun x ↦ by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f, g, ϕ]
    field_simp [hα]; ring
  rcases hne with hAne | hcne
  · obtain ⟨u, hu⟩ : ∃ u : ↥χ.nonNullSubsemigroup, A u ≠ 0 := by
      by_contra! hcon; exact hAne (funext hcon)
    have hxy := hsol u.1 u.1
    rw [hF (u.1 * σ u.1), hF u.1] at hxy
    have hσu : σ u.1 = u.1 := by
      have h := congrArg (fun z : ↥χ.nonNullSubsemigroup ↦ z.1.1) (nonNullEquiv_eq_self hp hq hpq u)
      exact Subtype.ext h
    have huu_nn : u.1 * u.1 ∈ χ.nonNullSubsemigroup := χ.nonNullSubsemigroup.mul_mem u.2 u.2
    have hχu : χ u.1 = 1 :=
      indicatorChar_of_notMem hp hq (by rw [← nullIdeal_indicatorChar hp hq]; exact u.2)
    have hχuu : χ (u.1 * u.1) = 1 := by rw [map_mul, hχu, mul_one]
    rw [hσu] at hxy
    dsimp only [ϕ] at hxy
    rw [MulHom.idealLayerExt_of_mem_nonNull _ _ _ huu_nn,
      MulHom.idealLayerExt_of_mem_nonNull _ _ _ u.2, hχuu, hχu, one_mul, one_mul,
      show (⟨u.1 * u.1, huu_nn⟩ : ↥χ.nonNullSubsemigroup) = u * u from rfl, hA u u] at hxy
    have hsub : A u + A u = 0 := by linear_combination hxy
    exact hu (by linear_combination hsub / 2)
  · obtain ⟨r, hr, hrp, hrq⟩ := exists_prime_ne_ne p q
    have hr_nn := mem_nonNullSubsemigroup_of_prime hp hq hr hrp hrq
    let w : ↥geTwoSubsemigroup := ⟨r, hr.two_le⟩
    let p_elem : ↥geTwoSubsemigroup := ⟨p, hp.two_le⟩
    have hxy := hsol w p_elem
    rw [hF (w * σ p_elem), hF w, hF p_elem] at hxy
    have hσp : σ p_elem = ⟨q, hq.two_le⟩ := Subtype.ext (swapNat_prime_left hp hpq)
    have hwq_p : w * σ p_elem ∈ χ.primeLayer := by
      rw [hσp]
      exact χ.mul_left_mem_primeLayer (q_mem_primeLayer hp hq hpq) hr_nn
    have hχw : χ w = 1 :=
      indicatorChar_of_notMem hp hq (by rw [← nullIdeal_indicatorChar hp hq]; exact hr_nn)
    have hχp : χ p_elem = 0 :=
      indicatorChar_of_mem hp hq ((mem_primePairIdeal_iff).mpr (Or.inl dvd_rfl))
    dsimp only [ϕ, g] at hxy
    rw [MulHom.idealLayerExt_of_mem_primeLayer _ _ _ hwq_p,
      MulHom.idealLayerExt_of_mem_nonNull _ _ _ hr_nn,
      MulHom.idealLayerExt_of_mem_primeLayer _ _ _ (p_mem_primeLayer hp hq hpq),
      constRho_apply, constRho_apply, hχw, hχp, one_mul, zero_add] at hxy
    exact hcne (by linear_combination hxy / 2)

end EquationSolutionsAndObstruction

end PrimeSwapExample

end Papers.arxiv_2210_06181

end

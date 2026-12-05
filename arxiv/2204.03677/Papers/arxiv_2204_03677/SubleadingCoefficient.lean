module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.BakerAkhiezerAxioms
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Subleading Homogeneous Term of Modified Baker–Akhiezer Polynomials

This module establishes, under standard Lean axioms, the explicit formula for the subleading
degree-$(N - 1)$ homogeneous component $P_1(z, x)$ of the polynomial factor $P(z, x)$ of any
modified multi-dimensional Baker–Akhiezer function $\psi(z, x) = P(z, x) e^{\langle z, x \rangle}$
on the regular Calogero–Moser–Sutherland locus, both as a polynomial identity in
`MvPolynomial (Fin n) ℂ` and in pointwise rational quotient form away from the root hyperplanes
$\langle \gamma, z \rangle = 0$.

## Main declarations

* `rootQuotientPoly`, `dotLinearForm_mul_rootQuotientPoly`, `isHomogeneous_rootQuotientPoly`,
  `couplingConst_mul_dotLinearForm_mul_rootQuotientPoly`: canonical polynomial quotients
  $A_\gamma(z) = P_0(z) / \langle \gamma, z \rangle$ for $\gamma \in R_+$ and homogeneity of
  degree $N - 1$.
* `subleadingHomogeneous`, `subleadingModelPoly`,
  `subleadingHomogeneous_eq_of_isBakerAkhiezerAt`,
  `homogeneousComponent_degSum_sub_one_eq_of_isBakerAkhiezerAt`,
  `subleadingHomogeneous_bakerAkhiezerPoly`,
  `homogeneousComponent_bakerAkhiezerPoly_degSum_sub_one`: polynomial formula
  $P_1(z, x) = -\sum_{\gamma \in R_+} \frac{g_\gamma}{2} \coth\langle \gamma, x \rangle
  A_\gamma(z)$ on `cfg.regularLocus`.
* `eval_subleading_div_topHomogeneous_of_isBakerAkhiezerAt`,
  `eval_homogeneousComponent_div_topHomogeneous_of_isBakerAkhiezerAt`,
  `eval_bakerAkhiezerPoly_subleading_div_topHomogeneous`: pointwise quotient identity for
  $P_1(z, x) / P_0(z)$ off the root hyperplanes $\langle \gamma, z \rangle = 0$.
* `exists_subleading_nonunique_at_zero`: sharpness of `x ∈ cfg.regularLocus` showing that at the
  singular point $x = 0$, the subleading homogeneous component $P_1$ is not uniquely determined
  by `IsBakerAkhiezerAt`.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):

*  and
  (lines 380–511): `rootQuotientPoly`, `subleadingHomogeneous`, `subleadingModelPoly`,
  `subleadingHomogeneous_eq_of_isBakerAkhiezerAt`,
  `homogeneousComponent_degSum_sub_one_eq_of_isBakerAkhiezerAt`,
  `subleadingHomogeneous_bakerAkhiezerPoly`,
  `homogeneousComponent_bakerAkhiezerPoly_degSum_sub_one`,
  `eval_subleading_div_topHomogeneous_of_isBakerAkhiezerAt`,
  `eval_homogeneousComponent_div_topHomogeneous_of_isBakerAkhiezerAt`,
  `eval_bakerAkhiezerPoly_subleading_div_topHomogeneous`.

## Formalization notes

*  (lines 380–387) omits the regularity condition
  $\sinh\langle \gamma, x \rangle \neq 0$ (`x ∈ cfg.regularLocus`); at
  $x = 0 \notin \mathrm{regularLocus}$, $\coth\langle \gamma, 0 \rangle$ has a pole and the
  subleading homogeneous component $P_1$ fails to be uniquely determined
  (`exists_subleading_nonunique_at_zero`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Root Quotient Polynomials and Multiplicity Factorizations -/

section RootQuotientPoly

/-- If `cfg.posRoots` is non-empty, the total multiplicity degree `cfg.degSum` is at least `1`. -/
theorem RootConfig.one_le_degSum_of_posRoots_nonempty {n : ℕ} (cfg : RootConfig n)
    (hne : cfg.posRoots.Nonempty) : 1 ≤ cfg.degSum := by
  obtain ⟨γ, hγ⟩ := hne
  rcases cfg.mem_posRoots_iff_reduced.mp hγ with hred | ⟨α, hα, _, _⟩
  · exact (cfg.one_le_mult_of_mem_reducedPosRoots hred).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (cfg.reducedPosRoots_subset_posRoots hred))
  · exact (cfg.one_le_mult_of_mem_reducedPosRoots hα).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (cfg.reducedPosRoots_subset_posRoots hα))

/-- If `α ∈ cfg.posRoots`, then `(4 : ℂ) • α` does not belong to `cfg.roots`. -/
theorem RootConfig.four_smul_notMem_roots {n : ℕ} (cfg : RootConfig n) {α : Fin n → ℂ}
    (hα : α ∈ cfg.posRoots) : (4 : ℂ) • α ∉ cfg.roots := by
  have hα0 := cfg.ne_zero_of_mem_posRoots hα
  have hscalar : ∀ {c : ℂ}, c ≠ 1 → c • α ≠ α := fun hc heq ↦ hα0 <| by
    ext i; have hi := congrFun heq i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    exact mul_left_cancel₀ (sub_ne_zero.mpr hc) (by linear_combination hi)
  rw [cfg.roots_eq_union, Finset.mem_union]
  rintro (hp | hn)
  · rcases cfg.collinear_pos α hα ((4 : ℂ) • α) hp
        (fun h ↦ hscalar (by norm_num) h.symm) ⟨4, rfl⟩ with h1 | h2
    · exact hscalar (c := 2) (by norm_num) (by
        ext i; have hi := congrFun h1 i
        simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢; linear_combination hi / 2)
    · exact hscalar (c := 8) (by norm_num) (by
        calc (8 : ℂ) • α = (2 : ℂ) • ((4 : ℂ) • α) := by rw [smul_smul]; norm_num
          _ = α := h2.symm)
  · obtain ⟨β, hβ, hβeq⟩ := Finset.mem_image.mp hn
    have hβ4 : β = (-4 : ℂ) • α := by
      ext i; have hi := congrFun hβeq i
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linear_combination -hi
    rcases cfg.collinear_pos α hα β hβ
        (fun h ↦ by subst h; exact hscalar (by norm_num) hβ4.symm) ⟨-4, hβ4⟩ with h1 | h2
    · exact hα0 (by
        ext i; have hi1 := congrFun hβ4 i; have hi2 := congrFun h1 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢
        linear_combination (hi1 - hi2) / 6)
    · exact hscalar (c := -8) (by norm_num) (by
        calc (-8 : ℂ) • α = (2 : ℂ) • ((-4 : ℂ) • α) := by rw [smul_smul]; norm_num
          _ = (2 : ℂ) • β := by rw [hβ4]
          _ = α := h2.symm)

/-- For `α ∈ cfg.posRoots`, `(4 : ℂ) • α` has multiplicity `0`, so the coupling constant of
`(2 : ℂ) • α` equals `4 * m_{2α} * (m_{2α} + 1) * ⟨α, α⟩`. -/
theorem RootConfig.couplingConst_two_smul {n : ℕ} (cfg : RootConfig n) {α : Fin n → ℂ}
    (hα : α ∈ cfg.posRoots) :
    cfg.couplingConst ((2 : ℂ) • α) =
      4 * (cfg.mult ((2 : ℂ) • α) : ℂ) * ((cfg.mult ((2 : ℂ) • α) + 1 : ℕ) : ℂ) *
        bilinPair α α := by
  have hm4 : cfg.mult ((2 : ℂ) • ((2 : ℂ) • α)) = 0 := by
    rw [smul_smul]; norm_num; exact cfg.mult_eq_zero_of_notMem _ (cfg.four_smul_notMem_roots hα)
  rw [cfg.couplingConst_def, hm4]
  simp only [mul_zero, add_zero, bilinPair_smul_left, bilinPair_smul_right]; ring

/-- Polynomial quotient $A_\gamma(z) = P_0(z) / \langle \gamma, z \rangle$ obtained by lowering
the exponent of `MvPolynomial.dotLinearForm γ` in `cfg.topHomogeneous` by `1` whenever
`γ ∈ cfg.posRoots` and `1 ≤ cfg.mult γ` (and `0` otherwise). -/
noncomputable def rootQuotientPoly {n : ℕ} (cfg : RootConfig n) (γ : Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ := by
  classical
  exact if γ ∈ cfg.posRoots ∧ 1 ≤ cfg.mult γ then
    (∏ δ ∈ cfg.posRoots.erase γ, (MvPolynomial.dotLinearForm δ) ^ cfg.mult δ) *
      (MvPolynomial.dotLinearForm γ) ^ (cfg.mult γ - 1)
  else 0

/-- Definitional expansion of `rootQuotientPoly`. -/
theorem rootQuotientPoly_def {n : ℕ} (cfg : RootConfig n) (γ : Fin n → ℂ) :
    rootQuotientPoly cfg γ =
      @ite (MvPolynomial (Fin n) ℂ) (γ ∈ cfg.posRoots ∧ 1 ≤ cfg.mult γ)
        (Classical.propDecidable _)
        ((∏ δ ∈ cfg.posRoots.erase γ, (MvPolynomial.dotLinearForm δ) ^ cfg.mult δ) *
          (MvPolynomial.dotLinearForm γ) ^ (cfg.mult γ - 1))
        0 := by
  classical unfold rootQuotientPoly; split_ifs <;> rfl

/-- Outside `cfg.posRoots`, `rootQuotientPoly cfg γ` vanishes. -/
@[simp]
theorem rootQuotientPoly_of_notMem {n : ℕ} (cfg : RootConfig n) {γ : Fin n → ℂ}
    (hγ : γ ∉ cfg.posRoots) : rootQuotientPoly cfg γ = 0 := by
  classical simp [rootQuotientPoly_def, hγ]

/-- When `cfg.mult γ = 0`, `rootQuotientPoly cfg γ` vanishes. -/
@[simp]
theorem rootQuotientPoly_of_mult_eq_zero {n : ℕ} (cfg : RootConfig n) {γ : Fin n → ℂ}
    (hm : cfg.mult γ = 0) : rootQuotientPoly cfg γ = 0 := by
  classical simp [rootQuotientPoly_def, hm]

/-- Fundamental factorization $\langle \gamma, z \rangle A_\gamma(z) = P_0(z)$ for any
`γ ∈ cfg.posRoots` with `1 ≤ cfg.mult γ`. -/
theorem dotLinearForm_mul_rootQuotientPoly {n : ℕ} (cfg : RootConfig n) {γ : Fin n → ℂ}
    (hγ : γ ∈ cfg.posRoots) (hm : 1 ≤ cfg.mult γ) :
    MvPolynomial.dotLinearForm γ * rootQuotientPoly cfg γ = cfg.topHomogeneous := by
  classical
  simp only [rootQuotientPoly_def, hγ, hm, and_self, ↓reduceIte, cfg.topHomogeneous_def]
  rw [← Finset.mul_prod_erase cfg.posRoots _ hγ, mul_left_comm, ← pow_succ',
    Nat.sub_add_cancel hm, mul_comm]

/-- Weighted factorization $g_\gamma \langle \gamma, z \rangle A_\gamma(z) = g_\gamma P_0(z)$
valid for every `γ ∈ cfg.posRoots`. -/
theorem couplingConst_mul_dotLinearForm_mul_rootQuotientPoly {n : ℕ} (cfg : RootConfig n)
    {γ : Fin n → ℂ} (hγ : γ ∈ cfg.posRoots) :
    MvPolynomial.C (cfg.couplingConst γ) *
        (MvPolynomial.dotLinearForm γ * rootQuotientPoly cfg γ) =
      MvPolynomial.C (cfg.couplingConst γ) * cfg.topHomogeneous := by
  by_cases hm : 1 ≤ cfg.mult γ
  · rw [dotLinearForm_mul_rootQuotientPoly cfg hγ hm]
  · simp [cfg.couplingConst_def, show cfg.mult γ = 0 by omega]

/-- Every `rootQuotientPoly cfg γ` is homogeneous of degree `cfg.degSum - 1`. -/
theorem isHomogeneous_rootQuotientPoly {n : ℕ} (cfg : RootConfig n) (γ : Fin n → ℂ) :
    (rootQuotientPoly cfg γ).IsHomogeneous (cfg.degSum - 1) := by
  classical
  by_cases hcond : γ ∈ cfg.posRoots ∧ 1 ≤ cfg.mult γ
  · obtain ⟨hγ, hm⟩ := hcond
    have hprod : ∀ s : Finset (Fin n → ℂ),
        (∏ δ ∈ s, (MvPolynomial.dotLinearForm δ) ^ cfg.mult δ).IsHomogeneous
          (∑ δ ∈ s, cfg.mult δ) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.isHomogeneous_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hpow : ((MvPolynomial.dotLinearForm a) ^ cfg.mult a).IsHomogeneous (cfg.mult a) := by
          simpa using (MvPolynomial.isHomogeneous_dotLinearForm a).pow (cfg.mult a)
        exact hpow.mul ih
    simp only [rootQuotientPoly_def, hγ, hm, and_self, ↓reduceIte]
    have hdeg : (∑ δ ∈ cfg.posRoots.erase γ, cfg.mult δ) + (cfg.mult γ - 1) = cfg.degSum - 1 := by
      have hsum := Finset.add_sum_erase cfg.posRoots cfg.mult hγ
      rw [cfg.degSum_def, ← hsum]; omega
    rw [← hdeg]
    have hpowγ : ((MvPolynomial.dotLinearForm γ) ^ (cfg.mult γ - 1)).IsHomogeneous
        (cfg.mult γ - 1) := by
      simpa using (MvPolynomial.isHomogeneous_dotLinearForm γ).pow (cfg.mult γ - 1)
    exact (hprod (cfg.posRoots.erase γ)).mul hpowγ
  · simp [rootQuotientPoly_def, hcond, MvPolynomial.isHomogeneous_zero]

/-- Total degree bound `(rootQuotientPoly cfg γ).totalDegree ≤ cfg.degSum - 1`. -/
theorem totalDegree_rootQuotientPoly_le {n : ℕ} (cfg : RootConfig n) (γ : Fin n → ℂ) :
    (rootQuotientPoly cfg γ).totalDegree ≤ cfg.degSum - 1 :=
  (isHomogeneous_rootQuotientPoly cfg γ).totalDegree_le

private noncomputable def reducedComplementPoly {n : ℕ} (cfg : RootConfig n) (α : Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ := by
  classical
  exact MvPolynomial.C ((2 : ℂ) ^ cfg.mult ((2 : ℂ) • α)) *
    ∏ γ ∈ (cfg.posRoots.erase α).erase ((2 : ℂ) • α),
      (MvPolynomial.dotLinearForm γ) ^ cfg.mult γ

private lemma two_smul_ne_self_of_ne_zero {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) :
    (2 : ℂ) • α ≠ α := fun heq ↦ hα <| by
  ext i; have hi := congrFun heq i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linear_combination hi

private lemma topHomogeneous_eq_pow_mul_reducedComplement {n : ℕ} (cfg : RootConfig n)
    {α : Fin n → ℂ} (hα : α ∈ cfg.posRoots) :
    cfg.topHomogeneous =
      (MvPolynomial.dotLinearForm α) ^ (cfg.mult α + cfg.mult ((2 : ℂ) • α)) *
        reducedComplementPoly cfg α := by
  classical
  have hα0 := cfg.ne_zero_of_mem_posRoots hα
  have hdot2 : MvPolynomial.dotLinearForm ((2 : ℂ) • α) =
      MvPolynomial.C 2 * MvPolynomial.dotLinearForm α := by
    rw [MvPolynomial.dotLinearForm_smul, MvPolynomial.smul_eq_C_mul]
  rw [cfg.topHomogeneous_def, ← Finset.mul_prod_erase cfg.posRoots _ hα]
  by_cases h2 : (2 : ℂ) • α ∈ cfg.posRoots
  · have h2e : (2 : ℂ) • α ∈ cfg.posRoots.erase α :=
      Finset.mem_erase.mpr ⟨two_smul_ne_self_of_ne_zero hα0, h2⟩
    rw [← Finset.mul_prod_erase (cfg.posRoots.erase α) _ h2e, reducedComplementPoly,
      hdot2, mul_pow, ← map_pow, pow_add]; ring
  · have hm2 : cfg.mult ((2 : ℂ) • α) = 0 := by
      by_contra hne; exact h2 (cfg.two_smul_mem_posRoots_of_mult_ne_zero hα hne)
    have her : (cfg.posRoots.erase α).erase ((2 : ℂ) • α) = cfg.posRoots.erase α :=
      Finset.erase_eq_of_notMem fun hm ↦ h2 (Finset.mem_of_mem_erase hm)
    simp [reducedComplementPoly, hm2, her, map_one]

private lemma rootQuotientPoly_reduced_eq {n : ℕ} (cfg : RootConfig n) {α : Fin n → ℂ}
    (hα : α ∈ cfg.reducedPosRoots) :
    rootQuotientPoly cfg α =
      (MvPolynomial.dotLinearForm α) ^ (cfg.mult α + cfg.mult ((2 : ℂ) • α) - 1) *
        reducedComplementPoly cfg α := by
  have hαp := cfg.reducedPosRoots_subset_posRoots hα
  have hm₁ := cfg.one_le_mult_of_mem_reducedPosRoots hα
  apply mul_left_cancel₀ (mt MvPolynomial.dotLinearForm_eq_zero_iff.mp
    (cfg.ne_zero_of_mem_posRoots hαp))
  rw [dotLinearForm_mul_rootQuotientPoly cfg hαp hm₁,
    topHomogeneous_eq_pow_mul_reducedComplement cfg hαp, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel (by omega)]

private lemma rootQuotientPoly_two_smul_eq {n : ℕ} (cfg : RootConfig n) {α : Fin n → ℂ}
    (hα : α ∈ cfg.reducedPosRoots) (hm₂ : 1 ≤ cfg.mult ((2 : ℂ) • α)) :
    rootQuotientPoly cfg ((2 : ℂ) • α) =
      MvPolynomial.C (2⁻¹ : ℂ) *
        ((MvPolynomial.dotLinearForm α) ^ (cfg.mult α + cfg.mult ((2 : ℂ) • α) - 1) *
          reducedComplementPoly cfg α) := by
  have hαp := cfg.reducedPosRoots_subset_posRoots hα
  have h2p := cfg.two_smul_mem_posRoots_of_mult_ne_zero hαp (by omega)
  apply mul_left_cancel₀ (mt MvPolynomial.dotLinearForm_eq_zero_iff.mp
    (cfg.ne_zero_of_mem_posRoots h2p))
  rw [dotLinearForm_mul_rootQuotientPoly cfg h2p hm₂,
    topHomogeneous_eq_pow_mul_reducedComplement cfg hαp, MvPolynomial.dotLinearForm_smul,
    MvPolynomial.smul_eq_C_mul]
  have h2inv : MvPolynomial.C (2 : ℂ) * MvPolynomial.C (2⁻¹ : ℂ) =
      (1 : MvPolynomial (Fin n) ℂ) := by rw [← map_mul]; norm_num
  symm
  calc (MvPolynomial.C 2 * MvPolynomial.dotLinearForm α) *
        (MvPolynomial.C (2⁻¹ : ℂ) *
          (MvPolynomial.dotLinearForm α ^ (cfg.mult α + cfg.mult ((2 : ℂ) • α) - 1) *
            reducedComplementPoly cfg α))
      = (MvPolynomial.C (2 : ℂ) * MvPolynomial.C (2⁻¹ : ℂ)) *
          ((MvPolynomial.dotLinearForm α *
            MvPolynomial.dotLinearForm α ^ (cfg.mult α + cfg.mult ((2 : ℂ) • α) - 1)) *
            reducedComplementPoly cfg α) := by ring
    _ = MvPolynomial.dotLinearForm α ^ (cfg.mult α + cfg.mult ((2 : ℂ) • α)) *
          reducedComplementPoly cfg α := by
        rw [h2inv, one_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]

private lemma pow_dvd_rootQuotientPoly_of_ne {n : ℕ} (cfg : RootConfig n) {α γ : Fin n → ℂ}
    (hα : α ∈ cfg.posRoots) (hγ : γ ∈ cfg.posRoots) (hne1 : γ ≠ α) (hne2 : γ ≠ (2 : ℂ) • α) :
    (MvPolynomial.dotLinearForm α) ^ (cfg.mult α + cfg.mult ((2 : ℂ) • α)) ∣
      rootQuotientPoly cfg γ := by
  classical
  by_cases hm : 1 ≤ cfg.mult γ
  · simp only [rootQuotientPoly_def, hγ, hm, and_self, ↓reduceIte]
    refine dvd_mul_of_dvd_left ?_ _
    rw [← Finset.mul_prod_erase (cfg.posRoots.erase γ) _ (Finset.mem_erase.mpr ⟨hne1.symm, hα⟩)]
    by_cases h2 : (2 : ℂ) • α ∈ cfg.posRoots
    · have h2e : (2 : ℂ) • α ∈ (cfg.posRoots.erase γ).erase α :=
        Finset.mem_erase.mpr ⟨two_smul_ne_self_of_ne_zero (cfg.ne_zero_of_mem_posRoots hα),
          Finset.mem_erase.mpr ⟨hne2.symm, h2⟩⟩
      rw [← Finset.mul_prod_erase ((cfg.posRoots.erase γ).erase α) _ h2e,
        MvPolynomial.dotLinearForm_smul, MvPolynomial.smul_eq_C_mul, mul_pow, pow_add]
      exact ⟨MvPolynomial.C (2 : ℂ) ^ cfg.mult ((2 : ℂ) • α) *
        ∏ x ∈ ((cfg.posRoots.erase γ).erase α).erase ((2 : ℂ) • α),
          MvPolynomial.dotLinearForm x ^ cfg.mult x, by ring⟩
    · have hm2 : cfg.mult ((2 : ℂ) • α) = 0 := by
        by_contra hne; exact h2 (cfg.two_smul_mem_posRoots_of_mult_ne_zero hα hne)
      rw [hm2, add_zero]; exact dvd_mul_right _ _
  · simp [show cfg.mult γ = 0 by omega]

end RootQuotientPoly

/-! ### 2. Subleading Symmetric-Difference Polynomial Calculus -/

section SubleadingCalculus

private lemma isHomogeneous_monomial_one {n : ℕ} (m : Fin n →₀ ℕ) {k : ℕ} (hm : m.degree = k) :
    (MvPolynomial.monomial m (1 : ℂ)).IsHomogeneous k := fun d hd ↦ by
  rw [MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with h
  · subst h
    simpa [Finsupp.weight_apply, smul_eq_mul, mul_one, Finsupp.sum, ← Finsupp.degree_apply]
      using hm
  · exact (hd rfl).elim

private lemma eq_zero_of_degree_eq_zero {n : ℕ} {m : Fin n →₀ ℕ} (hm : m.degree = 0) : m = 0 := by
  ext i; by_contra hi
  have h1 := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr hi)
  rw [← Finsupp.degree_apply, hm] at h1; simp only [Finsupp.coe_zero, Pi.zero_apply] at *; omega

private lemma homogeneousComponent_taylor_monomial {n : ℕ} (a : Fin n → ℂ) :
    ∀ (d : ℕ) (m : Fin n →₀ ℕ), m.degree = d →
      (MvPolynomial.taylor a (MvPolynomial.monomial m (1 : ℂ))).homogeneousComponent d =
          MvPolynomial.monomial m 1 ∧
        (1 ≤ d →
          (MvPolynomial.taylor a (MvPolynomial.monomial m (1 : ℂ))).homogeneousComponent
              (d - 1) = MvPolynomial.dirDeriv a (MvPolynomial.monomial m 1)) := by
  intro d; induction d with
  | zero =>
    intro m hm; have hm0 := eq_zero_of_degree_eq_zero hm; subst hm0
    refine ⟨?_, fun h ↦ by omega⟩
    have h1 : (MvPolynomial.monomial (0 : Fin n →₀ ℕ) (1 : ℂ)) = 1 := by simp
    rw [h1, map_one, MvPolynomial.homogeneousComponent_eq_self
      (MvPolynomial.isHomogeneous_one (Fin n) ℂ)]
  | succ d ih =>
    intro m hm
    have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at hm
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
    have him : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let m' := m - Finsupp.single i 1
    have hm_eq : m = Finsupp.single i 1 + m' := by
      ext j; by_cases hj : j = i <;> simp [m', hj]; omega
    have hm'_deg : m'.degree = d := by
      have := congrArg Finsupp.degree hm_eq; simp [map_add, hm] at this; omega
    obtain ⟨htop', hsub'⟩ := ih m' hm'_deg
    set M' : MvPolynomial (Fin n) ℂ := MvPolynomial.monomial m' 1
    have hprod : MvPolynomial.monomial m (1 : ℂ) = MvPolynomial.X i * M' := by
      rw [hm_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    have htaylor : MvPolynomial.taylor a (MvPolynomial.monomial m (1 : ℂ)) =
        MvPolynomial.X i * MvPolynomial.taylor a M' +
          MvPolynomial.C (a i) * MvPolynomial.taylor a M' := by
      rw [hprod, map_mul, MvPolynomial.taylor_X, add_mul]
    have htd_tM' : (MvPolynomial.taylor a M').totalDegree ≤ d :=
      (MvPolynomial.totalDegree_taylor_le a M').trans
        (isHomogeneous_monomial_one m' hm'_deg).totalDegree_le
    refine ⟨?_, fun _ ↦ ?_⟩
    · rw [htaylor, map_add, mul_comm (MvPolynomial.X i),
        (MvPolynomial.isHomogeneous_X ℂ i).homogeneousComponent_mul_right _ (d + 1),
        MvPolynomial.homogeneousComponent_C_mul,
        MvPolynomial.homogeneousComponent_eq_zero (d + 1) _
          (htd_tM'.trans_lt (Nat.lt_succ_self d))]
      simp [htop', hprod, mul_comm]
    · simp only [Nat.add_sub_cancel]
      rw [htaylor, map_add, MvPolynomial.homogeneousComponent_C_mul, htop']
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
      · have hM'1 : M' = 1 := by simp [M', eq_zero_of_degree_eq_zero hm'_deg]
        rw [mul_comm (MvPolynomial.X i),
          (MvPolynomial.isHomogeneous_X ℂ i).homogeneousComponent_mul_right _ 0]
        simp [hprod, hM'1]
      · rw [mul_comm (MvPolynomial.X i),
          (MvPolynomial.isHomogeneous_X ℂ i).homogeneousComponent_mul_right _ d]
        split_ifs with hd1
        · rw [hsub' hd_pos, hprod, MvPolynomial.dirDeriv_mul, MvPolynomial.dirDeriv_X]; ring
        · omega

private lemma homogeneousComponent_taylor_of_totalDegree_le {n : ℕ} (a : Fin n → ℂ)
    {k : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.totalDegree ≤ k + 1) :
    (MvPolynomial.taylor a Q).homogeneousComponent (k + 1) = Q.homogeneousComponent (k + 1) ∧
      (MvPolynomial.taylor a Q).homogeneousComponent k =
        MvPolynomial.dirDeriv a (Q.homogeneousComponent (k + 1)) + Q.homogeneousComponent k := by
  classical
  have hQsum : Q = ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) * MvPolynomial.monomial m 1 := by
    conv_lhs => rw [Q.as_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [MvPolynomial.C_mul_monomial, mul_one]
  have hm_le : ∀ m ∈ Q.support, m.degree ≤ k + 1 := fun m hm ↦ by
    rw [Finsupp.degree_apply]; exact (MvPolynomial.le_totalDegree hm).trans hQ
  have htd_mon : ∀ m : Fin n →₀ ℕ,
      (MvPolynomial.taylor a (MvPolynomial.monomial m (1 : ℂ))).totalDegree ≤ m.degree :=
    fun m ↦ (MvPolynomial.totalDegree_taylor_le a _).trans
      (isHomogeneous_monomial_one m rfl).totalDegree_le
  constructor
  · conv_lhs => rw [hQsum]
    conv_rhs => rw [hQsum]
    simp only [map_sum, map_mul, MvPolynomial.taylor_C, MvPolynomial.homogeneousComponent_C_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases lt_or_eq_of_le (hm_le m hm) with hlt | heq
    · rw [MvPolynomial.homogeneousComponent_eq_zero (k + 1) _ ((htd_mon m).trans_lt hlt),
        MvPolynomial.homogeneousComponent_eq_zero (k + 1) _
          ((isHomogeneous_monomial_one m rfl).totalDegree_le.trans_lt hlt)]
    · rw [(homogeneousComponent_taylor_monomial a (k + 1) m heq).1,
        MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_monomial_one m heq)]
  · conv_lhs => rw [hQsum]
    have hdir : MvPolynomial.dirDeriv a (Q.homogeneousComponent (k + 1)) =
        ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) *
          MvPolynomial.dirDeriv a
            ((MvPolynomial.monomial m (1 : ℂ)).homogeneousComponent (k + 1)) := by
      conv_lhs => rw [hQsum]
      simp only [map_sum, ← MvPolynomial.smul_eq_C_mul, map_smul]
    rw [hdir]
    conv_rhs => arg 2; rw [hQsum]
    simp only [map_sum, map_mul, MvPolynomial.taylor_C, MvPolynomial.homogeneousComponent_C_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← mul_add]; congr 1
    rcases lt_or_eq_of_le (hm_le m hm) with hlt | heq
    · rw [MvPolynomial.homogeneousComponent_eq_zero (k + 1) _
        ((isHomogeneous_monomial_one m rfl).totalDegree_le.trans_lt hlt), map_zero, zero_add]
      rcases lt_or_eq_of_le (by omega : m.degree ≤ k) with hlt_k | heq_k
      · rw [MvPolynomial.homogeneousComponent_eq_zero k _ ((htd_mon m).trans_lt hlt_k),
          MvPolynomial.homogeneousComponent_eq_zero k _
            ((isHomogeneous_monomial_one m rfl).totalDegree_le.trans_lt hlt_k)]
      · rw [(homogeneousComponent_taylor_monomial a k m heq_k).1,
          MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_monomial_one m heq_k)]
    · have h0_k : (MvPolynomial.monomial m (1 : ℂ)).homogeneousComponent k = 0 := by
        ext ν; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
        split_ifs with h1 h2
        · subst h2; omega
        · rfl
        · simp
      rw [MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_monomial_one m heq), h0_k,
        add_zero]
      simpa using (homogeneousComponent_taylor_monomial a (k + 1) m heq).2 (by omega)

private noncomputable def subComp {n : ℕ} (d : ℕ) (Q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  if 1 ≤ d then Q.homogeneousComponent (d - 1) else 0

private noncomputable def polySymmDiffSub {n : ℕ} (γ x : Fin n → ℂ)
    (Q : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.C (Complex.exp (bilinPair γ x)) * MvPolynomial.taylor γ Q -
    MvPolynomial.C (Complex.exp (-bilinPair γ x)) * MvPolynomial.taylor (-γ) Q

private lemma eval_polySymmDiffSub_mul_exp {n : ℕ} (γ x z : Fin n → ℂ)
    (Q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval z (polySymmDiffSub γ x Q) * Complex.exp (bilinPair z x) =
      symmDiffVec γ (fun w ↦ MvPolynomial.eval w Q * Complex.exp (bilinPair w x)) z := by
  simp only [polySymmDiffSub, symmDiffVec_apply, map_sub, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_taylor, bilinPair_add_left, bilinPair_sub_left, Complex.exp_add,
    Complex.exp_sub, Complex.exp_neg]
  rw [show z - γ = z + (-γ) from sub_eq_add_neg z γ]; ring

private lemma polySymmDiff_step_subleading {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0)
    (γ x : Fin n → ℂ) {d : ℕ} (hd : 1 ≤ d) {Q : MvPolynomial (Fin n) ℂ} (hQd : Q.totalDegree ≤ d)
    (hvan : ∀ z : Fin n → ℂ, bilinPair α z = 0 →
      symmDiffVec γ (fun w ↦ MvPolynomial.eval w Q * Complex.exp (bilinPair w x)) z = 0) :
    ∃ Q' : MvPolynomial (Fin n) ℂ,
      Q'.totalDegree ≤ d - 1 ∧
      hypDiv α 0 (symmDiffVec γ (fun w ↦ MvPolynomial.eval w Q * Complex.exp (bilinPair w x))) =
        (fun w ↦ MvPolynomial.eval w Q' * Complex.exp (bilinPair w x)) ∧
      MvPolynomial.dotLinearForm α * Q'.homogeneousComponent (d - 1) =
        MvPolynomial.C (2 * Complex.sinh (bilinPair γ x)) * Q.homogeneousComponent d ∧
      MvPolynomial.dotLinearForm α * subComp (d - 1) Q' =
        MvPolynomial.C (2 * Complex.cosh (bilinPair γ x)) *
          MvPolynomial.dirDeriv γ (Q.homogeneousComponent d) +
        MvPolynomial.C (2 * Complex.sinh (bilinPair γ x)) * subComp d Q := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel, subComp, hd, ↓reduceIte]
  set R := polySymmDiffSub γ x Q
  have hR_le : R.totalDegree ≤ k + 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      (((MvPolynomial.totalDegree_mul _ _).trans (by simp)).trans
        ((MvPolynomial.totalDegree_taylor_le γ Q).trans hQd))
      (((MvPolynomial.totalDegree_mul _ _).trans (by simp)).trans
        ((MvPolynomial.totalDegree_taylor_le (-γ) Q).trans hQd)))
  obtain ⟨htop_pos, hsub_pos⟩ := homogeneousComponent_taylor_of_totalDegree_le γ hQd
  obtain ⟨htop_neg, hsub_neg⟩ := homogeneousComponent_taylor_of_totalDegree_le (-γ) hQd
  have hR_top : R.homogeneousComponent (k + 1) =
      MvPolynomial.C (2 * Complex.sinh (bilinPair γ x)) * Q.homogeneousComponent (k + 1) := by
    dsimp only [R, polySymmDiffSub]
    rw [map_sub, MvPolynomial.homogeneousComponent_C_mul, MvPolynomial.homogeneousComponent_C_mul,
      htop_pos, htop_neg, ← sub_mul, ← map_sub]
    congr 2; exact (Complex.two_sinh (bilinPair γ x)).symm
  have hR_sub : R.homogeneousComponent k =
      MvPolynomial.C (2 * Complex.cosh (bilinPair γ x)) *
        MvPolynomial.dirDeriv γ (Q.homogeneousComponent (k + 1)) +
      MvPolynomial.C (2 * Complex.sinh (bilinPair γ x)) * Q.homogeneousComponent k := by
    dsimp only [R, polySymmDiffSub]
    rw [map_sub, MvPolynomial.homogeneousComponent_C_mul, MvPolynomial.homogeneousComponent_C_mul,
      hsub_pos, hsub_neg, MvPolynomial.dirDeriv_neg, LinearMap.neg_apply]
    have hc : (MvPolynomial.C (Complex.exp (bilinPair γ x)) : MvPolynomial (Fin n) ℂ) +
        MvPolynomial.C (Complex.exp (-bilinPair γ x)) =
        MvPolynomial.C (2 * Complex.cosh (bilinPair γ x)) := by rw [← map_add, Complex.two_cosh]
    have hs : (MvPolynomial.C (Complex.exp (bilinPair γ x)) : MvPolynomial (Fin n) ℂ) -
        MvPolynomial.C (Complex.exp (-bilinPair γ x)) =
        MvPolynomial.C (2 * Complex.sinh (bilinPair γ x)) := by rw [← map_sub, Complex.two_sinh]
    linear_combination hc * MvPolynomial.dirDeriv γ (Q.homogeneousComponent (k + 1)) +
      hs * Q.homogeneousComponent k
  obtain ⟨Q', hQ'eq⟩ := (dotLinearForm_dvd_iff_forall_eval_eq_zero hα).mpr fun z hz ↦ by
    have he := hvan z hz; rw [← eval_polySymmDiffSub_mul_exp] at he
    exact (mul_eq_zero.mp he).resolve_right (Complex.exp_ne_zero _)
  have hQ'_le : Q'.totalDegree ≤ k := by
    by_cases hQ'0 : Q' = 0
    · simp [hQ'0]
    · have hmul : R.totalDegree = 1 + Q'.totalDegree := by
        dsimp only [R] at hQ'eq ⊢
        rw [hQ'eq, MvPolynomial.totalDegree_mul_of_isDomain
          (mt MvPolynomial.dotLinearForm_eq_zero_iff.mp hα) hQ'0,
          MvPolynomial.totalDegree_dotLinearForm hα]
      omega
  have hQ'_hyp :
      hypDiv α 0 (symmDiffVec γ (fun w ↦ MvPolynomial.eval w Q * Complex.exp (bilinPair w x))) =
        fun w ↦ MvPolynomial.eval w Q' * Complex.exp (bilinPair w x) := by
    have hanal : AnalyticOnNhd ℂ
        (fun w ↦ MvPolynomial.eval w Q' * Complex.exp (bilinPair w x)) univ := by
      simp_rw [bilinPair_comm _ x]
      exact (AnalyticOnNhd.eval_mvPolynomial Q').mul
        (AnalyticOnNhd.cexp (analyticOnNhd_bilinPair_right x))
    refine hypDiv_eq_of_mul_eq hα 0 hanal fun z ↦ ?_
    rw [← eval_polySymmDiffSub_mul_exp, hQ'eq, sub_zero, map_mul, eval_dotLinearForm_eq_bilinPair]
    ring
  have hmul_top : MvPolynomial.dotLinearForm α * Q'.homogeneousComponent k =
      R.homogeneousComponent (k + 1) := by
    have h1 := congrArg (MvPolynomial.homogeneousComponent (k + 1)) hQ'eq
    rw [mul_comm (MvPolynomial.dotLinearForm α) Q',
      (MvPolynomial.isHomogeneous_dotLinearForm α).homogeneousComponent_mul_right Q'
        (k + 1)] at h1
    simpa [mul_comm] using h1.symm
  have hmul_sub : MvPolynomial.dotLinearForm α * (if 1 ≤ k then Q'.homogeneousComponent (k - 1)
      else 0) = R.homogeneousComponent k := by
    have h1 := congrArg (MvPolynomial.homogeneousComponent k) hQ'eq
    rw [mul_comm (MvPolynomial.dotLinearForm α) Q',
      (MvPolynomial.isHomogeneous_dotLinearForm α).homogeneousComponent_mul_right Q' k] at h1
    split_ifs at h1 ⊢ with hk <;> simpa [mul_comm] using h1.symm
  exact ⟨Q', hQ'_le, hQ'_hyp, hmul_top.trans hR_top, hmul_sub.trans hR_sub⟩

private lemma iterate_comp_symmDiffVec_local {n : ℕ} (γ α : Fin n → ℂ) (j : ℕ)
    (g : (Fin n → ℂ) → ℂ) :
    (symmDiffVec γ ∘ hypDiv α 0)^[j] (symmDiffVec γ g) =
      symmDiffVec γ ((hypDiv α 0 ∘ symmDiffVec γ)^[j] g) := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.comp_apply, ih,
      Function.iterate_succ_apply' (hypDiv α 0 ∘ symmDiffVec γ) j g]; rfl

private lemma iterate_subleading_mod_pow {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0)
    {γ x : Fin n → ℂ} (hsinh : Complex.sinh (bilinPair γ x) ≠ 0)
    {d₀ e₀ : ℕ} (hed : e₀ ≤ d₀) {Q₀ B : MvPolynomial (Fin n) ℂ} (hQ₀ : Q₀.totalDegree ≤ d₀)
    {c₀ : ℂ} (htop₀ : Q₀.homogeneousComponent d₀ =
      MvPolynomial.C c₀ * (MvPolynomial.dotLinearForm α) ^ e₀ * B) :
    ∀ k : ℕ, k ≤ e₀ →
      (∀ s ∈ Finset.Icc 1 k, ∀ z : Fin n → ℂ, bilinPair α z = 0 →
        ((symmDiffVec γ ∘ hypDiv α 0)^[s - 1]
          (symmDiffVec γ (fun w ↦ MvPolynomial.eval w Q₀ * Complex.exp (bilinPair w x)))) z = 0) →
      ∃ Qk : MvPolynomial (Fin n) ℂ,
        Qk.totalDegree ≤ d₀ - k ∧
        (hypDiv α 0 ∘ symmDiffVec γ)^[k]
            (fun w ↦ MvPolynomial.eval w Q₀ * Complex.exp (bilinPair w x)) =
          (fun w ↦ MvPolynomial.eval w Qk * Complex.exp (bilinPair w x)) ∧
        Qk.homogeneousComponent (d₀ - k) =
          MvPolynomial.C (c₀ * (2 * Complex.sinh (bilinPair γ x)) ^ k) *
            (MvPolynomial.dotLinearForm α) ^ (e₀ - k) * B ∧
        (MvPolynomial.dotLinearForm α) ^ e₀ ∣
          ((MvPolynomial.dotLinearForm α) ^ k * subComp (d₀ - k) Qk -
            MvPolynomial.C ((2 * Complex.sinh (bilinPair γ x)) ^ k) *
              (subComp d₀ Q₀ +
                MvPolynomial.C
                  ((∑ i ∈ Finset.range k, ((e₀ - i : ℕ) : ℂ)) * bilinPair γ α * c₀ *
                    (Complex.cosh (bilinPair γ x) / Complex.sinh (bilinPair γ x))) *
                  (MvPolynomial.dotLinearForm α) ^ (e₀ - 1) * B)) := by
  intro k; induction k with
  | zero => intro _ _; exact ⟨Q₀, hQ₀, rfl, by simpa using htop₀, by simp⟩
  | succ k ih =>
    intro hke hvan
    obtain ⟨Qk, hQk_deg, hQk_fn, hQk_top, hQk_dvd⟩ := ih (by omega) fun s hs ↦
      hvan s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
        (Finset.mem_Icc.mp hs).2.trans (Nat.le_succ k)⟩)
    have hvan_k : ∀ z : Fin n → ℂ, bilinPair α z = 0 →
        symmDiffVec γ (fun w ↦ MvPolynomial.eval w Qk * Complex.exp (bilinPair w x)) z = 0 := by
      intro z hz
      have h0 := hvan (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) z hz
      rwa [Nat.add_sub_cancel, iterate_comp_symmDiffVec_local, hQk_fn] at h0
    obtain ⟨Qk1, hQk1_deg, hQk1_fn, hQk1_top_mul, hQk1_sub_mul⟩ :=
      polySymmDiff_step_subleading hα γ x (by omega : 1 ≤ d₀ - k) hQk_deg hvan_k
    set L := MvPolynomial.dotLinearForm α
    set sγ : ℂ := 2 * Complex.sinh (bilinPair γ x)
    set cγ : ℂ := 2 * Complex.cosh (bilinPair γ x)
    set tγ : ℂ := Complex.cosh (bilinPair γ x) / Complex.sinh (bilinPair γ x)
    have htop_eq : Qk1.homogeneousComponent (d₀ - (k + 1)) =
        MvPolynomial.C (c₀ * sγ ^ (k + 1)) * L ^ (e₀ - (k + 1)) * B := by
      rw [show d₀ - (k + 1) = d₀ - k - 1 by omega]
      apply mul_left_cancel₀ (mt MvPolynomial.dotLinearForm_eq_zero_iff.mp hα)
      rw [hQk1_top_mul, hQk_top]
      have hpow : L * L ^ (e₀ - (k + 1)) = L ^ (e₀ - k) := by
        rw [← pow_succ', show e₀ - (k + 1) + 1 = e₀ - k by omega]
      rw [← hpow]; simp only [map_mul, pow_succ]; ring
    have hfn_eq : (hypDiv α 0 ∘ symmDiffVec γ)^[k + 1]
          (fun w ↦ MvPolynomial.eval w Q₀ * Complex.exp (bilinPair w x)) =
        fun w ↦ MvPolynomial.eval w Qk1 * Complex.exp (bilinPair w x) := by
      rw [Function.iterate_succ_apply', Function.comp_apply, hQk_fn, hQk1_fn]
    refine ⟨Qk1, by simpa [Nat.sub_sub] using hQk1_deg, hfn_eq, htop_eq, ?_⟩
    rw [show d₀ - (k + 1) = d₀ - k - 1 by omega]
    have hdir_pow : MvPolynomial.dirDeriv γ (L ^ (e₀ - k)) =
        MvPolynomial.C (((e₀ - k : ℕ) : ℂ) * bilinPair γ α) * L ^ (e₀ - k - 1) := by
      obtain ⟨m, hm⟩ : ∃ m, e₀ - k = m + 1 := ⟨e₀ - k - 1, by omega⟩
      rw [hm, MvPolynomial.dirDeriv_pow, Nat.add_sub_cancel, MvPolynomial.dirDeriv_dotLinearForm,
        bilinPair_def, MvPolynomial.smul_eq_C_mul]
      simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one]; ring
    have hdir_top : MvPolynomial.dirDeriv γ (Qk.homogeneousComponent (d₀ - k)) =
        MvPolynomial.C (c₀ * sγ ^ k * ((e₀ - k : ℕ) : ℂ) * bilinPair γ α) * L ^ (e₀ - k - 1) * B +
        MvPolynomial.C (c₀ * sγ ^ k) * L ^ (e₀ - k) * MvPolynomial.dirDeriv γ B := by
      rw [hQk_top, show MvPolynomial.C (c₀ * sγ ^ k) * L ^ (e₀ - k) * B =
          (c₀ * sγ ^ k) • (L ^ (e₀ - k) * B) by rw [MvPolynomial.smul_eq_C_mul, mul_assoc],
        map_smul, MvPolynomial.dirDeriv_mul, hdir_pow, MvPolynomial.smul_eq_C_mul]
      simp only [map_mul]; ring
    have hmul := congrArg (L ^ k * ·) hQk1_sub_mul
    have hpow1 : L ^ k * L ^ (e₀ - k - 1) = L ^ (e₀ - 1) := by
      rw [← pow_add, show k + (e₀ - k - 1) = e₀ - 1 by omega]
    have hpow2 : L ^ k * L ^ (e₀ - k) = L ^ e₀ := by
      rw [← pow_add, show k + (e₀ - k) = e₀ by omega]
    set dγ : ℂ := c₀ * sγ ^ k * ((e₀ - k : ℕ) : ℂ) * bilinPair γ α
    have hstep_mul : L ^ (k + 1) * subComp (d₀ - k - 1) Qk1 =
        MvPolynomial.C sγ * (L ^ k * subComp (d₀ - k) Qk) +
        MvPolynomial.C (cγ * dγ) * L ^ (e₀ - 1) * B +
        L ^ e₀ * (MvPolynomial.C (cγ * c₀ * sγ ^ k) * MvPolynomial.dirDeriv γ B) := by
      rw [show L ^ k * (L * subComp (d₀ - k - 1) Qk1) =
          L ^ (k + 1) * subComp (d₀ - k - 1) Qk1 by rw [pow_succ]; ring, hdir_top] at hmul
      linear_combination hmul +
        (MvPolynomial.C cγ * MvPolynomial.C dγ) * hpow1 * B +
        (MvPolynomial.C cγ * MvPolynomial.C (c₀ * sγ ^ k) * MvPolynomial.dirDeriv γ B) * hpow2 -
        (by simp only [map_mul]; ring :
          MvPolynomial.C (cγ * dγ) - MvPolynomial.C cγ * MvPolynomial.C dγ = 0) *
          L ^ (e₀ - 1) * B -
        L ^ e₀ * (by simp only [map_mul]; ring :
          MvPolynomial.C (cγ * c₀ * sγ ^ k) - MvPolynomial.C cγ * MvPolynomial.C (c₀ * sγ ^ k) =
            0) * MvPolynomial.dirDeriv γ B
    have hcγ_eq : cγ = sγ * tγ := by dsimp [cγ, sγ, tγ]; field_simp [hsinh]
    obtain ⟨U, hU⟩ := hQk_dvd
    refine ⟨MvPolynomial.C sγ * U +
      MvPolynomial.C (cγ * c₀ * sγ ^ k) * MvPolynomial.dirDeriv γ B, ?_⟩
    rw [Finset.sum_range_succ, hstep_mul]
    simp only [dγ, hcγ_eq, pow_succ, map_mul, map_add, add_mul] at hU ⊢
    linear_combination MvPolynomial.C sγ * hU

private lemma two_mul_sum_sub_eq (m₁ m₂ : ℕ) :
    2 * ∑ i ∈ Finset.range m₁, ((m₁ + m₂ - i : ℕ) : ℂ) =
      (m₁ : ℂ) * ((m₁ + 2 * m₂ + 1 : ℕ) : ℂ) := by
  induction m₁ with
  | zero => simp
  | succ k ih =>
    have hsplit : ∑ i ∈ Finset.range (k + 1), ((k + 1 + m₂ - i : ℕ) : ℂ) =
        ((k + 1 + m₂ : ℕ) : ℂ) + ∑ j ∈ Finset.range k, ((k + m₂ - j : ℕ) : ℂ) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ congrArg Nat.cast (by omega)
    rw [hsplit, mul_add, ih]; push_cast; ring

private lemma dvd_of_C_mul_dvd {n : ℕ} {c : ℂ} (hc : c ≠ 0) {d f : MvPolynomial (Fin n) ℂ}
    (hdvd : d ∣ MvPolynomial.C c * f) : d ∣ f := by
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨MvPolynomial.C c⁻¹ * u, ?_⟩
  have hcinv : MvPolynomial.C c⁻¹ * (MvPolynomial.C c * f) = f := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [← hcinv, hu]; ring

end SubleadingCalculus

/-! ### 3. Explicit Formula for the Subleading Homogeneous Component -/

section MainSubleadingFormula

/-- Subleading homogeneous component `P₁(z)` of degree `cfg.degSum - 1` when `1 ≤ cfg.degSum`
(and `0` when `cfg.degSum = 0`). -/
noncomputable def subleadingHomogeneous {n : ℕ} (cfg : RootConfig n)
    (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  if 1 ≤ cfg.degSum then P.homogeneousComponent (cfg.degSum - 1) else 0

/-- Definitional expansion of `subleadingHomogeneous`. -/
theorem subleadingHomogeneous_def {n : ℕ} (cfg : RootConfig n) (P : MvPolynomial (Fin n) ℂ) :
    subleadingHomogeneous cfg P =
      if 1 ≤ cfg.degSum then P.homogeneousComponent (cfg.degSum - 1) else 0 := by rfl

/-- When `1 ≤ cfg.degSum`, `subleadingHomogeneous cfg P` equals
`P.homogeneousComponent (cfg.degSum - 1)`. -/
@[simp]
theorem subleadingHomogeneous_of_one_le {n : ℕ} {cfg : RootConfig n}
    (h : 1 ≤ cfg.degSum) (P : MvPolynomial (Fin n) ℂ) :
    subleadingHomogeneous cfg P = P.homogeneousComponent (cfg.degSum - 1) := by
  simp [subleadingHomogeneous_def, h]

/-- Explicit model polynomial
$-\sum_{\gamma \in R_+} \frac{g_\gamma}{2} \coth\langle \gamma, x \rangle A_\gamma(z)$
for the subleading degree-$(N - 1)$ homogeneous component of the Baker–Akhiezer polynomial. -/
noncomputable def subleadingModelPoly {n : ℕ} (cfg : RootConfig n) (x : Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ :=
  - ∑ γ ∈ cfg.posRoots,
    MvPolynomial.C
      (cfg.couplingConst γ / 2 *
        (Complex.cosh (bilinPair γ x) / Complex.sinh (bilinPair γ x))) *
      rootQuotientPoly cfg γ

/-- Definitional expansion of `subleadingModelPoly`. -/
theorem subleadingModelPoly_def {n : ℕ} (cfg : RootConfig n) (x : Fin n → ℂ) :
    subleadingModelPoly cfg x =
      - ∑ γ ∈ cfg.posRoots,
        MvPolynomial.C
          (cfg.couplingConst γ / 2 *
            (Complex.cosh (bilinPair γ x) / Complex.sinh (bilinPair γ x))) *
          rootQuotientPoly cfg γ := by rfl

/-- `subleadingModelPoly cfg x` is homogeneous of degree `cfg.degSum - 1`. -/
theorem isHomogeneous_subleadingModelPoly {n : ℕ} (cfg : RootConfig n) (x : Fin n → ℂ) :
    (subleadingModelPoly cfg x).IsHomogeneous (cfg.degSum - 1) := by
  rw [subleadingModelPoly_def]; refine MvPolynomial.IsHomogeneous.neg ?_
  classical
  have hsum : ∀ s : Finset (Fin n → ℂ),
      (∑ γ ∈ s, MvPolynomial.C (cfg.couplingConst γ / 2 *
        (Complex.cosh (bilinPair γ x) / Complex.sinh (bilinPair γ x))) *
        rootQuotientPoly cfg γ).IsHomogeneous (cfg.degSum - 1) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.isHomogeneous_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact ((isHomogeneous_rootQuotientPoly cfg a).C_mul _).add ih
  exact hsum cfg.posRoots

/-- Total degree bound `(subleadingModelPoly cfg x).totalDegree ≤ cfg.degSum - 1`. -/
theorem totalDegree_subleadingModelPoly_le {n : ℕ} (cfg : RootConfig n) (x : Fin n → ℂ) :
    (subleadingModelPoly cfg x).totalDegree ≤ cfg.degSum - 1 :=
  (isHomogeneous_subleadingModelPoly cfg x).totalDegree_le

private lemma pow_dvd_subleadingModelPoly_add_local {n : ℕ} (cfg : RootConfig n)
    (x : Fin n → ℂ) {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) :
    (MvPolynomial.dotLinearForm α) ^ (cfg.mult α + cfg.mult ((2 : ℂ) • α)) ∣
      (subleadingModelPoly cfg x +
        (MvPolynomial.C (cfg.couplingConst α / 2 *
            (Complex.cosh (bilinPair α x) / Complex.sinh (bilinPair α x))) *
          rootQuotientPoly cfg α +
        MvPolynomial.C (cfg.couplingConst ((2 : ℂ) • α) / 2 *
            (Complex.cosh (bilinPair ((2 : ℂ) • α) x) /
              Complex.sinh (bilinPair ((2 : ℂ) • α) x))) *
          rootQuotientPoly cfg ((2 : ℂ) • α))) := by
  classical
  have hαp := cfg.reducedPosRoots_subset_posRoots hα
  let term : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun γ ↦
    MvPolynomial.C (cfg.couplingConst γ / 2 *
      (Complex.cosh (bilinPair γ x) / Complex.sinh (bilinPair γ x))) * rootQuotientPoly cfg γ
  change (MvPolynomial.dotLinearForm α) ^ (cfg.mult α + cfg.mult ((2 : ℂ) • α)) ∣
    (-(∑ γ ∈ cfg.posRoots, term γ) + (term α + term ((2 : ℂ) • α)))
  rw [← Finset.add_sum_erase cfg.posRoots term hαp]
  by_cases h2 : (2 : ℂ) • α ∈ cfg.posRoots
  · have h2e : (2 : ℂ) • α ∈ cfg.posRoots.erase α :=
      Finset.mem_erase.mpr ⟨two_smul_ne_self_of_ne_zero (cfg.ne_zero_of_mem_posRoots hαp), h2⟩
    let sRem := (cfg.posRoots.erase α).erase ((2 : ℂ) • α)
    rw [← Finset.add_sum_erase (cfg.posRoots.erase α) term h2e, show
      -(term α + (term ((2 : ℂ) • α) + ∑ γ ∈ sRem, term γ)) + (term α + term ((2 : ℂ) • α)) =
        - ∑ γ ∈ sRem, term γ by ring]
    refine dvd_neg.mpr (Finset.dvd_sum fun γ hγ ↦ ?_)
    have hγ2 : γ ∈ cfg.posRoots.erase α := (Finset.mem_erase.mp hγ).2
    exact dvd_mul_of_dvd_right (pow_dvd_rootQuotientPoly_of_ne cfg hαp
      (Finset.mem_of_mem_erase hγ2) (Finset.mem_erase.mp hγ2).1 (Finset.mem_erase.mp hγ).1) _
  · have hterm2 : term ((2 : ℂ) • α) = 0 := by simp [term, h2]
    rw [hterm2, add_zero, show -(term α + ∑ γ ∈ cfg.posRoots.erase α, term γ) + term α =
      - ∑ γ ∈ cfg.posRoots.erase α, term γ by ring]
    exact dvd_neg.mpr (Finset.dvd_sum fun γ hγ ↦ dvd_mul_of_dvd_right
      (pow_dvd_rootQuotientPoly_of_ne cfg hαp (Finset.mem_of_mem_erase hγ)
        (Finset.mem_erase.mp hγ).1 (fun heq ↦ h2 (heq ▸ Finset.mem_of_mem_erase hγ))) _)

/-- **Polynomial subleading homogeneous component formula** at any regular parameter
`x ∈ cfg.regularLocus`: if `ψx(z) = P(z) exp⟨z, x⟩` satisfies `IsBakerAkhiezerAt cfg x ψx`,
then `subleadingHomogeneous cfg P = subleadingModelPoly cfg x`. -/
theorem subleadingHomogeneous_eq_of_isBakerAkhiezerAt {n : ℕ} {cfg : RootConfig n}
    {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus) {ψx : (Fin n → ℂ) → ℂ}
    (hψx : IsBakerAkhiezerAt cfg x ψx) {P : MvPolynomial (Fin n) ℂ}
    (hP : ∀ z : Fin n → ℂ, ψx z = MvPolynomial.eval z P * Complex.exp (bilinPair z x)) :
    subleadingHomogeneous cfg P = subleadingModelPoly cfg x := by
  obtain ⟨⟨P', hdeg', hhot', hfac'⟩, hinv⟩ := (isBakerAkhiezerAt_iff cfg x ψx).mp hψx
  have hPeq : P = P' := MvPolynomial.funext fun z ↦
    mul_right_cancel₀ (Complex.exp_ne_zero _) ((hP z).symm.trans (hfac' z))
  subst hPeq
  by_cases hN : 1 ≤ cfg.degSum
  · rw [subleadingHomogeneous_of_one_le hN]
    set P₁ := P.homogeneousComponent (cfg.degSum - 1)
    have hanal : AnalyticOnNhd ℂ
        (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x)) univ := by
      simp_rw [bilinPair_comm _ x]
      exact (AnalyticOnNhd.eval_mvPolynomial P).mul
        (AnalyticOnNhd.cexp (analyticOnNhd_bilinPair_right x))
    have halt := (isQuasiInvariant_iff_forall_isAltQuasiInvariant cfg hanal).mp
      (fun α hα s hs z hz ↦ by dsimp only; rw [← hP, ← hP]; exact hinv α hα s hs z hz)
    have hdvd_all : ∀ α ∈ cfg.reducedPosRoots,
        (MvPolynomial.dotLinearForm α) ^ (cfg.mult α + cfg.mult ((2 : ℂ) • α)) ∣
          (P₁ - subleadingModelPoly cfg x) := by
      intro α hα
      have hαp := cfg.reducedPosRoots_subset_posRoots hα
      have hα0 := cfg.ne_zero_of_mem_posRoots hαp
      have hm₁ : 1 ≤ cfg.mult α := cfg.one_le_mult_of_mem_reducedPosRoots hα
      set m₁ := cfg.mult α; set m₂ := cfg.mult ((2 : ℂ) • α); set M := m₁ + m₂
      have hMN : M ≤ cfg.degSum := by
        rw [cfg.degSum_eq_sum_reducedPosRoots]
        exact Finset.single_le_sum (f := fun β ↦ cfg.mult β + cfg.mult ((2 : ℂ) • β))
          (fun _ _ ↦ Nat.zero_le _) hα
      set L := MvPolynomial.dotLinearForm α; set B := reducedComplementPoly cfg α
      set T₁ := MvPolynomial.C (cfg.couplingConst α / 2 *
        (Complex.cosh (bilinPair α x) / Complex.sinh (bilinPair α x))) * rootQuotientPoly cfg α
      set T₂ := MvPolynomial.C (cfg.couplingConst ((2 : ℂ) • α) / 2 *
        (Complex.cosh (bilinPair ((2 : ℂ) • α) x) / Complex.sinh (bilinPair ((2 : ℂ) • α) x))) *
        rootQuotientPoly cfg ((2 : ℂ) • α)
      have htop₀ : P.homogeneousComponent cfg.degSum = MvPolynomial.C 1 * L ^ M * B := by
        rw [hhot', map_one, one_mul, topHomogeneous_eq_pow_mul_reducedComplement cfg hαp]
      obtain ⟨hpart1, hpart2⟩ := (isAltQuasiInvariant_iff α m₁ m₂ _).mp (halt α hα)
      have hsinh1 : Complex.sinh (bilinPair α x) ≠ 0 := cfg.mem_regularLocus.mp hx α hαp
      obtain ⟨Q₁, hQ₁_deg, hQ₁_fn, hQ₁_top, hQ₁_dvd⟩ :=
        iterate_subleading_mod_pow hα0 hsinh1 hMN hdeg' htop₀ m₁ (by omega) hpart1
      rw [show subComp cfg.degSum P = P₁ by simp [subComp, hN, P₁], mul_one] at hQ₁_dvd
      have hsum1 : (∑ i ∈ Finset.range m₁, ((M - i : ℕ) : ℂ)) * bilinPair α α =
          cfg.couplingConst α / 2 := by
        rw [cfg.couplingConst_def]; apply mul_left_cancel₀ (two_ne_zero' ℂ)
        linear_combination two_mul_sum_sub_eq m₁ m₂ * bilinPair α α
      rw [hsum1, mul_assoc (MvPolynomial.C _), ← rootQuotientPoly_reduced_eq cfg hα] at hQ₁_dvd
      change L ^ M ∣ L ^ m₁ * subComp (cfg.degSum - m₁) Q₁ -
        MvPolynomial.C ((2 * Complex.sinh (bilinPair α x)) ^ m₁) * (P₁ + T₁) at hQ₁_dvd
      have hs1_ne : (2 * Complex.sinh (bilinPair α x)) ^ m₁ ≠ 0 :=
        pow_ne_zero m₁ (mul_ne_zero two_ne_zero hsinh1)
      have hmod_cand : L ^ M ∣ subleadingModelPoly cfg x + (T₁ + T₂) :=
        pow_dvd_subleadingModelPoly_add_local cfg x hα
      by_cases hm₂_pos : 1 ≤ m₂
      · have h2p := cfg.two_smul_mem_posRoots_of_mult_ne_zero hαp (by omega)
        have hsinh2 := cfg.mem_regularLocus.mp hx ((2 : ℂ) • α) h2p
        have hvan2 : ∀ t ∈ Finset.Icc 1 m₂, ∀ z : Fin n → ℂ, bilinPair α z = 0 →
            ((symmDiffVec ((2 : ℂ) • α) ∘ hypDiv α 0)^[t - 1]
              (symmDiffVec ((2 : ℂ) • α)
                (fun w ↦ MvPolynomial.eval w Q₁ * Complex.exp (bilinPair w x)))) z = 0 := by
          intro t ht z hz
          have ht1 := (Finset.mem_Icc.mp ht).1
          have hQ₁_eq : hypDiv α 0 ((symmDiffVec α ∘ hypDiv α 0)^[m₁ - 1]
              (symmDiffVec α (fun w ↦ MvPolynomial.eval w P * Complex.exp (bilinPair w x)))) =
              fun w ↦ MvPolynomial.eval w Q₁ * Complex.exp (bilinPair w x) := by
            rw [← hQ₁_fn, iterate_comp_symmDiffVec_local]
            nth_rw 2 [show m₁ = (m₁ - 1) + 1 by omega]; rw [Function.iterate_succ_apply']; rfl
          have h0 := hpart2 t ht z hz; rw [← hQ₁_eq]
          nth_rw 1 [show t = (t - 1) + 1 by omega] at h0
          rwa [Function.iterate_succ_apply, Function.comp_apply] at h0
        rw [show M - m₁ = m₂ by omega, one_mul] at hQ₁_top
        obtain ⟨Q₂, _, _, _, hQ₂_dvd⟩ := iterate_subleading_mod_pow hα0 hsinh2 (by omega)
          hQ₁_deg hQ₁_top m₂ le_rfl hvan2
        have hmLm₂ : L ^ m₁ * L ^ m₂ = L ^ M := (pow_add L m₁ m₂).symm
        have hdvd_mul := mul_dvd_mul_left (L ^ m₁) hQ₂_dvd
        rw [hmLm₂] at hdvd_mul
        have hpow_sub : L ^ m₁ * L ^ (m₂ - 1) = L ^ (M - 1) := by
          rw [← pow_add, show m₁ + (m₂ - 1) = M - 1 by omega]
        have hsum2 : (∑ i ∈ Finset.range m₂, ((m₂ - i : ℕ) : ℂ)) *
            bilinPair ((2 : ℂ) • α) α = cfg.couplingConst ((2 : ℂ) • α) / 2 * 2⁻¹ := by
          have h2 := two_mul_sum_sub_eq m₂ 0; simp only [add_zero, mul_zero] at h2
          rw [cfg.couplingConst_two_smul hαp, bilinPair_smul_left]
          apply mul_left_cancel₀ (two_ne_zero' ℂ)
          linear_combination 2 * h2 * bilinPair α α
        have hterm2_eq : L ^ m₁ * (MvPolynomial.C
              ((∑ i ∈ Finset.range m₂, ((m₂ - i : ℕ) : ℂ)) * bilinPair ((2 : ℂ) • α) α *
                (2 * Complex.sinh (bilinPair α x)) ^ m₁ *
                (Complex.cosh (bilinPair ((2 : ℂ) • α) x) /
                  Complex.sinh (bilinPair ((2 : ℂ) • α) x))) * L ^ (m₂ - 1) * B) =
            MvPolynomial.C ((2 * Complex.sinh (bilinPair α x)) ^ m₁) * T₂ := by
          dsimp only [T₂]; rw [rootQuotientPoly_two_smul_eq cfg hα hm₂_pos,
            show L ^ m₁ * (MvPolynomial.C _ * L ^ (m₂ - 1) * B) =
              MvPolynomial.C _ * (L ^ m₁ * L ^ (m₂ - 1)) * B by ring, hpow_sub,
            show ((∑ i ∈ Finset.range m₂, ((m₂ - i : ℕ) : ℂ)) * bilinPair ((2 : ℂ) • α) α *
                (2 * Complex.sinh (bilinPair α x)) ^ m₁ *
                (Complex.cosh (bilinPair ((2 : ℂ) • α) x) /
                  Complex.sinh (bilinPair ((2 : ℂ) • α) x))) =
              ((∑ i ∈ Finset.range m₂, ((m₂ - i : ℕ) : ℂ)) * bilinPair ((2 : ℂ) • α) α) *
                (2 * Complex.sinh (bilinPair α x)) ^ m₁ *
                (Complex.cosh (bilinPair ((2 : ℂ) • α) x) /
                  Complex.sinh (bilinPair ((2 : ℂ) • α) x)) by ring, hsum2]
          simp only [map_mul]; ring
        have hdvd_step2 : L ^ M ∣
            (L ^ m₁ * subComp (cfg.degSum - m₁) Q₁ +
              MvPolynomial.C ((2 * Complex.sinh (bilinPair α x)) ^ m₁) * T₂) := by
          refine dvd_of_C_mul_dvd (pow_ne_zero m₂ (mul_ne_zero two_ne_zero hsinh2)) ?_
          convert dvd_sub (dvd_mul_right (L ^ M) (subComp (cfg.degSum - m₁ - m₂) Q₂))
            hdvd_mul using 1
          rw [← hterm2_eq, ← hmLm₂]; ring
        have hdvd_P1 : L ^ M ∣ (P₁ + (T₁ + T₂)) := by
          refine dvd_of_C_mul_dvd hs1_ne ?_
          convert dvd_sub hdvd_step2 hQ₁_dvd using 1; ring
        convert dvd_sub hdvd_P1 hmod_cand using 1; ring
      · have hM_eq : M = m₁ := by dsimp [M]; omega
        have h20 : rootQuotientPoly cfg ((2 : ℂ) • α) = 0 :=
          rootQuotientPoly_of_mult_eq_zero cfg (by omega)
        have hT₂0 : T₂ = 0 := by simp [T₂, h20]
        rw [hM_eq] at hQ₁_dvd hmod_cand ⊢; rw [hT₂0, add_zero] at hmod_cand
        have hdvd_P1 : L ^ m₁ ∣ (P₁ + T₁) := by
          refine dvd_of_C_mul_dvd hs1_ne ?_
          convert dvd_sub (dvd_mul_right (L ^ m₁) (subComp (cfg.degSum - m₁) Q₁)) hQ₁_dvd using 1
          ring
        convert dvd_sub hdvd_P1 hmod_cand using 1; ring
    have htop_dvd := cfg.topHomogeneous_dvd_of_forall_reducedPosRoots_dvd hdvd_all
    have hdiff_deg : (P₁ - subleadingModelPoly cfg x).totalDegree ≤ cfg.degSum - 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le
        (MvPolynomial.homogeneousComponent_isHomogeneous (cfg.degSum - 1) P).totalDegree_le
        (totalDegree_subleadingModelPoly_le cfg x))
    by_contra hne; obtain ⟨Q, hQ⟩ := htop_dvd
    have hQ_ne : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact sub_ne_zero.mpr hne hQ
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain cfg.topHomogeneous_ne_zero hQ_ne
    rw [← hQ, cfg.totalDegree_topHomogeneous] at hmul; omega
  · have hN0 : cfg.degSum = 0 := by omega
    have hempty : cfg.posRoots = ∅ := by
      by_contra hne_pos
      have := cfg.one_le_degSum_of_posRoots_nonempty (Finset.nonempty_iff_ne_empty.mpr hne_pos)
      omega
    simp [subleadingHomogeneous_def, subleadingModelPoly_def, hN0, hempty]

/-- **Polynomial subleading homogeneous component formula** directly in terms of
`P.homogeneousComponent (cfg.degSum - 1)` when `1 ≤ cfg.degSum`. -/
theorem homogeneousComponent_degSum_sub_one_eq_of_isBakerAkhiezerAt {n : ℕ} {cfg : RootConfig n}
    (hN : 1 ≤ cfg.degSum) {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus)
    {ψx : (Fin n → ℂ) → ℂ} (hψx : IsBakerAkhiezerAt cfg x ψx) {P : MvPolynomial (Fin n) ℂ}
    (hP : ∀ z : Fin n → ℂ, ψx z = MvPolynomial.eval z P * Complex.exp (bilinPair z x)) :
    P.homogeneousComponent (cfg.degSum - 1) = subleadingModelPoly cfg x := by
  rw [← subleadingHomogeneous_of_one_le hN,
    subleadingHomogeneous_eq_of_isBakerAkhiezerAt hx hψx hP]

/-- **Global polynomial subleading homogeneous component formula** for `bakerAkhiezerPoly cfg ψ x`
on `x ∈ cfg.regularLocus`. -/
theorem subleadingHomogeneous_bakerAkhiezerPoly {n : ℕ} {cfg : RootConfig n}
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus) :
    subleadingHomogeneous cfg (bakerAkhiezerPoly cfg ψ x) = subleadingModelPoly cfg x :=
  subleadingHomogeneous_eq_of_isBakerAkhiezerAt hx ((isBakerAkhiezer_iff cfg ψ).mp hψ x hx)
    (eval_bakerAkhiezerPoly_mul_exp hψ hx)

/-- **Global polynomial subleading homogeneous component formula** directly for
`(bakerAkhiezerPoly cfg ψ x).homogeneousComponent (cfg.degSum - 1)` when `1 ≤ cfg.degSum`. -/
theorem homogeneousComponent_bakerAkhiezerPoly_degSum_sub_one {n : ℕ} {cfg : RootConfig n}
    (hN : 1 ≤ cfg.degSum) {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus) :
    (bakerAkhiezerPoly cfg ψ x).homogeneousComponent (cfg.degSum - 1) =
      subleadingModelPoly cfg x := by
  rw [← subleadingHomogeneous_of_one_le hN, subleadingHomogeneous_bakerAkhiezerPoly hψ hx]

/-- **Pointwise rational quotient formula** for $P_1(z, x) / P_0(z)$ at `x ∈ cfg.regularLocus`
and any `z ∈ ℂⁿ` off the root hyperplanes $\langle \gamma, z \rangle = 0$ ($\gamma \in R_+$). -/
theorem eval_subleading_div_topHomogeneous_of_isBakerAkhiezerAt {n : ℕ} {cfg : RootConfig n}
    {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus) {ψx : (Fin n → ℂ) → ℂ}
    (hψx : IsBakerAkhiezerAt cfg x ψx) {P : MvPolynomial (Fin n) ℂ}
    (hP : ∀ z : Fin n → ℂ, ψx z = MvPolynomial.eval z P * Complex.exp (bilinPair z x))
    {z : Fin n → ℂ} (hz : ∀ γ ∈ cfg.posRoots, bilinPair γ z ≠ 0) :
    MvPolynomial.eval z (subleadingHomogeneous cfg P) /
        MvPolynomial.eval z cfg.topHomogeneous =
      - ∑ γ ∈ cfg.posRoots,
        (cfg.couplingConst γ / (2 * bilinPair γ z)) *
          (Complex.cosh (bilinPair γ x) / Complex.sinh (bilinPair γ x)) := by
  have htop_ne : MvPolynomial.eval z cfg.topHomogeneous ≠ 0 := by
    rw [cfg.eval_topHomogeneous]
    exact Finset.prod_ne_zero_iff.mpr fun γ hγ ↦ pow_ne_zero _ (hz γ hγ)
  rw [subleadingHomogeneous_eq_of_isBakerAkhiezerAt hx hψx hP, subleadingModelPoly_def,
    map_neg, neg_div, map_sum, Finset.sum_div]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun γ hγ ↦ ?_)
  by_cases hm : 1 ≤ cfg.mult γ
  · have hmul := congrArg (MvPolynomial.eval z) (dotLinearForm_mul_rootQuotientPoly cfg hγ hm)
    rw [map_mul, eval_dotLinearForm_eq_bilinPair] at hmul
    have hquot : MvPolynomial.eval z (rootQuotientPoly cfg γ) /
        MvPolynomial.eval z cfg.topHomogeneous = (bilinPair γ z)⁻¹ := by
      rw [div_eq_iff htop_ne, ← hmul, inv_mul_cancel_left₀ (hz γ hγ)]
    rw [map_mul, MvPolynomial.eval_C, mul_div_assoc, hquot]; ring
  · simp [cfg.couplingConst_def, show cfg.mult γ = 0 by omega]

/-- **Pointwise rational quotient formula** directly for
`P.homogeneousComponent (cfg.degSum - 1)` when `1 ≤ cfg.degSum`. -/
theorem eval_homogeneousComponent_div_topHomogeneous_of_isBakerAkhiezerAt {n : ℕ}
    {cfg : RootConfig n} (hN : 1 ≤ cfg.degSum) {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus)
    {ψx : (Fin n → ℂ) → ℂ} (hψx : IsBakerAkhiezerAt cfg x ψx) {P : MvPolynomial (Fin n) ℂ}
    (hP : ∀ z : Fin n → ℂ, ψx z = MvPolynomial.eval z P * Complex.exp (bilinPair z x))
    {z : Fin n → ℂ} (hz : ∀ γ ∈ cfg.posRoots, bilinPair γ z ≠ 0) :
    MvPolynomial.eval z (P.homogeneousComponent (cfg.degSum - 1)) /
        MvPolynomial.eval z cfg.topHomogeneous =
      - ∑ γ ∈ cfg.posRoots,
        (cfg.couplingConst γ / (2 * bilinPair γ z)) *
          (Complex.cosh (bilinPair γ x) / Complex.sinh (bilinPair γ x)) := by
  rw [← subleadingHomogeneous_of_one_le hN]
  exact eval_subleading_div_topHomogeneous_of_isBakerAkhiezerAt hx hψx hP hz

/-- **Global pointwise rational quotient formula** for `bakerAkhiezerPoly cfg ψ x` on
`x ∈ cfg.regularLocus` and `z` off the root hyperplanes. -/
theorem eval_bakerAkhiezerPoly_subleading_div_topHomogeneous {n : ℕ} {cfg : RootConfig n}
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus)
    {z : Fin n → ℂ} (hz : ∀ γ ∈ cfg.posRoots, bilinPair γ z ≠ 0) :
    MvPolynomial.eval z (subleadingHomogeneous cfg (bakerAkhiezerPoly cfg ψ x)) /
        MvPolynomial.eval z cfg.topHomogeneous =
      - ∑ γ ∈ cfg.posRoots,
        (cfg.couplingConst γ / (2 * bilinPair γ z)) *
          (Complex.cosh (bilinPair γ x) / Complex.sinh (bilinPair γ x)) :=
  eval_subleading_div_topHomogeneous_of_isBakerAkhiezerAt hx
    ((isBakerAkhiezer_iff cfg ψ).mp hψ x hx) (eval_bakerAkhiezerPoly_mul_exp hψ hx) hz

/-- Sharpness of `x ∈ cfg.regularLocus`: on `ℂ²` with a single positive root `α = (1, 0)` of
multiplicity `2`, at the singular parameter `x = 0 ∉ cfg.regularLocus`, for every `c : ℂ` the
polynomial `P_c(z) = z₀² + c z₁` satisfies `IsBakerAkhiezerAt cfg 0` while its subleading
homogeneous component `c z₁` depends arbitrarily on `c`. -/
theorem exists_subleading_nonunique_at_zero :
    ∃ (cfg : RootConfig 2) (P₁ P₂ : MvPolynomial (Fin 2) ℂ),
      1 ≤ cfg.degSum ∧
      IsBakerAkhiezerAt cfg 0
        (fun z ↦ MvPolynomial.eval z P₁ * Complex.exp (bilinPair z 0)) ∧
      IsBakerAkhiezerAt cfg 0
        (fun z ↦ MvPolynomial.eval z P₂ * Complex.exp (bilinPair z 0)) ∧
      P₁.homogeneousComponent (cfg.degSum - 1) ≠
        P₂.homogeneousComponent (cfg.degSum - 1) := by
  classical
  let e₀ : Fin 2 → ℂ := Pi.single 0 1
  have he₀_pair : bilinPair e₀ e₀ = 1 := by simp [e₀]
  have he₀_ne_neg : e₀ ≠ -e₀ := fun h ↦ by
    have h0 := congrFun h 0; simp [e₀] at h0; norm_num at h0
  let cfg : RootConfig 2 :=
    { roots := {e₀, -e₀}, posRoots := {e₀}, mult := fun v ↦ if v = e₀ ∨ v = -e₀ then 2 else 0
      nonisotropic := fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp [he₀_pair]
        · rw [Finset.mem_singleton.mp hv']; simp [he₀_pair]
      roots_eq_union := by ext v; simp
      disjoint_pos_neg := by simp [he₀_ne_neg]
      collinear_pos := fun α hα β hβ hne _ ↦
        (hne ((Finset.mem_singleton.mp hα).trans (Finset.mem_singleton.mp hβ).symm)).elim
      mult_eq_zero_of_notMem := fun v hv ↦ by simp at hv; simp [hv]
      one_le_mult_reduced := fun α hα _ ↦ by
        rcases Finset.mem_insert.mp hα with rfl | hα'
        · simp
        · rw [Finset.mem_singleton.mp hα']; simp }
  have hdeg : cfg.degSum = 2 := by simp [RootConfig.degSum_def, cfg]
  have htop : cfg.topHomogeneous = (MvPolynomial.X 0) ^ 2 := by
    rw [RootConfig.topHomogeneous_def]
    simp only [cfg, Finset.prod_singleton, ↓reduceIte, true_or]
    congr 1; rw [MvPolynomial.dotLinearForm_def, Fin.sum_univ_two]; simp [e₀]
  have hBA : ∀ c : ℂ, IsBakerAkhiezerAt cfg 0 (fun z ↦
      MvPolynomial.eval z ((MvPolynomial.X 0) ^ 2 + MvPolynomial.C c * MvPolynomial.X 1) *
        Complex.exp (bilinPair z 0)) := fun c ↦ by
    set Pc : MvPolynomial (Fin 2) ℂ :=
      (MvPolynomial.X 0) ^ 2 + MvPolynomial.C c * MvPolynomial.X 1
    have hX0_hom : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow 2
    have hX1_hom : (MvPolynomial.C c * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).C_mul c
    refine (isBakerAkhiezerAt_iff cfg 0 _).mpr ⟨⟨Pc, ?_, ?_, fun _ ↦ rfl⟩, fun α hα s _ z hz ↦ ?_⟩
    · rw [hdeg]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le hX0_hom.totalDegree_le (hX1_hom.totalDegree_le.trans (by omega)))
    · rw [hdeg, htop, map_add, MvPolynomial.homogeneousComponent_eq_self hX0_hom,
        MvPolynomial.homogeneousComponent_eq_zero 2 _
          (hX1_hom.totalDegree_le.trans_lt (by omega)), add_zero]
    · have hα_eq : α = e₀ := Finset.mem_singleton.mp (cfg.reducedPosRoots_subset_posRoots hα)
      subst hα_eq
      simp [Pc, e₀, show z 0 = 0 by simpa [e₀] using hz]
  refine ⟨cfg, (MvPolynomial.X 0) ^ 2, (MvPolynomial.X 0) ^ 2 + MvPolynomial.X 1, by omega,
    by simpa using hBA 0, by simpa using hBA 1, ?_⟩
  rw [hdeg]; simp only [Nat.reduceSub]; intro heq
  have hev := congrArg (MvPolynomial.eval (Pi.single 1 1)) heq
  have hX0_comp1 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2).homogeneousComponent 1 =
      0 := by
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]; ext ν
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
    split_ifs with h1 h2
    · subst h2; simp at h1
    · rfl
    · simp
  simp only [map_add, hX0_comp1, zero_add,
    MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)),
    map_zero, MvPolynomial.eval_X, Pi.single_eq_same] at hev
  exact zero_ne_one hev

end MainSubleadingFormula

end Papers.arxiv_2204_03677

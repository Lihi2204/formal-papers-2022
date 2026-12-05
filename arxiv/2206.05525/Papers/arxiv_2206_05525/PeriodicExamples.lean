module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Zhang, "Periodic multivariate formal
   power series", arXiv:2206.05525 (v1), https://arxiv.org/abs/2206.05525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Papers.arxiv_2206_05525.OrderRigidity
public import Papers.arxiv_2206_05525.PeriodicPolyTables

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Linear Subgroups, Minimality Counterexample, and Explicit Periodic Examples

Formalizes Section 1 (`G_∞(H)`, `lines 81–83`), Section 3 ( minimality
disproof, `line 192`), and Section 5.2 (`p = 2, 3, 4` recurrence examples, `lines 485–531`) of
`main.tex` (`arXiv:2206.05525v1`) under standard Lean axioms. All
declarations live in `namespace Papers.arxiv_2206_05525`:

1. **Subgroups `G_∞(H)`**: `Papers.arxiv_2206_05525.subgroupOfLinear` modeling
   `G_∞(H) = {φ ∈ G_∞(n, K) | φ₁ ∈ H}` with `@[simp, grind =]` API and a nonlinear witness over
   `ℤ`.
2. **Cutoff minimality disproof and domain-assumption sharpness witnesses**:
   `Papers.arxiv_2206_05525.cutoff_not_minimal_finOne_zmod2` proving `(x^2 ∘ ψ)_{[3]} = 0` for
   all constant-free `ψ` over `ZMod 2`, together with sharpness witnesses
   `Papers.arxiv_2206_05525.not_hasSubst_const_one` and
   `Papers.arxiv_2206_05525.lemfaneq53_sharpness_dualNumber` for the paper's constant-free
   domain assumption.
3. **Explicit periodic recurrence examples**:
   - `p = 2`: exact coefficients `a_3, a_5, a_7, a_9, a_{11}` over arbitrary
     fields with `(2 : K) ≠ 0` and over `ℚ`, with a joint non-vacuity witness.
   - `p = 3`: exact coefficient `a_4`, repaired `a_7` and `a_{10}` over `(3 : K) ≠ 0`, `ℚ[ω]`,
     and `ℂ`, plus compiling Lean disproofs `erratum_p3_coeff_seven_false` and
     `erratum_p3_coeff_ten_false` of the misprinted `main.tex` lines `505–511`.
   - `p = 4`: exact coefficients `a_5` and `a_9` over `(4 : K) ≠ 0`, `ℚ[i]`, and `ℂ`.

## Main declarations (in `Papers.arxiv_2206_05525`)

- `Papers.arxiv_2206_05525.subgroupOfLinear`,
  `Papers.arxiv_2206_05525.exists_mem_subgroupOfLinear_zpowers_neg_one_ne_linearSection`.
- `Papers.arxiv_2206_05525.cutoff_not_minimal_finOne_zmod2`,
  `Papers.arxiv_2206_05525.not_hasSubst_const_one`,
  `Papers.arxiv_2206_05525.lemfaneq53_sharpness_dualNumber`.
- `Papers.arxiv_2206_05525.periodic_two_coeff_eq`,
  `Papers.arxiv_2206_05525.periodic_two_coeff_rat_eq`,
  `Papers.arxiv_2206_05525.exists_periodic_two_witness_rat`.
- `Papers.arxiv_2206_05525.cyclotomicThreeField`, `Papers.arxiv_2206_05525.omegaThree`,
  `Papers.arxiv_2206_05525.isPrimitiveRoot_omegaThree`,
  `Papers.arxiv_2206_05525.periodic_three_coeff_four_eq`,
  `Papers.arxiv_2206_05525.periodic_three_coeff_seven_eq`,
  `Papers.arxiv_2206_05525.periodic_three_coeff_ten_eq`,
  `Papers.arxiv_2206_05525.periodic_three_coeff_adjoin_eq`,
  `Papers.arxiv_2206_05525.periodic_three_coeff_complex_eq`,
  `Papers.arxiv_2206_05525.erratum_p3_coeff_seven_false`,
  `Papers.arxiv_2206_05525.erratum_p3_coeff_ten_false`,
  `Papers.arxiv_2206_05525.exists_periodic_three_witness_adjoin`.
- `Papers.arxiv_2206_05525.gaussianRatField`, `Papers.arxiv_2206_05525.gaussianI`,
  `Papers.arxiv_2206_05525.isPrimitiveRoot_gaussianI`,
  `Papers.arxiv_2206_05525.periodic_four_coeff_five_eq`,
  `Papers.arxiv_2206_05525.periodic_four_coeff_nine_eq`,
  `Papers.arxiv_2206_05525.periodic_four_coeff_adjoin_eq`,
  `Papers.arxiv_2206_05525.periodic_four_coeff_complex_eq`,
  `Papers.arxiv_2206_05525.exists_periodic_four_witness_adjoin`.

## Source correspondence

* `main.tex` (`arXiv:2206.05525v1`): Section 1 (`lines 81–83`),
  Section 3 (`(ii)`, ), Section 5.1, and Section 5.2 (, `lines 485–531`).

## Formalization notes

1. Eq.  (`line 192`): in `n = 1` over `ZMod 2`, `(x^2 ∘ ψ)_3 = 0` for all
   constant-free `ψ`, so `r(2, 3) = 0 < 3 - 2 + 1`
   (`Papers.arxiv_2206_05525.cutoff_not_minimal_finOne_zmod2`).
2. Section 5.2, `p = 3` (`lines 505–511`): `main.tex` misprints `(3ω - 1) a_3^3` and
   `-(79 + 74ω)/9 a_2^3 a_3^2` in `a_7`, and misprints/splits `a_2^5 a_3^2`, `a_2^3 a_3^3`, and
   `a_2 a_3^4` in `a_{10}` (`Papers.arxiv_2206_05525.erratum_p3_coeff_seven_false`,
   `Papers.arxiv_2206_05525.erratum_p3_coeff_ten_false`; repaired in
   `Papers.arxiv_2206_05525.periodic_three_coeff_seven_eq` and
   `Papers.arxiv_2206_05525.periodic_three_coeff_ten_eq`).
-/

public section

namespace Papers.arxiv_2206_05525

open MvPowerSeries MvPowerSeries.CoordAuto

/-! ### Section 1: Formal transformation subgroups `G_∞(H)` (`lines 81–83`) -/

section SubgroupOfLinear

/-- The formal transformation subgroup `G_∞(H)` of automorphisms whose origin Jacobian lies in
`H ≤ Matrix.GeneralLinearGroup σ R`. -/
@[expose] noncomputable def subgroupOfLinear {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (H : Subgroup (Matrix.GeneralLinearGroup σ R)) : Subgroup (CoordAuto σ R) :=
  H.comap jacobianHom

/-- Definitional formula for `subgroupOfLinear`. -/
theorem subgroupOfLinear_def {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (H : Subgroup (Matrix.GeneralLinearGroup σ R)) :
    subgroupOfLinear H = H.comap jacobianHom := rfl

/-- Membership in `subgroupOfLinear H` means `jacobianHom φ ∈ H`. -/
@[simp, grind =]
theorem mem_subgroupOfLinear_iff {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (H : Subgroup (Matrix.GeneralLinearGroup σ R)) (φ : CoordAuto σ R) :
    φ ∈ subgroupOfLinear H ↔ jacobianHom φ ∈ H := Iff.rfl

/-- `G_∞(GL_n(R)) = G_∞(n, R)`. -/
@[simp]
theorem subgroupOfLinear_top {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ] :
    subgroupOfLinear (⊤ : Subgroup (Matrix.GeneralLinearGroup σ R)) = ⊤ :=
  Subgroup.comap_top _

/-- `G_∞({1}) = K_1(σ, R)`. -/
@[simp]
theorem subgroupOfLinear_bot {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ] :
    subgroupOfLinear (⊥ : Subgroup (Matrix.GeneralLinearGroup σ R)) = congruenceSubgroup σ R 1 := by
  ext φ; rw [mem_subgroupOfLinear_iff, Subgroup.mem_bot, congruenceSubgroup_one, MonoidHom.mem_ker]

/-- `linearSection A ∈ subgroupOfLinear H ↔ A ∈ H`. -/
theorem linearSection_mem_subgroupOfLinear_iff {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (H : Subgroup (Matrix.GeneralLinearGroup σ R))
    (A : Matrix.GeneralLinearGroup σ R) :
    linearSection A ∈ subgroupOfLinear H ↔ A ∈ H := by
  rw [mem_subgroupOfLinear_iff, jacobianHom_linearSection]

/-- Monotonicity of `subgroupOfLinear`. -/
theorem subgroupOfLinear_mono {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup σ R)} (h : H₁ ≤ H₂) :
    subgroupOfLinear H₁ ≤ subgroupOfLinear H₂ :=
  Subgroup.comap_mono h

/-- Non-vacuity witness for `subgroupOfLinear`: over `ℤ` for any nonempty finite `σ`,
`subgroupOfLinear (Subgroup.zpowers (-1))` contains a nonlinear `2`-periodic element. -/
theorem exists_mem_subgroupOfLinear_zpowers_neg_one_ne_linearSection {σ : Type*} [Fintype σ]
    [DecidableEq σ] [Nonempty σ] :
    ∃ φ : CoordAuto σ ℤ,
      φ ∈ subgroupOfLinear (Subgroup.zpowers (-1 : Matrix.GeneralLinearGroup σ ℤ)) ∧
        φ ≠ linearSection (jacobianHom φ) := by
  obtain ⟨φ, _, hJ, hne⟩ := exists_orderOf_eq_two_ne_linearSection_int (σ := σ)
  exact ⟨φ, by rw [mem_subgroupOfLinear_iff, hJ]; exact Subgroup.mem_zpowers _, hne⟩

end SubgroupOfLinear

/-! ### Section 3: Minimality disproof for Eq.  in 1D over `𝔽₂` -/

section CutoffMinimalityDisproof

/-- Disproof of universal cutoff minimality over `ZMod 2`: in `Fin 1`, `φ = fun _ ↦ X 0 ^ 2` is
nonzero and degree-`2` homogeneous, yet `(φ ∘_subst ψ)_{[3]} = (φ ∘_subst ψ_{\le 0})_{[3]} = 0` for
every constant-free `ψ`, even though `0 < 3 + 1 - 2`. -/
theorem cutoff_not_minimal_finOne_zmod2 :
    let φ : Fin 1 → MvPowerSeries (Fin 1) (ZMod 2) := fun _ ↦ X 0 ^ 2
    (∀ i, IsHomogeneous (φ i) 2) ∧ φ ≠ 0 ∧ 0 < 3 + 1 - 2 ∧
      ∀ ψ : Fin 1 → MvPowerSeries (Fin 1) (ZMod 2), (∀ i, constantCoeff (ψ i) = 0) →
        homogCompFamily 3 (substComp φ ψ) =
          homogCompFamily 3 (substComp φ (truncTotalFamily 0 ψ)) ∧
        homogCompFamily 3 (substComp φ ψ) = 0 := by
  intro φ
  refine ⟨fun _ d hd ↦ ?_, fun h0 ↦ ?_, by decide, fun ψ hψ ↦ ?_⟩
  · rw [coeff_X_pow] at hd; split_ifs at hd with heq
    · subst heq; simp [Finsupp.weight_apply]
    · exact absurd rfl hd
  · have hc := congrArg (fun f : Fin 1 → MvPowerSeries (Fin 1) (ZMod 2) ↦
      coeff (Finsupp.single 0 2) (f 0)) h0
    rw [Pi.zero_apply, coeff_zero, coeff_X_pow, ite_eq_left rfl] at hc
    exact one_ne_zero hc
  · have hs : HasSubst ψ := hasSubst_of_constantCoeff_zero hψ
    have htr0 : truncTotalFamily 0 ψ = 0 := by
      rw [truncTotalFamily_zero_eq_constFamily]
      funext i; rw [constFamily_apply, hψ i, map_zero, Pi.zero_apply]
    have hs0 : HasSubst (0 : Fin 1 → MvPowerSeries (Fin 1) (ZMod 2)) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ rfl
    have hzero : homogCompFamily 3 (substComp φ ψ) = 0 := by
      funext i; obtain rfl : i = 0 := Fin.eq_zero i; ext d
      rw [coeff_homogCompFamily, Pi.zero_apply, coeff_zero]
      split_ifs with hdeg
      · have hd3 : d = Finsupp.single 0 3 := Finsupp.ext fun j ↦ by
          obtain rfl : j = 0 := Fin.eq_zero j
          rw [Finsupp.single_eq_same, ← hdeg, Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
            Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one, smul_eq_mul, mul_one]
        subst hd3
        rw [substComp_apply]; change coeff (Finsupp.single 0 3) (subst ψ (X 0 ^ 2)) = 0
        rw [← substAlgHom_apply hs, map_pow, substAlgHom_apply hs, subst_X hs, sq,
          ← coeff1_def, coeff1_mul, mulFun_def]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have h2 : (2 : ZMod 2) = 0 := rfl
        linear_combination (coeff1 (ψ 0) 0 * coeff1 (ψ 0) 3 +
          coeff1 (ψ 0) 1 * coeff1 (ψ 0) 2) * h2
      · rfl
    have hrhs : homogCompFamily 3 (substComp φ (truncTotalFamily 0 ψ)) = 0 := by
      rw [htr0]; funext i; ext d; rw [coeff_homogCompFamily, Pi.zero_apply, coeff_zero]
      split_ifs
      · rw [substComp_apply]; change coeff d (subst (0 : Fin 1 → _) (X 0 ^ 2)) = 0
        rw [← substAlgHom_apply hs0, map_pow, substAlgHom_apply hs0, subst_X hs0, Pi.zero_apply,
          zero_pow (by decide), coeff_zero]
      · rfl
    exact ⟨hzero.trans hrhs.symm, hzero⟩

/-- Domain-assumption sharpness witness showing `HasSubst φ` fails over any field `K` and nonempty
index type `σ` when `φ = fun _ ↦ 1`, confirming that right composition and iterates require the
paper's constant-free (or nilpotent constant-term) domain hypothesis. -/
theorem not_hasSubst_const_one {σ K : Type*} [Field K] [Nonempty σ] :
    ¬ HasSubst (fun _ : σ ↦ (1 : MvPowerSeries σ K)) := by
  intro hs
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  have hn : IsNilpotent (constantCoeff (1 : MvPowerSeries σ K)) := hs.const_coeff i₀
  rw [map_one] at hn
  exact one_ne_zero (isNilpotent_iff_eq_zero.mp hn)

/-- Domain-assumption sharpness witness showing the degree-`(k + 1)` iterate identity requires
vanishing constant terms even when `HasSubst φ` holds: over
`DualNumber ℤ` in one variable `Unit`, `φ = fun _ ↦ C DualNumber.eps + X () ^ 2` satisfies
`HasSubst φ`, yet
`(φ^2)_{[2]} = 2 * C DualNumber.eps * X () ^ 2 ≠ 0 =
  (φ^1)_{[2]} ∘_subst φ_{[1]} + ((φ^1)_{\le 1} ∘_subst φ)_{[2]}`. -/
theorem lemfaneq53_sharpness_dualNumber :
    let φ : Unit → MvPowerSeries Unit (DualNumber ℤ) := fun _ ↦ C DualNumber.eps + X () ^ 2
    HasSubst φ ∧
      homogCompFamily 2 (substCompIter φ 2) ≠
        substComp (homogCompFamily 2 (substCompIter φ 1)) (homogCompFamily 1 φ) +
          homogCompFamily 2 (substComp (truncTotalFamily 1 (substCompIter φ 1)) φ) := by
  intro φ
  have hs : HasSubst φ := hasSubst_of_constantCoeff_nilpotent fun _ ↦
    ⟨2, by simp [φ, DualNumber.eps_pow_two]⟩
  refine ⟨hs, fun heq ↦ ?_⟩
  have h1 : substCompIter φ 1 = φ := substCompIter_one φ
  have h2 : substCompIter φ 2 () = C DualNumber.eps + 2 * (C DualNumber.eps * X () ^ 2) +
      X () ^ 4 := by
    rw [substCompIter_succ, h1, substComp_apply]
    change subst φ (C DualNumber.eps + X () ^ 2) = _
    rw [← substAlgHom_apply hs, map_add, map_pow, substAlgHom_apply hs, substAlgHom_apply hs,
      subst_C, subst_X hs]
    change C DualNumber.eps + (C DualNumber.eps + X () ^ 2) ^ 2 = _
    rw [add_sq, ← map_pow, DualNumber.eps_pow_two, map_zero, zero_add, ← pow_mul]
    ring
  have hne0 : (Finsupp.single () 2 : Unit →₀ ℕ) ≠ 0 := by
    intro h; have hv := congrArg (fun d : Unit →₀ ℕ ↦ d ()) h; simp at hv
  have hX4 : coeff (Finsupp.single () 2) (X () ^ 4 : MvPowerSeries Unit (DualNumber ℤ)) = 0 := by
    rw [coeff_X_pow, ite_eq_right]
    intro h; have hv := congrArg (fun d : Unit →₀ ℕ ↦ d ()) h; simp at hv
  have hC : coeff (Finsupp.single () 2)
      (C DualNumber.eps : MvPowerSeries Unit (DualNumber ℤ)) = 0 := by
    rw [coeff_C, ite_eq_right hne0]
  have hlhs : coeff (Finsupp.single () 2) (homogCompFamily 2 (substCompIter φ 2) ()) =
      2 * DualNumber.eps := by
    rw [coeff_homogCompFamily, ite_eq_left (by simp), h2, map_add, map_add, hC, zero_add, hX4,
      add_zero, ← map_ofNat (C : DualNumber ℤ →+* MvPowerSeries Unit (DualNumber ℤ)) 2,
      coeff_C_mul, coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  have hhom1 : homogCompFamily 1 φ = 0 := by
    funext _; apply MvPowerSeries.ext; intro d
    rw [coeff_homogCompFamily, Pi.zero_apply, coeff_zero]
    split_ifs with hd
    · dsimp [φ]; rw [map_add, coeff_C_of_ne_zero (fun h ↦ by subst h; simp at hd), zero_add,
        coeff_X_pow, ite_eq_right]
      rintro rfl; simp at hd
    · rfl
  have htr1 : truncTotalFamily 1 φ = fun _ ↦ C DualNumber.eps := by
    funext _; apply MvPowerSeries.ext; intro d; rw [coeff_truncTotalFamily]
    split_ifs with hd
    · dsimp [φ]; rw [map_add, coeff_X_pow, ite_eq_right, add_zero]
      rintro rfl; simp at hd
    · exact (coeff_C_of_ne_zero (fun h ↦ by subst h; simp at hd) _).symm
  have hrhs1 : substComp (homogCompFamily 2 (substCompIter φ 1)) (homogCompFamily 1 φ) = 0 := by
    funext _; rw [hhom1, substComp_apply,
      ← substAlgHom_apply (hasSubst_of_constantCoeff_zero fun _ ↦ rfl)]
    have hdeg2 : homogCompFamily 2 (substCompIter φ 1) () = X () ^ 2 := by
      apply MvPowerSeries.ext; intro d; rw [coeff_homogCompFamily, h1]
      split_ifs with hd
      · have hdne : d ≠ 0 := by rintro rfl; simp at hd
        dsimp [φ]; rw [(coeff d).map_add, coeff_C_of_ne_zero hdne, zero_add]
      · rw [coeff_X_pow, ite_eq_right]; rintro rfl; simp at hd
    rw [hdeg2, map_pow, substAlgHom_apply (hasSubst_of_constantCoeff_zero fun _ ↦ rfl),
      subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ rfl), Pi.zero_apply, zero_pow (by decide)]
  have hrhs2 : homogCompFamily 2 (substComp (truncTotalFamily 1 (substCompIter φ 1)) φ) = 0 := by
    funext _; apply MvPowerSeries.ext; intro d
    rw [h1, htr1, coeff_homogCompFamily, Pi.zero_apply, coeff_zero]
    split_ifs with hd
    · rw [substComp_apply, subst_C, coeff_C_of_ne_zero (fun h ↦ by subst h; simp at hd)]
    · rfl
  have hc := congrArg (fun f : Unit → MvPowerSeries Unit (DualNumber ℤ) ↦
    coeff (Finsupp.single () 2) (f ())) heq
  rw [hlhs, hrhs1, hrhs2, zero_add, Pi.zero_apply, coeff_zero] at hc
  have hsnd : (2 * DualNumber.eps : DualNumber ℤ).snd = 0 := congrArg TrivSqZeroExt.snd hc
  change (2 : ℤ) * 1 + 0 * 0 = 0 at hsnd
  omega

end CutoffMinimalityDisproof

/-! ### Section 5.2: Explicit `p = 2, 3, 4` periodic recurrence examples (`lines 485–531`) -/

section PeriodicExamplesP2

/-- Explicit coefficients `a_3, a_5, a_7, a_9, a_{11}` for `2`-periodic `1`-dimensional series
with `φ₁ = -x` over any field with `(2 : K) ≠ 0`. -/
theorem periodic_two_coeff_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {φ : CoordAuto (Fin 1) K}
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) K) = (-1 : K) • (1 : Matrix (Fin 1) (Fin 1) K))
    (hord : orderOf φ = 2) :
    let a : ℕ → K := fun n ↦ coeff1 (φ 0) n
    a 3 = -a 2 ^ 2 ∧
    a 5 = 2 * a 2 ^ 4 - 3 * a 2 * a 4 ∧
    a 7 = -13 * a 2 ^ 6 + 18 * a 2 ^ 3 * a 4 - 2 * a 4 ^ 2 - 4 * a 2 * a 6 ∧
    a 9 = 145 * a 2 ^ 8 - 221 * a 2 ^ 5 * a 4 + 50 * a 2 ^ 2 * a 4 ^ 2 +
      35 * a 2 ^ 3 * a 6 - 5 * a 2 * a 8 - 5 * a 4 * a 6 ∧
    a 11 = -2328 * a 2 ^ 10 + 3879 * a 2 ^ 7 * a 4 - 561 * a 2 ^ 5 * a 6 -
      1263 * a 2 ^ 4 * a 4 ^ 2 + 61 * a 2 ^ 3 * a 8 + 171 * a 2 ^ 2 * a 4 * a 6 +
      55 * a 2 * a 4 ^ 3 - 6 * a 2 * a 10 - 3 * a 6 ^ 2 - 6 * a 4 * a 8 := by
  have ha0 : coeff1 (φ 0) 0 = 0 := by rw [coeff1_constantCoeff_eq, φ.constantCoeff_apply]
  have ha1 : coeff1 (φ 0) 1 = -1 := originJacobian_coeff1_one φ hJ
  have hrec := (orderOf_eq_iff_coeff1_mul_succ h2 (isPrimitiveRoot_neg_one_field h2) φ hJ).mp hord
  exact periodic_two_iter_coeffs h2 ha0 ha1 fun k hk ↦ hrec k hk

/-- Specialization of `periodic_two_coeff_eq` to `CoordAuto (Fin 1) ℚ`. -/
theorem periodic_two_coeff_rat_eq {φ : CoordAuto (Fin 1) ℚ}
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) ℚ) = (-1 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ))
    (hord : orderOf φ = 2) :
    let a : ℕ → ℚ := fun n ↦ coeff1 (φ 0) n
    a 3 = -a 2 ^ 2 ∧
    a 5 = 2 * a 2 ^ 4 - 3 * a 2 * a 4 ∧
    a 7 = -13 * a 2 ^ 6 + 18 * a 2 ^ 3 * a 4 - 2 * a 4 ^ 2 - 4 * a 2 * a 6 ∧
    a 9 = 145 * a 2 ^ 8 - 221 * a 2 ^ 5 * a 4 + 50 * a 2 ^ 2 * a 4 ^ 2 +
      35 * a 2 ^ 3 * a 6 - 5 * a 2 * a 8 - 5 * a 4 * a 6 ∧
    a 11 = -2328 * a 2 ^ 10 + 3879 * a 2 ^ 7 * a 4 - 561 * a 2 ^ 5 * a 6 -
      1263 * a 2 ^ 4 * a 4 ^ 2 + 61 * a 2 ^ 3 * a 8 + 171 * a 2 ^ 2 * a 4 * a 6 +
      55 * a 2 * a 4 ^ 3 - 6 * a 2 * a 10 - 3 * a 6 ^ 2 - 6 * a 4 * a 8 :=
  periodic_two_coeff_eq (by norm_num : (2 : ℚ) ≠ 0) hJ hord

/-- Joint non-vacuity witness for `periodic_two_coeff_rat_eq` in `CoordAuto (Fin 1) ℚ` with
`a_{2k} = 1`. -/
theorem exists_periodic_two_witness_rat :
    ∃ φ : CoordAuto (Fin 1) ℚ,
      orderOf φ = 2 ∧
      (jacobianHom φ : Matrix (Fin 1) (Fin 1) ℚ) = (-1 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ) ∧
      coeff1 (φ 0) 2 = 1 ∧ coeff1 (φ 0) 3 = -1 ∧ coeff1 (φ 0) 5 = -1 ∧ coeff1 (φ 0) 7 = -1 := by
  obtain ⟨φ, ⟨hord, hJ, hfree⟩, _⟩ :=
    existsUnique_periodic_scalar (by norm_num : (2 : ℚ) ≠ 0)
      (isPrimitiveRoot_neg_one_field (by norm_num : (2 : ℚ) ≠ 0)) (fun _ ↦ (1 : ℚ))
  have ha2 : coeff1 (φ 0) 2 = 1 := hfree 2 le_rfl (by decide)
  have ha4 : coeff1 (φ 0) 4 = 1 := hfree 4 (by decide) (by decide)
  have ha6 : coeff1 (φ 0) 6 = 1 := hfree 6 (by decide) (by decide)
  obtain ⟨h3, h5, h7, -, -⟩ := periodic_two_coeff_rat_eq hJ hord
  dsimp only at h3 h5 h7
  refine ⟨φ, hord, hJ, ha2, ?_, ?_, ?_⟩ <;> [rw [h3, ha2]; rw [h5, ha2, ha4];
    rw [h7, ha2, ha4, ha6]] <;> norm_num

end PeriodicExamplesP2

section PeriodicExamplesP3

/-- Canonical quadratic-extension field `ℚ[ω]` with `ω = exp(2πi/3)`. -/
noncomputable abbrev cyclotomicThreeField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 3)}

/-- Primitive cube root `ω = exp(2πi/3)` viewed inside `cyclotomicThreeField`. -/
noncomputable def omegaThree : cyclotomicThreeField :=
  ⟨Complex.exp (2 * Real.pi * Complex.I / 3),
    IntermediateField.subset_adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 3)}
      (Set.mem_singleton _)⟩

/-- `omegaThree` is a primitive `3`-rd root of unity in `cyclotomicThreeField`. -/
theorem isPrimitiveRoot_omegaThree : IsPrimitiveRoot omegaThree 3 := by
  have hC : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by decide)
  refine IsPrimitiveRoot.mk_of_lt omegaThree (by decide)
    (Subtype.ext (by simpa [omegaThree] using hC.pow_eq_one)) fun l hl0 hl3 ↦ ?_
  intro hl
  exact hC.pow_ne_one_of_pos_of_lt hl0.ne' hl3 (congrArg Subtype.val hl)

/-- Degree-`4` coefficient relation for `3`-periodic `1`-dimensional series with `φ₁ = ω x`,
over any field with `(3 : K) ≠ 0` and `IsPrimitiveRoot ω 3`. -/
theorem periodic_three_coeff_four_eq {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω 3) {φ : CoordAuto (Fin 1) K}
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) K) = ω • (1 : Matrix (Fin 1) (Fin 1) K))
    (hord : orderOf φ = 3) :
    let a : ℕ → K := fun n ↦ coeff1 (φ 0) n
    a 4 = (1 - 4 * ω) / 3 * a 2 ^ 3 - (7 + 8 * ω) / 3 * a 2 * a 3 :=
  periodic_three_iter_four_eq h3 hω
    (by rw [coeff1_constantCoeff_eq, φ.constantCoeff_apply])
    (originJacobian_coeff1_one φ hJ)
    ((orderOf_eq_iff_coeff1_mul_succ h3 hω φ hJ).mp hord 1 le_rfl)

/-- Degree-`7` coefficient relation for `3`-periodic `1`-dimensional series with `φ₁ = ω x`, over
any field with `(3 : K) ≠ 0` and `IsPrimitiveRoot ω 3`. -/
theorem periodic_three_coeff_seven_eq {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω 3) {φ : CoordAuto (Fin 1) K}
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) K) = ω • (1 : Matrix (Fin 1) (Fin 1) K))
    (hord : orderOf φ = 3) :
    let a : ℕ → K := fun n ↦ coeff1 (φ 0) n
    a 7 = -(1 + 4 * ω) * a 3 ^ 3 + (4 - 8 * ω) * a 2 ^ 2 * a 5 +
      (116 - 68 * ω) / 9 * a 2 ^ 6 - (10 + 14 * ω) / 3 * a 2 * a 6 -
      (13 + 11 * ω) / 3 * a 3 * a 5 - (154 + 332 * ω) / 9 * a 2 ^ 4 * a 3 -
      (79 + 41 * ω) / 9 * a 2 ^ 2 * a 3 ^ 2 :=
  periodic_three_iter_seven_eq h3 hω
    (by rw [coeff1_constantCoeff_eq, φ.constantCoeff_apply])
    (originJacobian_coeff1_one φ hJ)
    (periodic_three_coeff_four_eq h3 hω hJ hord)
    ((orderOf_eq_iff_coeff1_mul_succ h3 hω φ hJ).mp hord 2 (by decide))

/-- Degree-`10` coefficient relation for `3`-periodic `1`-dimensional series with `φ₁ = ω x`, over
any field with `(3 : K) ≠ 0` and `IsPrimitiveRoot ω 3`. -/
theorem periodic_three_coeff_ten_eq {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω 3) {φ : CoordAuto (Fin 1) K}
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) K) = ω • (1 : Matrix (Fin 1) (Fin 1) K))
    (hord : orderOf φ = 3) :
    let a : ℕ → K := fun n ↦ coeff1 (φ 0) n
    a 10 = (22586 + 5656 * ω) / 27 * a 2 ^ 9 + (1461 - 14576 * ω) / 9 * a 2 ^ 7 * a 3 -
      (8395 + 7798 * ω) / 9 * a 2 ^ 5 * a 3 ^ 2 -
      (1199 + 4882 * ω) / 27 * a 2 ^ 3 * a 3 ^ 3 - (340 + 258 * ω) / 3 * a 2 * a 3 ^ 4 +
      (1247 - 182 * ω) / 3 * a 2 ^ 5 * a 5 - (2131 + 4319 * ω) / 9 * a 2 ^ 3 * a 3 * a 5 +
      (-338 + 80 * ω) / 9 * a 2 * a 3 ^ 2 * a 5 + (7 - 15 * ω) * a 2 * a 5 ^ 2 -
      (103 + 1154 * ω) / 9 * a 2 ^ 4 * a 6 - (545 + 361 * ω) / 9 * a 2 ^ 2 * a 3 * a 6 -
      (7 + 22 * ω) * a 3 ^ 2 * a 6 - (16 + 17 * ω) / 3 * a 5 * a 6 +
      (10 - 12 * ω) * a 2 ^ 2 * a 8 - (19 + 14 * ω) / 3 * a 3 * a 8 -
      (13 + 20 * ω) / 3 * a 2 * a 9 :=
  periodic_three_iter_ten_eq h3 hω
    (by rw [coeff1_constantCoeff_eq, φ.constantCoeff_apply])
    (originJacobian_coeff1_one φ hJ)
    (periodic_three_coeff_four_eq h3 hω hJ hord)
    (periodic_three_coeff_seven_eq h3 hω hJ hord)
    ((orderOf_eq_iff_coeff1_mul_succ h3 hω φ hJ).mp hord 3 (by decide))

/-- Specialization of the repaired `p = 3` recurrence formulas (`a_4, a_7, a_{10}`) to
`cyclotomicThreeField = ℚ[ω]`. -/
theorem periodic_three_coeff_adjoin_eq {φ : CoordAuto (Fin 1) cyclotomicThreeField}
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) cyclotomicThreeField) =
      omegaThree • (1 : Matrix (Fin 1) (Fin 1) cyclotomicThreeField))
    (hord : orderOf φ = 3) :
    let a : ℕ → cyclotomicThreeField := fun n ↦ coeff1 (φ 0) n
    a 4 = (1 - 4 * omegaThree) / 3 * a 2 ^ 3 - (7 + 8 * omegaThree) / 3 * a 2 * a 3 ∧
    a 7 = -(1 + 4 * omegaThree) * a 3 ^ 3 + (4 - 8 * omegaThree) * a 2 ^ 2 * a 5 +
      (116 - 68 * omegaThree) / 9 * a 2 ^ 6 - (10 + 14 * omegaThree) / 3 * a 2 * a 6 -
      (13 + 11 * omegaThree) / 3 * a 3 * a 5 -
      (154 + 332 * omegaThree) / 9 * a 2 ^ 4 * a 3 -
      (79 + 41 * omegaThree) / 9 * a 2 ^ 2 * a 3 ^ 2 ∧
    a 10 = (22586 + 5656 * omegaThree) / 27 * a 2 ^ 9 +
      (1461 - 14576 * omegaThree) / 9 * a 2 ^ 7 * a 3 -
      (8395 + 7798 * omegaThree) / 9 * a 2 ^ 5 * a 3 ^ 2 -
      (1199 + 4882 * omegaThree) / 27 * a 2 ^ 3 * a 3 ^ 3 -
      (340 + 258 * omegaThree) / 3 * a 2 * a 3 ^ 4 +
      (1247 - 182 * omegaThree) / 3 * a 2 ^ 5 * a 5 -
      (2131 + 4319 * omegaThree) / 9 * a 2 ^ 3 * a 3 * a 5 +
      (-338 + 80 * omegaThree) / 9 * a 2 * a 3 ^ 2 * a 5 + (7 - 15 * omegaThree) * a 2 * a 5 ^ 2 -
      (103 + 1154 * omegaThree) / 9 * a 2 ^ 4 * a 6 -
      (545 + 361 * omegaThree) / 9 * a 2 ^ 2 * a 3 * a 6 -
      (7 + 22 * omegaThree) * a 3 ^ 2 * a 6 - (16 + 17 * omegaThree) / 3 * a 5 * a 6 +
      (10 - 12 * omegaThree) * a 2 ^ 2 * a 8 - (19 + 14 * omegaThree) / 3 * a 3 * a 8 -
      (13 + 20 * omegaThree) / 3 * a 2 * a 9 :=
  ⟨periodic_three_coeff_four_eq (by norm_num) isPrimitiveRoot_omegaThree hJ hord,
   periodic_three_coeff_seven_eq (by norm_num) isPrimitiveRoot_omegaThree hJ hord,
   periodic_three_coeff_ten_eq (by norm_num) isPrimitiveRoot_omegaThree hJ hord⟩

/-- Specialization of the repaired `p = 3` recurrence formulas (`a_4, a_7, a_{10}`) to `ℂ` at
`ω = exp(2πi/3)`. -/
theorem periodic_three_coeff_complex_eq {φ : CoordAuto (Fin 1) ℂ}
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / 3) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (hord : orderOf φ = 3) :
    let ω := Complex.exp (2 * Real.pi * Complex.I / 3)
    let a : ℕ → ℂ := fun n ↦ coeff1 (φ 0) n
    a 4 = (1 - 4 * ω) / 3 * a 2 ^ 3 - (7 + 8 * ω) / 3 * a 2 * a 3 ∧
    a 7 = -(1 + 4 * ω) * a 3 ^ 3 + (4 - 8 * ω) * a 2 ^ 2 * a 5 +
      (116 - 68 * ω) / 9 * a 2 ^ 6 - (10 + 14 * ω) / 3 * a 2 * a 6 -
      (13 + 11 * ω) / 3 * a 3 * a 5 - (154 + 332 * ω) / 9 * a 2 ^ 4 * a 3 -
      (79 + 41 * ω) / 9 * a 2 ^ 2 * a 3 ^ 2 ∧
    a 10 = (22586 + 5656 * ω) / 27 * a 2 ^ 9 + (1461 - 14576 * ω) / 9 * a 2 ^ 7 * a 3 -
      (8395 + 7798 * ω) / 9 * a 2 ^ 5 * a 3 ^ 2 -
      (1199 + 4882 * ω) / 27 * a 2 ^ 3 * a 3 ^ 3 - (340 + 258 * ω) / 3 * a 2 * a 3 ^ 4 +
      (1247 - 182 * ω) / 3 * a 2 ^ 5 * a 5 - (2131 + 4319 * ω) / 9 * a 2 ^ 3 * a 3 * a 5 +
      (-338 + 80 * ω) / 9 * a 2 * a 3 ^ 2 * a 5 + (7 - 15 * ω) * a 2 * a 5 ^ 2 -
      (103 + 1154 * ω) / 9 * a 2 ^ 4 * a 6 - (545 + 361 * ω) / 9 * a 2 ^ 2 * a 3 * a 6 -
      (7 + 22 * ω) * a 3 ^ 2 * a 6 - (16 + 17 * ω) / 3 * a 5 * a 6 +
      (10 - 12 * ω) * a 2 ^ 2 * a 8 - (19 + 14 * ω) / 3 * a 3 * a 8 -
      (13 + 20 * ω) / 3 * a 2 * a 9 :=
  ⟨periodic_three_coeff_four_eq (by norm_num) (Complex.isPrimitiveRoot_exp 3 (by decide)) hJ hord,
   periodic_three_coeff_seven_eq (by norm_num) (Complex.isPrimitiveRoot_exp 3 (by decide)) hJ hord,
   periodic_three_coeff_ten_eq (by norm_num) (Complex.isPrimitiveRoot_exp 3 (by decide)) hJ hord⟩

/-- Degree-`7` formula disproof: exhibits a `3`-periodic series in
`CoordAuto (Fin 1) cyclotomicThreeField` (`a_2 = 0, a_3 = 1, a_5 = a_6 = 0`) violating the
alternative `a_7` polynomial with `(3ω - 1) a_3^3` and `-(79 + 74ω)/9 a_2^3 a_3^2`. -/
theorem erratum_p3_coeff_seven_false :
    ∃ φ : CoordAuto (Fin 1) cyclotomicThreeField,
      orderOf φ = 3 ∧
      (jacobianHom φ : Matrix (Fin 1) (Fin 1) cyclotomicThreeField) =
        omegaThree • (1 : Matrix (Fin 1) (Fin 1) cyclotomicThreeField) ∧
      let a : ℕ → cyclotomicThreeField := fun n ↦ coeff1 (φ 0) n
      a 7 ≠ (3 * omegaThree - 1) * a 3 ^ 3 + (4 - 8 * omegaThree) * a 2 ^ 2 * a 5 +
        (116 - 68 * omegaThree) / 9 * a 2 ^ 6 - (10 + 14 * omegaThree) / 3 * a 2 * a 6 -
        (13 + 11 * omegaThree) / 3 * a 3 * a 5 -
        (154 + 332 * omegaThree) / 9 * a 2 ^ 4 * a 3 -
        (79 + 74 * omegaThree) / 9 * a 2 ^ 3 * a 3 ^ 2 := by
  obtain ⟨φ, ⟨hord, hJ, hfree⟩, _⟩ :=
    existsUnique_periodic_scalar (by norm_num : (3 : cyclotomicThreeField) ≠ 0)
      isPrimitiveRoot_omegaThree (fun n ↦ if n = 3 then 1 else 0)
  have ha2 : coeff1 (φ 0) 2 = 0 := hfree 2 le_rfl (by decide)
  have ha3 : coeff1 (φ 0) 3 = 1 := hfree 3 (by decide) (by decide)
  have ha5 : coeff1 (φ 0) 5 = 0 := hfree 5 (by decide) (by decide)
  have ha6 : coeff1 (φ 0) 6 = 0 := hfree 6 (by decide) (by decide)
  have h7 := (periodic_three_coeff_adjoin_eq hJ hord).2.1
  dsimp only at h7
  refine ⟨φ, hord, hJ, fun heq ↦ ?_⟩
  dsimp only at heq
  rw [h7, ha2, ha3, ha5, ha6] at heq
  have hdiff : ((0 : ℤ) : cyclotomicThreeField) +
      ((-7 : ℤ) : cyclotomicThreeField) * omegaThree = 0 := by
    push_cast; linear_combination heq
  have hz := (int_add_mul_primitive_three_eq_zero isPrimitiveRoot_omegaThree hdiff).2
  omega

/-- Degree-`10` formula disproof: exhibits a `3`-periodic series in
`CoordAuto (Fin 1) cyclotomicThreeField` (`a_2 = a_3 = 1, a_5 = a_6 = a_8 = a_9 = 0`) violating the
alternative `a_{10}` polynomial. -/
theorem erratum_p3_coeff_ten_false :
    ∃ φ : CoordAuto (Fin 1) cyclotomicThreeField,
      orderOf φ = 3 ∧
      (jacobianHom φ : Matrix (Fin 1) (Fin 1) cyclotomicThreeField) =
        omegaThree • (1 : Matrix (Fin 1) (Fin 1) cyclotomicThreeField) ∧
      let a : ℕ → cyclotomicThreeField := fun n ↦ coeff1 (φ 0) n
      a 10 ≠ (22586 + 5656 * omegaThree) / 27 * a 2 ^ 9 +
        (1461 - 14576 * omegaThree) / 9 * a 2 ^ 7 * a 3 -
        (14446 + 14501 * omegaThree) / 27 * a 2 ^ 5 * a 3 ^ 2 -
        (8891 + 12490 * omegaThree) / 27 * a 2 ^ 6 * a 3 ^ 2 +
        (8 - 1604 * omegaThree) / 27 * a 2 ^ 3 * a 3 ^ 3 -
        (8101 + 8 * omegaThree) / 27 * a 2 ^ 4 * a 3 ^ 3 +
        (374 + 505 * omegaThree) / 3 * a 2 * a 3 ^ 4 +
        (1247 - 182 * omegaThree) / 3 * a 2 ^ 5 * a 5 -
        (2131 + 4319 * omegaThree) / 9 * a 2 ^ 3 * a 3 * a 5 +
        (-338 + 80 * omegaThree) / 9 * a 2 * a 3 ^ 2 * a 5 +
        (7 - 15 * omegaThree) * a 2 * a 5 ^ 2 -
        (103 + 1154 * omegaThree) / 9 * a 2 ^ 4 * a 6 -
        (545 + 361 * omegaThree) / 9 * a 2 ^ 2 * a 3 * a 6 -
        (7 + 22 * omegaThree) * a 3 ^ 2 * a 6 - (16 + 17 * omegaThree) / 3 * a 5 * a 6 +
        (10 - 12 * omegaThree) * a 2 ^ 2 * a 8 - (19 + 14 * omegaThree) / 3 * a 3 * a 8 -
        (13 + 20 * omegaThree) / 3 * a 2 * a 9 := by
  obtain ⟨φ, ⟨hord, hJ, hfree⟩, _⟩ :=
    existsUnique_periodic_scalar (by norm_num : (3 : cyclotomicThreeField) ≠ 0)
      isPrimitiveRoot_omegaThree (fun n ↦ if n = 2 ∨ n = 3 then 1 else 0)
  have ha2 : coeff1 (φ 0) 2 = 1 := hfree 2 le_rfl (by decide)
  have ha3 : coeff1 (φ 0) 3 = 1 := hfree 3 (by decide) (by decide)
  have ha5 : coeff1 (φ 0) 5 = 0 := hfree 5 (by decide) (by decide)
  have ha6 : coeff1 (φ 0) 6 = 0 := hfree 6 (by decide) (by decide)
  have ha8 : coeff1 (φ 0) 8 = 0 := hfree 8 (by decide) (by decide)
  have ha9 : coeff1 (φ 0) 9 = 0 := hfree 9 (by decide) (by decide)
  have h10 := (periodic_three_coeff_adjoin_eq hJ hord).2.2
  dsimp only at h10
  refine ⟨φ, hord, hJ, fun heq ↦ ?_⟩
  dsimp only at heq
  rw [h10, ha2, ha3, ha5, ha6, ha8, ha9] at heq
  have hdiff : ((-1380 : ℤ) : cyclotomicThreeField) +
      ((-6540 : ℤ) : cyclotomicThreeField) * omegaThree = 0 := by
    push_cast; linear_combination 27 * heq
  have hz := (int_add_mul_primitive_three_eq_zero isPrimitiveRoot_omegaThree hdiff).1
  omega

/-- Joint non-vacuity witness for the `p = 3` repaired formulas in
`CoordAuto (Fin 1) cyclotomicThreeField` (`a_2 = 1, a_3 = 0, ...`). -/
theorem exists_periodic_three_witness_adjoin :
    ∃ φ : CoordAuto (Fin 1) cyclotomicThreeField,
      orderOf φ = 3 ∧
      (jacobianHom φ : Matrix (Fin 1) (Fin 1) cyclotomicThreeField) =
        omegaThree • (1 : Matrix (Fin 1) (Fin 1) cyclotomicThreeField) ∧
      coeff1 (φ 0) 2 = 1 ∧ coeff1 (φ 0) 4 = (1 - 4 * omegaThree) / 3 ∧
      coeff1 (φ 0) 7 = (116 - 68 * omegaThree) / 9 := by
  obtain ⟨φ, ⟨hord, hJ, hfree⟩, _⟩ :=
    existsUnique_periodic_scalar (by norm_num : (3 : cyclotomicThreeField) ≠ 0)
      isPrimitiveRoot_omegaThree (fun n ↦ if n = 2 then 1 else 0)
  have ha2 : coeff1 (φ 0) 2 = 1 := hfree 2 le_rfl (by decide)
  have ha3 : coeff1 (φ 0) 3 = 0 := hfree 3 (by decide) (by decide)
  have ha5 : coeff1 (φ 0) 5 = 0 := hfree 5 (by decide) (by decide)
  have ha6 : coeff1 (φ 0) 6 = 0 := hfree 6 (by decide) (by decide)
  obtain ⟨h4, h7, -⟩ := periodic_three_coeff_adjoin_eq hJ hord
  dsimp only at h4 h7
  refine ⟨φ, hord, hJ, ha2, ?_, ?_⟩
  · rw [h4, ha2, ha3]; ring
  · rw [h7, ha2, ha3, ha5, ha6]; ring

end PeriodicExamplesP3

section PeriodicExamplesP4

/-- Canonical Gaussian-rational field `ℚ[i]`. -/
noncomputable abbrev gaussianRatField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.I}

/-- Imaginary unit `i` viewed inside `gaussianRatField`. -/
noncomputable def gaussianI : gaussianRatField :=
  ⟨Complex.I, IntermediateField.subset_adjoin ℚ {Complex.I} (Set.mem_singleton _)⟩

/-- `gaussianI` is a primitive `4`-th root of unity in `gaussianRatField`. -/
theorem isPrimitiveRoot_gaussianI : IsPrimitiveRoot gaussianI 4 := by
  refine IsPrimitiveRoot.mk_of_lt gaussianI (by decide)
    (Subtype.ext (by simp [gaussianI, Complex.I_pow_four])) fun l hl0 hl4 ↦ ?_
  intro hl
  exact Complex.isPrimitiveRoot_I.pow_ne_one_of_pos_of_lt hl0.ne' hl4 (congrArg Subtype.val hl)

/-- Degree-`5` coefficient relation for `4`-periodic `1`-dimensional series with `φ₁ = ω x`,
over any field with `(4 : K) ≠ 0` and `IsPrimitiveRoot ω 4`. -/
theorem periodic_four_coeff_five_eq {K : Type*} [Field K] (h4 : (4 : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω 4) {φ : CoordAuto (Fin 1) K}
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) K) = ω • (1 : Matrix (Fin 1) (Fin 1) K))
    (hord : orderOf φ = 4) :
    let a : ℕ → K := fun n ↦ coeff1 (φ 0) n
    a 5 = (-3 + 5 * ω) / 2 * a 2 ^ 4 + (12 + 5 * ω) / 2 * a 2 ^ 2 * a 3 -
      (3 * ω) / 2 * a 3 ^ 2 + (1 - 3 * ω) * a 2 * a 4 :=
  periodic_four_iter_five_eq h4 hω
    (by rw [coeff1_constantCoeff_eq, φ.constantCoeff_apply])
    (originJacobian_coeff1_one φ hJ)
    ((orderOf_eq_iff_coeff1_mul_succ h4 hω φ hJ).mp hord 1 le_rfl)

/-- Degree-`9` coefficient relation for `4`-periodic `1`-dimensional series with `φ₁ = ω x`,
over any field with `(4 : K) ≠ 0` and `IsPrimitiveRoot ω 4`. -/
theorem periodic_four_coeff_nine_eq {K : Type*} [Field K] (h4 : (4 : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω 4) {φ : CoordAuto (Fin 1) K}
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) K) = ω • (1 : Matrix (Fin 1) (Fin 1) K))
    (hord : orderOf φ = 4) :
    let a : ℕ → K := fun n ↦ coeff1 (φ 0) n
    a 9 = (743 + 118 * ω) / 4 * a 2 ^ 8 - (35 + 578 * ω) * a 2 ^ 6 * a 3 +
      (-3504 + 1307 * ω) / 8 * a 2 ^ 4 * a 3 ^ 2 + (172 + 215 * ω) / 4 * a 2 ^ 2 * a 3 ^ 3 -
      (65 * ω) / 8 * a 3 ^ 4 + (-345 + 23 * ω) / 2 * a 2 ^ 5 * a 4 +
      (119 + 332 * ω) / 2 * a 2 ^ 3 * a 3 * a 4 + (2 + 99 * ω) / 2 * a 2 * a 3 ^ 2 * a 4 +
      (33 - 25 * ω) / 2 * a 2 ^ 2 * a 4 ^ 2 + (32 - 7 * ω) / 2 * a 3 * a 4 ^ 2 -
      (35 - 25 * ω) * a 2 ^ 3 * a 6 + (32 + 11 * ω) * a 2 * a 3 * a 6 -
      (1 + 5 * ω) * a 4 * a 6 + (24 + 27 * ω) / 2 * a 2 ^ 2 * a 7 - 5 * ω * a 3 * a 7 +
      (3 - 5 * ω) * a 2 * a 8 :=
  periodic_four_iter_nine_eq h4 hω
    (by rw [coeff1_constantCoeff_eq, φ.constantCoeff_apply])
    (originJacobian_coeff1_one φ hJ)
    (periodic_four_coeff_five_eq h4 hω hJ hord)
    ((orderOf_eq_iff_coeff1_mul_succ h4 hω φ hJ).mp hord 2 (by decide))

/-- Specialization of the `p = 4` recurrence formulas (`a_5, a_9`) to `gaussianRatField = ℚ[i]`. -/
theorem periodic_four_coeff_adjoin_eq {φ : CoordAuto (Fin 1) gaussianRatField}
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) gaussianRatField) =
      gaussianI • (1 : Matrix (Fin 1) (Fin 1) gaussianRatField))
    (hord : orderOf φ = 4) :
    let a : ℕ → gaussianRatField := fun n ↦ coeff1 (φ 0) n
    a 5 = (-3 + 5 * gaussianI) / 2 * a 2 ^ 4 + (12 + 5 * gaussianI) / 2 * a 2 ^ 2 * a 3 -
      (3 * gaussianI) / 2 * a 3 ^ 2 + (1 - 3 * gaussianI) * a 2 * a 4 ∧
    a 9 = (743 + 118 * gaussianI) / 4 * a 2 ^ 8 - (35 + 578 * gaussianI) * a 2 ^ 6 * a 3 +
      (-3504 + 1307 * gaussianI) / 8 * a 2 ^ 4 * a 3 ^ 2 +
      (172 + 215 * gaussianI) / 4 * a 2 ^ 2 * a 3 ^ 3 - (65 * gaussianI) / 8 * a 3 ^ 4 +
      (-345 + 23 * gaussianI) / 2 * a 2 ^ 5 * a 4 +
      (119 + 332 * gaussianI) / 2 * a 2 ^ 3 * a 3 * a 4 +
      (2 + 99 * gaussianI) / 2 * a 2 * a 3 ^ 2 * a 4 +
      (33 - 25 * gaussianI) / 2 * a 2 ^ 2 * a 4 ^ 2 +
      (32 - 7 * gaussianI) / 2 * a 3 * a 4 ^ 2 - (35 - 25 * gaussianI) * a 2 ^ 3 * a 6 +
      (32 + 11 * gaussianI) * a 2 * a 3 * a 6 - (1 + 5 * gaussianI) * a 4 * a 6 +
      (24 + 27 * gaussianI) / 2 * a 2 ^ 2 * a 7 - 5 * gaussianI * a 3 * a 7 +
      (3 - 5 * gaussianI) * a 2 * a 8 :=
  ⟨periodic_four_coeff_five_eq (by norm_num) isPrimitiveRoot_gaussianI hJ hord,
   periodic_four_coeff_nine_eq (by norm_num) isPrimitiveRoot_gaussianI hJ hord⟩

/-- Specialization of the `p = 4` recurrence formulas (`a_5, a_9`) to `ℂ` at `i = Complex.I`. -/
theorem periodic_four_coeff_complex_eq {φ : CoordAuto (Fin 1) ℂ}
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) ℂ) =
      Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (hord : orderOf φ = 4) :
    let a : ℕ → ℂ := fun n ↦ coeff1 (φ 0) n
    a 5 = (-3 + 5 * Complex.I) / 2 * a 2 ^ 4 + (12 + 5 * Complex.I) / 2 * a 2 ^ 2 * a 3 -
      (3 * Complex.I) / 2 * a 3 ^ 2 + (1 - 3 * Complex.I) * a 2 * a 4 ∧
    a 9 = (743 + 118 * Complex.I) / 4 * a 2 ^ 8 - (35 + 578 * Complex.I) * a 2 ^ 6 * a 3 +
      (-3504 + 1307 * Complex.I) / 8 * a 2 ^ 4 * a 3 ^ 2 +
      (172 + 215 * Complex.I) / 4 * a 2 ^ 2 * a 3 ^ 3 - (65 * Complex.I) / 8 * a 3 ^ 4 +
      (-345 + 23 * Complex.I) / 2 * a 2 ^ 5 * a 4 +
      (119 + 332 * Complex.I) / 2 * a 2 ^ 3 * a 3 * a 4 +
      (2 + 99 * Complex.I) / 2 * a 2 * a 3 ^ 2 * a 4 +
      (33 - 25 * Complex.I) / 2 * a 2 ^ 2 * a 4 ^ 2 +
      (32 - 7 * Complex.I) / 2 * a 3 * a 4 ^ 2 - (35 - 25 * Complex.I) * a 2 ^ 3 * a 6 +
      (32 + 11 * Complex.I) * a 2 * a 3 * a 6 - (1 + 5 * Complex.I) * a 4 * a 6 +
      (24 + 27 * Complex.I) / 2 * a 2 ^ 2 * a 7 - 5 * Complex.I * a 3 * a 7 +
      (3 - 5 * Complex.I) * a 2 * a 8 :=
  ⟨periodic_four_coeff_five_eq (by norm_num) Complex.isPrimitiveRoot_I hJ hord,
   periodic_four_coeff_nine_eq (by norm_num) Complex.isPrimitiveRoot_I hJ hord⟩

/-- Joint non-vacuity witness for the `p = 4` example in `CoordAuto (Fin 1) gaussianRatField`
(`a_2 = 1, a_3 = a_4 = ... = 0`). -/
theorem exists_periodic_four_witness_adjoin :
    ∃ φ : CoordAuto (Fin 1) gaussianRatField,
      orderOf φ = 4 ∧
      (jacobianHom φ : Matrix (Fin 1) (Fin 1) gaussianRatField) =
        gaussianI • (1 : Matrix (Fin 1) (Fin 1) gaussianRatField) ∧
      coeff1 (φ 0) 2 = 1 ∧ coeff1 (φ 0) 5 = (-3 + 5 * gaussianI) / 2 ∧
      coeff1 (φ 0) 9 = (743 + 118 * gaussianI) / 4 := by
  obtain ⟨φ, ⟨hord, hJ, hfree⟩, _⟩ :=
    existsUnique_periodic_scalar (by norm_num : (4 : gaussianRatField) ≠ 0)
      isPrimitiveRoot_gaussianI (fun n ↦ if n = 2 then 1 else 0)
  have ha2 : coeff1 (φ 0) 2 = 1 := hfree 2 le_rfl (by decide)
  have ha3 : coeff1 (φ 0) 3 = 0 := hfree 3 (by decide) (by decide)
  have ha4 : coeff1 (φ 0) 4 = 0 := hfree 4 (by decide) (by decide)
  have ha6 : coeff1 (φ 0) 6 = 0 := hfree 6 (by decide) (by decide)
  have ha7 : coeff1 (φ 0) 7 = 0 := hfree 7 (by decide) (by decide)
  have ha8 : coeff1 (φ 0) 8 = 0 := hfree 8 (by decide) (by decide)
  obtain ⟨h5, h9⟩ := periodic_four_coeff_adjoin_eq hJ hord
  dsimp only at h5 h9
  refine ⟨φ, hord, hJ, ha2, ?_, ?_⟩
  · rw [h5, ha2, ha3, ha4]; ring
  · rw [h9, ha2, ha3, ha4, ha6, ha7, ha8]; ring

end PeriodicExamplesP4

end Papers.arxiv_2206_05525

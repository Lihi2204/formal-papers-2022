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

public import PaperLib.RingTheory.MvPowerSeries.JetGroup

/-!
# Jet-Group Structure, Period-Step Invariant, Universal Polynomials, and Inversion Recurrence

Formalizes Sections 2 and 3 of Xue Zhang, *Periodic multivariate formal power series*,
`arXiv:2206.05525v2` (`main.tex`,  and
), under standard Lean axioms in `namespace Papers.arxiv_2206_05525`,
building on `PaperLib.RingTheory.MvPowerSeries.CoordAuto` and
`PaperLib.RingTheory.MvPowerSeries.JetGroup`.

## Main declarations (`Papers.arxiv_2206_05525.*`)

- `homogOneLinearEquivMatrix`, `homogOneLinearEquivMatrix_substComp`, `homogCompFamily_one_mul`,
  `jacobianHom_mul_eq`, `jetPoly_dim_eq_sum`, `jetGroup_one_iso_GL`,
  `coordAuto_completedGroup_compat`: degree-1 matrix isomorphism, jet-space
  dimension formula, first jet-group isomorphism `G_1 ≃* GL`, and inverse-limit compatibility.
- `homogCompFamily_one_inv`, `homogCompFamily_succ_inv`, `eq_inv_of_recurrence`: recursive
  inversion formula and uniqueness.
- `periodStep`, `periodStep_eq_sSup_of_ne`, `periodStep_eq_zero_iff`,
  `periodStep_pos_of_ne_linear`, `dvd_sub_one_of_homogCompFamily_ne_zero`,
  `periodStep_shearQuad_finOne`, `periodStep_oddQuintic_finOne`, `periodStep_inv`: period-step
  invariant `T(φ)` and inversion invariance `T(φ⁻¹) = T(φ)` with line-146 examples.
- `quadInvAuto`, `quadInvAuto_inv_sq_eq`, `coeff_inv_quadInvAuto_recurrence`,
  `coeff_inv_quadInvAuto_deg_one_to_six`: Section 2 quadratic inverse example (`x + a x²`),
  its square-root equation `(1 + 2a g)² = 1 + 4ax`, and Catalan coefficients at degrees `1..6`.
- `HigherJetIdx`, `univJetAuto`, `univCompPoly`, `univInvPoly`,
  `univCompPoly_aeval_univInvPoly_right`, `univCompPoly_aeval_univInvPoly_left`,
  `eval₂_univCompPoly_mem_congruenceSubgroup_one`, `eval₂_univInvPoly_mem_congruenceSubgroup_one`:
  universal integral structure polynomials `P_k, I_k ∈ ℤ[...]` and arbitrary base-change
  specialization.
- `substComp_homogCompFamily_one`, `substComp_homogCompFamily_one_add`,
  `substComp_add_of_constantCoeff_zero`, `homogCompFamily_substComp_cutoff`,
  `cutoff_sharpness_min`, `cutoff_sharpness_min_of_two_le_card`, `truncTotalFamily_mul_eq_sum`,
  `truncTotalFamily_succ_mul`, `cutoff_sharpness_zero_coordAuto`, `jetMk_mul_symm`,
  `homogCompFamily_succ_mul_comm_of_mem_congruenceSubgroup`: Section 3 linearity, cutoff degree
  bounds and sharpness, cutoff
  expansions, and first-mismatch commutator symmetry. Note that `k ≥ 1` in  and constant-free
  series for
  formal composition in / are standard domain hypotheses.
- `eval₂_univCompPoly_quadInv_witness`, `imtsidlem1_noncommuting_witness`: joint non-vacuity
  witnesses for universal polynomials and first-mismatch symmetry.

## Formalization notes

-  (`main.tex:191–193`, `arXiv:2206.05525v2`): states `r(k, j) = max(j - k + 1,
  0)` is always minimal across all `j ≥ k`, which requires either `2 ≤ |σ|` or `(k : K) ≠ 0`; in
  one variable over `𝔽₂`, `(x² ∘ ψ)_3 = 0` for all `ψ`, so `r = 0 < 3 - 2 + 1` suffices there.
-/

public section

namespace Papers.arxiv_2206_05525

open MvPowerSeries MvPowerSeries.CoordAuto

/-! ### Section 2: Degree-1 linear isomorphism and jet-group correspondence -/

section LinearMatrixAndJetCorresp

/-- Canonical `R`-linear isomorphism `R[X]_1^σ ≃ₗ[R] Matrix σ σ R` sending a degree-`1`
homogeneous polynomial tuple to its coefficient matrix. -/
noncomputable def homogOneLinearEquivMatrix (σ R : Type*) [CommRing R] [Fintype σ]
    [DecidableEq σ] :
    (σ → MvPolynomial.homogeneousSubmodule σ R 1) ≃ₗ[R] Matrix σ σ R where
  toFun p := Matrix.of fun i j ↦ (p i : MvPolynomial σ R).coeff (Finsupp.single j 1)
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  invFun A i := ⟨∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j,
    Submodule.sum_mem _ fun j _ ↦ by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_C_mul_X (A i j) j⟩
  left_inv p := by
    funext i; apply Subtype.ext; apply MvPolynomial.ext; intro d
    rw [MvPolynomial.coeff_sum]
    by_cases hd : d.degree = 1
    · obtain ⟨j, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one d).mpr hd
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; have hne : Finsupp.single j 1 ≠ Finsupp.single k 1 := fun h ↦
          hk ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h.symm)
        simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · rw [((MvPolynomial.mem_homogeneousSubmodule _ _).mp (p i).2).coeff_eq_zero hd]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : d ≠ Finsupp.single k 1 := fun h ↦ hd (by simp [h])
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne.symm]
  right_inv A := by
    ext i j; simp only [Matrix.of_apply, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; have hne : Finsupp.single j 1 ≠ Finsupp.single k 1 := fun h ↦
        hk ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h.symm)
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

@[simp, grind =] theorem homogOneLinearEquivMatrix_apply {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (p : σ → MvPolynomial.homogeneousSubmodule σ R 1) (i j : σ) :
    homogOneLinearEquivMatrix σ R p i j = (p i : MvPolynomial σ R).coeff (Finsupp.single j 1) := by
  rfl

@[simp, grind =] theorem homogOneLinearEquivMatrix_symm_apply {σ R : Type*} [CommRing R]
    [Fintype σ] [DecidableEq σ] (A : Matrix σ σ R) (i : σ) :
    ((homogOneLinearEquivMatrix σ R).symm A i : MvPolynomial σ R) =
      ∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j := by
  rfl

/-- Coercing `(homogOneLinearEquivMatrix σ R).symm A` into formal power series yields
`linearFamily A`. -/
theorem coe_homogOneLinearEquivMatrix_symm {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (A : Matrix σ σ R) :
    (fun i ↦ (((homogOneLinearEquivMatrix σ R).symm A i : MvPolynomial σ R) :
        MvPowerSeries σ R)) = linearFamily A := by
  funext i; rw [homogOneLinearEquivMatrix_symm_apply, linearFamily_apply,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]

/-- The origin Jacobian of `p : σ → R[X]_1` equals `homogOneLinearEquivMatrix σ R p`. -/
theorem originJacobian_homogOne {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (p : σ → MvPolynomial.homogeneousSubmodule σ R 1) :
    originJacobian (fun i ↦ ((p i : MvPolynomial σ R) : MvPowerSeries σ R)) =
      homogOneLinearEquivMatrix σ R p := by
  ext i j; rw [originJacobian_eq_coeff_single, MvPolynomial.coeff_coe,
    homogOneLinearEquivMatrix_apply]

/-- Composing two degree-`1` homogeneous polynomial tuples under `substComp` produces the linear
series family of the matrix product under `homogOneLinearEquivMatrix`. -/
theorem homogOneLinearEquivMatrix_substComp {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (p q : σ → MvPolynomial.homogeneousSubmodule σ R 1) :
    substComp (fun i ↦ ((p i : MvPolynomial σ R) : MvPowerSeries σ R))
        (fun i ↦ ((q i : MvPolynomial σ R) : MvPowerSeries σ R)) =
      linearFamily (homogOneLinearEquivMatrix σ R p * homogOneLinearEquivMatrix σ R q) := by
  have hp : (fun i ↦ ((p i : MvPolynomial σ R) : MvPowerSeries σ R)) =
      linearFamily (homogOneLinearEquivMatrix σ R p) := by
    conv_lhs => rw [← (homogOneLinearEquivMatrix σ R).symm_apply_apply p]
    exact coe_homogOneLinearEquivMatrix_symm _
  have hq : (fun i ↦ ((q i : MvPolynomial σ R) : MvPowerSeries σ R)) =
      linearFamily (homogOneLinearEquivMatrix σ R q) := by
    conv_lhs => rw [← (homogOneLinearEquivMatrix σ R).symm_apply_apply q]
    exact coe_homogOneLinearEquivMatrix_symm _
  rw [hp, hq, substComp_linearFamily_linearFamily]

/-- The degree-`1` homogeneous part of `φ : CoordAuto σ R` equals
`linearFamily (originJacobian φ)`. -/
theorem homogCompFamily_one_eq_linearFamily {σ R : Type*} [CommRing R] [Fintype σ]
    (φ : CoordAuto σ R) :
    homogCompFamily 1 (φ : σ → MvPowerSeries σ R) =
      linearFamily (originJacobian (φ : σ → MvPowerSeries σ R)) := by
  funext i; rw [homogCompFamily_apply, homogeneousComponent_one_eq_linearFamily]

/-- Taking degree-`1` homogeneous parts preserves group multiplication in `CoordAuto σ R`
as composition of linear parts (`(φ * ψ)_1 = φ_1 ∘_subst ψ_1`). -/
theorem homogCompFamily_one_mul {σ R : Type*} [CommRing R] [Finite σ]
    (φ ψ : CoordAuto σ R) :
    homogCompFamily 1 ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      substComp (homogCompFamily 1 (φ : σ → MvPowerSeries σ R))
        (homogCompFamily 1 (ψ : σ → MvPowerSeries σ R)) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  rw [homogCompFamily_one_eq_linearFamily, homogCompFamily_one_eq_linearFamily,
    homogCompFamily_one_eq_linearFamily, coe_mul,
    originJacobian_substComp _ ψ.constantCoeff_apply, substComp_linearFamily_linearFamily]

/-- The origin Jacobian matrix of `φ * ψ : CoordAuto σ R` is `J(φ) * J(ψ)`. -/
theorem jacobianHom_mul_eq {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (φ ψ : CoordAuto σ R) :
    (jacobianHom (φ * ψ) : Matrix σ σ R) =
      originJacobian (φ : σ → MvPowerSeries σ R) *
        originJacobian (ψ : σ → MvPowerSeries σ R) := by
  rw [map_mul, Units.val_mul, jacobianHom_apply, jacobianHom_apply]

/-- Paper-correspondence dimension formula for the polynomial truncation space `V_k(σ, K)` and
coordinate ring `K[V_k(σ, K)]_{\det J}` (`k ≥ 1`). -/
theorem jetPoly_dim_eq_sum (σ K : Type*) [Field K] [Fintype σ] [DecidableEq σ]
    (k : ℕ) (hk : 1 ≤ k) :
    Module.finrank K (jetTruncSpace σ K k) =
        Fintype.card σ * ∑ i ∈ Finset.Icc 1 k, (Fintype.card σ + i - 1).choose i ∧
      ringKrullDim (Localization.Away (universalOriginJacobianDet σ K k hk)) =
        ((Fintype.card σ * ∑ i ∈ Finset.Icc 1 k,
          (Fintype.card σ + i - 1).choose i : ℕ) : WithBot ℕ∞) :=
  ⟨finrank_jetTruncSpace σ K k, ringKrullDim_jetPolyCoordRing σ K k hk⟩

/-- The first jet group isomorphism `jetGroupOneEquivGL : G_1(σ, R) ≃* GL σ R` sends `jetMk 1 φ`
to `originJacobian φ`. -/
theorem jetGroup_one_iso_GL (σ R : Type*) [CommRing R] [Fintype σ] [DecidableEq σ]
    (φ : CoordAuto σ R) :
    Function.Bijective (jetGroupOneEquivGL σ R) ∧
      (jetGroupOneEquivGL σ R (jetMk σ R 1 φ) : Matrix σ σ R) =
        originJacobian (φ : σ → MvPowerSeries σ R) :=
  ⟨(jetGroupOneEquivGL σ R).bijective, by rw [jetGroupOneEquivGL_apply, jacobianHom_apply]⟩

/-- Projective-limit compatibility: `coordAutoEquivCompletedGroup` is a group isomorphism onto
compatible sequences `(A_k)_{k ∈ ℕ}` with `π_{k, m}(A_k) = A_m`. -/
theorem coordAuto_completedGroup_compat (σ R : Type*) [CommRing R] [Finite σ]
    (φ : CoordAuto σ R) {k m : ℕ} (hmk : m ≤ k) :
    Function.Bijective (coordAutoEquivCompletedGroup σ R) ∧
      jetProj σ R hmk (TauCeti.CompletedGroup.projection k (coordAutoEquivCompletedGroup σ R φ)) =
        TauCeti.CompletedGroup.projection m (coordAutoEquivCompletedGroup σ R φ) :=
  ⟨(coordAutoEquivCompletedGroup σ R).bijective, by
    rw [projection_coordAutoEquivCompletedGroup, projection_coordAutoEquivCompletedGroup,
      jetProj_mk]⟩

end LinearMatrixAndJetCorresp

/-! ### Section 3a: Inversion recurrence -/

section InversionRecurrence

/-- Degree-`1` term of the compositional inversion recurrence: `(φ⁻¹)_1 = L_{J(φ)⁻¹}`. -/
theorem homogCompFamily_one_inv {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (φ : CoordAuto σ R) :
    homogCompFamily 1 ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      linearFamily (jacobianHom φ)⁻¹.val := by
  rw [homogCompFamily_one_eq_linearFamily, originJacobian_coe, map_inv]

/-- Higher-degree compositional inversion recurrence: for `1 ≤ k`,
`(φ⁻¹)_{k + 1} = L_{J(φ)⁻¹} ∘_subst (-(φ ∘_subst (φ⁻¹)_{\le k})_{k + 1})`. -/
theorem homogCompFamily_succ_inv {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (φ : CoordAuto σ R) {k : ℕ} (hk : 1 ≤ k) :
    homogCompFamily (k + 1) ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      substComp (linearFamily (jacobianHom φ)⁻¹.val)
        (-homogCompFamily (k + 1) (substComp (φ : σ → MvPowerSeries σ R)
          (truncTotalFamily k ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R)))) := by
  set ψ : CoordAuto σ R := φ⁻¹
  have hψ₀ : ∀ i, constantCoeff (ψ i) = 0 := ψ.constantCoeff_apply
  have hψk₀ : ∀ i, constantCoeff (truncTotalFamily k (ψ : σ → MvPowerSeries σ R) i) = 0 :=
    fun i ↦ by rw [constantCoeff_truncTotalFamily, hψ₀ i]
  have hprod : homogCompFamily (k + 1) (substComp (φ : σ → MvPowerSeries σ R) ψ) = 0 := by
    rw [← coe_mul, show φ * ψ = 1 from mul_inv_cancel φ, coe_one,
      homogCompFamily_X_of_ne (by omega)]
  have hexp := homogCompFamily_succ_substComp φ.constantCoeff_apply hψ₀ hk
  have hexpTrunc := homogCompFamily_succ_substComp φ.constantCoeff_apply hψk₀ hk
  rw [truncTotalFamily_truncTotalFamily_of_le le_rfl,
    homogCompFamily_truncTotalFamily_of_lt (by omega : k < k + 1),
    homogCompFamily_truncTotalFamily_of_le hk] at hexpTrunc
  have hzero1 : substComp (homogCompFamily 1 (φ : σ → MvPowerSeries σ R))
      (0 : σ → MvPowerSeries σ R) = 0 := by
    rw [homogCompFamily_one_eq_linearFamily]
    funext i; rw [substComp_linearFamily_left]; simp
  rw [hzero1, add_zero] at hexpTrunc
  have hlin : substComp (homogCompFamily 1 (φ : σ → MvPowerSeries σ R))
      (homogCompFamily (k + 1) (ψ : σ → MvPowerSeries σ R)) =
      -homogCompFamily (k + 1) (substComp (φ : σ → MvPowerSeries σ R)
        (truncTotalFamily k (ψ : σ → MvPowerSeries σ R))) := by
    apply eq_neg_of_add_eq_zero_right
    have hsum : homogCompFamily (k + 1) (substComp (φ : σ → MvPowerSeries σ R)
          (truncTotalFamily k (ψ : σ → MvPowerSeries σ R))) +
        substComp (homogCompFamily 1 (φ : σ → MvPowerSeries σ R))
          (homogCompFamily (k + 1) (ψ : σ → MvPowerSeries σ R)) = 0 := by
      rw [hexpTrunc, ← hprod]; rw [hexp]; abel
    exact hsum
  rw [homogCompFamily_one_eq_linearFamily, originJacobian_coe] at hlin
  have hcc : ∀ i, constantCoeff (homogCompFamily (k + 1) (ψ : σ → MvPowerSeries σ R) i) = 0 :=
    fun i ↦ constantCoeff_homogCompFamily (by omega) _ i
  have hinv := congrArg (substComp (linearFamily (jacobianHom φ)⁻¹.val)) hlin
  rwa [← substComp_assoc (linearFamily (jacobianHom φ)⁻¹.val) (constantCoeff_linearFamily _) hcc,
    substComp_linearFamily_linearFamily, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    linearFamily_one, X_substComp hcc] at hinv

/-- Uniqueness from the inversion recurrence: any `ψ : CoordAuto σ R` satisfying
`homogCompFamily_one_inv` and `homogCompFamily_succ_inv` equals `φ⁻¹`. -/
theorem eq_inv_of_recurrence {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {φ ψ : CoordAuto σ R}
    (h1 : homogCompFamily 1 (ψ : σ → MvPowerSeries σ R) = linearFamily (jacobianHom φ)⁻¹.val)
    (hsucc : ∀ k : ℕ, 1 ≤ k →
      homogCompFamily (k + 1) (ψ : σ → MvPowerSeries σ R) =
        substComp (linearFamily (jacobianHom φ)⁻¹.val)
          (-homogCompFamily (k + 1) (substComp (φ : σ → MvPowerSeries σ R)
            (truncTotalFamily k (ψ : σ → MvPowerSeries σ R))))) :
    ψ = φ⁻¹ := by
  have htrunc : ∀ m : ℕ, truncTotalFamily m (ψ : σ → MvPowerSeries σ R) =
      truncTotalFamily m ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) := by
    intro m; induction m with
    | zero =>
      rw [truncTotalFamily_zero_eq_constFamily, truncTotalFamily_zero_eq_constFamily]
      funext i; rw [constFamily_apply, constFamily_apply, ψ.constantCoeff_apply,
        (φ⁻¹ : CoordAuto σ R).constantCoeff_apply]
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [truncTotalFamily_eq_sum_homogCompFamily, Finset.sum_range_succ, Finset.sum_range_one,
          truncTotalFamily_eq_sum_homogCompFamily, Finset.sum_range_succ, Finset.sum_range_one,
          homogCompFamily_zero_eq_constFamily, homogCompFamily_zero_eq_constFamily]
        have hz : ∀ (γ : CoordAuto σ R), constFamily (γ : σ → MvPowerSeries σ R) = 0 :=
          fun γ ↦ funext fun i ↦ by rw [constFamily_apply, γ.constantCoeff_apply, map_zero]; rfl
        rw [hz ψ, hz φ⁻¹, zero_add, zero_add, h1, homogCompFamily_one_inv]
      · rw [truncTotalFamily_eq_sum_homogCompFamily, Finset.sum_range_succ,
          ← truncTotalFamily_eq_sum_homogCompFamily,
          truncTotalFamily_eq_sum_homogCompFamily (m + 1), Finset.sum_range_succ,
          ← truncTotalFamily_eq_sum_homogCompFamily, ih, hsucc m hm,
          homogCompFamily_succ_inv φ hm, ih]
  refine DFunLike.ext ψ φ⁻¹ fun i ↦ MvPowerSeries.ext fun d ↦ ?_
  have hd := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff d (f i)) (htrunc d.degree)
  rwa [coeff_truncTotalFamily, coeff_truncTotalFamily, ite_eq_left le_rfl,
    ite_eq_left le_rfl] at hd

end InversionRecurrence

/-! ### Section 2 (cont.): Period-step invariant `T(φ)` and `T(φ⁻¹) = T(φ)` -/

section PeriodStep

private lemma eq_homogCompFamily_one_of_forall_ge_two {σ R : Type*} [CommRing R]
    (φ : CoordAuto σ R) (h : ∀ j : ℕ, 2 ≤ j → homogCompFamily j (φ : σ → MvPowerSeries σ R) = 0) :
    (φ : σ → MvPowerSeries σ R) = homogCompFamily 1 (φ : σ → MvPowerSeries σ R) := by
  funext i; apply MvPowerSeries.ext; intro d
  rw [coeff_homogCompFamily]
  rcases Nat.lt_trichotomy d.degree 1 with hd0 | hd1 | hd2
  · have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    subst hdz; rw [ite_eq_right (by simp), coeff_zero_eq_constantCoeff_apply, φ.constantCoeff_apply]
  · rw [ite_eq_left hd1]
  · rw [ite_eq_right (ne_of_gt hd2)]
    have hd0 := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff d (f i)) (h d.degree hd2)
    rwa [coeff_homogCompFamily, ite_eq_left rfl, Pi.zero_apply, coeff_zero] at hd0

/-- The **period-step invariant** `T(φ)` of `φ : CoordAuto σ R`: `0` when `φ` equals its linear
part, and otherwise the greatest positive divisor `m` of `j - 1` across all degrees `j ≥ 2` where
`φ_{[j]} ≠ 0`. -/
noncomputable def periodStep {σ R : Type*} [CommRing R] (φ : CoordAuto σ R) : ℕ := by
  classical
  exact if (φ : σ → MvPowerSeries σ R) = homogCompFamily 1 (φ : σ → MvPowerSeries σ R) then 0
  else sSup {m : ℕ | 0 < m ∧ ∀ j : ℕ, 2 ≤ j →
    homogCompFamily j (φ : σ → MvPowerSeries σ R) ≠ 0 → m ∣ j - 1}

/-- When `φ` differs from its linear part `linearFamily (originJacobian φ)`, `periodStep φ`
equals the supremum of all positive `m` dividing `j - 1` whenever `φ_{[j]} ≠ 0` (`j ≥ 2`). -/
theorem periodStep_eq_sSup_of_ne {σ R : Type*} [CommRing R] [Fintype σ] {φ : CoordAuto σ R}
    (hne : (φ : σ → MvPowerSeries σ R) ≠
      linearFamily (originJacobian (φ : σ → MvPowerSeries σ R))) :
    periodStep φ = sSup {m : ℕ | 0 < m ∧ ∀ j : ℕ, 2 ≤ j →
      homogCompFamily j (φ : σ → MvPowerSeries σ R) ≠ 0 → m ∣ j - 1} := by
  classical
  rw [periodStep, ite_eq_right]
  rwa [homogCompFamily_one_eq_linearFamily]

private lemma periodStepSet_bddAbove_of_ne {σ R : Type*} [CommRing R] {φ : CoordAuto σ R}
    (hne : (φ : σ → MvPowerSeries σ R) ≠ homogCompFamily 1 (φ : σ → MvPowerSeries σ R)) :
    BddAbove {m : ℕ | 0 < m ∧ ∀ j : ℕ, 2 ≤ j →
      homogCompFamily j (φ : σ → MvPowerSeries σ R) ≠ 0 → m ∣ j - 1} := by
  have hex : ∃ j : ℕ, 2 ≤ j ∧ homogCompFamily j (φ : σ → MvPowerSeries σ R) ≠ 0 := by
    by_contra hno; push Not at hno
    exact hne (eq_homogCompFamily_one_of_forall_ge_two φ hno)
  obtain ⟨j₀, hj₀, hnz⟩ := hex
  exact ⟨j₀ - 1, fun m hm ↦ Nat.le_of_dvd (by omega) (hm.2 j₀ hj₀ hnz)⟩

private lemma periodStepSet_nonempty {σ R : Type*} [CommRing R] (φ : CoordAuto σ R) :
    ({m : ℕ | 0 < m ∧ ∀ j : ℕ, 2 ≤ j →
      homogCompFamily j (φ : σ → MvPowerSeries σ R) ≠ 0 → m ∣ j - 1}).Nonempty :=
  ⟨1, Nat.one_pos, fun _ _ _ ↦ one_dvd _⟩

/-- `periodStep φ = 0` if and only if `φ` equals its degree-`1` homogeneous part. -/
theorem periodStep_eq_zero_iff_homogCompFamily {σ R : Type*} [CommRing R] (φ : CoordAuto σ R) :
    periodStep φ = 0 ↔
      (φ : σ → MvPowerSeries σ R) = homogCompFamily 1 (φ : σ → MvPowerSeries σ R) := by
  classical
  rw [periodStep]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · have hmem := Nat.sSup_mem (periodStepSet_nonempty φ) (periodStepSet_bddAbove_of_ne h)
    exact ⟨fun h0 ↦ absurd (h0 ▸ hmem.1) (lt_irrefl 0), fun h1 ↦ absurd h1 h⟩

/-- `periodStep φ = 0` if and only if `φ = linearFamily (originJacobian φ)`. -/
theorem periodStep_eq_zero_iff {σ R : Type*} [CommRing R] [Fintype σ] (φ : CoordAuto σ R) :
    periodStep φ = 0 ↔
      (φ : σ → MvPowerSeries σ R) = linearFamily (originJacobian (φ : σ → MvPowerSeries σ R)) := by
  rw [periodStep_eq_zero_iff_homogCompFamily, homogCompFamily_one_eq_linearFamily]

/-- When `φ` is not equal to `linearFamily (originJacobian φ)`, `periodStep φ > 0`. -/
theorem periodStep_pos_of_ne_linear {σ R : Type*} [CommRing R] [Fintype σ] {φ : CoordAuto σ R}
    (hne : (φ : σ → MvPowerSeries σ R) ≠
      linearFamily (originJacobian (φ : σ → MvPowerSeries σ R))) :
    0 < periodStep φ :=
  Nat.pos_of_ne_zero (fun h ↦ hne ((periodStep_eq_zero_iff φ).mp h))

/-- Every degree `j` where `homogCompFamily j φ ≠ 0` satisfies `periodStep φ ∣ j - 1`. -/
theorem dvd_sub_one_of_homogCompFamily_ne_zero {σ R : Type*} [CommRing R] (φ : CoordAuto σ R)
    {j : ℕ} (hj : homogCompFamily j (φ : σ → MvPowerSeries σ R) ≠ 0) :
    periodStep φ ∣ j - 1 := by
  classical
  rcases Nat.lt_trichotomy j 1 with hj0 | hj1 | hj2
  · have hjz : j = 0 := by omega
    subst hjz; exfalso; apply hj; funext i; rw [homogCompFamily_zero_eq_constFamily,
      constFamily_apply, φ.constantCoeff_apply, map_zero, Pi.zero_apply]
  · subst hj1; simp
  · by_cases hlin : (φ : σ → MvPowerSeries σ R) =
        homogCompFamily 1 (φ : σ → MvPowerSeries σ R)
    · exfalso; apply hj; have hsub := congrArg (homogCompFamily j) hlin
      rwa [homogCompFamily_homogCompFamily, ite_eq_right (by omega : j ≠ 1)] at hsub
    · have hmem := Nat.sSup_mem (periodStepSet_nonempty φ) (periodStepSet_bddAbove_of_ne hlin)
      have hps : periodStep φ = sSup {m : ℕ | 0 < m ∧ ∀ r : ℕ, 2 ≤ r →
          homogCompFamily r (φ : σ → MvPowerSeries σ R) ≠ 0 → m ∣ r - 1} := by
        rw [periodStep, ite_eq_right hlin]
      rw [hps]; exact hmem.2 j hj2 hj

private lemma coeff_X_pow_single_ne {R : Type*} [CommRing R] {m k : ℕ} (hmk : m ≠ k) :
    coeff (Finsupp.single (0 : Fin 1) k) (X 0 ^ m : MvPowerSeries (Fin 1) R) = 0 := by
  rw [coeff_X_pow, ite_eq_right]
  intro h; have hd := congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) h; simp at hd; exact hmk hd.symm

private lemma coeff_X_single_ne {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≠ k) :
    coeff (Finsupp.single (0 : Fin 1) k) (X 0 : MvPowerSeries (Fin 1) R) = 0 := by
  simpa using coeff_X_pow_single_ne (R := R) hk

private lemma homogCompFamily_ne_zero_of_coeff_ne_zero {σ τ R : Type*} [CommRing R]
    {f : σ → MvPowerSeries τ R} {i : σ} {d : τ →₀ ℕ} {j : ℕ} (hd : d.degree = j)
    (hc : coeff d (f i) ≠ 0) : homogCompFamily j f ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun u : σ → MvPowerSeries τ R ↦ coeff d (u i)) h
  rw [coeff_homogCompFamily, ite_eq_left hd, Pi.zero_apply, coeff_zero] at h0
  exact hc h0

private lemma isFormalCoordAuto_finOne {R : Type*} [CommRing R]
    {f : Fin 1 → MvPowerSeries (Fin 1) R} (hc : constantCoeff (f 0) = 0)
    (h1 : coeff (Finsupp.single 0 1) (f 0) = 1) : IsFormalCoordAuto f := by
  refine isFormalCoordAuto_iff_isUnit_det.mpr ⟨fun i ↦ ?_, ?_⟩
  · have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hc
  · have hJ : originJacobian f = 1 := by
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _; have hj : j = 0 := Subsingleton.elim _ _
      subst hi; subst hj
      rw [originJacobian_eq_coeff_single, h1, Matrix.one_apply_eq]
    rw [hJ, Matrix.det_one]; exact isUnit_one

/-- Quadratic shear witness: `X + X²` defines a `CoordAuto (Fin 1) R` over any nontrivial
commutative ring `R`, and any `φ` with `φ = (fun _ ↦ X 0 + X 0 ^ 2)` has `periodStep φ = 1`. -/
theorem periodStep_shearQuad_finOne {R : Type*} [CommRing R] [Nontrivial R] :
    (∃ φ : CoordAuto (Fin 1) R,
        (φ : Fin 1 → MvPowerSeries (Fin 1) R) = fun _ ↦ X 0 + X 0 ^ 2) ∧
      ∀ φ : CoordAuto (Fin 1) R,
        (φ : Fin 1 → MvPowerSeries (Fin 1) R) = (fun _ ↦ X 0 + X 0 ^ 2) → periodStep φ = 1 := by
  refine ⟨⟨⟨fun _ ↦ X 0 + X 0 ^ 2, isFormalCoordAuto_finOne (by simp)
    (by rw [map_add, coeff_index_single_self_X, coeff_X_pow_single_ne (by decide), add_zero])⟩,
    rfl⟩, fun φ hφ ↦ ?_⟩
  have hc2 : coeff (Finsupp.single (0 : Fin 1) 2)
      ((φ : Fin 1 → MvPowerSeries (Fin 1) R) 0) ≠ 0 := by
    rw [hφ, map_add, coeff_X_single_ne (by decide), zero_add, coeff_X_pow, ite_eq_left rfl]
    exact one_ne_zero
  exact Nat.dvd_one.mp (by
    simpa using dvd_sub_one_of_homogCompFamily_ne_zero φ
      (homogCompFamily_ne_zero_of_coeff_ne_zero
        (by simp : (Finsupp.single (0 : Fin 1) 2).degree = 2) hc2))

/-- Odd quintic witness: `X + X³ + X⁵` defines a `CoordAuto (Fin 1) R` over any nontrivial
commutative ring `R`, and any `φ` with `φ = (fun _ ↦ X 0 + X 0 ^ 3 + X 0 ^ 5)` has
`periodStep φ = 2`. -/
theorem periodStep_oddQuintic_finOne {R : Type*} [CommRing R] [Nontrivial R] :
    (∃ φ : CoordAuto (Fin 1) R,
        (φ : Fin 1 → MvPowerSeries (Fin 1) R) = fun _ ↦ X 0 + X 0 ^ 3 + X 0 ^ 5) ∧
      ∀ φ : CoordAuto (Fin 1) R,
        (φ : Fin 1 → MvPowerSeries (Fin 1) R) = (fun _ ↦ X 0 + X 0 ^ 3 + X 0 ^ 5) →
          periodStep φ = 2 := by
  classical
  refine ⟨⟨⟨fun _ ↦ X 0 + X 0 ^ 3 + X 0 ^ 5, isFormalCoordAuto_finOne (by simp) (by
    rw [map_add, map_add, coeff_index_single_self_X, coeff_X_pow_single_ne (by decide),
      coeff_X_pow_single_ne (by decide), add_zero, add_zero])⟩, rfl⟩, fun φ hφ ↦ ?_⟩
  have hc3 : coeff (Finsupp.single (0 : Fin 1) 3)
      ((φ : Fin 1 → MvPowerSeries (Fin 1) R) 0) ≠ 0 := by
    rw [hφ, map_add, map_add, coeff_X_single_ne (by decide), zero_add, coeff_X_pow,
      ite_eq_left rfl, coeff_X_pow_single_ne (by decide), add_zero]
    exact one_ne_zero
  have hne3 := homogCompFamily_ne_zero_of_coeff_ne_zero
    (by simp : (Finsupp.single (0 : Fin 1) 3).degree = 3) hc3
  have hdvd2 : periodStep φ ∣ 2 := by
    simpa using dvd_sub_one_of_homogCompFamily_ne_zero φ hne3
  have hneLin : (φ : Fin 1 → MvPowerSeries (Fin 1) R) ≠
      homogCompFamily 1 (φ : Fin 1 → MvPowerSeries (Fin 1) R) := fun h ↦ by
    apply hne3
    have hsub := congrArg (homogCompFamily 3) h
    rwa [homogCompFamily_homogCompFamily, ite_eq_right (by decide : (3 : ℕ) ≠ 1)] at hsub
  have h2mem : 2 ∈ {m : ℕ | 0 < m ∧ ∀ j : ℕ, 2 ≤ j →
      homogCompFamily j (φ : Fin 1 → MvPowerSeries (Fin 1) R) ≠ 0 → m ∣ j - 1} := by
    refine ⟨by decide, fun j hj hnz ↦ ?_⟩
    have hex : ∃ d : Fin 1 →₀ ℕ, d.degree = j ∧ coeff d (φ 0) ≠ 0 := by
      by_contra hno; push Not at hno
      exact hnz (funext fun i ↦ by
        have hi : i = 0 := Subsingleton.elim _ _; subst hi
        exact MvPowerSeries.ext fun d ↦ by
          rw [coeff_homogCompFamily, Pi.zero_apply, coeff_zero]; split_ifs with hd
          · exact hno d hd
          · rfl)
    obtain ⟨d, hdeg, hcd⟩ := hex
    change coeff d ((φ : Fin 1 → MvPowerSeries (Fin 1) R) 0) ≠ 0 at hcd
    rw [hφ, map_add, map_add, coeff_X, coeff_X_pow, coeff_X_pow] at hcd
    by_cases h1 : d = Finsupp.single 0 1
    · subst h1; simp at hdeg; omega
    · by_cases h3 : d = Finsupp.single 0 3
      · subst h3; simp only [Finsupp.degree_single] at hdeg; rw [← hdeg]
      · by_cases h5 : d = Finsupp.single 0 5
        · subst h5; simp only [Finsupp.degree_single] at hdeg; rw [← hdeg]; decide
        · simp [h1, h3, h5] at hcd
  rw [periodStep, ite_eq_right hneLin]
  exact Nat.le_antisymm (Nat.le_of_dvd (by decide)
    (by rwa [periodStep, ite_eq_right hneLin] at hdvd2))
    (le_csSup (periodStepSet_bddAbove_of_ne hneLin) h2mem)

private def HasStepDeg {σ R : Type*} [Semiring R] (m : ℕ) (g : MvPowerSeries σ R) : Prop :=
  ∀ d : σ →₀ ℕ, coeff d g ≠ 0 → ∃ c : ℕ, d.degree = m * c + 1

private lemma hasStepDeg_iff_homog {σ τ R : Type*} [CommRing R] (m : ℕ)
    (f : σ → MvPowerSeries τ R) :
    (∀ i, HasStepDeg m (f i)) ↔
      (∀ i, constantCoeff (f i) = 0) ∧
        ∀ j : ℕ, 2 ≤ j → homogCompFamily j f ≠ 0 → m ∣ j - 1 := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j hj hnz ↦ ?_⟩
    · by_contra hnz; obtain ⟨c, hc⟩ := h i 0 (by rwa [coeff_zero_eq_constantCoeff_apply])
      simp at hc
    · have hex : ∃ i d, d.degree = j ∧ coeff d (f i) ≠ 0 := by
        by_contra hno; push Not at hno
        apply hnz; funext i; apply MvPowerSeries.ext; intro d
        rw [coeff_homogCompFamily, Pi.zero_apply, coeff_zero]
        split_ifs with hd
        · exact hno i d hd
        · rfl
      obtain ⟨i, d, rfl, hcd⟩ := hex; obtain ⟨c, hc⟩ := h i d hcd; exact ⟨c, by omega⟩
  · rintro ⟨hf₀, hdvd⟩ i d hcd
    have hd0 : d ≠ 0 := fun hz ↦ by
      subst hz; rw [coeff_zero_eq_constantCoeff_apply] at hcd; exact hcd (hf₀ i)
    have hdeg1 : 1 ≤ d.degree := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦
      hd0 ((Finsupp.degree_eq_zero_iff d).mp h))
    rcases eq_or_lt_of_le hdeg1 with hd1 | hd2
    · exact ⟨0, by simp [← hd1]⟩
    · obtain ⟨c, hc⟩ := hdvd d.degree hd2 (homogCompFamily_ne_zero_of_coeff_ne_zero rfl hcd)
      exact ⟨c, by omega⟩

private lemma coeff_mul_step_mod {σ R : Type*} [CommSemiring R] {m r₁ r₂ : ℕ}
    {g h : MvPowerSeries σ R}
    (hg : ∀ d : σ →₀ ℕ, coeff d g ≠ 0 → ∃ c : ℕ, d.degree = m * c + r₁)
    (hh : ∀ d : σ →₀ ℕ, coeff d h ≠ 0 → ∃ c : ℕ, d.degree = m * c + r₂)
    {d : σ →₀ ℕ} (hd : coeff d (g * h) ≠ 0) : ∃ c : ℕ, d.degree = m * c + (r₁ + r₂) := by
  classical
  rw [coeff_mul] at hd
  obtain ⟨pq, hpq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  obtain ⟨c₁, hc₁⟩ := hg pq.1 (left_ne_zero_of_mul hne)
  obtain ⟨c₂, hc₂⟩ := hh pq.2 (right_ne_zero_of_mul hne)
  have hsum := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hpq)
  rw [map_add, hc₁, hc₂] at hsum; exact ⟨c₁ + c₂, by rw [← hsum]; ring⟩

private lemma coeff_pow_hasStepDeg {σ R : Type*} [CommSemiring R] {m : ℕ}
    {g : MvPowerSeries σ R} (hg : HasStepDeg m g) (k : ℕ) :
    ∀ d : σ →₀ ℕ, coeff d (g ^ k) ≠ 0 → ∃ c : ℕ, d.degree = m * c + k := by
  classical
  induction k with
  | zero =>
    intro d hd; rw [pow_zero] at hd
    by_cases hd0 : d = 0
    · subst hd0; exact ⟨0, by simp⟩
    · rw [coeff_one, ite_eq_right hd0] at hd; exact absurd rfl hd
  | succ k ih => intro d hd; rw [pow_succ] at hd; exact coeff_mul_step_mod ih hg hd

private lemma coeff_prod_pow_hasStepDeg {σ τ R : Type*} [CommRing R] {m : ℕ}
    {ψ : τ → MvPowerSeries σ R} (hψ : ∀ j, HasStepDeg m (ψ j)) (e : τ →₀ ℕ) :
    ∀ d : σ →₀ ℕ, coeff d (e.prod fun j k ↦ ψ j ^ k) ≠ 0 →
      ∃ c : ℕ, d.degree = m * c + e.degree := by
  classical
  induction e using Finsupp.induction with
  | zero =>
    intro d hd; rw [Finsupp.prod_zero_index] at hd; rw [map_zero]
    by_cases hd0 : d = 0
    · subst hd0; exact ⟨0, by simp⟩
    · rw [coeff_one, ite_eq_right hd0] at hd; exact absurd rfl hd
  | single_add j k f _ _ ih =>
    intro d hd
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun j k ↦ ψ j ^ k) (pow_zero _)] at hd
    rw [map_add, Finsupp.degree_single]
    exact coeff_mul_step_mod (coeff_pow_hasStepDeg (hψ j) k) ih hd

private lemma substComp_hasStepDeg {σ τ υ R : Type*} [CommRing R] [Finite τ] {m : ℕ}
    {φ : σ → MvPowerSeries τ R} {ψ : τ → MvPowerSeries υ R}
    (hφ : ∀ i, HasStepDeg m (φ i)) (hψ : ∀ j, HasStepDeg m (ψ j)) (i : σ) :
    HasStepDeg m (substComp φ ψ i) := by
  intro d hd
  have hψ₀ : ∀ j, constantCoeff (ψ j) = 0 := fun j ↦ by
    by_contra hnz; obtain ⟨c, hc⟩ := hψ j 0 (by rwa [coeff_zero_eq_constantCoeff_apply])
    simp at hc
  rw [substComp_apply, coeff_subst (hasSubst_of_constantCoeff_zero hψ₀)] at hd
  have hex : ∃ e : τ →₀ ℕ, coeff e (φ i) • coeff d (e.prod fun j k ↦ ψ j ^ k) ≠ 0 := by
    by_contra hno; push Not at hno
    have h0 : (fun e : τ →₀ ℕ ↦ coeff e (φ i) • coeff d (e.prod fun j k ↦ ψ j ^ k)) =
        fun _ ↦ 0 := funext hno
    rw [h0, finsum_zero] at hd; exact hd rfl
  obtain ⟨e, he⟩ := hex
  obtain ⟨a, ha⟩ := hφ i e (fun hz ↦ he (by simp [hz]))
  obtain ⟨b, hb⟩ := coeff_prod_pow_hasStepDeg hψ e d (fun hz ↦ he (by simp [hz]))
  exact ⟨a + b, by rw [hb, ha]; ring⟩

private lemma linearFamily_hasStepDeg {σ τ R : Type*} [CommRing R] [Fintype τ] (m : ℕ)
    (A : Matrix σ τ R) (i : σ) : HasStepDeg m (linearFamily A i) := by
  classical
  intro d hd; rw [linearFamily_apply, map_sum] at hd
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [coeff_C_mul, coeff_X] at hj
  by_cases hdj : d = Finsupp.single j 1
  · subst hdj; exact ⟨0, by simp⟩
  · simp [hdj] at hj

private lemma inv_hasStepDeg_of_hasStepDeg {σ R : Type*} [CommRing R] [Finite σ] {m : ℕ}
    (φ : CoordAuto σ R) (hφ : ∀ i, HasStepDeg m (φ i)) (i : σ) :
    HasStepDeg m ((φ⁻¹ : CoordAuto σ R) i) := by
  classical
  cases nonempty_fintype σ
  have hhom : ∀ j : ℕ, 2 ≤ j →
      homogCompFamily j ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) ≠ 0 → m ∣ j - 1 := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj hnz
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hk : 1 ≤ k := by omega
      have htrunc : ∀ s : σ, HasStepDeg m
          (truncTotalFamily k ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) s) := by
        refine (hasStepDeg_iff_homog m _).mpr ⟨fun s ↦ by
          rw [constantCoeff_truncTotalFamily, CoordAuto.constantCoeff_inv], fun r hr hnzr ↦ ?_⟩
        by_cases hrk : k < r
        · exact absurd (homogCompFamily_truncTotalFamily_of_lt hrk _) hnzr
        · rw [homogCompFamily_truncTotalFamily_of_le (by omega : r ≤ k)] at hnzr
          exact ih r (by omega) hr hnzr
      have hcomp := substComp_hasStepDeg hφ htrunc
      have hneg : ∀ s, HasStepDeg m
          ((-homogCompFamily (k + 1) (substComp (φ : σ → MvPowerSeries σ R)
            (truncTotalFamily k ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R)))) s) := by
        intro s d hd; rw [Pi.neg_apply, map_neg, neg_ne_zero, coeff_homogCompFamily] at hd
        split_ifs at hd with hdeg
        · exact hcomp s d hd
        · exact absurd rfl hd
      have hinv := substComp_hasStepDeg (linearFamily_hasStepDeg m (jacobianHom φ)⁻¹.val) hneg
      rw [← homogCompFamily_succ_inv φ hk] at hinv
      exact ((hasStepDeg_iff_homog m _).mp hinv).2 (k + 1) hj
        (by rwa [homogCompFamily_homogCompFamily, ite_eq_left rfl])
  exact ((hasStepDeg_iff_homog m _).mpr ⟨CoordAuto.constantCoeff_inv φ, hhom⟩) i

/-- **Invariance of the period-step under inversion**: `T(φ⁻¹) = T(φ)` for every
`φ : CoordAuto σ R`. -/
theorem periodStep_inv {σ R : Type*} [CommRing R] [Finite σ] (φ : CoordAuto σ R) :
    periodStep φ⁻¹ = periodStep φ := by
  classical
  cases nonempty_fintype σ
  have hlin_iff : (φ : σ → MvPowerSeries σ R) =
        linearFamily (originJacobian (φ : σ → MvPowerSeries σ R)) ↔
      ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
        linearFamily (originJacobian ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R)) := by
    have heq_iff : ∀ ψ : CoordAuto σ R, (ψ : σ → MvPowerSeries σ R) =
          linearFamily (originJacobian (ψ : σ → MvPowerSeries σ R)) ↔
          ψ = linearSection (jacobianHom ψ) := fun ψ ↦
      ⟨fun h ↦ DFunLike.ext _ _ fun i ↦ by
          rw [linearSection_apply, jacobianHom_apply]; exact congrFun h i,
        fun h ↦ by conv_lhs => rw [h, linearSection_apply, jacobianHom_apply]⟩
    rw [heq_iff φ, heq_iff φ⁻¹]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congrArg Inv.inv h
      rwa [← map_inv (linearSection (σ := σ) (R := R)),
        ← map_inv (jacobianHom (σ := σ) (R := R))] at h1
    · have h1 := congrArg Inv.inv h
      rwa [inv_inv, ← map_inv (linearSection (σ := σ) (R := R)),
        ← map_inv (jacobianHom (σ := σ) (R := R)), inv_inv] at h1
  by_cases hlin : (φ : σ → MvPowerSeries σ R) =
      linearFamily (originJacobian (φ : σ → MvPowerSeries σ R))
  · rw [(periodStep_eq_zero_iff φ).mpr hlin, (periodStep_eq_zero_iff φ⁻¹).mpr (hlin_iff.mp hlin)]
  · have hlin' : ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) ≠
        linearFamily (originJacobian ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R)) :=
      fun h ↦ hlin (hlin_iff.mpr h)
    rw [periodStep_eq_sSup_of_ne hlin', periodStep_eq_sSup_of_ne hlin]
    congr 1; ext m
    refine ⟨fun ⟨hm, hdvd⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, hdvd⟩ ↦ ⟨hm, ?_⟩⟩
    · have h2 := inv_hasStepDeg_of_hasStepDeg φ⁻¹
        ((hasStepDeg_iff_homog m _).mpr ⟨CoordAuto.constantCoeff_inv φ, hdvd⟩)
      rw [inv_inv] at h2; exact ((hasStepDeg_iff_homog m _).mp h2).2
    · exact ((hasStepDeg_iff_homog m _).mp (inv_hasStepDeg_of_hasStepDeg φ
        ((hasStepDeg_iff_homog m _).mpr ⟨φ.constantCoeff_apply, hdvd⟩))).2

end PeriodStep

/-! ### Section 2 (cont.): Quadratic inverse example (`line 148`) -/

section QuadInvExample

/-- The one-variable quadratic automorphism `X 0 + a * X 0 ^ 2` in `CoordAuto (Fin 1) R`. -/
noncomputable def quadInvAuto {R : Type*} [CommRing R] (a : R) : CoordAuto (Fin 1) R :=
  ⟨fun _ ↦ X 0 + C a * X 0 ^ 2, isFormalCoordAuto_finOne (by simp)
    (by rw [map_add, coeff_index_single_self_X, coeff_C_mul,
      coeff_X_pow_single_ne (by decide), mul_zero, add_zero])⟩

@[simp, grind =] theorem quadInvAuto_apply {R : Type*} [CommRing R] (a : R) (i : Fin 1) :
    (quadInvAuto a : Fin 1 → MvPowerSeries (Fin 1) R) i = X 0 + C a * X 0 ^ 2 := by
  rfl

private lemma quadInvAuto_inv_rel {R : Type*} [CommRing R] (a : R) :
    ((quadInvAuto a)⁻¹ : CoordAuto (Fin 1) R) 0 +
        C a * ((quadInvAuto a)⁻¹ : CoordAuto (Fin 1) R) 0 ^ 2 = X 0 := by
  have hcomp := congrFun (CoordAuto.substComp_coe_inv_right (quadInvAuto a)) 0
  rw [substComp_apply, quadInvAuto_apply] at hcomp
  have hs := hasSubst_of_constantCoeff_zero ((quadInvAuto a)⁻¹.constantCoeff_apply)
  change subst (⇑(quadInvAuto a)⁻¹) (X 0 + C a * X 0 ^ 2) = X 0 at hcomp
  rwa [subst_add hs, subst_X hs, subst_mul hs, subst_C, subst_pow hs, subst_X hs] at hcomp

/-- Algebraic square-root equation `(1 + 2a g)² = 1 + 4ax` satisfied by
`g = (quadInvAuto a)⁻¹ 0` over any commutative ring `R`, corresponding to
`φ⁻¹ = (√(4ax + 1) - 1) / (2a)`. -/
theorem quadInvAuto_inv_sq_eq {R : Type*} [CommRing R] (a : R) :
    (1 + C (2 * a) * ((quadInvAuto a)⁻¹ : CoordAuto (Fin 1) R) 0) ^ 2 =
      1 + C (4 * a) * X 0 := by
  have hrel := quadInvAuto_inv_rel a
  have h2 : C (2 * a : R) = (2 : MvPowerSeries (Fin 1) R) * C a := by
    rw [map_mul, map_ofNat]
  have h4 : C (4 * a : R) = (4 : MvPowerSeries (Fin 1) R) * C a := by
    rw [map_mul, map_ofNat]
  rw [h2, h4, ← hrel]
  ring

/-- Catalan-type coefficient recurrence for `(quadInvAuto a)⁻¹` over any commutative ring `R`,
avoiding characteristic-`2` or `a ≠ 0` divisions. -/
theorem coeff_inv_quadInvAuto_recurrence {R : Type*} [CommRing R] (a : R) :
    let g : MvPowerSeries (Fin 1) R := ((quadInvAuto a)⁻¹ : CoordAuto (Fin 1) R) 0
    coeff (Finsupp.single 0 1) g = 1 ∧
      ∀ n : ℕ, 1 ≤ n →
        coeff (Finsupp.single 0 (n + 1)) g =
          -a * ∑ i ∈ Finset.Icc 1 n,
            coeff (Finsupp.single 0 i) g * coeff (Finsupp.single 0 (n + 1 - i)) g := by
  intro g
  set c : ℕ → R := fun k ↦ coeff (Finsupp.single 0 k) g
  have hg₀ : constantCoeff g = 0 := (quadInvAuto a)⁻¹.constantCoeff_apply 0
  have hc0 : c 0 = 0 := by
    dsimp [c]; rw [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hg₀]
  have hrel : g + C a * g ^ 2 = X 0 := quadInvAuto_inv_rel a
  have hc_sq : ∀ m : ℕ, coeff (Finsupp.single 0 m) (g ^ 2) =
      ∑ i ∈ Finset.range (m + 1), c i * c (m - i) := fun m ↦ by
    classical
    rw [sq, coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    change ∑ x ∈ Finset.antidiagonal m, c x.1 * c x.2 = _
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ c i * c j) m
  have hc1 : c 1 = 1 := by
    have h1 := congrArg (coeff (Finsupp.single 0 1)) hrel
    rw [map_add, coeff_C_mul, hc_sq 1, Finset.sum_range_succ, Finset.sum_range_one, hc0,
      zero_mul, mul_zero, add_zero, mul_zero, add_zero, coeff_index_single_self_X] at h1
    exact h1
  refine ⟨hc1, fun n hn ↦ ?_⟩
  have hn1 := congrArg (coeff (Finsupp.single 0 (n + 1))) hrel
  rw [map_add, coeff_C_mul, hc_sq (n + 1), coeff_X_single_ne (by omega)] at hn1
  have hsum : ∑ i ∈ Finset.range (n + 1 + 1), c i * c (n + 1 - i) =
      ∑ i ∈ Finset.Icc 1 n, c i * c (n + 1 - i) := by
    rw [Finset.sum_range_succ, Nat.sub_self, hc0, mul_zero, add_zero, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1), hc0, zero_mul, zero_add]
    change ∑ k ∈ Finset.Ico 1 (Order.succ n), c k * c (n + 1 - k) = _
    rw [Finset.Ico_succ_right_eq_Icc]
  rw [hsum] at hn1
  have hneg := eq_neg_of_add_eq_zero_left hn1
  rwa [neg_mul_eq_neg_mul] at hneg

/-- Explicit Catalan coefficients of `(X 0 + a * X 0 ^ 2)⁻¹` at degrees `1..6` over any commutative
ring `R`. -/
theorem coeff_inv_quadInvAuto_deg_one_to_six {R : Type*} [CommRing R] (a : R) :
    let g : MvPowerSeries (Fin 1) R := ((quadInvAuto a)⁻¹ : CoordAuto (Fin 1) R) 0
    coeff (Finsupp.single 0 1) g = 1 ∧
      coeff (Finsupp.single 0 2) g = -a ∧
      coeff (Finsupp.single 0 3) g = 2 * a ^ 2 ∧
      coeff (Finsupp.single 0 4) g = -5 * a ^ 3 ∧
      coeff (Finsupp.single 0 5) g = 14 * a ^ 4 ∧
      coeff (Finsupp.single 0 6) g = -42 * a ^ 5 := by
  intro g
  obtain ⟨hc1, hrec⟩ := coeff_inv_quadInvAuto_recurrence a
  change coeff (Finsupp.single 0 1) g = 1 at hc1
  have hc2 : coeff (Finsupp.single 0 2) g = -a := by
    have h := hrec 1 (by decide)
    simp only [Finset.Icc_self, Finset.sum_singleton] at h; rw [h, hc1]; ring
  have hc3 : coeff (Finsupp.single 0 3) g = 2 * a ^ 2 := by
    have h := hrec 2 (by decide)
    simp only [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton] at h; rw [h, hc1, hc2]; ring
  have hc4 : coeff (Finsupp.single 0 4) g = -5 * a ^ 3 := by
    have h := hrec 3 (by decide)
    simp only [Finset.sum_Icc_succ_top (by decide : 1 ≤ 3), Finset.sum_Icc_succ_top
      (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton] at h
    rw [h, hc1, hc2, hc3]; ring
  have hc5 : coeff (Finsupp.single 0 5) g = 14 * a ^ 4 := by
    have h := hrec 4 (by decide)
    simp only [Finset.sum_Icc_succ_top (by decide : 1 ≤ 4), Finset.sum_Icc_succ_top
      (by decide : 1 ≤ 3), Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton] at h
    rw [h, hc1, hc2, hc3, hc4]; ring
  have hc6 : coeff (Finsupp.single 0 6) g = -42 * a ^ 5 := by
    have h := hrec 5 (by decide)
    simp only [Finset.sum_Icc_succ_top (by decide : 1 ≤ 5), Finset.sum_Icc_succ_top
      (by decide : 1 ≤ 4), Finset.sum_Icc_succ_top (by decide : 1 ≤ 3), Finset.sum_Icc_succ_top
      (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton] at h
    rw [h, hc1, hc2, hc3, hc4, hc5]; ring
  exact ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩

end QuadInvExample

/-! ### Section 2 (cont.): Universal structure polynomials `P_k, I_k ∈ ℤ[...]` (`lines 151–158`) -/

section UniversalStructurePolynomials

/-- Monomial index type `(i, d)` with `2 ≤ |d| ≤ k` parameterizing the higher-order jet space
`⨁_{j=2}^k (R[X_σ]_j)^σ`. -/
abbrev HigherJetIdx (σ : Type*) (k : ℕ) : Type _ :=
  {p : σ × (σ →₀ ℕ) // 2 ≤ p.2.degree ∧ p.2.degree ≤ k}

private lemma finite_higherJetIdx (σ : Type*) [Finite σ] (k : ℕ) :
    Finite (HigherJetIdx σ k) := by
  have hsub : {d : σ →₀ ℕ | 2 ≤ d.degree ∧ d.degree ≤ k} ⊆ {d : σ →₀ ℕ | d.degree ≤ k} :=
    fun _ h ↦ h.2
  have _ : Finite {d : σ →₀ ℕ // 2 ≤ d.degree ∧ d.degree ≤ k} :=
    ((Finsupp.finite_of_degree_le k (σ := σ)).subset hsub).to_subtype
  exact Finite.of_equiv (σ × {d : σ →₀ ℕ // 2 ≤ d.degree ∧ d.degree ≤ k})
    { toFun := fun q ↦ ⟨(q.1, q.2.1), q.2.2⟩
      invFun := fun p ↦ (p.1.1, ⟨p.1.2, p.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Universal `K_1(σ, R)` automorphism `X + ∑_{p} v_p X^{d_p}` associated to a coordinate
assignment `v : HigherJetIdx σ k → R`. -/
noncomputable def univJetAuto {σ R : Type*} [CommRing R] [Finite σ] (k : ℕ)
    (v : HigherJetIdx σ k → R) : CoordAuto σ R := by
  classical
  have _ : Finite (HigherJetIdx σ k) := finite_higherJetIdx σ k
  let _ : Fintype (HigherJetIdx σ k) := Fintype.ofFinite _
  let _ : Fintype σ := Fintype.ofFinite σ
  let f : σ → MvPowerSeries σ R := fun i ↦
    X i + ∑ p : HigherJetIdx σ k, if p.1.1 = i then monomial p.1.2 (v p) else 0
  have hf₀ : ∀ i, constantCoeff (f i) = 0 := fun i ↦ by
    rw [map_add, constantCoeff_X, zero_add, map_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    split_ifs with hp
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, ite_eq_right]
      intro h; have hd := p.2.1; rw [← h] at hd; simp at hd
    · exact map_zero _
  have hJ : originJacobian f = 1 := by
    ext i j
    rw [originJacobian_eq_coeff_single, map_add, map_sum, Finset.sum_eq_zero]
    · rw [add_zero, ← originJacobian_eq_coeff_single, originJacobian_X]
    · intro p _
      split_ifs with hp
      · rw [coeff_monomial, ite_eq_right]; intro h; have hd := p.2.1
        rw [← h] at hd; simp at hd
      · exact map_zero _
  exact ⟨f, isFormalCoordAuto_iff_isUnit_det.mpr
    ⟨hf₀, by rw [hJ, Matrix.det_one]; exact isUnit_one⟩⟩

/-- Coefficient extraction for `univJetAuto`. -/
theorem coeff_univJetAuto {σ R : Type*} [CommRing R] [Finite σ] (k : ℕ)
    (v : HigherJetIdx σ k → R) (i : σ) (d : σ →₀ ℕ) :
    coeff d ((univJetAuto k v : CoordAuto σ R) i) =
      coeff d (X i : MvPowerSeries σ R) +
        if h : 2 ≤ d.degree ∧ d.degree ≤ k then v ⟨(i, d), h⟩ else 0 := by
  classical
  have _ : Finite (HigherJetIdx σ k) := finite_higherJetIdx σ k
  let _ : Fintype (HigherJetIdx σ k) := Fintype.ofFinite _
  rw [univJetAuto]
  change coeff d (X i + ∑ p : HigherJetIdx σ k,
    if p.1.1 = i then monomial p.1.2 (v p) else 0) = _
  rw [map_add, map_sum]; congr 1
  by_cases hd : 2 ≤ d.degree ∧ d.degree ≤ k
  · rw [dite_eq_left hd, Finset.sum_eq_single ⟨(i, d), hd⟩]
    · rw [ite_eq_left rfl, coeff_monomial, ite_eq_left rfl]
    · intro p _ hp; split_ifs with hpi
      · rw [coeff_monomial, ite_eq_right]; intro hpd; apply hp
        exact Subtype.ext (Prod.ext hpi hpd.symm)
      · exact map_zero _
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hd, Finset.sum_eq_zero]; intro p _
    split_ifs with hpi
    · rw [coeff_monomial, ite_eq_right]; intro h; apply hd; rw [h]; exact p.2
    · exact map_zero _

/-- Every universal jet automorphism lies in `congruenceSubgroup σ R 1`. -/
theorem univJetAuto_mem_congruenceSubgroup_one {σ R : Type*} [CommRing R] [Finite σ]
    (k : ℕ) (v : HigherJetIdx σ k → R) :
    univJetAuto k v ∈ congruenceSubgroup σ R 1 := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  rw [congruenceSubgroup_one, mem_ker_jacobianHom_iff]
  ext i j
  rw [originJacobian_eq_coeff_single, coeff_univJetAuto,
    dite_eq_right (fun h ↦ by have := h.1; simp at this), add_zero,
    ← originJacobian_eq_coeff_single, originJacobian_X]

/-- Base-change equivariance for `univJetAuto`. -/
theorem baseChangeHom_univJetAuto {σ R S : Type*} [CommRing R] [CommRing S] [Finite σ]
    (α : R →+* S) (k : ℕ) (v : HigherJetIdx σ k → R) :
    baseChangeHom α (univJetAuto k v) = univJetAuto k (α ∘ v) := by
  refine DFunLike.ext _ _ fun i ↦ MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_baseChangeHom, coeff_univJetAuto, coeff_univJetAuto, map_add]; congr 1
  · classical rw [coeff_X, coeff_X]; split_ifs <;> simp
  · split_ifs with h
    · rfl
    · exact map_zero _

/-- Universal structure polynomial `P_k ∈ ℤ[x, y]^s` governing multiplication in `G_{k, 1}`. -/
noncomputable def univCompPoly (σ : Type*) [Finite σ] (k : ℕ) :
    HigherJetIdx σ k → MvPolynomial (HigherJetIdx σ k ⊕ HigherJetIdx σ k) ℤ :=
  fun p ↦ coeff p.1.2 (((univJetAuto k (fun q ↦ MvPolynomial.X (Sum.inl q)) *
    univJetAuto k (fun q ↦ MvPolynomial.X (Sum.inr q)) :
      CoordAuto σ (MvPolynomial (HigherJetIdx σ k ⊕ HigherJetIdx σ k) ℤ)) :
    σ → MvPowerSeries σ _) p.1.1)

/-- Universal inverse polynomial `I_k ∈ ℤ[x]^s` governing inversion in `G_{k, 1}`. -/
noncomputable def univInvPoly (σ : Type*) [Finite σ] (k : ℕ) :
    HigherJetIdx σ k → MvPolynomial (HigherJetIdx σ k) ℤ :=
  fun p ↦ coeff p.1.2 ((((univJetAuto k (MvPolynomial.X : HigherJetIdx σ k →
    MvPolynomial (HigherJetIdx σ k) ℤ))⁻¹ :
      CoordAuto σ (MvPolynomial (HigherJetIdx σ k) ℤ)) : σ → MvPowerSeries σ _) p.1.1)

/-- Base-change specialization of `univCompPoly` to any commutative ring `R`. -/
theorem eval₂_univCompPoly_eq_coeff_mul {σ R : Type*} [CommRing R] [Finite σ] (k : ℕ)
    (x y : HigherJetIdx σ k → R) (p : HigherJetIdx σ k) :
    MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim x y) (univCompPoly σ k p) =
      coeff p.1.2 (((univJetAuto k x * univJetAuto k y : CoordAuto σ R) :
        σ → MvPowerSeries σ R) p.1.1) := by
  let α := MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x y)
  have h1 : baseChangeHom α (univJetAuto k (fun q ↦ MvPolynomial.X (Sum.inl q))) =
      univJetAuto k x := by rw [baseChangeHom_univJetAuto]; congr 1; funext q; simp [α]
  have h2 : baseChangeHom α (univJetAuto k (fun q ↦ MvPolynomial.X (Sum.inr q))) =
      univJetAuto k y := by rw [baseChangeHom_univJetAuto]; congr 1; funext q; simp [α]
  change α (univCompPoly σ k p) = _
  rw [univCompPoly, ← coeff_baseChangeHom α, map_mul, h1, h2]

/-- Base-change specialization of `univInvPoly` to any commutative ring `R`. -/
theorem eval₂_univInvPoly_eq_coeff_inv {σ R : Type*} [CommRing R] [Finite σ] (k : ℕ)
    (x : HigherJetIdx σ k → R) (p : HigherJetIdx σ k) :
    MvPolynomial.eval₂ (Int.castRingHom R) x (univInvPoly σ k p) =
      coeff p.1.2 ((((univJetAuto k x)⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) p.1.1) := by
  let α := MvPolynomial.eval₂Hom (Int.castRingHom R) x
  have h1 : baseChangeHom α (univJetAuto k (MvPolynomial.X : HigherJetIdx σ k →
      MvPolynomial (HigherJetIdx σ k) ℤ)) = univJetAuto k x := by
    rw [baseChangeHom_univJetAuto]; congr 1; funext q; simp [α]
  change α (univInvPoly σ k p) = _
  rw [univInvPoly, ← coeff_baseChangeHom α, map_inv, h1]

private lemma jetMk_eq_univJetAuto_of_mem_congruenceSubgroup_one {σ R : Type*} [CommRing R]
    [Finite σ] {k : ℕ} (_hk : 1 ≤ k) {φ : CoordAuto σ R} (hφ : φ ∈ congruenceSubgroup σ R 1) :
    jetMk σ R k φ =
      jetMk σ R k (univJetAuto k fun p : HigherJetIdx σ k ↦
        coeff p.1.2 ((φ : σ → MvPowerSeries σ R) p.1.1)) := by
  rw [jetMk_eq_iff]; funext i; apply MvPowerSeries.ext; intro d
  rw [coeff_truncTotalFamily, coeff_truncTotalFamily]
  split_ifs with hd
  · rw [coeff_univJetAuto]
    rcases Nat.lt_trichotomy d.degree 1 with hd0 | hd1 | hd2
    · have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
      subst hdz; rw [dite_eq_right (fun h ↦ by have := h.1; simp at this), add_zero,
        coeff_zero_eq_constantCoeff_apply, φ.constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_X]
    · rw [dite_eq_right (fun h ↦ by have := h.1; omega), add_zero]
      have h1 := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff d (f i))
        ((mem_congruenceSubgroup_iff_of_pos le_rfl).mp hφ)
      rwa [coeff_truncTotalFamily, ite_eq_left (by omega : d.degree ≤ 1)] at h1
    · rw [dite_eq_left ⟨hd2, hd⟩]
      classical rw [coeff_X, ite_eq_right (fun h ↦ by subst h; simp at hd2), zero_add]
  · rfl

private lemma aeval_eq_eval₂_int {ι S : Type*} [CommRing S] [Algebra ℤ S]
    (v : ι → S) (P : MvPolynomial ι ℤ) :
    MvPolynomial.aeval v P = MvPolynomial.eval₂ (Int.castRingHom S) v P := by
  rw [MvPolynomial.aeval_def, RingHom.eq_intCast' (algebraMap ℤ S)]

private lemma coeff_eq_zero_of_jetMk_eq_one {σ : Type*} [Finite σ] {k : ℕ}
    {φ : CoordAuto σ (MvPolynomial (HigherJetIdx σ k) ℤ)}
    (hmk : jetMk σ (MvPolynomial (HigherJetIdx σ k) ℤ) k φ = 1) (p : HigherJetIdx σ k) :
    coeff p.1.2 ((φ : σ → MvPowerSeries σ _) p.1.1) = 0 := by
  rw [← (jetMk σ _ k).map_one, jetMk_eq_iff] at hmk
  have hc := congrArg (fun f : σ → MvPowerSeries σ _ ↦ coeff p.1.2 (f p.1.1)) hmk
  rw [coeff_truncTotalFamily, coeff_truncTotalFamily, ite_eq_left p.2.2, ite_eq_left p.2.2,
    coe_one] at hc
  rw [hc]; classical rw [coeff_X, ite_eq_right]
  intro h; have := p.2.1; rw [h] at this; simp at this

private lemma jetMk_univJetAuto_inv_eq {σ : Type*} [Finite σ] (k : ℕ) :
    jetMk σ (MvPolynomial (HigherJetIdx σ k) ℤ) k
        ((univJetAuto k (MvPolynomial.X : HigherJetIdx σ k →
          MvPolynomial (HigherJetIdx σ k) ℤ))⁻¹) =
      jetMk σ (MvPolynomial (HigherJetIdx σ k) ℤ) k (univJetAuto k (univInvPoly σ k)) := by
  classical
  cases nonempty_fintype σ
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [jetMk_eq_iff, truncTotalFamily_zero_eq_constFamily, truncTotalFamily_zero_eq_constFamily]
    funext i; rw [constFamily_apply, constFamily_apply, CoordAuto.constantCoeff_inv,
      (univJetAuto 0 (univInvPoly σ 0)).constantCoeff_apply]
  · have hmem : (univJetAuto k (MvPolynomial.X : HigherJetIdx σ k →
        MvPolynomial (HigherJetIdx σ k) ℤ))⁻¹ ∈ congruenceSubgroup σ _ 1 :=
      (congruenceSubgroup σ _ 1).inv_mem (univJetAuto_mem_congruenceSubgroup_one k _)
    have hpoly : (fun p : HigherJetIdx σ k ↦ coeff p.1.2
        ((((univJetAuto k (MvPolynomial.X : HigherJetIdx σ k →
          MvPolynomial (HigherJetIdx σ k) ℤ))⁻¹ : CoordAuto σ _) :
          σ → MvPowerSeries σ _) p.1.1)) = univInvPoly σ k := funext fun p ↦ by rw [univInvPoly]
    rw [← hpoly]; exact jetMk_eq_univJetAuto_of_mem_congruenceSubgroup_one hk hmem

/-- Universal right-inverse polynomial identity `P_k(x, I_k(x)) = 0` in
`MvPolynomial (HigherJetIdx σ k) ℤ`. -/
theorem univCompPoly_aeval_univInvPoly_right {σ : Type*} [Finite σ] (k : ℕ)
    (p : HigherJetIdx σ k) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (univInvPoly σ k)) (univCompPoly σ k p) = 0 := by
  rw [aeval_eq_eval₂_int, eval₂_univCompPoly_eq_coeff_mul]
  refine coeff_eq_zero_of_jetMk_eq_one ?_ p
  rw [map_mul, ← jetMk_univJetAuto_inv_eq k, ← map_mul, mul_inv_cancel, map_one]

/-- Universal left-inverse polynomial identity `P_k(I_k(x), x) = 0` in
`MvPolynomial (HigherJetIdx σ k) ℤ`. -/
theorem univCompPoly_aeval_univInvPoly_left {σ : Type*} [Finite σ] (k : ℕ)
    (p : HigherJetIdx σ k) :
    MvPolynomial.aeval (Sum.elim (univInvPoly σ k) MvPolynomial.X) (univCompPoly σ k p) = 0 := by
  rw [aeval_eq_eval₂_int, eval₂_univCompPoly_eq_coeff_mul]
  refine coeff_eq_zero_of_jetMk_eq_one ?_ p
  rw [map_mul, ← jetMk_univJetAuto_inv_eq k, ← map_mul, inv_mul_cancel, map_one]

private lemma coeff_eq_of_jetMk_eq {σ R : Type*} [CommRing R] [Finite σ] {k : ℕ}
    {α β : CoordAuto σ R} (hmk : jetMk σ R k α = jetMk σ R k β) (p : HigherJetIdx σ k) :
    coeff p.1.2 ((α : σ → MvPowerSeries σ R) p.1.1) =
      coeff p.1.2 ((β : σ → MvPowerSeries σ R) p.1.1) := by
  rw [jetMk_eq_iff] at hmk
  have hc := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff p.1.2 (f p.1.1)) hmk
  rwa [coeff_truncTotalFamily, coeff_truncTotalFamily, ite_eq_left p.2.2,
    ite_eq_left p.2.2] at hc

/-- Arbitrary base-change specialization: for any commutative ring `R`, `univCompPoly` governs
multiplication of `congruenceSubgroup σ R 1` elements modulo `K_k(σ, R)` (`k ≥ 1`). -/
theorem eval₂_univCompPoly_mem_congruenceSubgroup_one {σ R : Type*} [CommRing R] [Finite σ]
    {k : ℕ} (hk : 1 ≤ k) {φ ψ : CoordAuto σ R}
    (hφ : φ ∈ congruenceSubgroup σ R 1) (hψ : ψ ∈ congruenceSubgroup σ R 1)
    (p : HigherJetIdx σ k) :
    coeff p.1.2 (((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) p.1.1) =
      MvPolynomial.eval₂ (Int.castRingHom R)
        (Sum.elim (fun q : HigherJetIdx σ k ↦ coeff q.1.2 ((φ : σ → MvPowerSeries σ R) q.1.1))
          (fun q : HigherJetIdx σ k ↦ coeff q.1.2 ((ψ : σ → MvPowerSeries σ R) q.1.1)))
        (univCompPoly σ k p) := by
  rw [eval₂_univCompPoly_eq_coeff_mul]; refine coeff_eq_of_jetMk_eq ?_ p
  rw [map_mul, map_mul, jetMk_eq_univJetAuto_of_mem_congruenceSubgroup_one hk hφ,
    jetMk_eq_univJetAuto_of_mem_congruenceSubgroup_one hk hψ]

/-- Arbitrary base-change specialization: for any commutative ring `R`, `univInvPoly` governs
inversion of `congruenceSubgroup σ R 1` elements modulo `K_k(σ, R)` (`k ≥ 1`). -/
theorem eval₂_univInvPoly_mem_congruenceSubgroup_one {σ R : Type*} [CommRing R] [Finite σ]
    {k : ℕ} (hk : 1 ≤ k) {φ : CoordAuto σ R} (hφ : φ ∈ congruenceSubgroup σ R 1)
    (p : HigherJetIdx σ k) :
    coeff p.1.2 (((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) p.1.1) =
      MvPolynomial.eval₂ (Int.castRingHom R)
        (fun q : HigherJetIdx σ k ↦ coeff q.1.2 ((φ : σ → MvPowerSeries σ R) q.1.1))
        (univInvPoly σ k p) := by
  rw [eval₂_univInvPoly_eq_coeff_inv]; refine coeff_eq_of_jetMk_eq ?_ p
  rw [map_inv, map_inv, jetMk_eq_univJetAuto_of_mem_congruenceSubgroup_one hk hφ]

end UniversalStructurePolynomials

/-! ### Section 3b: Linearity, cutoff formulas, expansion, and commutator symmetry -/

section Section3Lemmas

section LinearityLemma

variable {σ τ υ R : Type*} [CommRing R]

/-- Explicit matrix-sum evaluation of `substComp (homogCompFamily 1 φ) ψ`. -/
theorem substComp_homogCompFamily_one [Fintype τ] (φ : σ → MvPowerSeries τ R)
    (ψ : τ → MvPowerSeries υ R) (i : σ) :
    substComp (homogCompFamily 1 φ) ψ i = ∑ j : τ, C (originJacobian φ i j) * ψ j := by
  have h1 : homogCompFamily 1 φ = linearFamily (originJacobian φ) := funext fun s ↦ by
    rw [homogCompFamily_apply, homogeneousComponent_one_eq_linearFamily]
  rw [h1, substComp_linearFamily_left]

/-- Unconditional left-linearity of `homogCompFamily 1 φ`:
`φ_1 ∘_subst (ϕ + ψ) = φ_1 ∘_subst ϕ + φ_1 ∘_subst ψ`. -/
theorem substComp_homogCompFamily_one_add [Finite τ] (φ : σ → MvPowerSeries τ R)
    (ϕ ψ : τ → MvPowerSeries υ R) :
    substComp (homogCompFamily 1 φ) (ϕ + ψ) =
      substComp (homogCompFamily 1 φ) ϕ + substComp (homogCompFamily 1 φ) ψ :=
  homogCompFamily_one_substComp_add φ ϕ ψ

/-- Left composition with `homogCompFamily 1 φ` is additive on constant-free families and preserves
vanishing of constant coefficients. -/
theorem substComp_homogCompFamily_one_add_of_constantCoeff_zero [Finite τ]
    (φ : σ → MvPowerSeries τ R) {ϕ ψ : τ → MvPowerSeries υ R}
    (hϕ : ∀ j, constantCoeff (ϕ j) = 0) (hψ : ∀ j, constantCoeff (ψ j) = 0) :
    (∀ i, constantCoeff (substComp (homogCompFamily 1 φ) (ϕ + ψ) i) = 0) ∧
      substComp (homogCompFamily 1 φ) (ϕ + ψ) =
        substComp (homogCompFamily 1 φ) ϕ + substComp (homogCompFamily 1 φ) ψ := by
  refine ⟨fun i ↦ ?_, homogCompFamily_one_substComp_add φ ϕ ψ⟩
  rw [constantCoeff_substComp _ fun j ↦ by rw [Pi.add_apply, map_add, hϕ j, hψ j, add_zero]]
  exact constantCoeff_homogCompFamily Nat.one_ne_zero φ i

/-- Right-composition additivity `(ϕ + ψ) ∘_subst φ = ϕ ∘_subst φ + ψ ∘_subst φ` for
constant-free `φ`. -/
theorem substComp_add_of_constantCoeff_zero [Finite τ] (ϕ ψ : σ → MvPowerSeries τ R)
    {φ : τ → MvPowerSeries υ R} (hφ : ∀ j, constantCoeff (φ j) = 0) :
    substComp (ϕ + ψ) φ = substComp ϕ φ + substComp ψ φ :=
  add_substComp ϕ ψ hφ

end LinearityLemma

section CutoffAndSharpness

/-- Degree cutoff formula: for a family `φ` homogeneous of degree `k` and constant-free `ψ`,
`(φ ∘_subst ψ)_{[j]} = (φ ∘_subst ψ_{\le j + 1 - k})_{[j]}`. -/
theorem homogCompFamily_substComp_cutoff {σ τ υ R : Type*} [CommRing R] [Finite τ] [Finite υ]
    {k j : ℕ} {φ : σ → MvPowerSeries τ R} (hφ : ∀ i, IsHomogeneous (φ i) k)
    {ψ : τ → MvPowerSeries υ R} (hψ : ∀ s, constantCoeff (ψ s) = 0) :
    homogCompFamily j (substComp φ ψ) =
      homogCompFamily j (substComp φ (truncTotalFamily (j + 1 - k) ψ)) := by
  have hhom : homogCompFamily k φ = φ := funext fun i ↦ by
    rw [homogCompFamily_apply, ← isHomogeneous_iff_eq_homogeneousComponent.mp (hφ i)]
  simpa [hhom] using homogCompFamily_homogCompFamily_substComp φ hψ k j

private lemma coeff_X_pow_add_X_pow_single {σ R : Type*} [CommRing R]
    (i₀ : σ) {k j s : ℕ} (hs : 2 ≤ s) (hk : 1 ≤ k) (hdeg : k - 1 + s = j) :
    coeff (Finsupp.single i₀ j) ((X i₀ + X i₀ ^ s : MvPowerSeries σ R) ^ k) = (k : R) := by
  classical
  rw [add_pow, map_sum, Finset.sum_eq_single (k - 1)]
  · rw [show k - (k - 1) = 1 by omega, pow_one, ← pow_add, hdeg, Nat.choose_symm_of_eq_add
      (by omega : k = (k - 1) + 1), Nat.choose_one_right,
      show ((k : ℕ) : MvPowerSeries σ R) = C (k : R) by simp, mul_comm _ (C _),
      coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro m hm hne
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← pow_mul, ← pow_add, show ((k.choose m : ℕ) : MvPowerSeries σ R) = C (k.choose m : R)
      by simp, mul_comm _ (C _), coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
    intro heq; have hval := congrArg (fun d : σ →₀ ℕ ↦ d i₀) heq
    simp only [Finsupp.single_eq_same] at hval
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · simp at hval; omega
    · have hkm : 1 ≤ k - m - 1 := by omega
      have h1 : 2 * (k - m - 1) ≤ s * (k - m - 1) := Nat.mul_le_mul_right _ hs
      have h2 : s * (k - m) = s * (k - m - 1) + s := by
        rw [← Nat.mul_succ, show (k - m - 1).succ = k - m by omega]
      omega
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma isHomogeneous_X_pow {σ R : Type*} [CommRing R] (i₀ : σ) (k : ℕ) :
    IsHomogeneous (X i₀ ^ k : MvPowerSeries σ R) k := by
  classical
  intro d hd; rw [coeff_X_pow] at hd
  split_ifs at hd with h
  · subst h; simp [Finsupp.weight_apply]
  · exact absurd rfl hd

private lemma truncTotalFamily_zero_of_constantCoeff_zero {σ τ R : Type*} [CommRing R] [Finite τ]
    {ψ : σ → MvPowerSeries τ R} (hψ : ∀ s, constantCoeff (ψ s) = 0) :
    truncTotalFamily 0 ψ = 0 := by
  rw [truncTotalFamily_zero_eq_constFamily]; funext s
  rw [constFamily_apply, hψ s, map_zero, Pi.zero_apply]

private lemma substComp_zero_of_isHomogeneous {σ τ υ R : Type*} [CommRing R] [Finite τ]
    {k : ℕ} (hk : 1 ≤ k) {φ : σ → MvPowerSeries τ R} (hφ : ∀ i, IsHomogeneous (φ i) k) :
    substComp φ (0 : τ → MvPowerSeries υ R) = 0 := by
  funext i; apply MvPowerSeries.ext; intro d
  rw [substComp_apply, coeff_subst (hasSubst_of_constantCoeff_zero (by simp)), Pi.zero_apply,
    coeff_zero, finsum_eq_zero_of_forall_eq_zero]
  intro e; by_cases he : e = 0
  · subst he; rw [IsHomogeneous.coeff_eq_zero (hφ i) (by simp; omega), zero_smul]
  · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp he
    rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj)
      (by simp [zero_pow hj]), coeff_zero, smul_zero]

/-- Cutoff minimality witness in any dimension `≥ 1` whenever `(k : R) ≠ 0 ∨ k = j` (in particular
over any `CharZero R`): no `r < j + 1 - k` suffices for all degree-`k` homogeneous `φ` and
constant-free `ψ`. -/
theorem cutoff_sharpness_min {σ R : Type*} [CommRing R] [Nontrivial R] [Finite σ] [Nonempty σ]
    {k j r : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j) (hr : r < j + 1 - k) (hkR : (k : R) ≠ 0 ∨ k = j) :
    ∃ (φ ψ : σ → MvPowerSeries σ R),
      (∀ i, IsHomogeneous (φ i) k) ∧ (∀ i, constantCoeff (ψ i) = 0) ∧
        homogCompFamily j (substComp φ ψ) ≠
          homogCompFamily j (substComp φ (truncTotalFamily r ψ)) := by
  classical
  cases nonempty_fintype σ
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  let s := j + 1 - k
  let φ : σ → MvPowerSeries σ R := fun _ ↦ X i₀ ^ k
  let ψ : σ → MvPowerSeries σ R := if k = j then fun _ ↦ X i₀ else fun _ ↦ X i₀ + X i₀ ^ s
  have hφ : ∀ i, IsHomogeneous (φ i) k := fun _ ↦ isHomogeneous_X_pow i₀ k
  have hψ : ∀ i, constantCoeff (ψ i) = 0 := fun _ ↦ by
    dsimp [ψ]; split_ifs
    · simp
    · simp [zero_pow (by omega : s ≠ 0)]
  refine ⟨φ, ψ, hφ, hψ, fun heq ↦ ?_⟩
  have hcongr := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff (Finsupp.single i₀ j) (f i₀)) heq
  simp only [coeff_homogCompFamily, Finsupp.degree_single, ↓reduceIte] at hcongr
  have hψs := hasSubst_of_constantCoeff_zero hψ
  have hlhs : coeff (Finsupp.single i₀ j) (substComp φ ψ i₀) =
      if k = j then (1 : R) else (k : R) := by
    rw [substComp_apply]; change coeff (Finsupp.single i₀ j) (subst ψ (X i₀ ^ k)) = _
    rw [← substAlgHom_apply hψs, map_pow, substAlgHom_apply hψs, subst_X hψs]
    dsimp [ψ]; split_ifs with hkj_eq
    · subst hkj_eq; rw [coeff_X_pow, ite_eq_left rfl]
    · exact coeff_X_pow_add_X_pow_single i₀ (by omega : 2 ≤ s) hk (by omega)
  have hrhs : coeff (Finsupp.single i₀ j) (substComp φ (truncTotalFamily r ψ) i₀) = 0 := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [truncTotalFamily_zero_of_constantCoeff_zero hψ, substComp_zero_of_isHomogeneous hk hφ,
        Pi.zero_apply, coeff_zero]
    · have hkj_lt : k < j := by omega
      have htr : truncTotalFamily r ψ = fun _ ↦ X i₀ := by
        funext _; apply MvPowerSeries.ext; intro d; rw [coeff_truncTotalFamily]
        split_ifs with hd
        · simp only [ψ, ite_eq_right (by omega : k ≠ j)]
          rw [map_add, coeff_X_pow, ite_eq_right, add_zero]
          intro h; have h1 := congrArg Finsupp.degree h
          simp only [Finsupp.degree_single] at h1 hd; omega
        · rw [coeff_X, ite_eq_right]; intro h; rw [h] at hd; simp at hd; omega
      have hts : HasSubst (fun _ : σ ↦ (X i₀ : MvPowerSeries σ R)) :=
        hasSubst_of_constantCoeff_zero (by simp)
      rw [htr, substComp_apply]; change coeff (Finsupp.single i₀ j)
        (subst (fun _ ↦ X i₀) (X i₀ ^ k)) = 0
      rw [← substAlgHom_apply hts, map_pow, substAlgHom_apply hts, subst_X hts, coeff_X_pow,
        ite_eq_right]
      intro h; have hd := congrArg (fun d : σ →₀ ℕ ↦ d i₀) h; simp at hd; omega
  rw [hlhs, hrhs] at hcongr
  by_cases hkj_eq : k = j
  · rw [ite_eq_left hkj_eq] at hcongr; exact one_ne_zero hcongr
  · rw [ite_eq_right hkj_eq] at hcongr
    rcases hkR with hkR | rfl
    · exact hkR hcongr
    · exact absurd rfl hkj_eq

/-- Characteristic-free cutoff minimality witness whenever `2 ≤ Nat.card σ` and `R` is nontrivial
(including `𝔽₂`), showing no `r < j + 1 - k` suffices for all degree-`k` homogeneous `φ` and
constant-free `ψ` (`1 ≤ k ≤ j`). -/
theorem cutoff_sharpness_min_of_two_le_card {σ R : Type*} [CommRing R] [Nontrivial R] [Finite σ]
    (hσ : 2 ≤ Nat.card σ) {k j r : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j) (hr : r < j + 1 - k) :
    ∃ (φ ψ : σ → MvPowerSeries σ R),
      (∀ i, IsHomogeneous (φ i) k) ∧ (∀ i, constantCoeff (ψ i) = 0) ∧
        homogCompFamily j (substComp φ ψ) ≠
          homogCompFamily j (substComp φ (truncTotalFamily r ψ)) := by
  classical
  cases nonempty_fintype σ
  have hcard : 1 < Fintype.card σ := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp hcard
  let s := j + 1 - k
  let φ : σ → MvPowerSeries σ R := fun _ ↦ X i₀ ^ (k - 1) * X i₁
  let ψ : σ → MvPowerSeries σ R := Function.update X i₁ (X i₁ + X i₀ ^ s)
  have hφ : ∀ i, IsHomogeneous (φ i) k := fun _ ↦ by
    have h : IsHomogeneous (X i₀ ^ (k - 1) * X i₁ ^ 1 : MvPowerSeries σ R) ((k - 1) + 1) :=
      IsHomogeneous.mul (isHomogeneous_X_pow i₀ (k - 1)) (isHomogeneous_X_pow i₁ 1)
    rwa [pow_one, show k - 1 + 1 = k by omega] at h
  have hψ : ∀ i, constantCoeff (ψ i) = 0 := fun i ↦ by
    by_cases hi : i = i₁
    · subst hi; simp [ψ, zero_pow (by omega : s ≠ 0)]
    · simp [ψ, hi]
  refine ⟨φ, ψ, hφ, hψ, fun heq ↦ ?_⟩
  have hcongr := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff (Finsupp.single i₀ j) (f i₀)) heq
  simp only [coeff_homogCompFamily, Finsupp.degree_single, ↓reduceIte] at hcongr
  have hψs := hasSubst_of_constantCoeff_zero hψ
  have hlhs : coeff (Finsupp.single i₀ j) (substComp φ ψ i₀) = 1 := by
    rw [substComp_apply]
    change coeff (Finsupp.single i₀ j) (subst ψ (X i₀ ^ (k - 1) * X i₁)) = 1
    rw [← substAlgHom_apply hψs, map_mul, map_pow]
    simp only [substAlgHom_apply, subst_X hψs]
    have hψ0 : ψ i₀ = X i₀ := by simp [ψ, hne]
    have hψ1 : ψ i₁ = X i₁ + X i₀ ^ s := by simp [ψ]
    have hzero : coeff (Finsupp.single i₀ j) (X i₀ ^ (k - 1) * X i₁ : MvPowerSeries σ R) = 0 := by
      rw [coeff_mul]; refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hpq
      rw [coeff_X]; split_ifs with hq
      · rw [hq] at hsum; have hv := congrArg (fun d : σ →₀ ℕ ↦ d i₁) hsum
        simp [hne.symm] at hv
      · exact mul_zero _
    rw [hψ0, hψ1, mul_add, ← pow_add, show k - 1 + s = j by omega, map_add, hzero, zero_add,
      coeff_X_pow, ite_eq_left rfl]
  have hrhs : coeff (Finsupp.single i₀ j) (substComp φ (truncTotalFamily r ψ) i₀) = 0 := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [truncTotalFamily_zero_of_constantCoeff_zero hψ, substComp_zero_of_isHomogeneous hk hφ,
        Pi.zero_apply, coeff_zero]
    · have htr : truncTotalFamily r ψ = X := by
        funext i; apply MvPowerSeries.ext; intro d; rw [coeff_truncTotalFamily]
        split_ifs with hd
        · by_cases hi : i = i₁
          · subst hi; simp only [ψ, Function.update_self]
            rw [map_add, coeff_X_pow, ite_eq_right, add_zero]
            intro h; have h1 := congrArg Finsupp.degree h
            simp only [Finsupp.degree_single] at h1 hd; omega
          · simp [ψ, hi]
        · rw [coeff_X, ite_eq_right]; intro h; rw [h] at hd; simp at hd; omega
      rw [htr, substComp_X_right]; exact IsHomogeneous.coeff_eq_zero (hφ i₀) (by simp; omega)
  rw [hlhs, hrhs] at hcongr; exact one_ne_zero hcongr

end CutoffAndSharpness

section CoordAutoSection3

/-- Truncated composition sum formula for `CoordAuto σ R`:
`(φ * ψ)_{\le m} = ∑ i ∈ Icc 1 m, (φ_{[i]} ∘_subst ψ_{\le m + 1 - i})_{\le m}`. -/
theorem truncTotalFamily_mul_eq_sum {σ R : Type*} [CommRing R] [Finite σ]
    (φ ψ : CoordAuto σ R) (m : ℕ) :
    truncTotalFamily m ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      ∑ i ∈ Finset.Icc 1 m,
        truncTotalFamily m (substComp (homogCompFamily i (φ : σ → MvPowerSeries σ R))
          (truncTotalFamily (m + 1 - i) (ψ : σ → MvPowerSeries σ R))) := by
  rw [coe_mul]
  exact truncTotalFamily_substComp φ.constantCoeff_apply ψ.constantCoeff_apply m

/-- Cutoff expansion for `φ, ψ : CoordAuto σ R` and `1 ≤ k`:
`(φ * ψ)_{\le k + 1} = (φ_{\le k} ∘_subst ψ_{\le k})_{\le k + 1} + φ_{[1]} ∘_subst ψ_{[k + 1]} +
φ_{[k + 1]} ∘_subst ψ_{[1]}`. -/
theorem truncTotalFamily_succ_mul {σ R : Type*} [CommRing R] [Finite σ]
    (φ ψ : CoordAuto σ R) {k : ℕ} (hk : 1 ≤ k) :
    truncTotalFamily (k + 1) ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      truncTotalFamily (k + 1)
          (substComp (truncTotalFamily k (φ : σ → MvPowerSeries σ R))
            (truncTotalFamily k (ψ : σ → MvPowerSeries σ R))) +
        substComp (homogCompFamily 1 (φ : σ → MvPowerSeries σ R))
          (homogCompFamily (k + 1) (ψ : σ → MvPowerSeries σ R)) +
        substComp (homogCompFamily (k + 1) (φ : σ → MvPowerSeries σ R))
          (homogCompFamily 1 (ψ : σ → MvPowerSeries σ R)) := by
  rw [coe_mul]
  exact truncTotalFamily_substComp_succ φ.constantCoeff_apply ψ.constantCoeff_apply hk

/-- Sharpness of `k ≥ 1` in `truncTotalFamily_succ_mul`: at `k = 0`, the identity automorphism
`1 : CoordAuto σ R` violates the cutoff expansion over every nontrivial commutative ring `R` and
nonempty finite `σ`. -/
theorem cutoff_sharpness_zero_coordAuto {σ R : Type*} [CommRing R] [Nontrivial R] [Finite σ]
    [Nonempty σ] :
    truncTotalFamily (0 + 1) (((1 * 1 : CoordAuto σ R) : σ → MvPowerSeries σ R)) ≠
      truncTotalFamily (0 + 1)
          (substComp (truncTotalFamily 0 ((1 : CoordAuto σ R) : σ → MvPowerSeries σ R))
            (truncTotalFamily 0 ((1 : CoordAuto σ R) : σ → MvPowerSeries σ R))) +
        substComp (homogCompFamily 1 ((1 : CoordAuto σ R) : σ → MvPowerSeries σ R))
          (homogCompFamily (0 + 1) ((1 : CoordAuto σ R) : σ → MvPowerSeries σ R)) +
        substComp (homogCompFamily (0 + 1) ((1 : CoordAuto σ R) : σ → MvPowerSeries σ R))
          (homogCompFamily 1 ((1 : CoordAuto σ R) : σ → MvPowerSeries σ R)) := by
  simpa [coe_mul, coe_one] using cutoff_sharpness_zero (σ := σ) (R := R)

/-- Truncated inverse symmetry in `JetGroup`: `jetMk k (φ * ψ) = 1` implies
`jetMk k (ψ * φ) = 1`. -/
theorem jetMk_mul_symm {σ R : Type*} [CommRing R] [Finite σ] {k : ℕ} {φ ψ : CoordAuto σ R}
    (h : jetMk σ R k (φ * ψ) = 1) : jetMk σ R k (ψ * φ) = 1 := by
  rw [← (jetMk σ R k).map_one, jetMk_eq_iff] at h ⊢
  exact truncTotalFamily_mul_symm k h

/-- First-mismatch commutator symmetry: for `φ, ψ ∈ K_1(σ, R)` and `1 ≤ k` satisfying
`jetMk k (φ * ψ) = 1` (hence also `jetMk k (ψ * φ) = 1`),
`(φ * ψ)_{[k + 1]} = (ψ * φ)_{[k + 1]}`. -/
theorem homogCompFamily_succ_mul_comm_of_mem_congruenceSubgroup {σ R : Type*} [CommRing R]
    [Finite σ] {φ ψ : CoordAuto σ R} {k : ℕ} (hk : 1 ≤ k)
    (hφ : φ ∈ congruenceSubgroup σ R 1) (hψ : ψ ∈ congruenceSubgroup σ R 1)
    (h : jetMk σ R k (φ * ψ) = 1) :
    homogCompFamily (k + 1) ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      homogCompFamily (k + 1) ((ψ * φ : CoordAuto σ R) : σ → MvPowerSeries σ R) := by
  have h1 : ∀ {γ : CoordAuto σ R}, γ ∈ congruenceSubgroup σ R 1 →
      homogCompFamily 1 (γ : σ → MvPowerSeries σ R) = X := fun hγ ↦ by
    rw [mem_congruenceSubgroup_iff_of_pos le_rfl] at hγ
    rw [← homogCompFamily_truncTotalFamily_of_le le_rfl, hγ, homogCompFamily_one_X]
  rw [← (jetMk σ R k).map_one, jetMk_eq_iff] at h
  exact homogCompFamily_succ_mul_comm hk h (h1 hφ) (h1 hψ)

end CoordAutoSection3

end Section3Lemmas

section NonVacuityChecks

/-- Joint non-vacuity witness for universal polynomials (`univCompPoly`, `univInvPoly`, and
`eval₂_univInvPoly_mem_congruenceSubgroup_one`): over `Fin 1` and `ℤ`, evaluating `univInvPoly` on
`quadInvAuto 1 ∈ congruenceSubgroup (Fin 1) ℤ 1` at `k = 3` recovers the Catalan coefficients `-1`
and `2` at degrees `2` and `3`, while `univCompPoly` annihilates `univInvPoly`. -/
theorem eval₂_univCompPoly_quadInv_witness :
    let φ : CoordAuto (Fin 1) ℤ := quadInvAuto 1
    let v : HigherJetIdx (Fin 1) 3 → ℤ := fun q ↦
      coeff q.1.2 ((φ : Fin 1 → MvPowerSeries (Fin 1) ℤ) q.1.1)
    φ ∈ congruenceSubgroup (Fin 1) ℤ 1 ∧
      MvPolynomial.eval₂ (Int.castRingHom ℤ) v
          (univInvPoly (Fin 1) 3 ⟨(0, Finsupp.single 0 2), by simp, by simp⟩) = -1 ∧
      MvPolynomial.eval₂ (Int.castRingHom ℤ) v
          (univInvPoly (Fin 1) 3 ⟨(0, Finsupp.single 0 3), by simp, by simp⟩) = 2 ∧
      ∀ p : HigherJetIdx (Fin 1) 3,
        MvPolynomial.aeval (Sum.elim MvPolynomial.X (univInvPoly (Fin 1) 3))
          (univCompPoly (Fin 1) 3 p) = 0 := by
  intro φ v
  have hmem : φ ∈ congruenceSubgroup (Fin 1) ℤ 1 := by
    rw [congruenceSubgroup_one, mem_ker_jacobianHom_iff]
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _; have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    rw [originJacobian_eq_coeff_single, quadInvAuto_apply, map_add, coeff_index_single_self_X,
      coeff_C_mul, coeff_X_pow_single_ne (by decide), mul_zero, add_zero, Matrix.one_apply_eq]
  obtain ⟨_, hc2, hc3, _, _, _⟩ := coeff_inv_quadInvAuto_deg_one_to_six (1 : ℤ)
  refine ⟨hmem, ?_, ?_, fun p ↦ univCompPoly_aeval_univInvPoly_right 3 p⟩
  · simpa [v, φ] using (eval₂_univInvPoly_mem_congruenceSubgroup_one (by decide : 1 ≤ 3) hmem
      ⟨(0, Finsupp.single 0 2), by simp, by simp⟩).symm.trans hc2
  · simpa [v, φ] using (eval₂_univInvPoly_mem_congruenceSubgroup_one (by decide : 1 ≤ 3) hmem
      ⟨(0, Finsupp.single 0 3), by simp, by simp⟩).symm.trans (by simpa using hc3)

/-- Joint non-vacuity witness for `homogCompFamily_succ_mul_comm_of_mem_congruenceSubgroup`:
`coordAutoShearProd 0 1` and `coordAutoShearSq 0 1` lie in `congruenceSubgroup (Fin 2) ℤ 1`,
satisfy `jetMk 1 (φ * ψ) = 1`, agree at homogeneous degree `2`, yet fail to commute in
`CoordAuto (Fin 2) ℤ` (differing at degree `3`). -/
theorem imtsidlem1_noncommuting_witness :
    let φ : CoordAuto (Fin 2) ℤ := coordAutoShearProd 0 1
    let ψ : CoordAuto (Fin 2) ℤ := coordAutoShearSq 0 1
    φ ∈ congruenceSubgroup (Fin 2) ℤ 1 ∧ ψ ∈ congruenceSubgroup (Fin 2) ℤ 1 ∧
      jetMk (Fin 2) ℤ 1 (φ * ψ) = 1 ∧
      homogCompFamily 2 ((φ * ψ : CoordAuto (Fin 2) ℤ) : Fin 2 → MvPowerSeries (Fin 2) ℤ) =
        homogCompFamily 2 ((ψ * φ : CoordAuto (Fin 2) ℤ) : Fin 2 → MvPowerSeries (Fin 2) ℤ) ∧
      φ * ψ ≠ ψ * φ := by
  intro φ ψ
  have hφ := coordAutoShearProd_mem_congruenceSubgroup_one (R := ℤ) (0 : Fin 2) 1
  have hψ := coordAutoShearSq_mem_congruenceSubgroup_one (R := ℤ) (0 : Fin 2) 1
  have hmul : jetMk (Fin 2) ℤ 1 (φ * ψ) = 1 :=
    jetMk_eq_one_iff.mpr ((congruenceSubgroup (Fin 2) ℤ 1).mul_mem hφ hψ)
  refine ⟨hφ, hψ, hmul,
    homogCompFamily_succ_mul_comm_of_mem_congruenceSubgroup le_rfl hφ hψ hmul, fun hcomm ↦ ?_⟩
  obtain ⟨h1, h0⟩ := coeff_coordAutoShearProd_mul_shearSq (R := ℤ) (by decide : (0 : Fin 2) ≠ 1)
  have hc := congrArg (fun γ : CoordAuto (Fin 2) ℤ ↦ coeff (Finsupp.single 0 3) (γ 0)) hcomm
  change coeff (Finsupp.single 0 3) (((φ * ψ : CoordAuto (Fin 2) ℤ) : _) 0) =
      coeff (Finsupp.single 0 3) (((ψ * φ : CoordAuto (Fin 2) ℤ) : _) 0) at hc
  rw [h1, h0] at hc; exact one_ne_zero hc

end NonVacuityChecks

end Papers.arxiv_2206_05525

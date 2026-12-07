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
public import Papers.arxiv_2206_05525.LinearDiag

/-!
# Order Rigidity in Formal Transformation Groups and Integral Period Bounds

Formalizes Section 1 (, `Remark` on `ℤ`) and Section 5 (,
`Remark` on torsion-free rings) of `main.tex` (`arXiv:2206.05525v2`):

1. **Torsion-free and characteristic-`0` order rigidity**: every finite-order automorphism
   `φ : MvPowerSeries.CoordAuto σ R` over an additively torsion-free commutative ring `R`
   satisfies `orderOf φ = orderOf (jacobianHom φ)` (, ,
   Section 5 `Remark`).
2. **Characteristic-`p` sharpness**: for every `p ≥ 2`, `MvPowerSeries.CoordAuto Unit (ZMod p)`
   has a nontrivial order-`p` automorphism tangent to the identity (`φ ∈ K₁`), refuting order
   rigidity in prime characteristic.
3. **Integral period bounds and Section 1 `Remark` counterexamples**: over `ℤ`, one-variable
   automorphisms cannot have finite order `> 2`, while nonlinear `2`-periodic automorphisms exist
   in every dimension `n ≥ 1`; for `n ≥ 2`, explicit counterexamples refute both claims in the
   Section 1 `Remark` (`m ≤ 2` via `SL_n(ℤ)` and all-even `((φ_{\le 2k})^2)_{2k+1}` coefficients).

All declarations live in `namespace Papers.arxiv_2206_05525` and are proved under standard Lean
axioms.

## Main declarations (in `Papers.arxiv_2206_05525`)

- `Papers.arxiv_2206_05525.eq_one_of_mem_congruenceSubgroup_one_of_isOfFinOrder`,
  `Papers.arxiv_2206_05525.eq_one_of_mem_ker_jacobianHom_of_pow_eq_one`,
  `Papers.arxiv_2206_05525.orderOf_eq_orderOf_jacobianHom_of_isAddTorsionFree`,
  `Papers.arxiv_2206_05525.orderOf_eq_orderOf_jacobianHom`: torsion-free and characteristic-`0`
  order rigidity.
- `Papers.arxiv_2206_05525.exists_mem_congruenceSubgroup_one_pow_eq_one_ne_one_zmod`,
  `Papers.arxiv_2206_05525.exists_orderOf_ne_orderOf_jacobianHom_zmod`: characteristic-`p`
  sharpness witnesses over `ZMod p`.
- `Papers.arxiv_2206_05525.not_two_lt_orderOf_int_of_card_eq_one`,
  `Papers.arxiv_2206_05525.exists_orderOf_eq_two_ne_linearSection_int`: one-dimensional `m ≤ 2`
  integral bound and nonlinear `2`-periodic integer witness.
- `Papers.arxiv_2206_05525.erratum_sl_int_exists_orderOf_eq_three`,
  `Papers.arxiv_2206_05525.erratum_two_periodic_deg_three_coeff_odd`: Section 1 `Remark`
  counterexamples for `n ≥ 2`.

## Source correspondence

* `main.tex`: Theorem  (`lines 88–90`), Section 1
  `Remark` (`lines 98–100`), Theorem  (`lines 318–320`), and Section 5
  `Remark` (`lines 331–333`).

## Formalization notes

Disproofs for the two claims in the Section 1 `Remark` (`main.tex` lines 98–100) when `n ≥ 2`:
1. `Papers.arxiv_2206_05525.erratum_sl_int_exists_orderOf_eq_three`: `SL_n(ℤ)` embeds into
   `MvPowerSeries.CoordAuto σ ℤ` with order-`3` elements (`2 < orderOf φ`), refuting the `m ≤ 2`
   claim.
2. `Papers.arxiv_2206_05525.erratum_two_periodic_deg_three_coeff_odd`: `(-x + xy, -y + x^2)` in
   `MvPowerSeries.CoordAuto (Fin 2) ℤ` satisfies `(φ^2)_{\le 2} = X` with `jacobianHom φ = -1`,
   yet has odd `x^3`-coefficient `-1` in `((φ_{\le 2})^2)_3`, refuting the all-even-coefficients
   claim.
-/

public section

namespace Papers.arxiv_2206_05525

open MvPowerSeries MvPowerSeries.CoordAuto

/-! ### Inverse geometric series `(1 - a X_{i₀})⁻¹` helpers -/

section GeomHelpers

private lemma isUnit_one_sub_C_mul_X {σ R : Type*} [CommRing R] (i₀ : σ) (a : R) :
    IsUnit (1 - C a * X i₀ : MvPowerSeries σ R) :=
  isUnit_iff_constantCoeff.mpr (by simp [isUnit_one])

private noncomputable def invOneSubCMulX {σ R : Type*} [CommRing R] (i₀ : σ) (a : R) :
    MvPowerSeries σ R :=
  ((isUnit_one_sub_C_mul_X i₀ a).unit⁻¹ : (MvPowerSeries σ R)ˣ)

private lemma one_sub_C_mul_X_mul_invOneSubCMulX {σ R : Type*} [CommRing R] (i₀ : σ) (a : R) :
    (1 - C a * X i₀) * invOneSubCMulX i₀ a = 1 :=
  (isUnit_one_sub_C_mul_X i₀ a).mul_val_inv

private lemma constantCoeff_invOneSubCMulX {σ R : Type*} [CommRing R] (i₀ : σ) (a : R) :
    constantCoeff (invOneSubCMulX i₀ a) = 1 := by
  simpa using congrArg constantCoeff (one_sub_C_mul_X_mul_invOneSubCMulX (σ := σ) i₀ a)

private lemma coeff_single_X_mul {σ R : Type*} [CommRing R] [DecidableEq σ] (i₀ j : σ)
    (f : MvPowerSeries σ R) :
    coeff (Finsupp.single j 1) (X i₀ * f) = if j = i₀ then constantCoeff f else 0 := by
  rw [X_def, coeff_monomial_mul]
  split_ifs with h1 h2 h2
  · rw [h2, tsub_self, one_mul, coeff_zero_eq_constantCoeff]
  · exfalso; apply h2; by_contra hne; have h0 := h1 i₀; simp [hne] at h0
  · exfalso; exact h1 (h2 ▸ le_rfl)
  · rfl

private lemma coeff_single_invOneSubCMulX {σ R : Type*} [CommRing R] [DecidableEq σ]
    (i₀ j : σ) (a : R) :
    coeff (Finsupp.single j 1) (invOneSubCMulX i₀ a) = if j = i₀ then a else 0 := by
  have hu : invOneSubCMulX i₀ a = 1 + C a * (X i₀ * invOneSubCMulX i₀ a) := by
    have h := one_sub_C_mul_X_mul_invOneSubCMulX (σ := σ) i₀ a
    rw [sub_mul, one_mul, mul_assoc] at h; exact eq_add_of_sub_eq h
  rw [hu, map_add, coeff_one, ite_eq_right (by simp), zero_add, coeff_C_mul, coeff_single_X_mul,
    constantCoeff_invOneSubCMulX]
  split_ifs <;> simp

private lemma coeff_single_two_X_mul_invOneSubCMulX {σ R : Type*} [CommRing R] (i₀ : σ) (a : R) :
    coeff (Finsupp.single i₀ 2) (X i₀ * invOneSubCMulX i₀ a) = a := by
  classical
  rw [X_def, show (2 : ℕ) = 1 + 1 from rfl, Finsupp.single_add, coeff_add_monomial_mul,
    one_mul, coeff_single_invOneSubCMulX, ite_eq_left rfl]

end GeomHelpers

/-! ### Order rigidity in torsion-free rings and characteristic-`p` sharpness -/

section OrderRigidity

/-- A finite-order formal coordinate automorphism over an additively torsion-free commutative ring
that is tangent to the identity (`φ ∈ K₁(σ, R)`) must be the identity `1`. -/
theorem eq_one_of_mem_congruenceSubgroup_one_of_isOfFinOrder {σ R : Type*} [CommRing R]
    [IsAddTorsionFree R] [Finite σ] {φ : CoordAuto σ R}
    (hφ1 : φ ∈ congruenceSubgroup σ R 1) (hfin : IsOfFinOrder φ) : φ = 1 := by
  obtain ⟨s, hspos, hs⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hmem : ∀ k : ℕ, φ ∈ congruenceSubgroup σ R k := fun k ↦ by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rcases lt_trichotomy k 1 with hk0 | rfl | hk2
      · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0; rw [congruenceSubgroup_zero]; trivial
      · exact hφ1
      · have hpow := truncTotalFamily_pow_of_mem_congruenceSubgroup_of_le (by omega : 1 ≤ k - 1)
          (by omega : 1 ≤ k) (by omega : k ≤ 2 * (k - 1)) (ih (k - 1) (by omega)) s
        rw [hs, coe_one, truncTotalFamily_X_of_pos (by omega : 0 < k)] at hpow
        have hsmul : s • (truncTotalFamily k (φ : σ → MvPowerSeries σ R) - X) = 0 :=
          add_eq_left.mp hpow.symm
        rw [mem_congruenceSubgroup_iff, truncTotalFamily_X_of_pos (by omega : 0 < k)]
        funext i; rw [← sub_eq_zero]; ext d
        have hc := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff d (f i)) hsmul
        rw [Pi.zero_apply, coeff_zero, Pi.smul_apply, map_nsmul] at hc
        exact (nsmul_eq_zero_iff_right hspos.ne').mp hc
  have hbot : φ ∈ ⨅ k : ℕ, congruenceSubgroup σ R k := Subgroup.mem_iInf.mpr hmem
  rwa [iInf_congruenceSubgroup, Subgroup.mem_bot] at hbot

/-- If `jacobianHom φ = 1` and `φ ^ s = 1` for some `1 ≤ s` over an additively torsion-free
commutative ring `R`, then `φ = 1`. -/
theorem eq_one_of_mem_ker_jacobianHom_of_pow_eq_one {σ R : Type*} [CommRing R]
    [IsAddTorsionFree R] [Fintype σ] [DecidableEq σ] {φ : CoordAuto σ R}
    (hJ : jacobianHom φ = 1) {s : ℕ} (hs : 1 ≤ s) (hφs : φ ^ s = 1) : φ = 1 :=
  eq_one_of_mem_congruenceSubgroup_one_of_isOfFinOrder
    (by rw [congruenceSubgroup_one, MonoidHom.mem_ker]; exact hJ)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨s, hs, hφs⟩)

/-- **Torsion-free order rigidity**: for any finite-order `φ : CoordAuto σ R` over an additively
torsion-free commutative ring `R`, `orderOf φ = orderOf (jacobianHom φ)`. -/
theorem orderOf_eq_orderOf_jacobianHom_of_isAddTorsionFree {σ R : Type*} [CommRing R]
    [IsAddTorsionFree R] [Fintype σ] [DecidableEq σ] {φ : CoordAuto σ R}
    (hfin : IsOfFinOrder φ) : orderOf φ = orderOf (jacobianHom φ) := by
  set t := orderOf (jacobianHom φ)
  have ht_ker : φ ^ t ∈ congruenceSubgroup σ R 1 := by
    rw [congruenceSubgroup_one, MonoidHom.mem_ker, map_pow]; exact pow_orderOf_eq_one _
  obtain ⟨s, hspos, hs⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hpow1 : φ ^ t = 1 := eq_one_of_mem_congruenceSubgroup_one_of_isOfFinOrder ht_ker
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨s, hspos, by rw [← pow_mul, mul_comm, pow_mul, hs, one_pow]⟩)
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow1) (orderOf_map_dvd jacobianHom φ)

/-- **Characteristic-zero order rigidity**: for any finite-order `φ : CoordAuto σ K` over a field
`K` of characteristic zero, `orderOf φ = orderOf (jacobianHom φ)`. -/
theorem orderOf_eq_orderOf_jacobianHom {σ K : Type*} [Field K] [CharZero K] [Fintype σ]
    [DecidableEq σ] {φ : CoordAuto σ K} (hfin : IsOfFinOrder φ) :
    orderOf φ = orderOf (jacobianHom φ) :=
  orderOf_eq_orderOf_jacobianHom_of_isAddTorsionFree hfin

section CharPSharpness

private noncomputable def unitGeomFun {R : Type*} [CommRing R] (a : R) :
    Unit → MvPowerSeries Unit R := fun _ ↦ X () * invOneSubCMulX () a

private lemma originJacobian_unitGeomFun {R : Type*} [CommRing R] (a : R) :
    originJacobian (unitGeomFun a) = 1 := by
  ext i j; rw [originJacobian_eq_coeff_single, Matrix.one_apply_eq]
  change coeff (Finsupp.single j 1) (X () * invOneSubCMulX () a) = 1
  rw [coeff_single_X_mul, ite_eq_left (Subsingleton.elim j ()), constantCoeff_invOneSubCMulX]

private noncomputable def unitGeomAuto {R : Type*} [CommRing R] (a : R) : CoordAuto Unit R :=
  ⟨unitGeomFun a, isFormalCoordAuto_iff_isUnit_det.mpr
    ⟨fun _ ↦ by simp [unitGeomFun],
      by rw [originJacobian_unitGeomFun, Matrix.det_one]; exact isUnit_one⟩⟩

private lemma unitGeomAuto_zero {R : Type*} [CommRing R] : unitGeomAuto (0 : R) = 1 := by
  refine DFunLike.ext _ _ fun _ ↦ ?_; rw [coe_one]
  change X () * invOneSubCMulX () (0 : R) = X ()
  have h1 : invOneSubCMulX () (0 : R) = 1 := by
    simpa using one_sub_C_mul_X_mul_invOneSubCMulX (σ := Unit) () (0 : R)
  rw [h1, mul_one]

private lemma unitGeomAuto_mul {R : Type*} [CommRing R] (a b : R) :
    unitGeomAuto a * unitGeomAuto b = unitGeomAuto (a + b) := by
  refine DFunLike.ext _ _ fun _ ↦ ?_; rw [coe_mul, substComp_apply]
  change subst (unitGeomFun b) (X () * invOneSubCMulX () a) = X () * invOneSubCMulX () (a + b)
  have hb : HasSubst (unitGeomFun b) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp [unitGeomFun]
  rw [← substAlgHom_apply hb, map_mul, substAlgHom_apply hb, subst_X hb]
  set σa := substAlgHom hb (invOneSubCMulX () a)
  have hσa : (1 - C a * unitGeomFun b ()) * σa = 1 := by
    have h := congrArg (substAlgHom hb) (one_sub_C_mul_X_mul_invOneSubCMulX (σ := Unit) () a)
    rwa [map_mul, map_sub, map_one, map_mul, substAlgHom_apply hb, subst_C,
      substAlgHom_apply hb, subst_X hb] at h
  have hxb : (1 - C b * X ()) * unitGeomFun b () = X () := by
    calc (1 - C b * X ()) * (X () * invOneSubCMulX () b)
        = X () * ((1 - C b * X ()) * invOneSubCMulX () b) := by ring
      _ = X () := by rw [one_sub_C_mul_X_mul_invOneSubCMulX, mul_one]
  have hcomb : (1 - C (a + b) * X ()) * (unitGeomFun b () * σa) = X () := by
    have h1 : (1 - C b * X ()) * (1 - C a * unitGeomFun b ()) = 1 - C (a + b) * X () := by
      calc (1 - C b * X ()) * (1 - C a * unitGeomFun b ())
          = (1 - C b * X ()) - C a * ((1 - C b * X ()) * unitGeomFun b ()) := by ring
        _ = 1 - C (a + b) * X () := by rw [hxb, map_add]; ring
    calc (1 - C (a + b) * X ()) * (unitGeomFun b () * σa)
        = ((1 - C b * X ()) * unitGeomFun b ()) * ((1 - C a * unitGeomFun b ()) * σa) := by
          rw [← h1]; ring
      _ = X () := by rw [hxb, hσa, mul_one]
  calc unitGeomFun b () * σa
      = invOneSubCMulX () (a + b) * ((1 - C (a + b) * X ()) * (unitGeomFun b () * σa)) := by
        rw [← mul_assoc, mul_comm (invOneSubCMulX () (a + b)), one_sub_C_mul_X_mul_invOneSubCMulX,
          one_mul]
    _ = X () * invOneSubCMulX () (a + b) := by rw [hcomb, mul_comm]

private lemma unitGeomAuto_pow {R : Type*} [CommRing R] (m : ℕ) :
    unitGeomAuto (1 : R) ^ m = unitGeomAuto (m : R) := by
  induction m with
  | zero => simp [unitGeomAuto_zero]
  | succ m ih => rw [pow_succ, ih, unitGeomAuto_mul, Nat.cast_succ]

/-- **Characteristic-`p` sharpness of order rigidity (power-`p` form)**: for every `p ≥ 2`,
`CoordAuto Unit (ZMod p)` contains a non-identity element `φ ∈ K₁(Unit, ZMod p)` with
`φ ^ p = 1`. -/
theorem exists_mem_congruenceSubgroup_one_pow_eq_one_ne_one_zmod (p : ℕ) (hp : 2 ≤ p) :
    ∃ φ : CoordAuto Unit (ZMod p),
      φ ∈ congruenceSubgroup Unit (ZMod p) 1 ∧ φ ^ p = 1 ∧ φ ≠ 1 := by
  refine ⟨unitGeomAuto (1 : ZMod p), ?_, ?_, ?_⟩
  · rw [congruenceSubgroup_one, mem_ker_jacobianHom_iff]; exact originJacobian_unitGeomFun _
  · rw [unitGeomAuto_pow, ZMod.natCast_self, unitGeomAuto_zero]
  · intro heq
    have hc := congrArg (fun ψ : CoordAuto Unit (ZMod p) ↦ coeff (Finsupp.single () 2) (ψ ())) heq
    have hcoeff : coeff (Finsupp.single () 2) ((unitGeomAuto (1 : ZMod p) : CoordAuto Unit _) ()) =
        (1 : ZMod p) := coeff_single_two_X_mul_invOneSubCMulX () (1 : ZMod p)
    rw [hcoeff, coe_one, coeff_X, ite_eq_right (by
      intro h; have hv := congrArg (fun d : Unit →₀ ℕ ↦ d ()) h; simp at hv)] at hc
    have : Fact (1 < p) := ⟨by omega⟩; exact one_ne_zero hc

/-- **Characteristic-`p` sharpness of order rigidity (prime-field form)**: for every prime `p`,
over the characteristic-`p` field `ZMod p` there exists `φ : CoordAuto Unit (ZMod p)` of finite
order `p` with `jacobianHom φ = 1`, showing `orderOf φ ≠ orderOf (jacobianHom φ)`. -/
theorem exists_orderOf_ne_orderOf_jacobianHom_zmod (p : ℕ) [Fact p.Prime] :
    ∃ φ : CoordAuto Unit (ZMod p),
      IsOfFinOrder φ ∧ jacobianHom φ = 1 ∧ orderOf (jacobianHom φ) = 1 ∧
        orderOf φ = p ∧ orderOf φ ≠ orderOf (jacobianHom φ) := by
  have hp : Fact p.Prime := inferInstance
  obtain ⟨φ, hφ1, hφp, hφne⟩ :=
    exists_mem_congruenceSubgroup_one_pow_eq_one_ne_one_zmod p hp.out.two_le
  have hJ : jacobianHom φ = 1 := by rw [← MonoidHom.mem_ker, ← congruenceSubgroup_one]; exact hφ1
  have hord : orderOf φ = p :=
    (hp.out.eq_one_or_self_of_dvd (orderOf φ) (orderOf_dvd_of_pow_eq_one hφp)).resolve_left
      fun h1 ↦ hφne (orderOf_eq_one_iff.mp h1)
  refine ⟨φ, isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.out.pos, hφp⟩, hJ, by rw [hJ, orderOf_one],
    hord, by rw [hJ, orderOf_one, hord]; exact hp.out.ne_one⟩

end CharPSharpness

end OrderRigidity

/-! ### Section 1 integer remark and errata witnesses -/

section IntegerAndErrata

/-- Over `ℤ`, when `Fintype.card σ = 1`, no formal coordinate automorphism `φ : CoordAuto σ ℤ`
has finite order `> 2`. -/
theorem not_two_lt_orderOf_int_of_card_eq_one {σ : Type*} [Fintype σ] (hσ : Fintype.card σ = 1)
    (φ : CoordAuto σ ℤ) : ¬ 2 < orderOf φ := by
  classical
  intro hlt
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hσ
  have huniq : Unique σ := ⟨⟨i₀⟩, hi₀⟩
  have hdet_unit : IsUnit ((jacobianHom φ : Matrix σ σ ℤ) i₀ i₀) := by
    have hu := φ.isUnit_det_originJacobian
    rw [originJacobian_coe, Matrix.det_unique, hi₀ default] at hu; exact hu
  have hsq : (jacobianHom φ) ^ 2 = 1 := by
    ext i j; rw [hi₀ i, hi₀ j]
    change ((jacobianHom φ : Matrix σ σ ℤ) ^ 2) i₀ i₀ = (1 : Matrix σ σ ℤ) i₀ i₀
    rw [sq, Matrix.mul_apply, Fintype.sum_unique, hi₀ default, ← sq, Matrix.one_apply_eq]
    rcases Int.isUnit_iff.mp hdet_unit with h1 | h1 <;> simp [h1]
  have hφ2 : φ ^ 2 = 1 := eq_one_of_mem_ker_jacobianHom_of_pow_eq_one (by rw [map_pow, hsq])
    (by omega : 1 ≤ orderOf φ) (by rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])
  have hle : orderOf φ ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hφ2)
  omega

/-- For every nonempty finite index type `σ`, `CoordAuto σ ℤ` contains a nonlinear `2`-periodic
automorphism `φ` with `jacobianHom φ = -1` and `φ ≠ linearSection (jacobianHom φ)`. -/
theorem exists_orderOf_eq_two_ne_linearSection_int {σ : Type*} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] :
    ∃ φ : CoordAuto σ ℤ,
      orderOf φ = 2 ∧ jacobianHom φ = -1 ∧ φ ≠ linearSection (jacobianHom φ) := by
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  let u : MvPowerSeries σ ℤ := invOneSubCMulX i₀ (-1 : ℤ)
  have hu : (1 + X i₀) * u = 1 := by
    simpa [sub_neg_eq_add] using one_sub_C_mul_X_mul_invOneSubCMulX (σ := σ) i₀ (-1 : ℤ)
  let f : σ → MvPowerSeries σ ℤ := fun j ↦ if j = i₀ then -(X i₀ * u) else -X j
  have hf_cc : ∀ j, constantCoeff (f j) = 0 := fun j ↦ by
    by_cases hj : j = i₀ <;> simp [f, hj]
  have hf_J : originJacobian f = -1 := by
    ext i j; rw [originJacobian_eq_coeff_single, Matrix.neg_apply, Matrix.one_apply]
    by_cases hi : i = i₀
    · rw [hi]; dsimp only [f]
      rw [ite_eq_left rfl, map_neg, coeff_single_X_mul, constantCoeff_invOneSubCMulX]
      by_cases hj : i₀ = j <;> simp [hj, eq_comm]
    · dsimp only [f]; rw [ite_eq_right hi, map_neg, coeff_X]
      by_cases hij : i = j
      · rw [hij, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hij, ite_eq_right (fun h ↦ hij (Finsupp.single_left_inj
          (one_ne_zero (α := ℕ)) |>.mp h).symm), neg_zero]
  have hf_auto : IsFormalCoordAuto f := isFormalCoordAuto_iff_isUnit_det.mpr
    ⟨hf_cc, by rw [hf_J, Matrix.det_neg, Matrix.det_one, mul_one]
               exact ⟨⟨(-1) ^ Fintype.card σ, (-1) ^ Fintype.card σ,
                 by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow],
                 by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]⟩, rfl⟩⟩
  let φ : CoordAuto σ ℤ := ⟨f, hf_auto⟩
  have hφ_J : jacobianHom φ = -1 := by ext i j; rw [jacobianHom_apply, coe_mk, hf_J]; rfl
  have hφ2 : φ ^ 2 = 1 := by
    rw [sq]; refine DFunLike.ext _ _ fun j ↦ ?_; rw [coe_mul, coe_one, substComp_apply]
    change subst f (f j) = X j
    have hsf : HasSubst f := hasSubst_of_constantCoeff_zero hf_cc
    by_cases hj : j = i₀
    · rw [hj]; dsimp only [f]; rw [ite_eq_left rfl, ← substAlgHom_apply hsf, map_neg, map_mul,
        substAlgHom_X]; dsimp only [f]; rw [ite_eq_left rfl]
      have h1f : 1 + -(X i₀ * u) = u := by rw [← hu]; ring
      have hu_subst : u * substAlgHom hsf u = 1 := by
        have h := congrArg (substAlgHom hsf) hu
        rw [map_mul, map_add, map_one, substAlgHom_X] at h
        dsimp only [f] at h; rw [ite_eq_left rfl, h1f] at h; exact h
      have hsub_u : substAlgHom hsf u = 1 + X i₀ := by
        calc substAlgHom hsf u = ((1 + X i₀) * u) * substAlgHom hsf u := by rw [hu, one_mul]
          _ = (1 + X i₀) * (u * substAlgHom hsf u) := by ring
          _ = 1 + X i₀ := by rw [hu_subst, mul_one]
      rw [hsub_u]; calc -(-(X i₀ * u) * (1 + X i₀)) = X i₀ * ((1 + X i₀) * u) := by ring
        _ = X i₀ := by rw [hu, mul_one]
    · dsimp only [f]; rw [ite_eq_right hj, ← substAlgHom_apply hsf, map_neg, substAlgHom_X]
      dsimp only [f]; rw [ite_eq_right hj, neg_neg]
  have hφne1 : φ ≠ 1 := fun heq ↦ by
    have h1 := congrArg (fun g : Matrix.GeneralLinearGroup σ ℤ ↦ (g : Matrix σ σ ℤ) i₀ i₀)
      (by rw [← hφ_J, heq, map_one] : (-1 : Matrix.GeneralLinearGroup σ ℤ) = 1)
    simp at h1
  have hord : orderOf φ = 2 :=
    (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two (orderOf φ)
      (orderOf_dvd_of_pow_eq_one hφ2)).resolve_left fun h1 ↦ hφne1 (orderOf_eq_one_iff.mp h1)
  refine ⟨φ, hord, hφ_J, fun heq ↦ ?_⟩
  have hc := congrArg (fun γ : CoordAuto σ ℤ ↦ coeff (Finsupp.single i₀ 2) (γ i₀)) heq
  have hcoeff_lhs : coeff (Finsupp.single i₀ 2) ((φ : CoordAuto σ ℤ) i₀) = 1 := by
    change coeff (Finsupp.single i₀ 2) (f i₀) = 1
    dsimp only [f]; rw [ite_eq_left rfl, map_neg, coeff_single_two_X_mul_invOneSubCMulX, neg_neg]
  have hcoeff_rhs :
      coeff (Finsupp.single i₀ 2) ((linearSection (jacobianHom φ) : CoordAuto σ ℤ) i₀) = 0 := by
    rw [linearSection_apply, hφ_J, Units.val_neg, Units.val_one, linearFamily_apply, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hcx : coeff (Finsupp.single i₀ 2) (X j : MvPowerSeries σ ℤ) = 0 := by
      rw [coeff_X, ite_eq_right]; intro h; have hd := congrArg (fun d : σ →₀ ℕ ↦ d i₀) h
      by_cases hj : j = i₀ <;> simp [hj] at hd
    rw [Matrix.neg_apply, Matrix.one_apply, coeff_C_mul, hcx, mul_zero]
  rw [hcoeff_lhs, hcoeff_rhs] at hc; exact one_ne_zero hc

/-- Whenever `2 ≤ Fintype.card σ`, `CoordAuto σ ℤ` admits an automorphism `φ` whose Jacobian lies
in `SL_n(ℤ)` (`det = 1`) and whose exact order is `3 > 2`, refuting the integral period bound
`m ≤ 2` when `2 ≤ Fintype.card σ`. -/
theorem erratum_sl_int_exists_orderOf_eq_three {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hσ : 2 ≤ Fintype.card σ) :
    ∃ φ : CoordAuto σ ℤ,
      (jacobianHom φ : Matrix σ σ ℤ).det = 1 ∧ orderOf φ = 3 ∧ 2 < orderOf φ := by
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card σ)
  let M : Matrix σ σ ℤ := Matrix.of fun i j ↦
    if i = i₀ then (if j = i₁ then -1 else 0)
    else if i = i₁ then (if j = i₀ then 1 else if j = i₁ then -1 else 0)
    else if i = j then 1 else 0
  have hM3 : M ^ 3 = 1 := by
    have hmul_row : ∀ (N : Matrix σ σ ℤ) (i j : σ),
        (M * N) i j =
          if i = i₀ then -N i₁ j else if i = i₁ then N i₀ j - N i₁ j else N i j := by
      intro N i j; rw [Matrix.mul_apply]
      by_cases hi0 : i = i₀
      · rw [hi0, ite_eq_left rfl, Finset.sum_eq_single i₁]
        · simp [M]
        · intro k _ hk; simp [M, hk]
        · intro hi; exact absurd (Finset.mem_univ i₁) hi
      · by_cases hi1 : i = i₁
        · rw [hi1, ite_eq_right hne.symm, ite_eq_left rfl,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Finset.sum_eq_single i₁]
          · simp [M, hne.symm, sub_eq_add_neg]
          · intro k hk hk1; simp [M, hne.symm, (Finset.mem_erase.mp hk).1, hk1]
          · intro hk; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩) hk
        · rw [ite_eq_right hi0, ite_eq_right hi1, Finset.sum_eq_single i]
          · simp [M, hi0, hi1]
          · intro k _ hki; simp [M, hi0, hi1, hki.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
    have hM_i0 : ∀ j, M i₀ j = if j = i₁ then -1 else 0 := fun j ↦ by simp [M]
    have hM_i1 : ∀ j, M i₁ j = if j = i₀ then 1 else if j = i₁ then -1 else 0 := fun j ↦ by
      simp [M, hne.symm]
    ext i j; rw [pow_succ, pow_succ, pow_one, mul_assoc]
    by_cases hi0 : i = i₀
    · rw [hi0, hmul_row, ite_eq_left rfl, hmul_row, ite_eq_right hne.symm, ite_eq_left rfl, hM_i0,
        hM_i1, Matrix.one_apply]
      by_cases hj0 : j = i₀
      · rw [hj0]; simp [hne]
      · by_cases hj1 : j = i₁
        · rw [hj1]; simp [hne, hne.symm]
        · simp [hj0, hj1, Ne.symm hj0]
    · by_cases hi1 : i = i₁
      · rw [hi1, hmul_row, ite_eq_right hne.symm, ite_eq_left rfl, hmul_row, ite_eq_left rfl,
          hmul_row, ite_eq_right hne.symm, ite_eq_left rfl, hM_i0, Matrix.one_apply]
        by_cases hj0 : j = i₀
        · rw [hj0]; simp [hne, hne.symm]
        · by_cases hj1 : j = i₁
          · rw [hj1]; simp; ring
          · simp [hj1, Ne.symm hj1]
      · rw [hmul_row, ite_eq_right hi0, ite_eq_right hi1, hmul_row, ite_eq_right hi0,
          ite_eq_right hi1, Matrix.one_apply]
        by_cases hij : i = j
        · rw [← hij]; simp [M, hi0, hi1]
        · simp [M, hi0, hi1, hij]
  let P : Matrix.GeneralLinearGroup σ ℤ :=
    ⟨M, M ^ 2, by rw [← pow_succ', hM3], by rw [← pow_succ, hM3]⟩
  let φ : CoordAuto σ ℤ := linearSection P
  have hP3 : P ^ 3 = 1 := Units.ext hM3
  have hφ3 : φ ^ 3 = 1 := by dsimp only [φ]; rw [← map_pow, hP3, map_one]
  have hφne1 : φ ≠ 1 := fun heq ↦ by
    have hc := congrArg (fun γ : CoordAuto σ ℤ ↦ (jacobianHom γ : Matrix σ σ ℤ) i₁ i₀) heq
    rw [show jacobianHom φ = P from jacobianHom_linearSection P, map_one] at hc
    change M i₁ i₀ = (1 : Matrix σ σ ℤ) i₁ i₀ at hc; simp [M, hne.symm] at hc
  have hord : orderOf φ = 3 :=
    (Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 3) (orderOf φ)
      (orderOf_dvd_of_pow_eq_one hφ3)).resolve_left fun h1' ↦ hφne1 (orderOf_eq_one_iff.mp h1')
  have hdet : M.det = 1 := by
    have hd3 : M.det ^ 3 = 1 := by rw [← Matrix.det_pow, hM3, Matrix.det_one]
    nlinarith [sq_nonneg (2 * M.det + 1)]
  exact ⟨φ, by rw [jacobianHom_linearSection]; exact hdet, hord, by omega⟩

/-- The degree-`2` polynomial automorphism `φ(x, y) = (-x + xy, -y + x^2)` in `CoordAuto (Fin 2) ℤ`
has `jacobianHom φ = -1` and satisfies `(φ^2)_{\le 2} = X`, yet the degree-`3` homogeneous
component `((φ_{\le 2})^2)_3` has `x^3`-coefficient `-1`, which is odd — refuting evenness of
all higher `2`-periodic recurrence coefficients in dimension `2`. -/
theorem erratum_two_periodic_deg_three_coeff_odd :
    ∃ φ : CoordAuto (Fin 2) ℤ,
      (jacobianHom φ : Matrix (Fin 2) (Fin 2) ℤ) = (-1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      truncTotalFamily 2 ((φ ^ 2 : CoordAuto (Fin 2) ℤ) : Fin 2 → MvPowerSeries (Fin 2) ℤ) = X ∧
      ¬ Even (coeff (Finsupp.single 0 3)
        (homogCompFamily 3
          (substCompIter (truncTotalFamily 2 (φ : Fin 2 → MvPowerSeries (Fin 2) ℤ)) 2) 0)) := by
  let f : Fin 2 → MvPowerSeries (Fin 2) ℤ := ![-(X 0) + X 0 * X 1, -(X 1) + X 0 ^ 2]
  have hf_cc : ∀ i, constantCoeff (f i) = 0 := fun i ↦ by fin_cases i <;> simp [f]
  have hmon : ∀ (a b : ℕ) (d : Fin 2 →₀ ℕ),
      coeff d ((X 0 : MvPowerSeries (Fin 2) ℤ) ^ a * X 1 ^ b) =
        if d = Finsupp.single 0 a + Finsupp.single 1 b then 1 else 0 := fun a b d ↦ by
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul, coeff_monomial]
  have hf_J : originJacobian f = (-1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j; rw [originJacobian_eq_coeff_single, Matrix.smul_apply, Matrix.one_apply]
    have h01 : ∀ k : Fin 2, coeff (Finsupp.single k 1) (X 0 * X 1 : MvPowerSeries (Fin 2) ℤ) = 0 :=
      fun k ↦ by simpa using (hmon 1 1 (Finsupp.single k 1)).trans (ite_eq_right fun h ↦ by
        have hd := congrArg Finsupp.degree h; simp at hd)
    have h00 : ∀ k : Fin 2, coeff (Finsupp.single k 1) (X 0 ^ 2 : MvPowerSeries (Fin 2) ℤ) = 0 :=
      fun k ↦ by rw [coeff_X_pow, ite_eq_right]; intro h; have hd := congrArg Finsupp.degree h
                 simp at hd
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [f, coeff_X, Finsupp.single_eq_single_iff, h01, h00]
  let φ : CoordAuto (Fin 2) ℤ := ⟨f, isFormalCoordAuto_iff_isUnit_det.mpr
    ⟨hf_cc, by rw [hf_J, Matrix.det_smul, Matrix.det_one, mul_one]; simp⟩⟩
  have hφ_trunc : truncTotalFamily 2 (φ : Fin 2 → MvPowerSeries (Fin 2) ℤ) = f := by
    funext i; ext d; rw [coeff_truncTotalFamily]
    split_ifs with hd
    · rfl
    · have hhigh : ∀ a b : ℕ, a + b ≤ 2 →
          coeff d ((X 0 : MvPowerSeries (Fin 2) ℤ) ^ a * X 1 ^ b) = 0 := fun a b hab ↦ by
        rw [hmon, ite_eq_right]; rintro rfl; simp at hd; omega
      fin_cases i <;> dsimp
      · have h1 := hhigh 1 0 (by decide); have h2 := hhigh 1 1 (by decide)
        simp only [pow_one, pow_zero, mul_one] at h1 h2; simp [f, h1, h2]
      · have h1 := hhigh 0 1 (by decide); have h2 := hhigh 2 0 (by decide)
        simp only [pow_one, pow_zero, one_mul, mul_one] at h1 h2; simp [f, h1, h2]
  have hs : HasSubst f := hasSubst_of_constantCoeff_zero hf_cc
  have hcomp0 : substComp f f 0 = X 0 - X 0 ^ 3 - X 0 * X 1 ^ 2 + X 0 ^ 3 * X 1 := by
    rw [substComp_apply]; dsimp only [f]
    rw [Matrix.cons_val_zero, ← substAlgHom_apply hs, map_add, map_neg, map_mul,
      substAlgHom_apply hs, substAlgHom_apply hs, subst_X hs, subst_X hs]
    dsimp only [f]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hcomp1 : substComp f f 1 = X 1 - 2 * X 0 ^ 2 * X 1 + X 0 ^ 2 * X 1 ^ 2 := by
    rw [substComp_apply]; dsimp only [f]
    rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, ← substAlgHom_apply hs, map_add, map_neg,
      map_pow, substAlgHom_apply hs, substAlgHom_apply hs, subst_X hs, subst_X hs]
    dsimp only [f]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hf2 : substCompIter (φ : Fin 2 → MvPowerSeries (Fin 2) ℤ) 2 = substComp f f := by
    rw [substCompIter_succ, substCompIter_one]; rfl
  refine ⟨φ, by rw [jacobianHom_apply, coe_mk, hf_J], ?_, ?_⟩
  · rw [coordAuto_coe_pow, hf2]
    funext i; ext d; rw [coeff_truncTotalFamily]
    split_ifs with hd
    · have hkill : ∀ a b : ℕ, 3 ≤ a + b →
          coeff d ((X 0 : MvPowerSeries (Fin 2) ℤ) ^ a * X 1 ^ b) = 0 := fun a b hab ↦ by
        rw [hmon, ite_eq_right]; rintro rfl; simp at hd; omega
      revert i; rw [Fin.forall_fin_two]; constructor
      · rw [hcomp0, map_add, map_sub, map_sub,
          show coeff d (X 0 ^ 3 : MvPowerSeries (Fin 2) ℤ) = 0 from by
            simpa using hkill 3 0 (by decide),
          show coeff d (X 0 * X 1 ^ 2 : MvPowerSeries (Fin 2) ℤ) = 0 from by
            simpa using hkill 1 2 (by decide),
          show coeff d (X 0 ^ 3 * X 1 : MvPowerSeries (Fin 2) ℤ) = 0 from by
            simpa using hkill 3 1 (by decide), sub_zero, sub_zero, add_zero]
      · rw [hcomp1, map_add, map_sub, mul_assoc,
          show (2 : MvPowerSeries (Fin 2) ℤ) = C 2 by simp, coeff_C_mul,
          show coeff d (X 0 ^ 2 * X 1 : MvPowerSeries (Fin 2) ℤ) = 0 from by
            simpa using hkill 2 1 (by decide),
          hkill 2 2 (by decide), mul_zero, sub_zero, add_zero]
    · have hX : ∀ k : Fin 2, coeff d (X k : MvPowerSeries (Fin 2) ℤ) = 0 := fun k ↦ by
        rw [coeff_X, ite_eq_right]; rintro rfl; simp at hd
      exact (hX i).symm
  · have hstep2 : substCompIter f 2 = substComp f f := by rw [substCompIter_succ, substCompIter_one]
    rw [hφ_trunc, hstep2, coeff_homogCompFamily, ite_eq_left (by simp), hcomp0]
    have hcoeff0 : coeff (Finsupp.single 0 3) (X 0 : MvPowerSeries (Fin 2) ℤ) = 0 := by
      simpa using (hmon 1 0 (Finsupp.single 0 3)).trans (ite_eq_right fun h ↦ by
        have hd := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h; simp at hd)
    have hcoeff3 : coeff (Finsupp.single 0 3) (X 0 ^ 3 : MvPowerSeries (Fin 2) ℤ) = 1 := by
      rw [coeff_X_pow, ite_eq_left rfl]
    have hcoeff012 : coeff (Finsupp.single 0 3) (X 0 * X 1 ^ 2 : MvPowerSeries (Fin 2) ℤ) = 0 := by
      simpa using (hmon 1 2 (Finsupp.single 0 3)).trans (ite_eq_right fun h ↦ by
        have hd := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h; simp at hd)
    have hcoeff31 : coeff (Finsupp.single 0 3) (X 0 ^ 3 * X 1 : MvPowerSeries (Fin 2) ℤ) = 0 := by
      simpa using (hmon 3 1 (Finsupp.single 0 3)).trans (ite_eq_right fun h ↦ by
        have hd := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h; simp at hd)
    rw [map_add, map_sub, map_sub, hcoeff0, hcoeff3, hcoeff012, hcoeff31]; norm_num

end IntegerAndErrata

end Papers.arxiv_2206_05525

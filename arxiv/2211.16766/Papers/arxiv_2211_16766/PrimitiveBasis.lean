module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Jing, Aixian Zhang, Keqin Feng,
   "Arithmetic autocorrelation distribution of binary $m$-sequences", arXiv:2211.16766 (v1),
   https://arxiv.org/abs/2211.16766v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicEvaluation

import Mathlib.FieldTheory.Finite.Trace

/-!
# Finite Fields of Characteristic Two, Primitive Power Bases, and Trace-Equation Counting

Infrastructure for binary finite fields $\mathbb{F}_{2^m}$, primitive power bases
$\{1, \pi, \dots, \pi^{m - 1}\}$, $\mathbb{F}_2$-linear trace-equation fiber counts, and the
basis expansion of $(1 + \pi^\tau)^{-1}$ used in the arithmetic autocorrelation analysis of binary
$m$-sequences (`main.tex`, Sections 1 and 3):

1. **Finite fields of order $2^m$**: `Papers.arxiv_2211_16766.natCard_eq_two_pow_of_finrank`,
   `Papers.arxiv_2211_16766.two_eq_zero_of_algebra_zmod_two`,
   `Papers.arxiv_2211_16766.add_self_eq_zero_of_algebra_zmod_two`,
   `Papers.arxiv_2211_16766.algebraMap_trace_eq_sum_two_pow`, and
   `Papers.arxiv_2211_16766.trace_mul_ne_zero_of_ne_zero`.
2. **Primitive power bases**: `Papers.arxiv_2211_16766.adjoin_primitive_eq_top`,
   `Papers.arxiv_2211_16766.natDegree_minpoly_primitive`,
   `Papers.arxiv_2211_16766.coeff_zero_minpoly_primitive`,
   `Papers.arxiv_2211_16766.basisPrimitivePow`,
   `Papers.arxiv_2211_16766.basisPrimitivePow_apply`,
   `Papers.arxiv_2211_16766.linearIndependent_primitive_pow_fin`, and
   `Papers.arxiv_2211_16766.linearIndependent_one_primitive_pow`.
3. **Trace-equation counting**: `Papers.arxiv_2211_16766.traceEvalMap`,
   `Papers.arxiv_2211_16766.traceEvalMap_def`,
   `Papers.arxiv_2211_16766.traceEvalMap_apply`,
   `Papers.arxiv_2211_16766.traceEvalMap_surjective`,
   `Papers.arxiv_2211_16766.le_finrank_of_linearIndependent`,
   `Papers.arxiv_2211_16766.natCard_fiber_traceEvalMap_eq_of_finite`,
   `Papers.arxiv_2211_16766.natCard_fiber_traceEvalMap_eq`,
   `Papers.arxiv_2211_16766.natCard_traceEvalMap_and_sum_eq`, and
   `Papers.arxiv_2211_16766.natCard_traceEvalMap_two`.
4. **Basis expansion and bijection for $(1 + \pi^\tau)^{-1}$**:
   `Papers.arxiv_2211_16766.one_add_pow_ne_zero`,
   `Papers.arxiv_2211_16766.inv_one_add_pow_ne_zero`,
   `Papers.arxiv_2211_16766.inv_one_add_pow_ne_one`,
   `Papers.arxiv_2211_16766.invOneAddTauEquiv`,
   `Papers.arxiv_2211_16766.invOneAddTauEquiv_apply`,
   `Papers.arxiv_2211_16766.invOneAddTauEquiv_symm`,
   `Papers.arxiv_2211_16766.pow_invOneAddTauEquiv_symm`,
   `Papers.arxiv_2211_16766.invOneAddRepr`,
   `Papers.arxiv_2211_16766.invOneAddRepr_def`,
   `Papers.arxiv_2211_16766.invOneAddRepr_sum_eq`,
   `Papers.arxiv_2211_16766.invOneAddExp`,
   `Papers.arxiv_2211_16766.invOneAddExp_def`,
   `Papers.arxiv_2211_16766.one_le_invOneAddExp`,
   `Papers.arxiv_2211_16766.invOneAddExp_lt`,
   `Papers.arxiv_2211_16766.invOneAddExp_le_sub_one`,
   `Papers.arxiv_2211_16766.invOneAddRepr_invOneAddExp`,
   `Papers.arxiv_2211_16766.invOneAddRepr_eq_zero_of_lt`,
   `Papers.arxiv_2211_16766.inv_one_add_pow_eq_sum_invOneAddExp`,
   `Papers.arxiv_2211_16766.invOneAddConst`,
   `Papers.arxiv_2211_16766.invOneAddConst_def`,
   `Papers.arxiv_2211_16766.invOneAddRepr_eq_of_repr`,
   `Papers.arxiv_2211_16766.invOneAddExp_eq_of_repr`,
   `Papers.arxiv_2211_16766.invOneAddConst_eq_of_repr`,
   `Papers.arxiv_2211_16766.natCard_invOneAddExp_and_const`, and
   `Papers.arxiv_2211_16766.card_filter_invOneAddExp_and_const`.

## Main declarations

* `Papers.arxiv_2211_16766.natCard_eq_two_pow_of_finrank`,
  `Papers.arxiv_2211_16766.two_eq_zero_of_algebra_zmod_two`,
  `Papers.arxiv_2211_16766.add_self_eq_zero_of_algebra_zmod_two`,
  `Papers.arxiv_2211_16766.algebraMap_trace_eq_sum_two_pow`,
  `Papers.arxiv_2211_16766.trace_mul_ne_zero_of_ne_zero`.
* `Papers.arxiv_2211_16766.adjoin_primitive_eq_top`,
  `Papers.arxiv_2211_16766.natDegree_minpoly_primitive`,
  `Papers.arxiv_2211_16766.coeff_zero_minpoly_primitive`,
  `Papers.arxiv_2211_16766.basisPrimitivePow`,
  `Papers.arxiv_2211_16766.basisPrimitivePow_apply`,
  `Papers.arxiv_2211_16766.linearIndependent_primitive_pow_fin`,
  `Papers.arxiv_2211_16766.linearIndependent_one_primitive_pow`.
* `Papers.arxiv_2211_16766.traceEvalMap`,
  `Papers.arxiv_2211_16766.traceEvalMap_def`,
  `Papers.arxiv_2211_16766.traceEvalMap_apply`,
  `Papers.arxiv_2211_16766.traceEvalMap_surjective`,
  `Papers.arxiv_2211_16766.le_finrank_of_linearIndependent`,
  `Papers.arxiv_2211_16766.natCard_fiber_traceEvalMap_eq_of_finite`,
  `Papers.arxiv_2211_16766.natCard_fiber_traceEvalMap_eq`,
  `Papers.arxiv_2211_16766.natCard_traceEvalMap_and_sum_eq`,
  `Papers.arxiv_2211_16766.natCard_traceEvalMap_two`.
* `Papers.arxiv_2211_16766.one_add_pow_ne_zero`,
  `Papers.arxiv_2211_16766.inv_one_add_pow_ne_zero`,
  `Papers.arxiv_2211_16766.inv_one_add_pow_ne_one`,
  `Papers.arxiv_2211_16766.invOneAddTauEquiv`,
  `Papers.arxiv_2211_16766.invOneAddTauEquiv_apply`,
  `Papers.arxiv_2211_16766.invOneAddTauEquiv_symm`,
  `Papers.arxiv_2211_16766.pow_invOneAddTauEquiv_symm`,
  `Papers.arxiv_2211_16766.invOneAddRepr`,
  `Papers.arxiv_2211_16766.invOneAddRepr_def`,
  `Papers.arxiv_2211_16766.invOneAddRepr_sum_eq`,
  `Papers.arxiv_2211_16766.invOneAddExp`,
  `Papers.arxiv_2211_16766.invOneAddExp_def`,
  `Papers.arxiv_2211_16766.one_le_invOneAddExp`,
  `Papers.arxiv_2211_16766.invOneAddExp_lt`,
  `Papers.arxiv_2211_16766.invOneAddExp_le_sub_one`,
  `Papers.arxiv_2211_16766.invOneAddRepr_invOneAddExp`,
  `Papers.arxiv_2211_16766.invOneAddRepr_eq_zero_of_lt`,
  `Papers.arxiv_2211_16766.inv_one_add_pow_eq_sum_invOneAddExp`,
  `Papers.arxiv_2211_16766.invOneAddConst`,
  `Papers.arxiv_2211_16766.invOneAddConst_def`,
  `Papers.arxiv_2211_16766.invOneAddRepr_eq_of_repr`,
  `Papers.arxiv_2211_16766.invOneAddExp_eq_of_repr`,
  `Papers.arxiv_2211_16766.invOneAddConst_eq_of_repr`,
  `Papers.arxiv_2211_16766.natCard_invOneAddExp_and_const`,
  `Papers.arxiv_2211_16766.card_filter_invOneAddExp_and_const`.

## Source correspondence

* `main.tex`:
  * Section 1 (`\label{sec1}`, `L144-L170`): finite field trace and pattern distribution
    foundations.
  * Section 3 (`\label{sec3}`, `L641-L644`, `L767-L781`): primitive power-basis expansion and
    bijection for `(1 + π ^ τ)⁻¹`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_16766

open Finset Module Polynomial

/-! ### Finite fields of order `2 ^ m` -/

section FiniteFieldCharTwo

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In any field extending `ZMod 2`, the natural number `2` casts to `0`. -/
theorem two_eq_zero_of_algebra_zmod_two : (2 : F) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) F) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]

/-- In any field extending `ZMod 2`, every element satisfies `x + x = 0`. -/
theorem add_self_eq_zero_of_algebra_zmod_two (x : F) : x + x = 0 := by
  rw [← two_mul, two_eq_zero_of_algebra_zmod_two, zero_mul]

private lemma one_add_add_self_of_algebra_zmod_two (x : F) : 1 + (x + 1) = x := by
  rw [add_comm x 1, ← add_assoc, add_self_eq_zero_of_algebra_zmod_two, zero_add]

section Finite

variable [Finite F]

/-- A finite field of dimension `m` over `ZMod 2` has cardinality `2 ^ m`. -/
theorem natCard_eq_two_pow_of_finrank {m : ℕ} (hF : Module.finrank (ZMod 2) F = m) :
    Nat.card F = 2 ^ m := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F), Nat.card_zmod, hF]

/-- The trace from a finite field `F` of dimension `m` over `ZMod 2` equals the Frobenius sum
`∑ i ∈ Finset.range m, x ^ (2 ^ i)` after embedding into `F`. -/
theorem algebraMap_trace_eq_sum_two_pow {m : ℕ} (hF : Module.finrank (ZMod 2) F = m) (x : F) :
    algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F x) =
      ∑ i ∈ Finset.range m, x ^ (2 ^ i) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F x, hF, Nat.card_zmod]

/-- Nondegeneracy of the trace pairing on a finite field extending `ZMod 2`: every nonzero `a : F`
admits `b : F` with `Algebra.trace (ZMod 2) F (a * b) ≠ 0`. -/
theorem trace_mul_ne_zero_of_ne_zero {a : F} (ha : a ≠ 0) :
    ∃ b : F, Algebra.trace (ZMod 2) F (a * b) ≠ 0 := by
  have htr : Algebra.trace (ZMod 2) F ≠ 0 := Algebra.trace_ne_zero (ZMod 2) F
  have hex : ∃ c : F, Algebra.trace (ZMod 2) F c ≠ 0 := by
    by_contra hc
    push Not at hc
    exact htr (LinearMap.ext hc)
  obtain ⟨c, hc⟩ := hex
  refine ⟨a⁻¹ * c, ?_⟩
  rwa [mul_inv_cancel_left₀ ha]

end Finite

end FiniteFieldCharTwo

/-! ### Primitive elements and the primitive power basis -/

private lemma ne_zero_of_isPrimitiveRoot {F : Type*} [Field F] {m : ℕ} (hpos : 0 < m) {π : F}
    (hπ : IsPrimitiveRoot π (2 ^ m - 1)) : π ≠ 0 := by
  have hne : 2 ^ m - 1 ≠ 0 := by
    have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow hpos.ne' 2
    omega
  exact hπ.ne_zero hne

section PrimitivePowerBasis

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The powers `1` and `π ^ τ` are linearly independent over `ZMod 2` whenever `π` is a primitive
`(2 ^ m - 1)`-th root of unity and `1 ≤ τ < 2 ^ m - 1`. -/
theorem linearIndependent_one_primitive_pow {m : ℕ} {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ m - 1) :
    LinearIndependent (ZMod 2) ![1, π ^ τ] := by
  have hm : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    rw [hm', pow_zero] at hτ2
    omega
  have hπ0 : π ≠ 0 := ne_zero_of_isPrimitiveRoot hm hπ
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [Fin.sum_univ_two] at ha
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ha
  rcases zmod_two_eq_zero_or_one (a 0) with h0 | h0 <;>
    rcases zmod_two_eq_zero_or_one (a 1) with h1 | h1
  · intro i
    fin_cases i <;> assumption
  · simp only [h0, zero_smul, zero_add, h1, one_smul] at ha
    exact absurd ha (pow_ne_zero τ hπ0)
  · simp only [h0, one_smul, h1, zero_smul, add_zero] at ha
    exact absurd ha one_ne_zero
  · simp only [h0, h1, one_smul] at ha
    have hpow : π ^ τ = 1 := by
      have hadd := congrArg (1 + ·) ha
      rw [← add_assoc, add_self_eq_zero_of_algebra_zmod_two (1 : F), zero_add, add_zero] at hadd
      exact hadd
    exact absurd hpow (hπ.pow_ne_one_of_pos_of_lt (by omega) hτ2)

variable [Finite F]

/-- A primitive `(2 ^ m - 1)`-th root of unity generates `F` over `ZMod 2` as an intermediate
field. -/
theorem adjoin_primitive_eq_top {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) :
    IntermediateField.adjoin (ZMod 2) ({π} : Set F) = ⊤ := by
  classical
  have hm : 0 < m := hF ▸ Module.finrank_pos
  have hπ0 : π ≠ 0 := ne_zero_of_isPrimitiveRoot hm hπ
  let E := IntermediateField.adjoin (ZMod 2) ({π} : Set F)
  let f : Option (Fin (2 ^ m - 1)) → E
    | none => 0
    | some i => ⟨π ^ i.1, pow_mem (IntermediateField.mem_adjoin_simple_self (ZMod 2) π) i.1⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j => exact absurd (congrArg Subtype.val hxy).symm (pow_ne_zero j.1 hπ0)
    | some i =>
      cases y with
      | none => exact absurd (congrArg Subtype.val hxy) (pow_ne_zero i.1 hπ0)
      | some j =>
        exact congrArg some (Fin.ext (hπ.pow_inj i.isLt j.isLt (congrArg Subtype.val hxy)))
  have hcard_le : 2 ^ m ≤ Nat.card E := by
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    calc
      2 ^ m = (2 ^ m - 1) + 1 := (Nat.sub_add_cancel h2m).symm
      _ = Nat.card (Option (Fin (2 ^ m - 1))) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
      _ ≤ Nat.card E := Nat.card_le_card_of_injective f hf_inj
  have := Fintype.ofFinite F
  have hsub : (Finset.univ.filter (fun x : F ↦ x ∈ E)).card = (Finset.univ : Finset F).card := by
    refine le_antisymm (Finset.card_le_univ _) ?_
    have hE : Nat.card E = (Finset.univ.filter (fun x : F ↦ x ∈ E)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hE, Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_eq_two_pow_of_finrank hF]
    exact hcard_le
  have huniv : Finset.univ.filter (fun x : F ↦ x ∈ E) = Finset.univ :=
    Finset.eq_univ_of_card _ hsub
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Finset.univ.filter (fun x : F ↦ x ∈ E) := by
    rw [huniv]
    exact Finset.mem_univ x
  exact (Finset.mem_filter.mp hx).2

/-- The minimal polynomial over `ZMod 2` of a primitive `(2 ^ m - 1)`-th root of unity in `F`
has degree `m`. -/
theorem natDegree_minpoly_primitive {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) :
    (minpoly (ZMod 2) π).natDegree = m := by
  have hint : IsIntegral (ZMod 2) π := Algebra.IsIntegral.isIntegral π
  have heq : IntermediateField.adjoin (ZMod 2) ({π} : Set F) = ⊤ :=
    adjoin_primitive_eq_top hF hπ
  have hpb := (PowerBasis.ofAdjoinSimpleEqTop hint heq).finrank
  rw [PowerBasis.ofAdjoinSimpleEqTop_dim hint heq, hF] at hpb
  exact hpb.symm

/-- The minimal polynomial over `ZMod 2` of a primitive `(2 ^ m - 1)`-th root of unity in `F`
has constant coefficient `1`. -/
theorem coeff_zero_minpoly_primitive {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) :
    (minpoly (ZMod 2) π).coeff 0 = 1 := by
  have hm : 0 < m := hF ▸ Module.finrank_pos
  have hπ0 : π ≠ 0 := ne_zero_of_isPrimitiveRoot hm hπ
  have hint : IsIntegral (ZMod 2) π := Algebra.IsIntegral.isIntegral π
  have hne : (minpoly (ZMod 2) π).coeff 0 ≠ 0 := by
    intro hzero
    have hdvd : X ∣ minpoly (ZMod 2) π := Polynomial.X_dvd_iff.mpr hzero
    have hirr : Irreducible (minpoly (ZMod 2) π) := minpoly.irreducible hint
    obtain ⟨q, hq⟩ := hdvd
    rcases hirr.isUnit_or_isUnit hq with hX | hqU
    · exact Polynomial.not_isUnit_X hX
    · have hq0 : q = C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hqU)
      have hlc := (minpoly.monic hint).leadingCoeff
      rw [hq, hq0, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul,
        Polynomial.leadingCoeff_C] at hlc
      have hq1 : q = 1 := by rw [hq0, hlc, map_one]
      rw [hq1, mul_one] at hq
      have haev := minpoly.aeval (ZMod 2) π
      rw [hq, aeval_X] at haev
      exact hπ0 haev
  rcases zmod_two_eq_zero_or_one ((minpoly (ZMod 2) π).coeff 0) with h | h
  · exact absurd h hne
  · exact h

/-- The `ZMod 2`-basis `{1, π, …, π ^ (m - 1)}` of `F` induced by a primitive `(2 ^ m - 1)`-th
root of unity `π`. -/
noncomputable def basisPrimitivePow {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) :
    Basis (Fin m) (ZMod 2) F :=
  (PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral π)
    (adjoin_primitive_eq_top hF hπ)).basis.reindex
    (finCongr ((PowerBasis.ofAdjoinSimpleEqTop_dim (Algebra.IsIntegral.isIntegral π)
      (adjoin_primitive_eq_top hF hπ)).trans (natDegree_minpoly_primitive hF hπ)))

/-- Evaluation of `basisPrimitivePow` at index `i : Fin m` is `π ^ (i : ℕ)`. -/
@[simp]
theorem basisPrimitivePow_apply {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (i : Fin m) :
    basisPrimitivePow hF hπ i = π ^ (i : ℕ) := by
  have hint : IsIntegral (ZMod 2) π := Algebra.IsIntegral.isIntegral π
  have heq : IntermediateField.adjoin (ZMod 2) ({π} : Set F) = ⊤ :=
    adjoin_primitive_eq_top hF hπ
  let hpb := PowerBasis.ofAdjoinSimpleEqTop hint heq
  change (hpb.basis.reindex (finCongr ((PowerBasis.ofAdjoinSimpleEqTop_dim hint heq).trans
    (natDegree_minpoly_primitive hF hπ)))) i = π ^ (i : ℕ)
  rw [Basis.reindex_apply, hpb.basis_eq_pow, PowerBasis.ofAdjoinSimpleEqTop_gen]
  simp

/-- For any `l ≤ m`, the first `l` powers `1, π, …, π ^ (l - 1)` are linearly independent over
`ZMod 2`. -/
theorem linearIndependent_primitive_pow_fin {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {l : ℕ} (hl : l ≤ m) :
    LinearIndependent (ZMod 2) (fun j : Fin l ↦ π ^ (j : ℕ)) := by
  have hli := (basisPrimitivePow hF hπ).linearIndependent.comp (Fin.castLE hl)
    (Fin.castLE_injective hl)
  convert hli using 1
  ext j
  simp

end PrimitivePowerBasis

/-! ### General `ZMod 2`-linear trace-equation counting -/

section TraceEvalMap

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The `ZMod 2`-linear map sending `y : F` to the tuple of traces
`(Algebra.trace (ZMod 2) F (v j * y))_j`. -/
noncomputable def traceEvalMap {ι : Type*} (v : ι → F) : F →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun y j := Algebra.trace (ZMod 2) F (v j * y)
  map_add' y₁ y₂ := funext fun j ↦ by rw [mul_add, map_add, Pi.add_apply]
  map_smul' a y := funext fun j ↦ by
    rw [Algebra.mul_smul_comm, map_smul, Pi.smul_apply, RingHom.id_apply]

/-- Defining formula for `traceEvalMap v y`. -/
theorem traceEvalMap_def {ι : Type*} (v : ι → F) (y : F) :
    traceEvalMap v y = fun j ↦ Algebra.trace (ZMod 2) F (v j * y) := by rfl

/-- Coordinate evaluation of `traceEvalMap v y`. -/
@[simp, grind =]
theorem traceEvalMap_apply {ι : Type*} (v : ι → F) (y : F) (j : ι) :
    traceEvalMap v y j = Algebra.trace (ZMod 2) F (v j * y) := by rfl

variable [Finite F]

/-- If `v : ι → F` is linearly independent over `ZMod 2` on a finite index type `ι`, then
`traceEvalMap v` is surjective. -/
theorem traceEvalMap_surjective {ι : Type*} [Finite ι] {v : ι → F}
    (hv : LinearIndependent (ZMod 2) v) :
    Function.Surjective (traceEvalMap v) := by
  classical
  have := Fintype.ofFinite ι
  rw [← LinearMap.range_eq_top, ← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
  intro φ hφ
  have hφ_eval : ∀ y : F, φ (traceEvalMap v y) = 0 := fun y ↦
    (Submodule.mem_dualAnnihilator φ).mp hφ _ (LinearMap.mem_range_self _ y)
  let w : ι → ZMod 2 := fun j ↦ φ (Pi.single j 1)
  have hpi : ∀ x : ι → ZMod 2, φ x = ∑ j : ι, x j * w j := by
    intro x
    have hx : x = ∑ j : ι, x j • Pi.single j (1 : ZMod 2) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hsum : ∀ y : F, Algebra.trace (ZMod 2) F ((∑ j : ι, w j • v j) * y) = 0 := by
    intro y
    rw [Finset.sum_mul, map_sum]
    calc
      ∑ j : ι, Algebra.trace (ZMod 2) F ((w j • v j) * y)
          = ∑ j : ι, w j * Algebra.trace (ZMod 2) F (v j * y) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
      _ = ∑ j : ι, traceEvalMap v y j * w j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [traceEvalMap_apply, mul_comm]
      _ = φ (traceEvalMap v y) := (hpi _).symm
      _ = 0 := hφ_eval y
  have ha0 : ∑ j : ι, w j • v j = 0 := by
    by_contra hne
    obtain ⟨b, hb⟩ := trace_mul_ne_zero_of_ne_zero hne
    exact hb (hsum b)
  have hw0 : ∀ j : ι, w j = 0 := Fintype.linearIndependent_iff.mp hv w ha0
  apply LinearMap.ext
  intro x
  rw [hpi x, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hw0 j, mul_zero]

/-- If `v : ι → F` is `ZMod 2`-linearly independent for a finite index type `ι`, then every fiber
of `traceEvalMap v` has cardinality `2 ^ (m - Nat.card ι)`. -/
theorem natCard_fiber_traceEvalMap_eq_of_finite {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {ι : Type*} [Finite ι] {v : ι → F} (hv : LinearIndependent (ZMod 2) v) (c : ι → ZMod 2) :
    Nat.card { y : F // ∀ j : ι, Algebra.trace (ZMod 2) F (v j * y) = c j } =
      2 ^ (m - Nat.card ι) := by
  classical
  have := Fintype.ofFinite ι
  have hsurj : Function.Surjective (traceEvalMap v) := traceEvalMap_surjective hv
  have hrange : LinearMap.range (traceEvalMap v) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := (traceEvalMap v).finrank_range_add_finrank_ker
  rw [hrange, finrank_top, hF, Module.finrank_pi] at hrk
  have hker_dim :
      Module.finrank (ZMod 2) (LinearMap.ker (traceEvalMap v)) = m - Fintype.card ι := by
    omega
  obtain ⟨y₀, hy₀⟩ := hsurj c
  let e : { y : F // ∀ j : ι, Algebra.trace (ZMod 2) F (v j * y) = c j } ≃
      LinearMap.ker (traceEvalMap v) :=
    { toFun := fun y ↦ ⟨y.1 - y₀, by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero, hy₀]
        ext j
        exact y.2 j⟩
      invFun := fun z ↦ ⟨y₀ + z.1, fun j ↦ by
        have hz : traceEvalMap v z.1 = 0 := LinearMap.mem_ker.mp z.2
        have hadd := congrFun (map_add (traceEvalMap v) y₀ z.1) j
        rw [hy₀, hz, Pi.add_apply, Pi.zero_apply, add_zero, traceEvalMap_apply] at hadd
        exact hadd⟩
      left_inv := fun y ↦ Subtype.ext (by ring)
      right_inv := fun z ↦ Subtype.ext (by ring) }
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hker_dim,
    Nat.card_eq_fintype_card]

/-- If `v : Fin k → F` is linearly independent over `ZMod 2`, then `k ≤ m`. -/
theorem le_finrank_of_linearIndependent {m k : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {v : Fin k → F} (hv : LinearIndependent (ZMod 2) v) : k ≤ m := by
  simpa [hF] using hv.fintype_card_le_finrank

/-- For `v : Fin k → F` linearly independent over `ZMod 2` and any target `c : Fin k → ZMod 2`,
the solution set `{ y : F // ∀ j, trace (v j * y) = c j }` has cardinality `2 ^ (m - k)`. -/
theorem natCard_fiber_traceEvalMap_eq {m k : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {v : Fin k → F} (hv : LinearIndependent (ZMod 2) v) (c : Fin k → ZMod 2) :
    Nat.card { y : F // ∀ j : Fin k, Algebra.trace (ZMod 2) F (v j * y) = c j } =
      2 ^ (m - k) := by
  simpa using natCard_fiber_traceEvalMap_eq_of_finite hF hv c

/-- Counting solutions to a linearly independent trace system augmented with one linear combination
equation `(∑ j, a j • v j) * y` having target trace `d`. -/
theorem natCard_traceEvalMap_and_sum_eq {m k : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {v : Fin k → F} (hv : LinearIndependent (ZMod 2) v)
    (a c : Fin k → ZMod 2) (d : ZMod 2) :
    Nat.card { y : F // (∀ j : Fin k, Algebra.trace (ZMod 2) F (v j * y) = c j) ∧
      Algebra.trace (ZMod 2) F ((∑ j : Fin k, a j • v j) * y) = d } =
      if d = ∑ j : Fin k, a j * c j then 2 ^ (m - k) else 0 := by
  have hlin : ∀ y : F, (∀ j : Fin k, Algebra.trace (ZMod 2) F (v j * y) = c j) →
      Algebra.trace (ZMod 2) F ((∑ j : Fin k, a j • v j) * y) = ∑ j : Fin k, a j * c j := by
    intro y hy
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul, hy j]
  split_ifs with hd
  · let e : { y : F // (∀ j : Fin k, Algebra.trace (ZMod 2) F (v j * y) = c j) ∧
        Algebra.trace (ZMod 2) F ((∑ j : Fin k, a j • v j) * y) = d } ≃
        { y : F // ∀ j : Fin k, Algebra.trace (ZMod 2) F (v j * y) = c j } :=
      Equiv.subtypeEquivRight fun y ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hlin y h).trans hd.symm⟩⟩
    rw [Nat.card_congr e, natCard_fiber_traceEvalMap_eq hF hv c]
  · have hemp : IsEmpty { y : F // (∀ j : Fin k, Algebra.trace (ZMod 2) F (v j * y) = c j) ∧
        Algebra.trace (ZMod 2) F ((∑ j : Fin k, a j • v j) * y) = d } :=
      ⟨fun ⟨y, hy1, hy2⟩ ↦ hd (hy2.symm.trans (hlin y hy1))⟩
    exact Nat.card_of_isEmpty

/-- Two-equation specialization of `natCard_fiber_traceEvalMap_eq`: when `![u, v]` is linearly
independent over `ZMod 2`, any pair `(c, d)` of trace values occurs `2 ^ (m - 2)` times. -/
theorem natCard_traceEvalMap_two {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {u v : F} (huv : LinearIndependent (ZMod 2) ![u, v]) (c d : ZMod 2) :
    Nat.card { y : F // Algebra.trace (ZMod 2) F (u * y) = c ∧
      Algebra.trace (ZMod 2) F (v * y) = d } = 2 ^ (m - 2) := by
  let e : { y : F // Algebra.trace (ZMod 2) F (u * y) = c ∧
      Algebra.trace (ZMod 2) F (v * y) = d } ≃
      { y : F // ∀ j : Fin 2, Algebra.trace (ZMod 2) F (![u, v] j * y) = ![c, d] j } :=
    Equiv.subtypeEquivRight fun y ↦ by
      rw [Fin.forall_fin_two]
      rfl
  rw [Nat.card_congr e, natCard_fiber_traceEvalMap_eq hF huv ![c, d]]

end TraceEvalMap

/-! ### Basis representation and bijection for `(1 + π ^ τ)⁻¹` -/

section InvOneAddPow

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- When `π` is a primitive `(2 ^ m - 1)`-th root of unity and `1 ≤ τ < 2 ^ m - 1`, `1 + π ^ τ`
is nonzero. -/
theorem one_add_pow_ne_zero {m : ℕ} {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ m - 1) :
    1 + π ^ τ ≠ 0 := by
  intro hzero
  have hpow : π ^ τ = 1 := by
    have hadd := congrArg (1 + ·) hzero
    rw [← add_assoc, add_self_eq_zero_of_algebra_zmod_two (1 : F), zero_add, add_zero] at hadd
    exact hadd
  exact absurd hpow (hπ.pow_ne_one_of_pos_of_lt (by omega) hτ2)

/-- When `π` is a primitive `(2 ^ m - 1)`-th root of unity and `1 ≤ τ < 2 ^ m - 1`,
`(1 + π ^ τ)⁻¹` is nonzero. -/
theorem inv_one_add_pow_ne_zero {m : ℕ} {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ m - 1) :
    (1 + π ^ τ)⁻¹ ≠ 0 :=
  inv_ne_zero (one_add_pow_ne_zero hπ hτ1 hτ2)

end InvOneAddPow

section InvOneAddPowField

variable {F : Type*} [Field F]

/-- When `π` is a primitive `(2 ^ m - 1)`-th root of unity and `1 ≤ τ < 2 ^ m - 1`,
`(1 + π ^ τ)⁻¹` is not equal to `1`. -/
theorem inv_one_add_pow_ne_one {m : ℕ} {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ m - 1) :
    (1 + π ^ τ)⁻¹ ≠ 1 := by
  have hm : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    rw [hm', pow_zero] at hτ2
    omega
  have hπ0 : π ≠ 0 := ne_zero_of_isPrimitiveRoot hm hπ
  intro hone
  have h1 : 1 + π ^ τ = 1 := inv_eq_one.mp hone
  have h0 : π ^ τ = 0 := by simpa using h1
  exact absurd h0 (pow_ne_zero τ hπ0)

end InvOneAddPowField

section InvOneAddPowEquiv

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [Finite F]

private lemma exists_lt_pow_eq_of_ne_zero {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {u : F} (hu : u ≠ 0) :
    ∃ τ : ℕ, τ < 2 ^ m - 1 ∧ π ^ τ = u := by
  have hm : 0 < m := hF ▸ Module.finrank_pos
  have hπ0 : π ≠ 0 := ne_zero_of_isPrimitiveRoot hm hπ
  let g : Fin (2 ^ m - 1) → Fˣ := fun i ↦ Units.mk0 (π ^ (i : ℕ)) (pow_ne_zero (i : ℕ) hπ0)
  have hg_inj : Function.Injective g := fun i j hij ↦
    Fin.ext (hπ.pow_inj i.isLt j.isLt (congrArg Units.val hij))
  have hcard : Fintype.card (Fin (2 ^ m - 1)) = Nat.card Fˣ := by
    rw [Fintype.card_fin, Nat.card_units, natCard_eq_two_pow_of_finrank hF]
  have := Fintype.ofFinite Fˣ
  have hg_surj : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, by rw [hcard, Nat.card_eq_fintype_card]⟩ |>.2
  obtain ⟨i, hi⟩ := hg_surj (Units.mk0 u hu)
  exact ⟨i.1, i.2, congrArg Units.val hi⟩

/-- Bijection between exponents `τ ∈ Finset.Ico 1 (2 ^ m - 1)` and elements of `F \ {0, 1}`,
sending `τ` to `(1 + π ^ τ)⁻¹`. -/
noncomputable def invOneAddTauEquiv {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) :
    { τ : ℕ // τ ∈ Finset.Ico 1 (2 ^ m - 1) } ≃ { x : F // x ≠ 0 ∧ x ≠ 1 } :=
  let toFun : { τ : ℕ // τ ∈ Finset.Ico 1 (2 ^ m - 1) } → { x : F // x ≠ 0 ∧ x ≠ 1 } :=
    fun τ ↦
      have hτ := Finset.mem_Ico.mp τ.2
      ⟨(1 + π ^ (τ : ℕ))⁻¹,
        inv_one_add_pow_ne_zero hπ hτ.1 hτ.2,
        inv_one_add_pow_ne_one hπ hτ.1 hτ.2⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · intro τ₁ τ₂ hτ
      have hval := congrArg Subtype.val hτ
      dsimp [toFun] at hval
      have hpow : π ^ (τ₁ : ℕ) = π ^ (τ₂ : ℕ) := add_left_cancel (inv_inj.mp hval)
      exact Subtype.ext (hπ.pow_inj (Finset.mem_Ico.mp τ₁.2).2 (Finset.mem_Ico.mp τ₂.2).2 hpow)
    · rintro ⟨x, hx0, hx1⟩
      have hu : x⁻¹ + 1 ≠ 0 := by
        intro hzero
        have hxinv : x⁻¹ = 1 := by
          have hadd := congrArg (· + (1 : F)) hzero
          rw [add_assoc, add_self_eq_zero_of_algebra_zmod_two (1 : F), add_zero, zero_add] at hadd
          exact hadd
        exact hx1 (inv_eq_one.mp hxinv)
      obtain ⟨τ, hτ_lt, hτ_eq⟩ := exists_lt_pow_eq_of_ne_zero hF hπ hu
      have hτ_pos : 1 ≤ τ := by
        by_contra h0
        have hτ0 : τ = 0 := by omega
        rw [hτ0, pow_zero] at hτ_eq
        exact hx0 (inv_eq_zero.mp (add_right_cancel (hτ_eq.symm.trans (zero_add (1 : F)).symm)))
      refine ⟨⟨τ, Finset.mem_Ico.mpr ⟨hτ_pos, hτ_lt⟩⟩, Subtype.ext ?_⟩
      dsimp [toFun]
      rw [hτ_eq, one_add_add_self_of_algebra_zmod_two, inv_inv]
  Equiv.ofBijective toFun hbij

/-- Forward evaluation of `invOneAddTauEquiv`. -/
@[simp, grind =]
theorem invOneAddTauEquiv_apply {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    (τ : { τ : ℕ // τ ∈ Finset.Ico 1 (2 ^ m - 1) }) :
    (invOneAddTauEquiv hF hπ τ : F) = (1 + π ^ (τ : ℕ))⁻¹ := by rfl

/-- Characterization of `(invOneAddTauEquiv hF hπ).symm x`: `(1 + π ^ τ)⁻¹ = x`. -/
theorem invOneAddTauEquiv_symm {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    (x : { x : F // x ≠ 0 ∧ x ≠ 1 }) :
    (1 + π ^ ((invOneAddTauEquiv hF hπ).symm x : ℕ))⁻¹ = (x : F) := by
  have happ := congrArg Subtype.val ((invOneAddTauEquiv hF hπ).apply_symm_apply x)
  rwa [invOneAddTauEquiv_apply] at happ

/-- Power characterization of `(invOneAddTauEquiv hF hπ).symm x`: `π ^ τ = x⁻¹ + 1`. -/
theorem pow_invOneAddTauEquiv_symm {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    (x : { x : F // x ≠ 0 ∧ x ≠ 1 }) :
    π ^ ((invOneAddTauEquiv hF hπ).symm x : ℕ) = (x : F)⁻¹ + 1 := by
  have hinv := congrArg Inv.inv (invOneAddTauEquiv_symm hF hπ x)
  rw [inv_inv] at hinv
  have hadd := congrArg (· + (1 : F)) hinv
  rw [add_comm (1 : F) _, add_assoc, add_self_eq_zero_of_algebra_zmod_two (1 : F),
    add_zero] at hadd
  exact hadd

/-- The `i`-th coordinate of `(1 + π ^ τ)⁻¹` in the primitive power basis
`basisPrimitivePow hF hπ`. -/
noncomputable def invOneAddRepr {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ : ℕ) (i : Fin m) : ZMod 2 :=
  (basisPrimitivePow hF hπ).repr ((1 + π ^ τ)⁻¹) i

/-- Defining equation for `invOneAddRepr`. -/
theorem invOneAddRepr_def {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ : ℕ) (i : Fin m) :
    invOneAddRepr hF hπ τ i = (basisPrimitivePow hF hπ).repr ((1 + π ^ τ)⁻¹) i := by rfl

/-- Basis expansion of `(1 + π ^ τ)⁻¹` in terms of `invOneAddRepr`. -/
theorem invOneAddRepr_sum_eq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ : ℕ) :
    ∑ i : Fin m, invOneAddRepr hF hπ τ i • π ^ (i : ℕ) = (1 + π ^ τ)⁻¹ := by
  have hsum := (basisPrimitivePow hF hπ).sum_repr ((1 + π ^ τ)⁻¹)
  convert hsum using 2 with i
  rw [invOneAddRepr_def, basisPrimitivePow_apply]

/-- The largest index `i < m` whose coordinate in `(1 + π ^ τ)⁻¹` is `1` (or `0` if none). -/
noncomputable def invOneAddExp {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter (fun i ↦ invOneAddRepr hF hπ τ i = 1)).sup Fin.val

/-- Defining equation for `invOneAddExp`. -/
theorem invOneAddExp_def {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ : ℕ) :
    invOneAddExp hF hπ τ =
      ((Finset.univ : Finset (Fin m)).filter
        (fun i ↦ invOneAddRepr hF hπ τ i = 1)).sup Fin.val := by rfl

/-- Upper bound `invOneAddExp hF hπ τ < m`. -/
theorem invOneAddExp_lt {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ : ℕ) :
    invOneAddExp hF hπ τ < m := by
  have hm : 0 < m := hF ▸ Module.finrank_pos
  rw [invOneAddExp_def]
  exact (Finset.sup_lt_iff hm).mpr fun i _ ↦ i.isLt

/-- Upper bound `invOneAddExp hF hπ τ ≤ m - 1`. -/
theorem invOneAddExp_le_sub_one {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ : ℕ) :
    invOneAddExp hF hπ τ ≤ m - 1 :=
  Nat.le_sub_one_of_lt (invOneAddExp_lt hF hπ τ)

/-- Every basis coordinate of `(1 + π ^ τ)⁻¹` above `invOneAddExp hF hπ τ` vanishes. -/
theorem invOneAddRepr_eq_zero_of_lt {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ : ℕ) (j : Fin m)
    (hj : invOneAddExp hF hπ τ < (j : ℕ)) :
    invOneAddRepr hF hπ τ j = 0 := by
  rcases zmod_two_eq_zero_or_one (invOneAddRepr hF hπ τ j) with h0 | h1
  · exact h0
  · exfalso
    have hle : (j : ℕ) ≤ invOneAddExp hF hπ τ := by
      rw [invOneAddExp_def]
      exact Finset.le_sup (f := Fin.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
    omega

private lemma sum_fin_eq_sum_range {M : Type*} [AddCommMonoid M] (m : ℕ) (f : Fin m → M) :
    ∑ i : Fin m, f i = ∑ i ∈ Finset.range m, if h : i < m then f ⟨i, h⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if h : i < m then f ⟨i, h⟩ else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma sum_fin_split_at {M : Type*} [AddCommMonoid M] {m e : ℕ} (he : e < m)
    (f : Fin m → M) (hf : ∀ j : Fin m, e < (j : ℕ) → f j = 0) :
    ∑ j : Fin m, f j =
      (∑ i ∈ Finset.range e, if h : i < m then f ⟨i, h⟩ else 0) + f ⟨e, he⟩ := by
  rw [sum_fin_eq_sum_range]
  have hsplit : Finset.range m = Finset.range (e + 1) ∪ Finset.Ico (e + 1) m := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.succ_le_of_lt he)]
  have hdisj : Disjoint (Finset.range (e + 1)) (Finset.Ico (e + 1) m) := by
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 (e + 1) m
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ i ∈ Finset.Ico (e + 1) m,
      (if h : i < m then f ⟨i, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    rw [dite_eq_left hi2, hf ⟨i, hi2⟩ (by simpa using hi1)]
  rw [htail, add_zero, Finset.sum_range_succ, dite_eq_left he]

/-- When `1 ≤ τ < 2 ^ m - 1`, `invOneAddExp hF hπ τ` is at least `1`. -/
theorem one_le_invOneAddExp {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ m - 1) :
    1 ≤ invOneAddExp hF hπ τ := by
  have hm : 0 < m := hF ▸ Module.finrank_pos
  by_contra h0
  have he0 : invOneAddExp hF hπ τ = 0 := by omega
  have hsum := invOneAddRepr_sum_eq hF hπ τ
  rw [sum_fin_eq_sum_range, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm)] at hsum
  · rw [dite_eq_left hm, pow_zero] at hsum
    rcases zmod_two_eq_zero_or_one (invOneAddRepr hF hπ τ ⟨0, hm⟩) with hc | hc
    · rw [hc, zero_smul] at hsum
      exact inv_one_add_pow_ne_zero hπ hτ1 hτ2 hsum.symm
    · rw [hc, one_smul] at hsum
      exact inv_one_add_pow_ne_one hπ hτ1 hτ2 hsum.symm
  · intro i hi hi0
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hgt : invOneAddExp hF hπ τ < i := by rw [he0]; omega
    rw [dite_eq_left hi_lt, invOneAddRepr_eq_zero_of_lt hF hπ τ ⟨i, hi_lt⟩ hgt, zero_smul]

/-- When `1 ≤ τ < 2 ^ m - 1`, the coordinate of `(1 + π ^ τ)⁻¹` at index `invOneAddExp hF hπ τ`
is `1`. -/
theorem invOneAddRepr_invOneAddExp {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ m - 1) :
    invOneAddRepr hF hπ τ ⟨invOneAddExp hF hπ τ, invOneAddExp_lt hF hπ τ⟩ = 1 := by
  let s : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter (fun i ↦ invOneAddRepr hF hπ τ i = 1)
  have hsne : s.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsup : invOneAddExp hF hπ τ = 0 := by
      rw [invOneAddExp_def]
      change s.sup Fin.val = 0
      rw [hne, Finset.sup_empty]
      rfl
    exact absurd (one_le_invOneAddExp hF hπ hτ1 hτ2) (by omega)
  obtain ⟨i, hi, hisup⟩ := Finset.exists_mem_eq_sup s hsne Fin.val
  have heq : i = ⟨invOneAddExp hF hπ τ, invOneAddExp_lt hF hπ τ⟩ := Fin.ext hisup.symm
  rw [← heq]
  exact (Finset.mem_filter.mp hi).2

/-- Truncated basis expansion of `(1 + π ^ τ)⁻¹` up to the top nonzero power `π ^ e` (`e =
invOneAddExp hF hπ τ`). -/
theorem inv_one_add_pow_eq_sum_invOneAddExp {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ m - 1) :
    (1 + π ^ τ)⁻¹ =
      (∑ i ∈ Finset.range (invOneAddExp hF hπ τ),
        (if h : i < m then invOneAddRepr hF hπ τ ⟨i, h⟩ else 0) • π ^ i) +
        π ^ invOneAddExp hF hπ τ := by
  set e := invOneAddExp hF hπ τ
  have he_lt : e < m := invOneAddExp_lt hF hπ τ
  have hsum := (invOneAddRepr_sum_eq hF hπ τ).symm
  rw [sum_fin_split_at he_lt _ (fun j hj ↦ by
    rw [invOneAddRepr_eq_zero_of_lt hF hπ τ j hj, zero_smul])] at hsum
  rw [invOneAddRepr_invOneAddExp hF hπ hτ1 hτ2, one_smul] at hsum
  refine hsum.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_m : i < m := lt_trans (Finset.mem_range.mp hi) he_lt
  rw [dite_eq_left hi_m, dite_eq_left hi_m]

/-- The constant term `b₀` of `(1 + π ^ τ)⁻¹` in the primitive power basis
`basisPrimitivePow hF hπ`. -/
noncomputable def invOneAddConst {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ : ℕ) : ZMod 2 :=
  invOneAddRepr hF hπ τ ⟨0, hF ▸ Module.finrank_pos⟩

/-- Defining equation for `invOneAddConst`. -/
theorem invOneAddConst_def {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (τ : ℕ) :
    invOneAddConst hF hπ τ = invOneAddRepr hF hπ τ ⟨0, hF ▸ Module.finrank_pos⟩ := by rfl

private lemma repr_sum_range_add_pow {m e' : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) (he : e' < m) (c : ℕ → ZMod 2) (j : Fin m) :
    (basisPrimitivePow hF hπ).repr ((∑ i ∈ Finset.range e', c i • π ^ i) + π ^ e') j =
      if (j : ℕ) < e' then c j else if (j : ℕ) = e' then 1 else 0 := by
  let d : Fin m → ZMod 2 := fun k ↦
    if (k : ℕ) < e' then c k else if (k : ℕ) = e' then 1 else 0
  have hsum : ∑ k : Fin m, d k • basisPrimitivePow hF hπ k =
      (∑ i ∈ Finset.range e', c i • π ^ i) + π ^ e' := by
    rw [sum_fin_split_at he _ (fun k hk ↦ by
      have hk1 : ¬((k : ℕ) < e') := by omega
      have hk2 : ¬((k : ℕ) = e') := by omega
      change d k • basisPrimitivePow hF hπ k = 0
      dsimp [d]
      rw [ite_eq_right hk1, ite_eq_right hk2, zero_smul])]
    have hde : d ⟨e', he⟩ = 1 := by
      dsimp [d]
      simp
    rw [hde, one_smul, basisPrimitivePow_apply]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < e' := Finset.mem_range.mp hi
    have hi_m : i < m := lt_trans hi_lt he
    rw [dite_eq_left hi_m, basisPrimitivePow_apply]
    have hdi : d ⟨i, hi_m⟩ = c i := by
      dsimp [d]
      simp [hi_lt]
    rw [hdi]
  change (basisPrimitivePow hF hπ).coord j ((∑ i ∈ Finset.range e', c i • π ^ i) + π ^ e') = _
  rw [← hsum, map_sum, Finset.sum_eq_single j]
  · simp only [Basis.coord_apply, map_smul, Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
    rfl
  · intro k _ hkj
    simp only [Basis.coord_apply, map_smul, Basis.repr_self, Finsupp.single_eq_of_ne hkj.symm,
      smul_eq_mul, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Uniqueness of coordinates in `basisPrimitivePow`: any representation
`(1 + π ^ τ)⁻¹ = (∑ i ∈ Finset.range e', c i • π ^ i) + π ^ e'` with `e' ≤ m - 1`
determines every coordinate `invOneAddRepr hF hπ τ j`. -/
theorem invOneAddRepr_eq_of_repr {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ e' : ℕ}
    (he2 : e' ≤ m - 1) {c : ℕ → ZMod 2}
    (hrepr : (1 + π ^ τ)⁻¹ = (∑ i ∈ Finset.range e', c i • π ^ i) + π ^ e') (j : Fin m) :
    invOneAddRepr hF hπ τ j =
      if (j : ℕ) < e' then c j else if (j : ℕ) = e' then 1 else 0 := by
  have hm : 0 < m := hF ▸ Module.finrank_pos
  have he_lt : e' < m := by omega
  rw [invOneAddRepr_def, hrepr]
  exact repr_sum_range_add_pow hF hπ he_lt c j

/-- Uniqueness of the top exponent `invOneAddExp`: any representation
`(1 + π ^ τ)⁻¹ = (∑ i ∈ Finset.range e', c i • π ^ i) + π ^ e'` with `e' ≤ m - 1`
forces `invOneAddExp hF hπ τ = e'`. -/
theorem invOneAddExp_eq_of_repr {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ e' : ℕ}
    (he2 : e' ≤ m - 1) {c : ℕ → ZMod 2}
    (hrepr : (1 + π ^ τ)⁻¹ = (∑ i ∈ Finset.range e', c i • π ^ i) + π ^ e') :
    invOneAddExp hF hπ τ = e' := by
  have hm : 0 < m := hF ▸ Module.finrank_pos
  have he_lt : e' < m := by omega
  have hcoord := invOneAddRepr_eq_of_repr hF hπ he2 hrepr
  rw [invOneAddExp_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j hj ↦ ?_
    have hj1 : invOneAddRepr hF hπ τ j = 1 := (Finset.mem_filter.mp hj).2
    rw [hcoord j] at hj1
    by_contra hgt
    have hne1 : ¬((j : ℕ) < e') := by omega
    have hne2 : ¬((j : ℕ) = e') := by omega
    rw [ite_eq_right hne1, ite_eq_right hne2] at hj1
    exact zero_ne_one hj1
  · have hmem : (⟨e', he_lt⟩ : Fin m) ∈
        (Finset.univ : Finset (Fin m)).filter (fun i ↦ invOneAddRepr hF hπ τ i = 1) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hcoord ⟨e', he_lt⟩]
      simp
    exact Finset.le_sup (f := Fin.val) hmem

/-- Uniqueness of the constant term `invOneAddConst`: any representation
`(1 + π ^ τ)⁻¹ = (∑ i ∈ Finset.range e', c i • π ^ i) + π ^ e'` with `1 ≤ e' ≤ m - 1`
forces `invOneAddConst hF hπ τ = c 0`. -/
theorem invOneAddConst_eq_of_repr {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ e' : ℕ}
    (he1 : 1 ≤ e') (he2 : e' ≤ m - 1) {c : ℕ → ZMod 2}
    (hrepr : (1 + π ^ τ)⁻¹ = (∑ i ∈ Finset.range e', c i • π ^ i) + π ^ e') :
    invOneAddConst hF hπ τ = c 0 := by
  have hm : 0 < m := hF ▸ Module.finrank_pos
  rw [invOneAddConst_def, invOneAddRepr_eq_of_repr hF hπ he2 hrepr ⟨0, hm⟩]
  change (if (0 : ℕ) < e' then c (0 : ℕ) else if (0 : ℕ) = e' then 1 else 0) = c 0
  rw [ite_eq_left (Nat.succ_le_iff.mp he1)]

/-- Number of exponents `τ ∈ Finset.Ico 1 (2 ^ m - 1)` having top degree `invOneAddExp hF hπ τ = e`
and constant term `invOneAddConst hF hπ τ = b₀` equals `2 ^ (e - 1)`. -/
theorem natCard_invOneAddExp_and_const {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {e : ℕ}
    (he1 : 1 ≤ e) (he2 : e ≤ m - 1) (b₀ : ZMod 2) :
    Nat.card { τ : ℕ // τ ∈ Finset.Ico 1 (2 ^ m - 1) ∧
      invOneAddExp hF hπ τ = e ∧ invOneAddConst hF hπ τ = b₀ } = 2 ^ (e - 1) := by
  have hm : 0 < m := hF ▸ Module.finrank_pos
  have he_lt : e < m := by omega
  let coeffFn (b : Fin (e - 1) → ZMod 2) : ℕ → ZMod 2 := fun i ↦
    if i = 0 then b₀ else if h : i - 1 < e - 1 then b ⟨i - 1, h⟩ else 0
  let elemOf (b : Fin (e - 1) → ZMod 2) : F :=
    (∑ i ∈ Finset.range e, coeffFn b i • π ^ i) + π ^ e
  have hrepr_e : ∀ b, (basisPrimitivePow hF hπ).repr (elemOf b) ⟨e, he_lt⟩ = 1 := by
    intro b
    rw [repr_sum_range_add_pow hF hπ he_lt (coeffFn b) ⟨e, he_lt⟩]
    simp
  have elemOf_ne_zero : ∀ b, elemOf b ≠ 0 := by
    intro b hz
    have h1 := hrepr_e b
    rw [hz, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1
  have elemOf_ne_one : ∀ b, elemOf b ≠ 1 := by
    intro b hone
    have h1 := hrepr_e b
    have h0 : (1 : F) = basisPrimitivePow hF hπ ⟨0, hm⟩ := by simp
    rw [hone, h0, Basis.repr_self] at h1
    have hne : (⟨0, hm⟩ : Fin m) ≠ ⟨e, he_lt⟩ := by
      intro h
      have h0e := congrArg Fin.val h
      change (0 : ℕ) = e at h0e
      omega
    rw [Finsupp.single_eq_of_ne hne.symm] at h1
    exact zero_ne_one h1
  let S := { τ : ℕ // τ ∈ Finset.Ico 1 (2 ^ m - 1) ∧
    invOneAddExp hF hπ τ = e ∧ invOneAddConst hF hπ τ = b₀ }
  let fwd : S → (Fin (e - 1) → ZMod 2) := fun τ i ↦
    invOneAddRepr hF hπ τ.1 ⟨(i : ℕ) + 1, by omega⟩
  let bwd : (Fin (e - 1) → ZMod 2) → S := fun b ↦
    let x : { x : F // x ≠ 0 ∧ x ≠ 1 } := ⟨elemOf b, elemOf_ne_zero b, elemOf_ne_one b⟩
    let τ := (invOneAddTauEquiv hF hπ).symm x
    have hinv : (1 + π ^ (τ : ℕ))⁻¹ = elemOf b := invOneAddTauEquiv_symm hF hπ x
    ⟨τ.1, τ.2,
      invOneAddExp_eq_of_repr hF hπ he2 hinv,
      by
        have hc := invOneAddConst_eq_of_repr hF hπ he1 he2 hinv
        dsimp [coeffFn] at hc
        exact hc⟩
  let equiv : S ≃ (Fin (e - 1) → ZMod 2) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun ⟨τ, hτ_mem, hτ_e, hτ_c⟩ ↦ by
        have hτ := Finset.mem_Ico.mp hτ_mem
        have hinv := inv_one_add_pow_eq_sum_invOneAddExp hF hπ hτ.1 hτ.2
        rw [hτ_e] at hinv
        have hsum_eq : elemOf (fwd ⟨τ, hτ_mem, hτ_e, hτ_c⟩) = (1 + π ^ τ)⁻¹ := by
          rw [hinv]
          dsimp [elemOf]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_lt : i < e := Finset.mem_range.mp hi
          have hi_m : i < m := lt_trans hi_lt he_lt
          rw [dite_eq_left hi_m]
          by_cases hi0 : i = 0
          · subst hi0
            dsimp [coeffFn]
            rw [← hτ_c, invOneAddConst_def]
          · dsimp [coeffFn, fwd]
            have hi_sub : i - 1 < e - 1 := by omega
            rw [ite_eq_right hi0, dite_eq_left hi_sub]
            have hidx : (⟨i - 1 + 1, by omega⟩ : Fin m) = ⟨i, hi_m⟩ :=
              Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0))
            rw [hidx]
        have hsub : (⟨τ, hτ_mem⟩ : { t : ℕ // t ∈ Finset.Ico 1 (2 ^ m - 1) }) =
            (invOneAddTauEquiv hF hπ).symm
              ⟨elemOf (fwd ⟨τ, hτ_mem, hτ_e, hτ_c⟩),
                elemOf_ne_zero _, elemOf_ne_one _⟩ := by
          apply (invOneAddTauEquiv hF hπ).injective
          apply Subtype.ext
          rw [invOneAddTauEquiv_apply, (invOneAddTauEquiv hF hπ).apply_symm_apply]
          exact hsum_eq.symm
        exact Subtype.ext (congrArg (fun z : { t : ℕ // t ∈ Finset.Ico 1 (2 ^ m - 1) } ↦ z.1)
          hsub.symm)
      right_inv := fun b ↦ by
        ext i
        dsimp [fwd, bwd]
        have hinv : (1 + π ^ ((invOneAddTauEquiv hF hπ).symm
            ⟨elemOf b, elemOf_ne_zero b, elemOf_ne_one b⟩ : ℕ))⁻¹ = elemOf b :=
          invOneAddTauEquiv_symm hF hπ _
        have hrepr := invOneAddRepr_eq_of_repr hF hπ he2 hinv ⟨(i : ℕ) + 1, by omega⟩
        have hi_lt : (i : ℕ) + 1 < e := by
          have := i.isLt
          omega
        rw [hrepr, Fin.val_mk, ite_eq_left hi_lt]
        dsimp [coeffFn]
        rw [ite_eq_left i.isLt] }
  rw [Nat.card_congr equiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- `Finset.filter` cardinality form of `natCard_invOneAddExp_and_const`: the number of
`τ ∈ Finset.Ico 1 (2 ^ m - 1)` with `invOneAddExp hF hπ τ = e` and
`invOneAddConst hF hπ τ = b₀` equals `2 ^ (e - 1)`. -/
theorem card_filter_invOneAddExp_and_const {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {e : ℕ}
    (he1 : 1 ≤ e) (he2 : e ≤ m - 1) (b₀ : ZMod 2) :
    ((Finset.Ico 1 (2 ^ m - 1)).filter
      (fun τ ↦ invOneAddExp hF hπ τ = e ∧ invOneAddConst hF hπ τ = b₀)).card = 2 ^ (e - 1) := by
  classical
  let s := (Finset.Ico 1 (2 ^ m - 1)).filter
    (fun τ ↦ invOneAddExp hF hπ τ = e ∧ invOneAddConst hF hπ τ = b₀)
  let eqv : { τ : ℕ // τ ∈ s } ≃ { τ : ℕ // τ ∈ Finset.Ico 1 (2 ^ m - 1) ∧
      invOneAddExp hF hπ τ = e ∧ invOneAddConst hF hπ τ = b₀ } :=
    Equiv.subtypeEquivRight fun τ ↦ Finset.mem_filter
  rw [← Fintype.card_coe s, ← Nat.card_eq_fintype_card, Nat.card_congr eqv]
  exact natCard_invOneAddExp_and_const hF hπ he1 he2 b₀

end InvOneAddPowEquiv

end Papers.arxiv_2211_16766

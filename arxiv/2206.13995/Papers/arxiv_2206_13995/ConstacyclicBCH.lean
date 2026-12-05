module

public import Papers.arxiv_2206_13995.EAQECC
public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.BCHBound

import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Constacyclic BCH Bound and Table 1 Row 5 Impossibility at `k = 2`

This module establishes the constacyclic BCH minimum-distance bound, generator-polynomial
presentation of constacyclic codes, and the impossibility of realizing Table 1 Row 5 of
Hao Chen, "New MDS Entanglement-Assisted Quantum Codes from MDS Hermitian Self-Orthogonal
Codes" (`arXiv:2206.13995v1`) at `k = 2` via `λ`-constacyclic codes (`λ ^ (q + 1) = 1`), under
standard Lean axioms:

1. **Constacyclic BCH bound** (`add_one_le_hammingNorm_constacyclic_of_aeval_pow_eq_zero`,
   `le_hammingMinDist_constacyclicCodeOfGenPoly_of_aeval_pow_eq_zero`): reducing a `λ`-constacyclic
   code of length `n` (`λ` of order dividing `r`) to a cyclic code over an extension field via a
   primitive `(r * n)`-th root of unity `ζ`.
2. **Generator-polynomial and primitive-root helpers** (`exists_genPoly_of_isConstacyclicCode`,
   `exists_primitiveRoot_splittingField`): every `λ`-constacyclic linear code of length `n` is
   `TauCeti.cyclicCodeOfGenPoly n g` for some `g ∣ X ^ n - C (lam : F)`.
3. **Constacyclic impossibility at `k = 2`**
   (`constacyclic_not_isMDS_hermitianSelfOrthogonal_k_eq_two`): no `λ`-constacyclic linear code
   (`λ ^ (q + 1) = 1`) of length `n = (q ^ 2 + 1) / 5` (`7 ≤ q`, `q % 20 = 3 ∨ q % 20 = 7`) over
   `𝔽_{q^2}` is simultaneously Hermitian self-orthogonal, MDS, and `2`-dimensional.

## Source correspondence

* `main.tex`:
  * Section 3, Table 1, Row 5 (line 253) ->
    `constacyclic_not_isMDS_hermitianSelfOrthogonal_k_eq_two` (explaining why `[KZL14]` Theorem 3.2
    only produces odd `k`, whereas `k = 2` requires non-constacyclic codes).
-/

namespace Papers.arxiv_2206_13995

public section

noncomputable section

open Polynomial

/-! ### 1. Constacyclic BCH bound and generator polynomials -/

section ConstacyclicBCH

/-- **Constacyclic BCH bound (codeword weight)**: if `ζ` is a primitive `(r * n)`-th root of unity
in an extension field `K` of `F` (`r ≠ 0`, `n ≠ 0`) and `v : Fin n → F` is a nonzero word whose
`codewordToPoly v` vanishes at `m` consecutive `r`-spaced powers `ζ ^ (j₀ + (d₀ + j) * r)`
(`j < m`), then `m + 1 ≤ hammingNorm v`. -/
theorem add_one_le_hammingNorm_constacyclic_of_aeval_pow_eq_zero
    {F K : Type*} [Field F] [DecidableEq F] [Field K] [Algebra F K]
    {n r : ℕ} [NeZero n] (hr : r ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ (r * n))
    {j₀ d₀ m : ℕ} {v : Fin n → F} (hv : v ≠ 0)
    (hroots : ∀ j ∈ Finset.range m,
      aeval (ζ ^ (j₀ + (d₀ + j) * r)) (TauCeti.codewordToPoly v) = 0) :
    m + 1 ≤ hammingNorm v := by
  classical
  let β : K := ζ ^ r
  have hβ : IsPrimitiveRoot β n := by
    have h1 := hζ.pow_div_gcd r (by rw [Nat.gcd_eq_right (dvd_mul_right r n)]; exact hr)
    rwa [Nat.gcd_eq_right (dvd_mul_right r n), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr)]
      at h1
  let w : Fin n → K := fun i ↦ algebraMap F K (v i) * ζ ^ (j₀ * (i : ℕ))
  have hw_zero : ∀ i : Fin n, w i = 0 ↔ v i = 0 := fun i ↦ by
    simp [w, pow_ne_zero _ (hζ.ne_zero (mul_ne_zero hr (NeZero.ne n)))]
  have hw0 : w ≠ 0 := fun h0 ↦ hv (funext fun i ↦ (hw_zero i).mp (congrFun h0 i))
  have hwt : hammingNorm w = hammingNorm v :=
    congrArg Finset.card (Finset.filter_congr fun i _ ↦ not_congr (hw_zero i))
  have hroots_w : ∀ j ∈ Finset.range m,
      aeval (β ^ (d₀ + j)) (TauCeti.codewordToPoly w) = 0 := fun j hj ↦ by
    rw [TauCeti.aeval_codewordToPoly]
    have hv_j := hroots j hj
    rw [TauCeti.aeval_codewordToPoly] at hv_j
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hv_j
    simp only [w, Algebra.algebraMap_self, RingHom.id_apply, β, ← pow_mul, mul_assoc, ← pow_add]
    congr 2; ring
  rw [← hwt]
  exact TauCeti.add_one_le_hammingNorm_of_aeval_primitiveRoot_pow_eq_zero hβ hw0 hroots_w

/-- **Constacyclic BCH bound (minimum distance)**: if `ζ` is a primitive `(r * n)`-th root of
unity in an extension field `K` of `F` (`r ≠ 0`, `n ≠ 0`), `2 ≤ δ`,
`TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥`, and `g` vanishes at `δ - 1` consecutive `r`-spaced powers
`ζ ^ (j₀ + (d₀ + j) * r)` (`j < δ - 1`), then the minimum Hamming distance of
`TauCeti.cyclicCodeOfGenPoly n g` is at least `δ`. -/
theorem le_hammingMinDist_constacyclicCodeOfGenPoly_of_aeval_pow_eq_zero
    {F K : Type*} [Field F] [DecidableEq F] [Field K] [Algebra F K]
    {n r : ℕ} [NeZero n] (hr : r ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ (r * n))
    {j₀ d₀ δ : ℕ} (hδ : 2 ≤ δ) {g : F[X]} (hne : TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥)
    (hroots : ∀ j ∈ Finset.range (δ - 1), aeval (ζ ^ (j₀ + (d₀ + j) * r)) g = 0) :
    δ ≤ (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  have hne' : (TauCeti.cyclicCodeOfGenPoly n g).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hne (Submodule.toAddSubgroup_injective hbot)
  refine (Set.le_hammingMinDist_iff_hammingNorm hne').mpr fun v hv hv0 ↦ ?_
  obtain ⟨q, hq⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hv
  have hroots_v : ∀ j ∈ Finset.range (δ - 1),
      aeval (ζ ^ (j₀ + (d₀ + j) * r)) (TauCeti.codewordToPoly v) = 0 := fun j hj ↦ by
    rw [hq, map_mul, hroots j hj, zero_mul]
  have hb := add_one_le_hammingNorm_constacyclic_of_aeval_pow_eq_zero hr hζ hv0 hroots_v
  omega

/-- Every `lam`-constacyclic code `code : TauCeti.LinearCode F (Fin n)` (`n ≠ 0`) is presented by
a generator polynomial `g ∣ X ^ n - C (lam : F)` as `TauCeti.cyclicCodeOfGenPoly n g`. -/
theorem exists_genPoly_of_isConstacyclicCode {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {lam : Fˣ} {code : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsConstacyclicCode lam code) :
    ∃ g : F[X], g ∣ X ^ n - C (lam : F) ∧ code = TauCeti.cyclicCodeOfGenPoly n g := by
  let M : F[X] := X ^ n - C (lam : F)
  have hMmon : M.Monic := monic_X_pow_sub_C _ (NeZero.ne n)
  have hMdeg : M.degree = (n : WithBot ℕ) := degree_X_pow_sub_C (NeZero.pos n) _
  let φ : F[X] →ₗ[F] (Fin n → F) :=
    { toFun := fun f ↦ TauCeti.polyToCodeword n (f %ₘ M)
      map_add' := fun f₁ f₂ ↦ by rw [add_modByMonic, map_add]
      map_smul' := fun a f ↦ by
        simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul]
        rw [← smul_eq_C_mul, smul_modByMonic, map_smul] }
  have hφ_shift : ∀ f : F[X], φ (X * f) = TauCeti.constacyclicShift F n lam (φ f) := fun f ↦ by
    have hdeg1 : (f %ₘ M).degree < (n : WithBot ℕ) :=
      hMdeg ▸ Polynomial.degree_modByMonic_lt f hMmon
    have hpoly := TauCeti.codewordToPoly_constacyclicShift (R := F) lam (φ f)
    have hdeg2 : (TauCeti.codewordToPoly (TauCeti.constacyclicShift F n lam (φ f))).degree <
        M.degree := hMdeg ▸ TauCeti.degree_codewordToPoly_lt _
    have hmod : (TauCeti.codewordToPoly (TauCeti.constacyclicShift F n lam (φ f))) %ₘ M =
        (X * f) %ₘ M := by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hpoly ⊢
      rw [hpoly, TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg1, sub_modByMonic,
        Polynomial.mul_modByMonic (C _) M M, Polynomial.modByMonic_self hMmon, mul_zero,
        zero_modByMonic, sub_zero, Polynomial.mul_modByMonic X (f %ₘ M) M,
        (Polynomial.modByMonic_eq_self_iff hMmon).mpr (Polynomial.degree_modByMonic_lt f hMmon),
        ← Polynomial.mul_modByMonic X f M]
    rw [(Polynomial.modByMonic_eq_self_iff hMmon).mpr hdeg2] at hmod
    exact ((TauCeti.polyToCodeword_codewordToPoly _).symm.trans
      (congrArg (TauCeti.polyToCodeword n) hmod)).symm
  let I : Ideal F[X] :=
    { carrier := {f : F[X] | φ f ∈ code}
      zero_mem' := by simp [φ]
      add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, map_add]; exact code.add_mem ha hb
      smul_mem' := fun p {f} hf ↦ by
        rw [Set.mem_ofPred_eq, smul_eq_mul]
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => rw [add_mul, map_add]; exact code.add_mem hp₁ hp₂
        | monomial m a =>
          induction m with
          | zero =>
            rw [Polynomial.monomial_zero_left, ← smul_eq_C_mul, map_smul]; exact code.smul_mem a hf
          | succ m ih =>
            have hmul : Polynomial.monomial (m + 1) a * f = X * (Polynomial.monomial m a * f) := by
              simp [← Polynomial.C_mul_X_pow_eq_monomial, pow_succ']; ring
            rw [hmul, hφ_shift]; exact hC _ ih }
  let g := Submodule.IsPrincipal.generator I
  have hI_eq : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hM_mem : M ∈ I := by
    change φ M ∈ code
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Polynomial.modByMonic_self hMmon, map_zero]; exact code.zero_mem
  rw [hI_eq, Ideal.mem_span_singleton] at hM_mem
  refine ⟨g, hM_mem, Submodule.ext fun v ↦ ?_⟩
  have hv_mod : (TauCeti.codewordToPoly v) %ₘ M = TauCeti.codewordToPoly v :=
    (Polynomial.modByMonic_eq_self_iff hMmon).mpr (hMdeg ▸ TauCeti.degree_codewordToPoly_lt v)
  rw [TauCeti.mem_cyclicCodeOfGenPoly, ← Ideal.mem_span_singleton, ← hI_eq]
  change v ∈ code ↔ φ (TauCeti.codewordToPoly v) ∈ code
  simp [φ, hv_mod]

private lemma exists_unit_orderOf_eq {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd : d ∣ Nat.card Fˣ) : ∃ β : Fˣ, orderOf β = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ); obtain ⟨k, hk⟩ := hd
  have hcard_pos : 0 < Nat.card Fˣ := Nat.card_pos
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk; omega
  exact ⟨g ^ k, by rw [orderOf_pow' g hk0, hg, hk, Nat.gcd_eq_right (dvd_mul_left k d),
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]⟩

/-- Existence of a primitive `M`-th root of unity in `Polynomial.SplittingField (X ^ M - 1 : F[X])`
whenever `0 < M` and `(M : F) ≠ 0`. -/
theorem exists_primitiveRoot_splittingField {F : Type*} [Field F] [Finite F] {M : ℕ}
    (hM_pos : 0 < M) (hM_ne : (M : F) ≠ 0) :
    ∃ ζ : Polynomial.SplittingField (X ^ M - 1 : F[X]), IsPrimitiveRoot ζ M := by
  classical
  let K := Polynomial.SplittingField (X ^ M - 1 : F[X])
  have : FiniteDimensional F K := Polynomial.IsSplittingField.finiteDimensional K (X ^ M - 1 : F[X])
  have : Finite K := Finite.of_equiv _ (Module.finBasis F K).equivFun.toEquiv.symm
  have hM_K : (M : K) ≠ 0 := fun h0 ↦
    hM_ne ((RingHom.injective (algebraMap F K)) (by simpa using h0))
  have hsep : (X ^ M - 1 : K[X]).Separable := by
    simpa only [C_1] using Polynomial.separable_X_pow_sub_C (1 : K) hM_K one_ne_zero
  have hsplits : (X ^ M - 1 : K[X]).Splits := by
    have h := Polynomial.SplittingField.splits (X ^ M - 1 : F[X])
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at h
    exact h
  have hroots_card : (X ^ M - 1 : K[X]).roots.toFinset.card = M := by
    have hdeg : (X ^ M - 1 : K[X]).natDegree = M := by
      simpa only [C_1] using (Polynomial.natDegree_X_pow_sub_C (n := M) (1 : K))
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← hsplits.natDegree_eq_card_roots, hdeg]
  let kerSub := (powMonoidHom M : Kˣ →* Kˣ).ker
  let : Fintype Kˣ := Fintype.ofFinite Kˣ; let : Fintype kerSub := Fintype.ofFinite kerSub
  let Rset : Finset K := (X ^ M - 1 : K[X]).roots.toFinset
  have hM0 : (X ^ M - 1 : K[X]) ≠ 0 := by
    simpa only [C_1] using (monic_X_pow_sub_C (1 : K) hM_pos.ne').ne_zero
  have hmem : ∀ z ∈ Rset, z ^ M = 1 := fun z hz ↦ by
    dsimp [Rset] at hz
    have h := (Polynomial.mem_roots hM0).mp (Multiset.mem_toFinset.mp hz)
    rwa [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at h
  let f : Rset → kerSub := fun x ↦
    ⟨Units.mk0 x.1 (fun hx0 ↦ by
      have h := hmem x.1 x.2; rw [hx0, zero_pow hM_pos.ne'] at h; exact zero_ne_one h),
      Units.ext (by simpa [powMonoidHom_apply] using hmem x.1 x.2)⟩
  have hinj : Function.Injective f := fun a b hab ↦
    Subtype.ext (congrArg (fun z : kerSub ↦ ((z.1 : Kˣ) : K)) hab)
  have hle_ker : M ≤ Nat.card kerSub := calc
    M = Fintype.card Rset := (Fintype.card_coe Rset).trans hroots_card |>.symm
    _ ≤ Fintype.card kerSub := Fintype.card_le_of_injective f hinj
    _ = Nat.card kerSub := Nat.card_eq_fintype_card.symm
  rw [IsCyclic.card_powMonoidHom_ker] at hle_ker
  have hgcd : Nat.gcd (Nat.card Kˣ) M = M := Nat.le_antisymm (Nat.gcd_le_right _ hM_pos) hle_ker
  obtain ⟨ζ, hζ⟩ := exists_unit_orderOf_eq (F := K)
    (dvd_trans (dvd_of_eq hgcd.symm) (Nat.gcd_dvd_left _ _))
  refine ⟨(ζ : K), (IsPrimitiveRoot.iff_def (ζ : K) M).mpr ⟨?_, fun l hl ↦ by
    rw [← hζ]; exact orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using hl))⟩⟩
  have h1 : ζ ^ M = 1 := (congrArg (ζ ^ ·) hζ).symm.trans (pow_orderOf_eq_one ζ)
  rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]

end ConstacyclicBCH

/-! ### 2. Constacyclic impossibility at `k = 2` for Table 1, Row 5 -/

section ConstacyclicImpossibility

private lemma sq_sub_one_eq {q : ℕ} (hq : 1 ≤ q) : q ^ 2 - 1 = (q + 1) * (q - 1) := by
  zify [hq, show 1 ≤ q ^ 2 by nlinarith]; ring

private lemma exists_prime_pow_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) :
    ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ q = p ^ e ∧ CharP F p := by
  let := Fintype.ofFinite F; obtain ⟨k, hp, hcard⟩ := FiniteField.card F (ringChar F)
  obtain ⟨e, _, hqe⟩ := (Nat.dvd_prime_pow hp).mp
    ⟨q, by rw [← Nat.card_eq_fintype_card.trans hcard, hq, sq]⟩
  exact ⟨ringChar F, e, hp, Nat.pos_of_ne_zero fun h0 ↦ by
    have h1 := FiniteField.one_lt_of_natCard_eq_sq hq; simp [hqe, h0] at h1,
    hqe, ringChar.charP F⟩

private lemma row5_n_props {q : ℕ} (hq7 : 7 ≤ q) (hqmod : q % 20 = 3 ∨ q % 20 = 7) :
    5 ∣ q ^ 2 + 1 ∧ 2 ∣ (q ^ 2 + 1) / 5 ∧ q - 1 < (q ^ 2 + 1) / 5 ∧
      4 ∣ q + 1 ∧ 2 ∣ q - 1 := by
  rcases hqmod with h3 | h7
  · obtain ⟨m, hm⟩ : ∃ m, q = 20 * m + 3 := ⟨q / 20, by omega⟩
    have h5 : q ^ 2 + 1 = 5 * (2 * (40 * m ^ 2 + 12 * m + 1)) := by rw [hm]; ring
    have hdiv5 : (q ^ 2 + 1) / 5 = 2 * (40 * m ^ 2 + 12 * m + 1) := by rw [h5]; omega
    have hq1 : q - 1 = 20 * m + 2 := by omega
    have hm1 : 1 ≤ m := by omega
    refine ⟨⟨_, h5⟩, ⟨_, hdiv5⟩, by rw [hdiv5, hq1]; nlinarith, ⟨5 * m + 1, by omega⟩,
      ⟨10 * m + 1, by omega⟩⟩
  · obtain ⟨m, hm⟩ : ∃ m, q = 20 * m + 7 := ⟨q / 20, by omega⟩
    have h5 : q ^ 2 + 1 = 5 * (2 * (40 * m ^ 2 + 28 * m + 5)) := by rw [hm]; ring
    have hdiv5 : (q ^ 2 + 1) / 5 = 2 * (40 * m ^ 2 + 28 * m + 5) := by rw [h5]; omega
    have hq1 : q - 1 = 20 * m + 6 := by omega
    refine ⟨⟨_, h5⟩, ⟨_, hdiv5⟩, by rw [hdiv5, hq1]; nlinarith, ⟨5 * m + 2, by omega⟩,
      ⟨10 * m + 3, by omega⟩⟩

private lemma row5_n_cast_ne_zero {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (hq7 : 7 ≤ q) (hqmod : q % 20 = 3 ∨ q % 20 = 7) :
    (((q ^ 2 + 1) / 5 : ℕ) : F) ≠ 0 := by
  obtain ⟨h5, _⟩ := row5_n_props hq7 hqmod
  obtain ⟨p, e, hp, he0, hqp, _⟩ := exists_prime_pow_of_natCard_eq_sq hq
  rw [Ne, CharP.cast_eq_zero_iff F p ((q ^ 2 + 1) / 5)]
  intro hdiv
  have hpn5 : p ∣ 5 * ((q ^ 2 + 1) / 5) := dvd_mul_of_dvd_right hdiv 5
  rw [Nat.mul_div_cancel' h5] at hpn5
  have hpq : p ∣ q ^ 2 := by rw [hqp, ← pow_mul]; exact dvd_pow_self p (by omega)
  exact hp.not_dvd_one ((Nat.dvd_add_right hpq).mp hpn5)

private lemma units_sq_eq_one_cases {F : Type*} [Field F] {x : Fˣ} (hx : x ^ 2 = 1) :
    x = 1 ∨ x = -1 := by
  have h0 : ((x : F) - 1) * ((x : F) + 1) = 0 := by
    have h1 := congrArg Units.val hx; push_cast at h1; linear_combination h1
  exact (mul_eq_zero.mp h0).imp (fun h ↦ Units.ext (sub_eq_zero.mp h))
    fun h ↦ Units.ext (eq_neg_of_add_eq_zero_left h)

/-- **Constacyclic impossibility at `k = 2` (Table 1, Row 5)**: for a finite field `F` of
cardinality `q ^ 2` (`7 ≤ q`, `q % 20 = 3 ∨ q % 20 = 7`), block length `n = (q ^ 2 + 1) / 5`, and
unit `lam : Fˣ` satisfying `lam ^ (q + 1) = 1`, no `lam`-constacyclic code
`C : TauCeti.LinearCode F (Fin n)` is simultaneously Hermitian self-orthogonal, MDS, and
`2`-dimensional. -/
theorem constacyclic_not_isMDS_hermitianSelfOrthogonal_k_eq_two
    {F : Type*} [Field F] [Finite F] [DecidableEq F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (hq7 : 7 ≤ q) (hqmod : q % 20 = 3 ∨ q % 20 = 7)
    {lam : Fˣ} (hlam : lam ^ (q + 1) = 1)
    (C : TauCeti.LinearCode F (Fin ((q ^ 2 + 1) / 5)))
    (hC : TauCeti.IsConstacyclicCode lam C) :
    ¬ (C.IsHermitianSelfOrthogonal q hq ∧ TauCeti.IsMDS C ∧ Module.finrank F C = 2) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  rintro ⟨hso, hmds, hfin⟩
  set n : ℕ := (q ^ 2 + 1) / 5
  obtain ⟨h5, h2n, _, h4q1, h2q1⟩ := row5_n_props hq7 hqmod
  have hn10 : 10 ≤ n := (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
  have : NeZero n := ⟨by omega⟩
  have hn_F : (n : F) ≠ 0 := row5_n_cast_ne_zero hq hq7 hqmod
  obtain ⟨g₀, ⟨h₀, hh₀⟩, rfl⟩ := exists_genPoly_of_isConstacyclicCode hC
  have hM_mon : (X ^ n - Polynomial.C (lam : F)).Monic := monic_X_pow_sub_C _ (by omega)
  have hh₀_ne : h₀ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hh₀; exact hM_mon.ne_zero hh₀
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hh₀; exact hM_mon.ne_zero hh₀
  have hdeg_g₀ : g₀.natDegree = n - 2 := by
    have := TauCeti.finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C ⟨h₀, hh₀⟩
    have := TauCeti.natDegree_le_of_dvd_X_pow_sub_C ⟨h₀, hh₀⟩; omega
  have hdeg_sum : g₀.natDegree + h₀.natDegree = n := by
    rw [← natDegree_mul hg₀_ne hh₀_ne, ← hh₀, natDegree_X_pow_sub_C]
  let a : F := h₀.leadingCoeff
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh₀_ne
  let h : F[X] := Polynomial.C a⁻¹ * h₀
  have hh_mon : h.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ ha0]
  have hh_deg : h.natDegree = 2 := by dsimp [h]; rw [natDegree_C_mul (inv_ne_zero ha0)]; omega
  have hh_eq : g₀ * Polynomial.C a * h = X ^ n - Polynomial.C (lam : F) := by
    dsimp [h]; rw [mul_assoc, ← mul_assoc (Polynomial.C a), ← C_mul, mul_inv_cancel₀ ha0, C_1,
      one_mul, hh₀]
  have hh_sep : h.Separable := (Polynomial.separable_X_pow_sub_C (lam : F) hn_F lam.ne_zero).of_dvd
    ⟨g₀ * Polynomial.C a, by rw [← hh_eq, mul_comm]⟩
  by_cases hroot : ∃ z₁ : F, h.IsRoot z₁
  · obtain ⟨z₁, hz₁⟩ := hroot; obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hz₁
    have hQ_mon : Q.Monic := by
      have hlc := congrArg leadingCoeff hQ
      rw [hh_mon.leadingCoeff, leadingCoeff_mul, (monic_X_sub_C z₁).leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hQ_deg : Q.natDegree = 1 := by
      have hd := congrArg natDegree hQ
      rw [hh_deg, natDegree_mul (monic_X_sub_C z₁).ne_zero hQ_mon.ne_zero, natDegree_X_sub_C] at hd
      omega
    let z₂ : F := -Q.coeff 0
    have hQ_eq : Q = X - Polynomial.C z₂ := by
      have h1 := Polynomial.eq_X_add_C_of_degree_le_one
        (show Q.degree ≤ 1 by rw [degree_eq_natDegree hQ_mon.ne_zero, hQ_deg]; exact le_rfl)
      rw [show Q.coeff 1 = 1 by rw [← hQ_deg, ← leadingCoeff, hQ_mon.leadingCoeff], C_1, one_mul]
        at h1
      simpa [z₂, sub_eq_add_neg] using h1
    have h_fac : h = (X - Polynomial.C z₁) * (X - Polynomial.C z₂) := hQ.trans (by rw [hQ_eq])
    have hz12 : z₁ ≠ z₂ := fun heq ↦ by
      have hnd := Polynomial.nodup_roots hh_sep
      rw [h_fac, Polynomial.roots_mul (mul_ne_zero (monic_X_sub_C z₁).ne_zero
        (monic_X_sub_C z₂).ne_zero), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, heq]
        at hnd
      simp at hnd
    have hroot_pow : ∀ z : F, h.IsRoot z → z ^ n = lam := fun z hz ↦ by
      have hM : (X ^ n - Polynomial.C (lam : F)).IsRoot z := by
        rw [← hh_eq]; simp only [IsRoot.def, eval_mul, IsRoot.def.mp hz, mul_zero]
      simpa [IsRoot.def, sub_eq_zero] using hM
    have hz₁_pow := hroot_pow z₁ hz₁
    have hz₂_pow := hroot_pow z₂ (by simp [h_fac, IsRoot.def])
    let u₁ : Fˣ := Units.mk0 z₁ fun h0 ↦ lam.ne_zero (by rw [← hz₁_pow, h0, zero_pow (by omega)])
    let u₂ : Fˣ := Units.mk0 z₂ fun h0 ↦ lam.ne_zero (by rw [← hz₂_pow, h0, zero_pow (by omega)])
    let w : Fˣ → (Fin n → F) := fun u i ↦ (u⁻¹ : F) ^ i.1
    have hw_mem : ∀ u : Fˣ, (X - Polynomial.C (u : F)) ∣ h →
        w u ∈ TauCeti.cyclicCodeOfGenPoly n g₀ := fun u ⟨R, hR⟩ ↦ by
      have hupow : (u : F) ^ n = lam := hroot_pow _ (dvd_iff_isRoot.mp ⟨R, hR⟩)
      have hpoly : TauCeti.codewordToPoly (w u) =
          ∑ i ∈ Finset.range n, (Polynomial.C (u⁻¹ : F) * X) ^ i := by
        ext k; rw [Polynomial.finsetSum_coeff]
        simp_rw [mul_pow, ← C_pow, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
        split_ifs with hk
        · exact TauCeti.coeff_codewordToPoly (w u) ⟨k, hk⟩
        · exact TauCeti.coeff_codewordToPoly_of_ge (w u) (by omega)
      have hmul_id : TauCeti.codewordToPoly (w u) *
          (Polynomial.C (u⁻¹ : F) * (X - Polynomial.C (u : F))) =
          Polynomial.C ((lam⁻¹ : Fˣ) : F) * (X ^ n - Polynomial.C (lam : F)) := by
        rw [hpoly, show Polynomial.C (u⁻¹ : F) * (X - Polynomial.C (u : F)) =
              Polynomial.C (u⁻¹ : F) * X - 1 by
            rw [mul_sub, ← C_mul, inv_mul_cancel₀ u.ne_zero, C_1],
          geom_sum_mul, mul_pow, ← C_pow, inv_pow, hupow, mul_sub, ← C_mul]
        simp
      have hdiv_g : TauCeti.codewordToPoly (w u) * Polynomial.C (u⁻¹ : F) =
          g₀ * (Polynomial.C (((lam⁻¹ : Fˣ) : F) * a) * R) :=
        mul_right_cancel₀ (monic_X_sub_C (u : F)).ne_zero <| by
          rw [mul_assoc, hmul_id, ← hh_eq, hR, C_mul]; ring
      refine TauCeti.mem_cyclicCodeOfGenPoly.mpr
        ⟨Polynomial.C (((lam⁻¹ : Fˣ) : F) * a * (u : F)) * R, ?_⟩
      calc TauCeti.codewordToPoly (w u)
          = TauCeti.codewordToPoly (w u) * Polynomial.C (u⁻¹ : F) * Polynomial.C (u : F) := by
            rw [mul_assoc, ← C_mul, inv_mul_cancel₀ u.ne_zero, C_1, mul_one]
        _ = g₀ * (Polynomial.C (((lam⁻¹ : Fˣ) : F) * a * (u : F)) * R) := by
            rw [hdiv_g]; simp only [C_mul]; ring
    have hw₁ := hw_mem u₁ ⟨_, h_fac⟩; have hw₂ := hw_mem u₂ ⟨_, h_fac.trans (mul_comm _ _)⟩
    have hgcd_two : ∀ x : ℕ, 2 ∣ x → x ∣ (q + 1) * (q - 1) → Nat.gcd x n = 2 := fun x hx2 hxd ↦
      Nat.dvd_antisymm (by
        have hd1 : Nat.gcd x n ∣ 5 * n := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 5
        have h5n_eq : 5 * n = (q + 1) * (q - 1) + 2 := by
          rw [Nat.mul_div_cancel' h5, ← sq_sub_one_eq (by omega)]
          have : 1 ≤ q ^ 2 := by nlinarith
          omega
        rw [h5n_eq] at hd1; exact (Nat.dvd_add_right (dvd_trans (Nat.gcd_dvd_left _ _) hxd)).mp hd1)
        (Nat.dvd_gcd hx2 h2n)
    have hgcd_q1n : Nat.gcd (q + 1) n = 2 := hgcd_two (q + 1) (by omega) (dvd_mul_right _ _)
    have hgcd_q11n : Nat.gcd (q - 1) n = 2 := hgcd_two (q - 1) h2q1 (dvd_mul_left _ _)
    have hu_ord : ∀ u : Fˣ, (u : F) ^ n = lam → u ^ (2 * (q + 1)) = 1 := fun u hu ↦ by
      have hu_F : u ^ (q ^ 2 - 1) = 1 := Units.ext <| by
        push_cast; rw [← hq, Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one (u : F) u.ne_zero
      have h1 : u ^ n = lam := Units.ext (by push_cast; exact hu)
      have hu_n : u ^ ((q + 1) * n) = 1 := by rw [mul_comm, pow_mul, h1, hlam]
      have hdvd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu_F) (orderOf_dvd_of_pow_eq_one hu_n)
      rw [sq_sub_one_eq (by omega), Nat.gcd_mul_left, hgcd_q11n, mul_comm] at hdvd
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd
    have hinner_one : ∀ v₁ v₂ : Fˣ, v₁ ∈ ({u₁, u₂} : Set Fˣ) → v₂ ∈ ({u₁, u₂} : Set Fˣ) →
        (v₁⁻¹ : F) ^ q * (v₂⁻¹ : F) = 1 → False := fun v₁ v₂ hv₁ hv₂ heq ↦ by
      have hm₁ : w v₁ ∈ TauCeti.cyclicCodeOfGenPoly n g₀ := by
        rcases hv₁ with rfl | rfl <;> assumption
      have hm₂ : w v₂ ∈ TauCeti.cyclicCodeOfGenPoly n g₀ := by
        rcases hv₂ with rfl | rfl <;> assumption
      have h0 := (Submodule.isHermitianSelfOrthogonal_iff hq).mp hso (w v₁) hm₁ (w v₂) hm₂
      rw [CodingTheory.hermitianInner_def] at h0
      have hsum : ∑ i : Fin n, (w v₁ i) ^ q * w v₂ i = (n : F) := by
        calc ∑ i : Fin n, (w v₁ i) ^ q * w v₂ i
            = ∑ i : Fin n, ((v₁⁻¹ : F) ^ q * (v₂⁻¹ : F)) ^ i.1 := Finset.sum_congr rfl fun i _ ↦ by
              dsimp [w]; rw [← pow_mul, mul_comm i.1 q, pow_mul, mul_pow]
          _ = (n : F) := by simp_rw [heq, one_pow, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul, mul_one]
      exact hn_F (hsum ▸ h0)
    have hu₁_sq : (u₁ ^ (q + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; exact hu_ord u₁ (by simpa [u₁] using hz₁_pow)
    have hu₂_sq : (u₂ ^ (q + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; exact hu_ord u₂ (by simpa [u₂] using hz₂_pow)
    rcases units_sq_eq_one_cases hu₁_sq with h1 | h1
    · refine hinner_one u₁ u₁ (Set.mem_insert _ _) (Set.mem_insert _ _) ?_
      rw [← pow_succ, inv_pow, show (u₁ : F) ^ (q + 1) = 1 by simpa using congrArg Units.val h1,
        inv_one]
    · rcases units_sq_eq_one_cases hu₂_sq with h2 | h2
      · refine hinner_one u₂ u₂ (Set.mem_insert_of_mem _ rfl) (Set.mem_insert_of_mem _ rfl) ?_
        rw [← pow_succ, inv_pow, show (u₂ : F) ^ (q + 1) = 1 by simpa using congrArg Units.val h2,
          inv_one]
      · let d : Fˣ := u₁ / u₂
        have hd_n : d ^ n = 1 := by
          dsimp [d]; rw [div_pow, show u₁ ^ n = u₂ ^ n from
            Units.ext (by push_cast; exact hz₁_pow.trans hz₂_pow.symm)]; simp
        have hd_q1 : d ^ (q + 1) = 1 := by dsimp [d]; rw [div_pow, h1, h2]; simp
        have hd_2 : d ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hgcd_q1n ▸
          Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hd_q1) (orderOf_dvd_of_pow_eq_one hd_n))
        have hd_neg : d = -1 := (units_sq_eq_one_cases hd_2).resolve_left
          fun h1' ↦ hz12 (congrArg Units.val (div_eq_one.mp h1'))
        have hu₂_neg : (u₂ : F) = -(u₁ : F) := by
          have : u₁ = -u₂ := by
            calc u₁ = d * u₂ := (div_mul_cancel u₁ u₂).symm
              _ = (-1) * u₂ := by rw [hd_neg]
              _ = -u₂ := neg_one_mul u₂
          simpa using congrArg Units.val (neg_eq_iff_eq_neg.mp this.symm)
        refine hinner_one u₁ u₂ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) ?_
        rw [hu₂_neg, inv_neg, mul_neg, ← pow_succ, inv_pow,
          show (u₁ : F) ^ (q + 1) = -1 by simpa using congrArg Units.val h1,
          inv_neg, inv_one, neg_neg]
  · let L := Polynomial.SplittingField h
    have hroots_ne : (h.map (algebraMap F L)).roots ≠ 0 := Polynomial.Splits.roots_ne_zero
      (Polynomial.SplittingField.splits h)
      (by rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F L)), hh_deg]
          decide)
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    have hz_root : aeval z h = 0 := by
      have hm := (Polynomial.mem_roots (Polynomial.map_monic_ne_zero hh_mon)).mp hz
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hm
    have hz_n : z ^ n = algebraMap F L (lam : F) := by
      have h0 : aeval z (g₀ * Polynomial.C a * h) = 0 := by rw [aeval_mul, hz_root, mul_zero]
      rw [hh_eq, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h0; exact h0
    let m : ℕ := n / 2
    have hn_2m : n = 2 * m := by
      obtain ⟨m0, hm0⟩ := h2n; rw [← show n = (q ^ 2 + 1) / 5 from rfl] at hm0; omega
    have hm5 : 5 ≤ m := by omega
    obtain ⟨t, ht⟩ := h2q1
    have hzm_fixed : (z ^ m) ^ (q ^ 2) = z ^ m := by
      have h1 : (z ^ m) ^ (q ^ 2 - 1) = 1 := by
        rw [sq_sub_one_eq (by omega), ht, ← pow_mul, show m * ((q + 1) * (2 * t)) =
          n * ((q + 1) * t) by rw [hn_2m]; ring, pow_mul, hz_n, ← map_pow,
          ← Units.val_pow_eq_pow_val, pow_mul, hlam, one_pow, Units.val_one, map_one]
      have hq2_pos : 1 ≤ q ^ 2 := by nlinarith
      conv_lhs => rw [← Nat.sub_add_cancel hq2_pos, pow_succ, h1, one_mul]
    obtain ⟨μ, hμ⟩ :=
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := F) (z ^ m)).mp
        (hq ▸ hzm_fixed)
    have hint : IsIntegral F z := ⟨h, hh_mon, hz_root⟩
    have hmin_dvd : minpoly F z ∣ h := minpoly.dvd F z hz_root
    have hmin_deg : (minpoly F z).natDegree = 2 := by
      have hpos : 0 < (minpoly F z).natDegree := minpoly.natDegree_pos hint
      have hle : (minpoly F z).natDegree ≤ 2 := hh_deg ▸ Polynomial.natDegree_le_of_dvd hmin_dvd
        hh_mon.ne_zero
      have hne1 : (minpoly F z).natDegree ≠ 1 := fun h1 ↦ by
        let qm := minpoly F z; have hqm_mon : qm.Monic := minpoly.monic hint
        have hlin := Polynomial.eq_X_add_C_of_degree_le_one
          (show qm.degree ≤ 1 by rw [degree_eq_natDegree hqm_mon.ne_zero, h1]; exact le_rfl)
        rw [show qm.coeff 1 = 1 by rw [← h1, ← leadingCoeff, hqm_mon.leadingCoeff], C_1, one_mul]
          at hlin
        let c0 : F := qm.coeff 0
        have hrt : h.IsRoot (-c0) := by
          obtain ⟨R, hR⟩ := hmin_dvd; rw [IsRoot.def, hR, eval_mul]
          have hqm0 : qm.eval (-c0) = 0 := by rw [hlin, eval_add, eval_X, eval_C, neg_add_cancel]
          change qm.eval (-c0) * R.eval (-c0) = 0; rw [hqm0, zero_mul]
        exact hroot ⟨-c0, hrt⟩
      omega
    have hmin_eq : minpoly F z = h := (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hint) hh_mon hmin_dvd (by rw [hh_deg, hmin_deg])).symm
    have hμ2 : μ ^ 2 = (lam : F) := (RingHom.injective (algebraMap F L)) <| by
      rw [map_pow, hμ, ← pow_mul, mul_comm m 2, ← hn_2m, hz_n]
    have hfac_m : X ^ n - Polynomial.C (lam : F) =
        (X ^ m - Polynomial.C μ) * (X ^ m + Polynomial.C μ) := by
      rw [← hμ2, map_pow, hn_2m, mul_comm 2 m, pow_mul]; ring
    have hh_dvd_m : h ∣ X ^ m - Polynomial.C μ := by
      rw [← hmin_eq]; exact minpoly.dvd F z (by simp [hμ])
    obtain ⟨R, hR⟩ := hh_dvd_m
    have hg_dvd_m : (X ^ m + Polynomial.C μ) ∣ g₀ := by
      have h2 := mul_right_cancel₀ hh_mon.ne_zero (by rw [hh_eq, hfac_m, hR]; ring :
        g₀ * Polynomial.C a * h = (R * (X ^ m + Polynomial.C μ)) * h)
      refine ⟨R * Polynomial.C a⁻¹, ?_⟩
      calc g₀ = g₀ * Polynomial.C a * Polynomial.C a⁻¹ := by
            rw [mul_assoc, ← C_mul, mul_inv_cancel₀ ha0, C_1, mul_one]
        _ = (X ^ m + Polynomial.C μ) * (R * Polynomial.C a⁻¹) := by rw [h2]; ring
    have hv_rel : ∀ v ∈ TauCeti.cyclicCodeOfGenPoly n g₀,
        v ⟨0, by omega⟩ = μ * v ⟨m, by omega⟩ := fun v hv ↦ by
      obtain ⟨Q, hQ⟩ := dvd_trans hg_dvd_m (TauCeti.mem_cyclicCodeOfGenPoly.mp hv)
      rw [mul_comm (X ^ m + Polynomial.C μ)] at hQ
      have hdeg_Q : Q.natDegree < m := by
        by_cases hQ0 : Q = 0
        · rw [hQ0, natDegree_zero]; omega
        · have hv_lt := TauCeti.natDegree_codewordToPoly_lt v
          have hm_deg : (X ^ m + Polynomial.C μ).natDegree = m := by
            rw [natDegree_add_C, natDegree_X_pow]
          have hm_ne : X ^ m + Polynomial.C μ ≠ 0 := fun h0 ↦ by
            have := congrArg natDegree h0; rw [hm_deg, natDegree_zero] at this; omega
          rw [hQ, natDegree_mul hQ0 hm_ne, hm_deg] at hv_lt; omega
      have hQ_C : (Q * Polynomial.C μ).natDegree < m :=
        (natDegree_mul_le).trans_lt (by simp [hdeg_Q])
      have hQX0 : (Q * X ^ m).coeff 0 = 0 := by
        rw [coeff_mul_X_pow', ite_eq_right_iff.mpr fun h ↦ by omega]
      have h0 : v ⟨0, by omega⟩ = Q.coeff 0 * μ := by
        rw [← TauCeti.coeff_codewordToPoly v ⟨0, by omega⟩, hQ, mul_add]
        change (Q * X ^ m + Q * Polynomial.C μ).coeff 0 = Q.coeff 0 * μ
        rw [coeff_add, hQX0, zero_add, coeff_mul_C]
      have hm' : v ⟨m, by omega⟩ = Q.coeff 0 := by
        have hQXm : (Q * X ^ m).coeff m = Q.coeff 0 := by simpa using coeff_mul_X_pow Q m 0
        rw [← TauCeti.coeff_codewordToPoly v ⟨m, by omega⟩, hQ, mul_add]
        change (Q * X ^ m + Q * Polynomial.C μ).coeff m = Q.coeff 0
        rw [coeff_add, hQXm, coeff_eq_zero_of_natDegree_lt hQ_C, add_zero]
      rw [h0, hm', mul_comm]
    let i₀ : Fin n := ⟨0, by omega⟩; let im : Fin n := ⟨m, by omega⟩
    have hi0m : i₀ ≠ im := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, im] at this; omega
    let w : Fin n → F := fun i ↦ if i = i₀ then 1 else if i = im then (-μ) ^ q else 0
    have hw_dual : w ∈ (TauCeti.cyclicCodeOfGenPoly n g₀).hermitianDual q hq := by
      rw [Submodule.mem_hermitianDual]; intro v hv
      rw [CodingTheory.hermitianInner_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0m.symm, Finset.mem_univ im⟩),
        Finset.sum_eq_zero fun i hi ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
          simp [w, hi.1, hi.2, zero_pow (by omega : q ≠ 0)],
        add_zero, show w i₀ = 1 by simp [w], one_pow, one_mul,
        show w im = (-μ) ^ q by simp [w, hi0m.symm],
        show ((-μ) ^ q) ^ q = -μ by
          rw [← pow_mul, ← sq, ← Nat.card_eq_fintype_card.symm.trans hq]
          exact FiniteField.pow_card _,
        hv_rel v hv]; ring
    have hw_ne0 : w ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : F) ≠ 0) (by simpa [w, i₀] using congrFun h0 i₀)
    have hw_norm : hammingNorm w ≤ 2 :=
      (Finset.card_le_card (t := ({i₀, im} : Finset (Fin n))) fun i hi ↦ by
        rw [Finset.mem_filter] at hi; by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hi.2 (by simp [w, hnot.1, hnot.2])).trans Finset.card_le_two
    have hbot : TauCeti.cyclicCodeOfGenPoly n g₀ ≠ ⊥ := fun h0 ↦ by
      rw [h0, finrank_bot] at hfin; omega
    have htop : TauCeti.cyclicCodeOfGenPoly n g₀ ≠ ⊤ := fun h1 ↦ by
      rw [h1, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin; omega
    have hdual_mds := (isMDS_hermitianDual_iff hq hbot htop).mpr hmds
    have hdual_fin : Module.finrank F ((TauCeti.cyclicCodeOfGenPoly n g₀).hermitianDual q hq) =
        n - 2 := by
      have := Submodule.finrank_add_finrank_hermitianDual hq (TauCeti.cyclicCodeOfGenPoly n g₀)
      rw [hfin, Fintype.card_fin] at this; omega
    have hdual_dist :
        (((TauCeti.cyclicCodeOfGenPoly n g₀).hermitianDual q hq : Set (Fin n → F))).hammingMinDist =
          3 := by
      have := hdual_mds.hammingMinDist_eq; rw [Fintype.card_fin, hdual_fin] at this; omega
    have hle := Set.hammingMinDist_le_hammingNorm
      ((TauCeti.cyclicCodeOfGenPoly n g₀).hermitianDual q hq).zero_mem hw_dual hw_ne0
    omega

end ConstacyclicImpossibility

end
end
end Papers.arxiv_2206_13995

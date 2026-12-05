module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arezoo Zohrabi, Pasha Zusmanovich, "A
   δ-first Whitehead Lemma", arXiv:2211.06645, https://arxiv.org/abs/2211.06645, DOI:
   https://doi.org/10.1016/j.jalgebra.2020.12.040. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.DeltaDerivation.GradedModule
public import PaperLib.Algebra.Lie.DeltaDerivation.Module
public import TauCeti.Algebra.Lie.Sl2.Classification
public import TauCeti.Algebra.Lie.Sl2.Standard

import PaperLib.Algebra.Lie.SemisimpleProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.GeneralLinear.Radical

/-!
# Classification of $\delta$-Derivations of $\mathfrak{sl}_2(K)$ into Irreducible Modules

This module formalizes Section 3 (Lemma 9) of Arezoo Zohrabi and Pasha Zusmanovich,
*"A $\delta$-first Whitehead Lemma"*, classifying all $\delta$-derivations of the three-dimensional
simple Lie algebra $\mathfrak{sl}_2(K)$ (`LieAlgebra.SpecialLinear.sl (Fin 2) K`) with values in
its finite-dimensional irreducible modules `TauCeti.Sl2Std K n` (`V(n)`, of dimension `n + 1`) over
a field `K` of characteristic zero, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_06645.slFinTwo_deltaDerivationSubmodule_eq_bot_of_ne`: parameter vanishing;
  if `LieModule.deltaDerivationSubmodule K (sl (Fin 2) K) (TauCeti.Sl2Std K n) δ ≠ ⊥`, then
  `1 ≤ n` and `δ ∈ {1, -2 / n, 2 / (n + 2)}`.
* `Papers.arxiv_2211_06645.slFinTwo_derOne_eq_inner` and
  `Papers.arxiv_2211_06645.slFinTwo_derOne_finrank`: for `δ = 1`, every `1`-derivation is inner
  and for `1 ≤ n` the space has dimension `n + 1` (while for `n = 0` it vanishes).
* `Papers.arxiv_2211_06645.sl2NegTwoDivNBasis` and
  `Papers.arxiv_2211_06645.slFinTwo_derNegTwoDivN_finrank`: for `δ = -2 / n` (`1 ≤ n`),
  explicit `(n + 3)`-element basis and dimension formula `n + 3`.
* `Papers.arxiv_2211_06645.sl2TwoDivNAddTwoBasis` and
  `Papers.arxiv_2211_06645.slFinTwo_derTwoDivNAddTwo_finrank`: for `δ = 2 / (n + 2)` (`2 ≤ n`),
  explicit `(n - 1)`-element basis and dimension formula `n - 1`.
* `Papers.arxiv_2211_06645.nonempty_sl2StdTwo_lieModuleEquiv_adjoint` and
  `Papers.arxiv_2211_06645.slFinTwo_irred_delta_classification`: isomorphism of `V(2)` with the
  adjoint module and complete classification for arbitrary finite-dimensional irreducible
  `sl (Fin 2) K`-modules over an algebraically closed field of characteristic zero.
-/

public section

namespace Papers.arxiv_2211_06645

open scoped DirectSum
open LieAlgebra LieModule Module TauCeti

/-! ### 1. Basis and bracket calculus on `sl (Fin 2) K` and `TauCeti.Sl2Std K n` -/

section BasisCalculus

private noncomputable def mkSl2LinearMap {K : Type*} [Field K] {n : ℕ}
    (ve vf vh : Sl2Std K n) : SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n :=
  (slFinTwoBasis K).constr K ![ve, vf, vh]

private theorem mkSl2LinearMap_zero {K : Type*} [Field K] {n : ℕ} (ve vf vh : Sl2Std K n) :
    mkSl2LinearMap ve vf vh (slFinTwoBasis K 0) = ve := by
  rw [mkSl2LinearMap, Basis.constr_basis]; rfl

private theorem mkSl2LinearMap_one {K : Type*} [Field K] {n : ℕ} (ve vf vh : Sl2Std K n) :
    mkSl2LinearMap ve vf vh (slFinTwoBasis K 1) = vf := by
  rw [mkSl2LinearMap, Basis.constr_basis]; rfl

private theorem mkSl2LinearMap_two {K : Type*} [Field K] {n : ℕ} (ve vf vh : Sl2Std K n) :
    mkSl2LinearMap ve vf vh (slFinTwoBasis K 2) = vh := by
  rw [mkSl2LinearMap, Basis.constr_basis]; rfl

private theorem sl2LinearMap_ext {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {D₁ D₂ : SpecialLinear.sl (Fin 2) K →ₗ[K] V}
    (h0 : D₁ (slFinTwoBasis K 0) = D₂ (slFinTwoBasis K 0))
    (h1 : D₁ (slFinTwoBasis K 1) = D₂ (slFinTwoBasis K 1))
    (h2 : D₁ (slFinTwoBasis K 2) = D₂ (slFinTwoBasis K 2)) :
    D₁ = D₂ := by
  refine (slFinTwoBasis K).ext fun i ↦ ?_
  fin_cases i <;> assumption

private theorem isDeltaDerivation_slFinTwo_iff {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V]
    {δ : K} (D : SpecialLinear.sl (Fin 2) K →ₗ[K] V) :
    LieModule.IsDeltaDerivation δ D ↔
      ((2 : K) • D (slFinTwoBasis K 0) =
        δ • (⁅slFinTwoBasis K 2, D (slFinTwoBasis K 0)⁆ -
          ⁅slFinTwoBasis K 0, D (slFinTwoBasis K 2)⁆)) ∧
      (-((2 : K) • D (slFinTwoBasis K 1)) =
        δ • (⁅slFinTwoBasis K 2, D (slFinTwoBasis K 1)⁆ -
          ⁅slFinTwoBasis K 1, D (slFinTwoBasis K 2)⁆)) ∧
      (D (slFinTwoBasis K 2) =
        δ • (⁅slFinTwoBasis K 0, D (slFinTwoBasis K 1)⁆ -
          ⁅slFinTwoBasis K 1, D (slFinTwoBasis K 0)⁆)) := by
  constructor
  · intro hD
    refine ⟨?_, ?_, ?_⟩
    · have h := hD (slFinTwoBasis K 2) (slFinTwoBasis K 0)
      rwa [lie_slFinTwoBasis_two_zero, map_smul] at h
    · have h := hD (slFinTwoBasis K 2) (slFinTwoBasis K 1)
      rwa [lie_slFinTwoBasis_two_one, map_neg, map_smul] at h
    · have h := hD (slFinTwoBasis K 0) (slFinTwoBasis K 1)
      rwa [lie_slFinTwoBasis_zero_one] at h
  · rintro ⟨h20, h21, h01⟩
    let B := slFinTwoBasis K
    have hbasis : ∀ i j : Fin 3,
        D ⁅B i, B j⁆ = δ • (⁅B i, D (B j)⁆ - ⁅B j, D (B i)⁆) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · simp
      · simpa [B, lie_slFinTwoBasis_zero_one] using h01
      · have h := congrArg Neg.neg h20
        rw [← lie_skew (B 0) (B 2), map_neg]
        simpa [B, lie_slFinTwoBasis_two_zero, ← smul_neg, neg_sub] using h
      · have h := congrArg Neg.neg h01
        rw [← lie_skew (B 1) (B 0), map_neg]
        simpa [B, lie_slFinTwoBasis_zero_one, ← smul_neg, neg_sub] using h
      · simp
      · have h := congrArg Neg.neg h21
        rw [← lie_skew (B 1) (B 2), map_neg]
        simpa [B, lie_slFinTwoBasis_two_one, ← smul_neg, neg_sub] using h
      · simpa [B, lie_slFinTwoBasis_two_zero] using h20
      · simpa [B, lie_slFinTwoBasis_two_one] using h21
      · simp
    intro x y
    rw [← B.sum_repr x, ← B.sum_repr y, sum_lie, map_sum]
    simp only [sum_lie, lie_sum, map_sum, smul_lie, lie_smul, map_smul, hbasis, smul_sub,
      smul_smul, Finset.smul_sum, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm _ δ]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm _ δ, mul_comm ((B.repr y) j)]

private theorem lie_e_basisVector {K : Type*} [CommRing K] {n j : ℕ} (hj : j ≤ n) :
    ⁅slFinTwoBasis K 0, Sl2Std.basisVector K n j⁆ =
      (j : K) • Sl2Std.basisVector K n (j - 1) := by
  rw [Sl2Std.lie_slFinTwoBasis_zero, Sl2Std.raise_basisVector hj]

private theorem lie_f_basisVector {K : Type*} [CommRing K] {n : ℕ} (j : ℕ) :
    ⁅slFinTwoBasis K 1, Sl2Std.basisVector K n j⁆ =
      ((n : K) - j) • Sl2Std.basisVector K n (j + 1) := by
  rw [Sl2Std.lie_slFinTwoBasis_one, Sl2Std.lower_basisVector]

private theorem lie_h_basisVector {K : Type*} [CommRing K] {n : ℕ} (j : ℕ) :
    ⁅slFinTwoBasis K 2, Sl2Std.basisVector K n j⁆ =
      ((n : K) - 2 * j) • Sl2Std.basisVector K n j := by
  rw [Sl2Std.lie_slFinTwoBasis_two, Sl2Std.diag_basisVector]

private theorem basisVector_ne_zero {K : Type*} [Field K] {n j : ℕ} (hj : j ≤ n) :
    Sl2Std.basisVector K n j ≠ 0 := by
  rw [Sl2Std.basisVector_eq_basis (by omega)]
  exact (Sl2Std.basis K n).ne_zero ⟨j, by omega⟩

private theorem smul_basisVector_eq_iff {K : Type*} [Field K] {n j : ℕ} (hj : j ≤ n)
    {a b : K} :
    a • Sl2Std.basisVector K n j = b • Sl2Std.basisVector K n j ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 := congrFun h ⟨j, by omega⟩
  simp only [Sl2Std.smul_apply, Sl2Std.basisVector_apply, ↓reduceIte, mul_one] at h1
  exact h1

private theorem smul_basisVector_eq_zero_iff {K : Type*} [Field K] {n j : ℕ} (hj : j ≤ n)
    {a : K} :
    a • Sl2Std.basisVector K n j = 0 ↔ a = 0 := by
  simpa using (smul_basisVector_eq_iff (K := K) hj (a := a) (b := 0))

private theorem isDeltaDerivation_mkSl2LinearMap_mid {K : Type*} [Field K] {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m + 1 ≤ n) (δ η lam μ : K)
    (h20 : 2 * η = δ * (η * ((n : K) - 2 * ((m - 1 : ℕ) : K)) - μ * (m : K)))
    (h21 : -(2 * lam) = δ * (lam * ((n : K) - 2 * ((m + 1 : ℕ) : K)) - μ * ((n : K) - (m : K))))
    (h01 : μ = δ * (lam * ((m + 1 : ℕ) : K) - η * ((n : K) - ((m - 1 : ℕ) : K)))) :
    LieModule.IsDeltaDerivation δ
      (mkSl2LinearMap (η • Sl2Std.basisVector K n (m - 1))
        (lam • Sl2Std.basisVector K n (m + 1)) (μ • Sl2Std.basisVector K n m)) := by
  have hsub_add : m - 1 + 1 = m := by omega
  have hadd_sub : m + 1 - 1 = m := by omega
  rw [isDeltaDerivation_slFinTwo_iff]
  simp only [mkSl2LinearMap_zero, mkSl2LinearMap_one, mkSl2LinearMap_two,
    lie_smul, lie_e_basisVector (by omega : m + 1 ≤ n), lie_e_basisVector (by omega : m ≤ n),
    lie_f_basisVector, lie_h_basisVector, hsub_add, hadd_sub, ← neg_smul, smul_smul,
    ← sub_smul, smul_smul]
  rw [smul_basisVector_eq_iff (by omega : m - 1 ≤ n),
    smul_basisVector_eq_iff (by omega : m + 1 ≤ n), smul_basisVector_eq_iff (by omega : m ≤ n)]
  exact ⟨h20, h21, h01⟩

end BasisCalculus

/-! ### 2. `ℤ`-grading on `sl (Fin 2) K` and `TauCeti.Sl2Std K n` -/

section Grading

private def basisGrading {ι K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (b : Basis ι K M) (w : ι → ℤ) (g : ℤ) : Submodule K M :=
  Submodule.span K {x | ∃ i : ι, w i = g ∧ b i = x}

private theorem basis_mem_basisGrading {ι K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (b : Basis ι K M) (w : ι → ℤ) (i : ι) :
    b i ∈ basisGrading b w (w i) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

private noncomputable def basisDecompose {ι K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (b : Basis ι K M) (w : ι → ℤ) :
    M →ₗ[K] ⨁ g : ℤ, basisGrading b w g :=
  b.constr K fun i ↦
    DirectSum.lof K ℤ (fun g ↦ basisGrading b w g) (w i) ⟨b i, basis_mem_basisGrading b w i⟩

@[instance_reducible]
private noncomputable def basisDecomposition {ι K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (b : Basis ι K M) (w : ι → ℤ) :
    DirectSum.Decomposition (basisGrading b w) where
  decompose' := basisDecompose b w
  left_inv x := by
    have hx : x ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      simp [basisDecompose, DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
    | zero => simp
    | add u v _ _ ihu ihv => rw [map_add, map_add, ihu, ihv]
    | smul c u _ ihu =>
      have hsmul : ∀ (y : ⨁ g : ℤ, basisGrading b w g),
          DirectSum.coeAddMonoidHom (basisGrading b w) (c • y) =
            c • DirectSum.coeAddMonoidHom (basisGrading b w) y := by
        intro y
        induction y using DirectSum.induction_on' with
        | h0 => simp
        | hadd g z f _ _ ih =>
          rw [smul_add, map_add, map_add, ih, smul_add, DirectSum.coeAddMonoidHom_of,
            ← DirectSum.of_smul, DirectSum.coeAddMonoidHom_of]
          rfl
      rw [map_smul, hsmul, ihu]
  right_inv y := by
    induction y using DirectSum.induction_on' with
    | h0 => simp
    | hadd g x f _ hx ih =>
      clear hx
      rw [map_add, map_add, ih, add_right_cancel_iff]
      obtain ⟨v, hv⟩ := x
      rw [DirectSum.coeAddMonoidHom_of]
      induction hv using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl, rfl⟩ := hu
        simp [basisDecompose, DirectSum.lof_eq_of]
      | zero =>
        change basisDecompose b w 0 = DirectSum.of (fun i ↦ ↥(basisGrading b w i)) g 0
        rw [map_zero, map_zero]
      | add u w' _ _ ihu ihw =>
        have h1 : (⟨u + w', _⟩ : basisGrading b w g) =
            (⟨u, ‹_›⟩ : basisGrading b w g) + ⟨w', ‹_›⟩ := rfl
        rw [map_add, h1, map_add, ihu, ihw]
      | smul r u _ ihu =>
        have h1 : (⟨r • u, _⟩ : basisGrading b w g) =
            r • (⟨u, ‹_›⟩ : basisGrading b w g) := rfl
        rw [map_smul, h1, DirectSum.of_smul, ihu]

private def sl2Weight : Fin 3 → ℤ
  | 0 => -1
  | 1 => 1
  | 2 => 0

private noncomputable def sl2Grading (K : Type*) [Field K] :
    ℤ → Submodule K (SpecialLinear.sl (Fin 2) K) :=
  basisGrading (slFinTwoBasis K) sl2Weight

private noncomputable instance instSl2Decomposition (K : Type*) [Field K] :
    DirectSum.Decomposition (sl2Grading K) :=
  basisDecomposition (slFinTwoBasis K) sl2Weight

private noncomputable instance instSl2GradedLieAlgebra (K : Type*) [Field K] :
    GradedLieAlgebra (sl2Grading K) where
  bracket_mem {g₁ g₂ x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem x' hx' =>
      obtain ⟨i, rfl, rfl⟩ := hx'
      induction hy using Submodule.span_induction with
      | mem y' hy' =>
        obtain ⟨j, rfl, rfl⟩ := hy'
        rw [vadd_eq_add]
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · simp
        · rw [lie_slFinTwoBasis_zero_one, (rfl : sl2Weight 0 + sl2Weight 1 = sl2Weight 2)]
          exact basis_mem_basisGrading (slFinTwoBasis K) sl2Weight 2
        · rw [← lie_skew, lie_slFinTwoBasis_two_zero,
            (rfl : sl2Weight 0 + sl2Weight 2 = sl2Weight 0)]
          exact (sl2Grading K (sl2Weight 0)).neg_mem ((sl2Grading K (sl2Weight 0)).smul_mem 2
            (basis_mem_basisGrading (slFinTwoBasis K) sl2Weight 0))
        · rw [← lie_skew, lie_slFinTwoBasis_zero_one,
            (rfl : sl2Weight 1 + sl2Weight 0 = sl2Weight 2)]
          exact (sl2Grading K (sl2Weight 2)).neg_mem
            (basis_mem_basisGrading (slFinTwoBasis K) sl2Weight 2)
        · simp
        · rw [← lie_skew, lie_slFinTwoBasis_two_one, neg_neg,
            (rfl : sl2Weight 1 + sl2Weight 2 = sl2Weight 1)]
          exact (sl2Grading K (sl2Weight 1)).smul_mem 2
            (basis_mem_basisGrading (slFinTwoBasis K) sl2Weight 1)
        · rw [lie_slFinTwoBasis_two_zero, (rfl : sl2Weight 2 + sl2Weight 0 = sl2Weight 0)]
          exact (sl2Grading K (sl2Weight 0)).smul_mem 2
            (basis_mem_basisGrading (slFinTwoBasis K) sl2Weight 0)
        · rw [lie_slFinTwoBasis_two_one, (rfl : sl2Weight 2 + sl2Weight 1 = sl2Weight 1)]
          exact (sl2Grading K (sl2Weight 1)).neg_mem ((sl2Grading K (sl2Weight 1)).smul_mem 2
            (basis_mem_basisGrading (slFinTwoBasis K) sl2Weight 1))
        · simp
      | zero => simp
      | add u v _ _ ihu ihv => rw [lie_add]; exact (sl2Grading K _).add_mem ihu ihv
      | smul r u _ ihu => rw [lie_smul]; exact (sl2Grading K _).smul_mem r ihu
    | zero => simp
    | add u v _ _ ihu ihv => rw [add_lie]; exact (sl2Grading K _).add_mem ihu ihv
    | smul r u _ ihu => rw [smul_lie]; exact (sl2Grading K _).smul_mem r ihu

private noncomputable def sl2StdGrading (K : Type*) [Field K] (n : ℕ) :
    ℤ → Submodule K (Sl2Std K n) :=
  basisGrading (Sl2Std.basis K n) (fun i ↦ (i : ℤ))

private noncomputable instance instSl2StdDecomposition (K : Type*) [Field K] (n : ℕ) :
    DirectSum.Decomposition (sl2StdGrading K n) :=
  basisDecomposition (Sl2Std.basis K n) (fun i ↦ (i : ℤ))

private noncomputable instance instSl2StdGradedLieModule (K : Type*) [Field K] (n : ℕ) :
    GradedLieModule (sl2Grading K) (sl2StdGrading K n) where
  bracket_mem {g₁ g₂ x v} hx hv := by
    induction hx using Submodule.span_induction with
    | mem x' hx' =>
      obtain ⟨a, rfl, rfl⟩ := hx'
      induction hv using Submodule.span_induction with
      | mem v' hv' =>
        obtain ⟨i, rfl, rfl⟩ := hv'
        rw [vadd_eq_add]
        fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · rw [Sl2Std.lie_slFinTwoBasis_zero, Sl2Std.raise_basis]
          rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
          · simp [hi0]
          · have hmem := (sl2StdGrading K n (((i : ℕ) - 1 : ℕ) : ℤ)).smul_mem ((i : ℕ) : K)
              (basis_mem_basisGrading (Sl2Std.basis K n) (fun j ↦ (j : ℤ)) ⟨(i : ℕ) - 1, by omega⟩)
            have hg : (((i : ℕ) - 1 : ℕ) : ℤ) = sl2Weight 0 + (i : ℤ) := by
              simp [sl2Weight]; omega
            exact hg ▸ hmem
        · rw [Sl2Std.lie_slFinTwoBasis_one]
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hilt | hieq
          · rw [Sl2Std.lower_basis i hilt]
            have hmem := (sl2StdGrading K n (((i : ℕ) + 1 : ℕ) : ℤ)).smul_mem ((n : K) - (i : ℕ))
              (basis_mem_basisGrading (Sl2Std.basis K n) (fun j ↦ (j : ℤ)) ⟨(i : ℕ) + 1, by omega⟩)
            have hg : (((i : ℕ) + 1 : ℕ) : ℤ) = sl2Weight 1 + (i : ℤ) := by
              simp [sl2Weight]; omega
            exact hg ▸ hmem
          · have hilast : i = Fin.last n := Fin.ext hieq
            rw [hilast, Sl2Std.lower_basis_last]
            exact (sl2StdGrading K n _).zero_mem
        · rw [Sl2Std.lie_slFinTwoBasis_two, Sl2Std.diag_basis]
          have hmem := (sl2StdGrading K n (i : ℤ)).smul_mem ((n : K) - 2 * (i : ℕ))
            (basis_mem_basisGrading (Sl2Std.basis K n) (fun j ↦ (j : ℤ)) i)
          have hg : (i : ℤ) = sl2Weight 2 + (i : ℤ) := by simp [sl2Weight]
          exact hg ▸ hmem
      | zero => simp
      | add u w _ _ ihu ihw => rw [lie_add]; exact (sl2StdGrading K n _).add_mem ihu ihw
      | smul r u _ ihu => rw [lie_smul]; exact (sl2StdGrading K n _).smul_mem r ihu
    | zero => simp
    | add u w _ _ ihu ihw => rw [add_lie]; exact (sl2StdGrading K n _).add_mem ihu ihw
    | smul r u _ ihu => rw [smul_lie]; exact (sl2StdGrading K n _).smul_mem r ihu

private theorem mem_sl2StdGrading_eq_zero {K : Type*} [Field K] {n : ℕ} {g : ℤ}
    (hg : g < 0 ∨ (n : ℤ) < g) {v : Sl2Std K n} (hv : v ∈ sl2StdGrading K n g) :
    v = 0 := by
  have hset : {w : Sl2Std K n | ∃ i : Fin (n + 1), (i : ℤ) = g ∧ Sl2Std.basis K n i = w} = ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro i hi _
    have := i.isLt
    omega
  rw [sl2StdGrading, basisGrading, hset, Submodule.span_empty, Submodule.mem_bot] at hv
  exact hv

private theorem mem_sl2StdGrading_exists_smul {K : Type*} [Field K] {n : ℕ} {g : ℤ}
    (hg0 : 0 ≤ g) (hgn : g ≤ (n : ℤ)) {v : Sl2Std K n} (hv : v ∈ sl2StdGrading K n g) :
    ∃ c : K, v = c • Sl2Std.basisVector K n g.toNat := by
  have hlt : g.toNat < n + 1 := by omega
  let i₀ : Fin (n + 1) := ⟨g.toNat, hlt⟩
  have hset : {w : Sl2Std K n | ∃ i : Fin (n + 1), (i : ℤ) = g ∧ Sl2Std.basis K n i = w} =
      {Sl2Std.basis K n i₀} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      congr 1; ext; dsimp [i₀]; omega
    · rintro rfl
      exact ⟨i₀, by dsimp [i₀]; omega, rfl⟩
  rw [sl2StdGrading, basisGrading, hset, Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  exact ⟨c, by rw [Sl2Std.basisVector_eq_basis hlt]⟩

private theorem mem_sl2StdGrading_nat {K : Type*} [Field K] {n j : ℕ}
    {v : Sl2Std K n} (hv : v ∈ sl2StdGrading K n (j : ℤ)) :
    ∃ c : K, v = c • Sl2Std.basisVector K n j := by
  by_cases hjn : j ≤ n
  · obtain ⟨c, hc⟩ := mem_sl2StdGrading_exists_smul (by omega) (by omega) hv
    exact ⟨c, by simpa only [Int.toNat_natCast] using hc⟩
  · have hv0 : v = 0 := mem_sl2StdGrading_eq_zero (Or.inr (by omega)) hv
    exact ⟨0, by rw [hv0, zero_smul]⟩

end Grading

/-! ### 3. Explicit basis vectors for `δ = -2 / n` and `δ = 2 / (n + 2)` -/

section ExplicitBases

private noncomputable def negTwoDivNLinearMap (K : Type*) [Field K] (n : ℕ) (idx : Fin (n + 3)) :
    SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n :=
  if idx.1 = 0 then
    mkSl2LinearMap (Sl2Std.basisVector K n n) 0 0
  else if idx.1 = 1 then
    mkSl2LinearMap ((n : K) • Sl2Std.basisVector K n (n - 1)) 0
      ((2 : K) • Sl2Std.basisVector K n n)
  else if idx.1 < n + 1 then
    let m : ℕ := idx.1 - 1
    mkSl2LinearMap
      ((((m : ℕ) : K) * ((m + 1 : ℕ) : K)) • Sl2Std.basisVector K n (m - 1))
      (-(((n - m : ℕ) : K) * ((n - m + 1 : ℕ) : K)) • Sl2Std.basisVector K n (m + 1))
      (((2 : K) * ((m + 1 : ℕ) : K) * ((n - m + 1 : ℕ) : K)) • Sl2Std.basisVector K n m)
  else if idx.1 = n + 1 then
    mkSl2LinearMap 0 (-(n : K) • Sl2Std.basisVector K n 1) ((2 : K) • Sl2Std.basisVector K n 0)
  else
    mkSl2LinearMap 0 (Sl2Std.basisVector K n 0) 0

private theorem negTwoDivNLinearMap_zero (K : Type*) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    negTwoDivNLinearMap K n ⟨0, by omega⟩ =
      mkSl2LinearMap (Sl2Std.basisVector K n n) 0 0 := by
  simp [negTwoDivNLinearMap]

private theorem negTwoDivNLinearMap_one (K : Type*) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    negTwoDivNLinearMap K n ⟨1, by omega⟩ =
      mkSl2LinearMap ((n : K) • Sl2Std.basisVector K n (n - 1)) 0
        ((2 : K) • Sl2Std.basisVector K n n) := by
  simp [negTwoDivNLinearMap]

private theorem negTwoDivNLinearMap_mid (K : Type*) [Field K] (n : ℕ) (hn : 1 ≤ n)
    (k : ℕ) (hk : k < n - 1) :
    negTwoDivNLinearMap K n ⟨2 + k, by omega⟩ =
      let m := k + 1
      mkSl2LinearMap
        ((((m : ℕ) : K) * ((m + 1 : ℕ) : K)) • Sl2Std.basisVector K n (m - 1))
        (-(((n - m : ℕ) : K) * ((n - m + 1 : ℕ) : K)) • Sl2Std.basisVector K n (m + 1))
        (((2 : K) * ((m + 1 : ℕ) : K) * ((n - m + 1 : ℕ) : K)) • Sl2Std.basisVector K n m) := by
  simp only [negTwoDivNLinearMap, show 2 + k ≠ 0 by omega, show 2 + k ≠ 1 by omega,
    show 2 + k < n + 1 by omega, ↓reduceIte, show 2 + k - 1 = k + 1 by omega]

private theorem negTwoDivNLinearMap_n_add_one (K : Type*) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    negTwoDivNLinearMap K n ⟨n + 1, by omega⟩ =
      mkSl2LinearMap 0 (-(n : K) • Sl2Std.basisVector K n 1)
        ((2 : K) • Sl2Std.basisVector K n 0) := by
  simp only [negTwoDivNLinearMap, show n + 1 ≠ 0 by omega, show n + 1 ≠ 1 by omega,
    lt_irrefl _, ↓reduceIte]

private theorem negTwoDivNLinearMap_n_add_two (K : Type*) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    negTwoDivNLinearMap K n ⟨n + 2, by omega⟩ =
      mkSl2LinearMap 0 (Sl2Std.basisVector K n 0) 0 := by
  simp only [negTwoDivNLinearMap, show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega,
    show ¬ n + 2 < n + 1 by omega, show n + 2 ≠ n + 1 by omega, ↓reduceIte]

private def negTwoDivNDegree (n : ℕ) (idx : Fin (n + 3)) : ℤ :=
  if idx.1 = 0 then (n : ℤ) + 1
  else if idx.1 = 1 then (n : ℤ)
  else if idx.1 < n + 1 then ((idx.1 - 1 : ℕ) : ℤ)
  else if idx.1 = n + 1 then 0
  else -1

private theorem negTwoDivNDegree_injective (n : ℕ) : Function.Injective (negTwoDivNDegree n) := by
  intro i j hij
  have hi := i.isLt; have hj := j.isLt
  unfold negTwoDivNDegree at hij
  split_ifs at hij <;> ext <;> omega

private theorem negTwoDivNLinearMap_mem_homogeneous {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (idx : Fin (n + 3)) :
    ∀ β : ℤ, ∀ x ∈ sl2Grading K β,
      negTwoDivNLinearMap K n idx x ∈ sl2StdGrading K n (β + negTwoDivNDegree n idx) := by
  intro β x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl, rfl⟩ := hy
    have hmem_basis : ∀ (j : ℕ) (c : K),
        (j : ℤ) = sl2Weight a + negTwoDivNDegree n idx →
        c • Sl2Std.basisVector K n j ∈
          sl2StdGrading K n (sl2Weight a + negTwoDivNDegree n idx) := by
      intro j c hj
      rw [← hj]
      by_cases hjn : j ≤ n
      · rw [Sl2Std.basisVector_eq_basis (by omega)]
        exact (sl2StdGrading K n (j : ℤ)).smul_mem c
          (basis_mem_basisGrading (Sl2Std.basis K n) (fun i ↦ (i : ℤ)) ⟨j, by omega⟩)
      · rw [Sl2Std.basisVector_eq_zero (by omega), smul_zero]
        exact (sl2StdGrading K n _).zero_mem
    have hidx_lt := idx.isLt
    unfold negTwoDivNLinearMap
    split_ifs with h0 h1 hmid hlast1
    · fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [mkSl2LinearMap_zero]
        have h := hmem_basis n 1 (by simp [sl2Weight, negTwoDivNDegree, h0]); rwa [one_smul] at h
      · rw [mkSl2LinearMap_one]; exact (sl2StdGrading K n _).zero_mem
      · rw [mkSl2LinearMap_two]; exact (sl2StdGrading K n _).zero_mem
    · fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [mkSl2LinearMap_zero]
        exact hmem_basis (n - 1) (n : K) (by simp [sl2Weight, negTwoDivNDegree, h1]; omega)
      · rw [mkSl2LinearMap_one]; exact (sl2StdGrading K n _).zero_mem
      · rw [mkSl2LinearMap_two]
        exact hmem_basis n 2 (by simp [sl2Weight, negTwoDivNDegree, h1])
    · fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [mkSl2LinearMap_zero]
        exact hmem_basis (idx.1 - 1 - 1) _
          (by simp [sl2Weight, negTwoDivNDegree, h0, h1, hmid]; omega)
      · rw [mkSl2LinearMap_one]
        exact hmem_basis (idx.1 - 1 + 1) _
          (by simp [sl2Weight, negTwoDivNDegree, h0, h1, hmid]; omega)
      · rw [mkSl2LinearMap_two]
        exact hmem_basis (idx.1 - 1) _ (by simp [sl2Weight, negTwoDivNDegree, h0, h1, hmid])
    · fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [mkSl2LinearMap_zero]; exact (sl2StdGrading K n _).zero_mem
      · rw [mkSl2LinearMap_one]
        exact hmem_basis 1 (-(n : K)) (by simp [sl2Weight, negTwoDivNDegree, hlast1])
      · rw [mkSl2LinearMap_two]
        exact hmem_basis 0 2 (by simp [sl2Weight, negTwoDivNDegree, hlast1]; omega)
    · fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [mkSl2LinearMap_zero]; exact (sl2StdGrading K n _).zero_mem
      · rw [mkSl2LinearMap_one]
        have h := hmem_basis 0 1 (by simp [sl2Weight, negTwoDivNDegree, h0, h1, hmid, hlast1])
        rwa [one_smul] at h
      · rw [mkSl2LinearMap_two]; exact (sl2StdGrading K n _).zero_mem
  | zero => simp
  | add u v _ _ ihu ihv => rw [map_add]; exact (sl2StdGrading K n _).add_mem ihu ihv
  | smul r u _ ihu => rw [map_smul]; exact (sl2StdGrading K n _).smul_mem r ihu

private theorem negTwoDivNLinearMap_isDeltaDerivation {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (idx : Fin (n + 3)) :
    LieModule.IsDeltaDerivation (-2 / (n : K)) (negTwoDivNLinearMap K n idx) := by
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hidx_lt := idx.isLt
  unfold negTwoDivNLinearMap
  split_ifs with h0 h1 hmid hlast1
  · rw [isDeltaDerivation_slFinTwo_iff]
    simp only [mkSl2LinearMap_zero, mkSl2LinearMap_one, mkSl2LinearMap_two, lie_zero, sub_zero,
      lie_f_basisVector, lie_h_basisVector, smul_smul, sub_self, zero_smul, smul_zero, neg_zero,
      and_true]
    congr 1; field_simp; ring
  · rw [isDeltaDerivation_slFinTwo_iff]
    have hcast : ((n - 1 : ℕ) : K) = (n : K) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    have hsub : n - 1 + 1 = n := by omega
    simp only [mkSl2LinearMap_zero, mkSl2LinearMap_one, mkSl2LinearMap_two, lie_zero, zero_sub,
      lie_smul, lie_e_basisVector (le_refl n), lie_f_basisVector, lie_h_basisVector, hsub,
      smul_neg, smul_smul, ← sub_smul]
    refine ⟨?_, ?_, ?_⟩
    · congr 1; rw [hcast]; field_simp; ring
    · simp [sub_self]
    · rw [← neg_smul]; congr 1; rw [hcast]; field_simp; ring
  · set m : ℕ := idx.1 - 1
    have hm1 : 1 ≤ m := by omega
    have hmn : m + 1 ≤ n := by omega
    have hcast_m1 : ((m - 1 : ℕ) : K) = (m : K) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
    have hcast_nm : ((n - m : ℕ) : K) = (n : K) - (m : K) := Nat.cast_sub (by omega)
    have hcast_nm1 : ((n - m + 1 : ℕ) : K) = (n : K) - (m : K) + 1 := by
      rw [Nat.cast_add, hcast_nm, Nat.cast_one]
    have hcast_m_add1 : ((m + 1 : ℕ) : K) = (m : K) + 1 := by push_cast; ring
    refine isDeltaDerivation_mkSl2LinearMap_mid hm1 hmn _ _ _ _ ?_ ?_ ?_
    · rw [hcast_m1, hcast_m_add1, hcast_nm1]; field_simp; ring
    · rw [hcast_m_add1, hcast_nm, hcast_nm1]; field_simp; ring
    · rw [hcast_m1, hcast_m_add1, hcast_nm, hcast_nm1]; field_simp; ring
  · rw [isDeltaDerivation_slFinTwo_iff]
    simp only [mkSl2LinearMap_zero, mkSl2LinearMap_one, mkSl2LinearMap_two,
      lie_zero, zero_sub, sub_zero, lie_smul, ← neg_smul,
      lie_e_basisVector (by omega : 1 ≤ n), lie_e_basisVector (Nat.zero_le n),
      lie_f_basisVector, lie_h_basisVector, smul_smul, ← sub_smul]
    refine ⟨by simp, ?_, ?_⟩
    · congr 1; field_simp; ring
    · congr 1; field_simp; ring
  · rw [isDeltaDerivation_slFinTwo_iff]
    simp only [mkSl2LinearMap_zero, mkSl2LinearMap_one, mkSl2LinearMap_two,
      lie_zero, sub_zero, lie_e_basisVector (Nat.zero_le n), lie_h_basisVector,
      ← neg_smul, smul_smul, Nat.cast_zero, zero_smul, smul_zero, mul_zero, sub_self,
      true_and, and_true]
    congr 1; field_simp

private theorem negTwoDivNLinearMap_ne_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (idx : Fin (n + 3)) :
    negTwoDivNLinearMap K n idx ≠ 0 := by
  have hidx_lt := idx.isLt
  intro hzero
  unfold negTwoDivNLinearMap at hzero
  split_ifs at hzero with h0 h1 hmid hlast1
  · have h := DFunLike.congr_fun hzero (slFinTwoBasis K 0)
    rw [mkSl2LinearMap_zero, LinearMap.zero_apply] at h
    exact basisVector_ne_zero (le_refl n) h
  · have h := DFunLike.congr_fun hzero (slFinTwoBasis K 2)
    rw [mkSl2LinearMap_two, LinearMap.zero_apply,
      smul_basisVector_eq_zero_iff (le_refl n)] at h
    norm_num at h
  · set m : ℕ := idx.1 - 1
    have h := DFunLike.congr_fun hzero (slFinTwoBasis K 2)
    rw [mkSl2LinearMap_two, LinearMap.zero_apply,
      smul_basisVector_eq_zero_iff (by omega : m ≤ n)] at h
    have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnm1 : ((n - m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero two_ne_zero hm1) hnm1 h
  · have h := DFunLike.congr_fun hzero (slFinTwoBasis K 2)
    rw [mkSl2LinearMap_two, LinearMap.zero_apply,
      smul_basisVector_eq_zero_iff (Nat.zero_le n)] at h
    norm_num at h
  · have h := DFunLike.congr_fun hzero (slFinTwoBasis K 1)
    rw [mkSl2LinearMap_one, LinearMap.zero_apply] at h
    exact basisVector_ne_zero (Nat.zero_le n) h

private noncomputable def negTwoDivNVec {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (idx : Fin (n + 3)) :
    LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
      (Sl2Std K n) (-2 / (n : K)) :=
  ⟨negTwoDivNLinearMap K n idx, negTwoDivNLinearMap_isDeltaDerivation hn idx⟩

private noncomputable def twoDivNAddTwoLinearMap (K : Type*) [Field K] (n : ℕ)
    (k : Fin (n - 1)) :
    SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n :=
  let m : ℕ := k.1 + 1
  mkSl2LinearMap
    ((-1 : K) • Sl2Std.basisVector K n (m - 1))
    ((1 : K) • Sl2Std.basisVector K n (m + 1))
    ((2 : K) • Sl2Std.basisVector K n m)

private def twoDivNAddTwoDegree (k : ℕ) : ℤ :=
  ((k + 1 : ℕ) : ℤ)

private theorem twoDivNAddTwoLinearMap_mem_homogeneous {K : Type*} [Field K] (n : ℕ)
    (k : Fin (n - 1)) :
    ∀ β : ℤ, ∀ x ∈ sl2Grading K β,
      twoDivNAddTwoLinearMap K n k x ∈ sl2StdGrading K n (β + twoDivNAddTwoDegree k.1) := by
  intro β x hx
  have hk_lt := k.isLt
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl, rfl⟩ := hy
    have hmem_basis : ∀ (j : ℕ) (c : K),
        (j : ℤ) = sl2Weight a + twoDivNAddTwoDegree k.1 →
        c • Sl2Std.basisVector K n j ∈
          sl2StdGrading K n (sl2Weight a + twoDivNAddTwoDegree k.1) := by
      intro j c hj
      rw [← hj]
      by_cases hjn : j ≤ n
      · rw [Sl2Std.basisVector_eq_basis (by omega)]
        exact (sl2StdGrading K n (j : ℤ)).smul_mem c
          (basis_mem_basisGrading (Sl2Std.basis K n) (fun i ↦ (i : ℤ)) ⟨j, by omega⟩)
      · rw [Sl2Std.basisVector_eq_zero (by omega), smul_zero]
        exact (sl2StdGrading K n _).zero_mem
    unfold twoDivNAddTwoLinearMap
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [mkSl2LinearMap_zero]
      exact hmem_basis (k.1 + 1 - 1) (-1) (by simp [sl2Weight, twoDivNAddTwoDegree])
    · rw [mkSl2LinearMap_one]
      exact hmem_basis (k.1 + 1 + 1) 1 (by simp [sl2Weight, twoDivNAddTwoDegree]; omega)
    · rw [mkSl2LinearMap_two]
      exact hmem_basis (k.1 + 1) 2 (by simp [sl2Weight, twoDivNAddTwoDegree])
  | zero => simp
  | add u v _ _ ihu ihv => rw [map_add]; exact (sl2StdGrading K n _).add_mem ihu ihv
  | smul r u _ ihu => rw [map_smul]; exact (sl2StdGrading K n _).smul_mem r ihu

private theorem twoDivNAddTwoLinearMap_isDeltaDerivation {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (k : Fin (n - 1)) :
    LieModule.IsDeltaDerivation (2 / ((n : K) + 2)) (twoDivNAddTwoLinearMap K n k) := by
  have hn2_ne : (n : K) + 2 ≠ 0 := by
    have h : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h; exact h
  have hk_lt := k.isLt
  set m : ℕ := k.1 + 1
  have hm1 : 1 ≤ m := by omega
  have hmn : m + 1 ≤ n := by omega
  have hcast_m1 : ((m - 1 : ℕ) : K) = (m : K) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  have hcast_m_add1 : ((m + 1 : ℕ) : K) = (m : K) + 1 := by push_cast; ring
  refine isDeltaDerivation_mkSl2LinearMap_mid hm1 hmn _ _ _ _ ?_ ?_ ?_
  · rw [hcast_m1]; field_simp; ring
  · rw [hcast_m_add1]; field_simp; ring
  · rw [hcast_m1, hcast_m_add1]; field_simp; ring

private theorem twoDivNAddTwoLinearMap_ne_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (k : Fin (n - 1)) :
    twoDivNAddTwoLinearMap K n k ≠ 0 := by
  have hk_lt := k.isLt
  intro hzero
  have h := DFunLike.congr_fun hzero (slFinTwoBasis K 2)
  unfold twoDivNAddTwoLinearMap at h
  rw [mkSl2LinearMap_two, LinearMap.zero_apply,
    smul_basisVector_eq_zero_iff (by omega : k.1 + 1 ≤ n)] at h
  norm_num at h

private noncomputable def twoDivNAddTwoVec {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (k : Fin (n - 1)) :
    LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
      (Sl2Std K n) (2 / ((n : K) + 2)) :=
  ⟨twoDivNAddTwoLinearMap K n k, twoDivNAddTwoLinearMap_isDeltaDerivation n k⟩

end ExplicitBases

/-! ### 4. Homogeneous degree analysis for `δ`-derivations of `sl (Fin 2) K` into `V(n)` -/

section HomogeneousClassification

private theorem eq_zero_of_isDeltaDerivation_zero_dim {K : Type*} [Field K] [CharZero K]
    (δ : K) (D : SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K 0)
    (hD : LieModule.IsDeltaDerivation δ D) :
    D = 0 := by
  rw [isDeltaDerivation_slFinTwo_iff] at hD
  obtain ⟨h20, h21, h01⟩ := hD
  have hmem0 : ∀ v : Sl2Std K 0, v ∈ sl2StdGrading K 0 0 := by
    intro v
    rw [← (Sl2Std.basis K 0).sum_repr v]
    refine sum_mem fun i _ ↦ (sl2StdGrading K 0 0).smul_mem _ ?_
    have hi0 : (i : ℤ) = 0 := by have := i.isLt; omega
    exact hi0 ▸ basis_mem_basisGrading (Sl2Std.basis K 0) (fun j ↦ (j : ℤ)) i
  obtain ⟨eta, heta⟩ := mem_sl2StdGrading_nat (hmem0 (D (slFinTwoBasis K 0)))
  obtain ⟨lam, hlam⟩ := mem_sl2StdGrading_nat (hmem0 (D (slFinTwoBasis K 1)))
  obtain ⟨mu, hmu⟩ := mem_sl2StdGrading_nat (hmem0 (D (slFinTwoBasis K 2)))
  rw [heta, hmu, lie_smul, lie_smul, lie_e_basisVector (le_refl 0), lie_h_basisVector,
    smul_smul, smul_smul] at h20
  simp only [Nat.cast_zero, mul_zero, sub_zero, zero_smul, smul_zero] at h20
  rw [smul_basisVector_eq_zero_iff (le_refl 0)] at h20
  have heta0 : eta = 0 := (mul_eq_zero.mp h20).resolve_left two_ne_zero
  rw [hlam, hmu, lie_smul, lie_smul, lie_f_basisVector, lie_h_basisVector,
    Sl2Std.basisVector_eq_zero (by omega : 0 < 1), smul_zero, smul_zero, sub_zero, smul_smul,
    smul_smul] at h21
  simp only [Nat.cast_zero, mul_zero, sub_zero, zero_smul, smul_zero] at h21
  rw [neg_eq_zero, smul_basisVector_eq_zero_iff (le_refl 0)] at h21
  have hlam0 : lam = 0 := (mul_eq_zero.mp h21).resolve_left two_ne_zero
  rw [hmu, hlam, heta, heta0, hlam0, zero_smul, lie_zero, lie_zero, sub_self, smul_zero] at h01
  refine sl2LinearMap_ext ?_ ?_ ?_
  · rw [heta, heta0, zero_smul]; exact (LinearMap.zero_apply _).symm
  · rw [hlam, hlam0, zero_smul]; exact (LinearMap.zero_apply _).symm
  · rw [hmu, h01]; exact (LinearMap.zero_apply _).symm

/-- Key polynomial identity for interior weights `1 ≤ m ≤ n - 1` (`Case 3` of Lemma 9):
eliminating the `h`-coefficient `μ` from the three `δ`-derivation equations leaves a `2 × 2` linear
system in `(η, λ)` whose determinant factors as `-(1 - δ) * (n * δ + 2) * ((n + 2) * δ - 2)`. -/
private theorem interior_det_factorization {K : Type*} [CommRing K] (n m δ : K) :
    (2 - δ * (n - 2 * m + 2) - δ ^ 2 * m * (n - m + 1)) *
        (2 + δ * (n - 2 * m - 2) - δ ^ 2 * (n - m) * (m + 1)) -
      (δ ^ 2 * m * (m + 1)) * (δ ^ 2 * (n - m) * (n - m + 1)) =
    -(1 - δ) * (n * δ + 2) * ((n + 2) * δ - 2) := by
  ring

private noncomputable def Sl2Eq20 {K : Type*} [Field K] {n : ℕ} (δ : K)
    (D : SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n) : Prop :=
  (2 : K) • D (slFinTwoBasis K 0) =
    δ • (⁅slFinTwoBasis K 2, D (slFinTwoBasis K 0)⁆ - ⁅slFinTwoBasis K 0, D (slFinTwoBasis K 2)⁆)

private noncomputable def Sl2Eq21 {K : Type*} [Field K] {n : ℕ} (δ : K)
    (D : SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n) : Prop :=
  -((2 : K) • D (slFinTwoBasis K 1)) =
    δ • (⁅slFinTwoBasis K 2, D (slFinTwoBasis K 1)⁆ - ⁅slFinTwoBasis K 1, D (slFinTwoBasis K 2)⁆)

private noncomputable def Sl2Eq01 {K : Type*} [Field K] {n : ℕ} (δ : K)
    (D : SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n) : Prop :=
  D (slFinTwoBasis K 2) =
    δ • (⁅slFinTwoBasis K 0, D (slFinTwoBasis K 1)⁆ - ⁅slFinTwoBasis K 1, D (slFinTwoBasis K 0)⁆)

private noncomputable def HomogDeltaSub {K : Type*} [Field K] (n : ℕ) (δ : K) (γ : ℤ) :=
  LieModule.homogeneousDeltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
    (Sl2Std K n) (sl2Grading K) (sl2StdGrading K n) δ γ

private noncomputable def HomogeneousClassificationProp {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (δ : K) (γ : ℤ) (D : HomogDeltaSub n δ γ) : Prop :=
  D = 0 ∨
    (δ = -2 / (n : K) ∧ ∃ idx : Fin (n + 3), ∃ c : K, D.1.1 = c • (negTwoDivNVec hn idx).1) ∨
    (δ = 2 / ((n : K) + 2) ∧ 2 ≤ n ∧ ∃ k : Fin (n - 1), ∃ c : K,
      D.1.1 = c • (twoDivNAddTwoVec n k).1) ∨
    (δ = 1)

private theorem homogeneous_classification_top {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (δ : K) (γ : ℤ) (D : HomogDeltaSub n δ γ)
    (hDe_mem : D.1.1 (slFinTwoBasis K 0) ∈ sl2StdGrading K n (-1 + γ))
    (hDf_mem : D.1.1 (slFinTwoBasis K 1) ∈ sl2StdGrading K n (1 + γ))
    (hDh_mem : D.1.1 (slFinTwoBasis K 2) ∈ sl2StdGrading K n (0 + γ))
    (h20 : Sl2Eq20 δ D.1.1) (hγ : γ = (n : ℤ) + 1) :
    HomogeneousClassificationProp hn δ γ D := by
  unfold Sl2Eq20 at h20
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDf0 : D.1.1 (slFinTwoBasis K 1) = 0 := mem_sl2StdGrading_eq_zero (Or.inr (by omega)) hDf_mem
  have hDh0 : D.1.1 (slFinTwoBasis K 2) = 0 := mem_sl2StdGrading_eq_zero (Or.inr (by omega)) hDh_mem
  obtain ⟨eta, heta⟩ := mem_sl2StdGrading_nat ((show -1 + γ = (n : ℤ) by omega) ▸ hDe_mem)
  rw [heta, hDh0, lie_zero, sub_zero, lie_smul, lie_h_basisVector, smul_smul, smul_smul,
    smul_smul, smul_basisVector_eq_iff (le_refl n)] at h20
  have hfac : eta * (2 + (n : K) * δ) = 0 := by linear_combination h20
  rcases mul_eq_zero.mp hfac with rfl | hroot
  · left; apply Subtype.ext; apply Subtype.ext
    refine sl2LinearMap_ext ?_ hDf0 hDh0
    rw [heta, zero_smul]; exact (LinearMap.zero_apply _).symm
  · right; left
    have hδ : δ = -2 / (n : K) := by rw [eq_div_iff hn_ne]; linear_combination hroot
    refine ⟨hδ, ⟨0, by omega⟩, eta, sl2LinearMap_ext ?_ ?_ ?_⟩
    · simp only [LinearMap.smul_apply, negTwoDivNVec, negTwoDivNLinearMap_zero K n hn,
        mkSl2LinearMap_zero, heta]
    · simp only [LinearMap.smul_apply, negTwoDivNVec, negTwoDivNLinearMap_zero K n hn,
        mkSl2LinearMap_one, hDf0, smul_zero]
    · simp only [LinearMap.smul_apply, negTwoDivNVec, negTwoDivNLinearMap_zero K n hn,
        mkSl2LinearMap_two, hDh0, smul_zero]

private theorem homogeneous_classification_subtop {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (δ : K) (γ : ℤ) (D : HomogDeltaSub n δ γ)
    (hDe_mem : D.1.1 (slFinTwoBasis K 0) ∈ sl2StdGrading K n (-1 + γ))
    (hDf_mem : D.1.1 (slFinTwoBasis K 1) ∈ sl2StdGrading K n (1 + γ))
    (hDh_mem : D.1.1 (slFinTwoBasis K 2) ∈ sl2StdGrading K n (0 + γ))
    (h20 : Sl2Eq20 δ D.1.1) (h01 : Sl2Eq01 δ D.1.1) (hγ : γ = (n : ℤ)) :
    HomogeneousClassificationProp hn δ γ D := by
  unfold Sl2Eq20 at h20; unfold Sl2Eq01 at h01
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDf0 : D.1.1 (slFinTwoBasis K 1) = 0 := mem_sl2StdGrading_eq_zero (Or.inr (by omega)) hDf_mem
  obtain ⟨mu, hmu⟩ := mem_sl2StdGrading_nat ((show 0 + γ = (n : ℤ) by omega) ▸ hDh_mem)
  obtain ⟨eta, heta⟩ := mem_sl2StdGrading_nat ((show -1 + γ = ((n - 1 : ℕ) : ℤ) by omega) ▸ hDe_mem)
  have hcast_n1 : ((n - 1 : ℕ) : K) = (n : K) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hsub_add : n - 1 + 1 = n := by omega
  rw [hmu, hDf0, heta, lie_zero, zero_sub, lie_smul, lie_f_basisVector, hsub_add, hcast_n1,
    smul_neg, ← neg_smul, smul_smul, smul_smul, smul_basisVector_eq_iff (le_refl n)] at h01
  have hmu_eq : mu = -δ * eta := by linear_combination h01
  rw [heta, hmu, lie_smul, lie_smul, lie_h_basisVector, lie_e_basisVector (le_refl n),
    hcast_n1, smul_smul, smul_smul, smul_smul, ← sub_smul, smul_smul,
    smul_basisVector_eq_iff (by omega : n - 1 ≤ n)] at h20
  have hquad : eta * (1 - δ) * (2 + (n : K) * δ) = 0 := by
    calc eta * (1 - δ) * (2 + (n : K) * δ)
        = (2 * eta - δ * (eta * ((n : K) - 2 * ((n : K) - 1)) - mu * (n : K))) -
            δ * (n : K) * (mu - -δ * eta) := by ring
      _ = 0 := by rw [h20, hmu_eq]; ring
  rcases mul_eq_zero.mp hquad with h12 | hroot
  · rcases mul_eq_zero.mp h12 with rfl | h1
    · left; apply Subtype.ext; apply Subtype.ext
      refine sl2LinearMap_ext ?_ hDf0 ?_
      · rw [heta, zero_smul]; exact (LinearMap.zero_apply _).symm
      · rw [hmu, hmu_eq, mul_zero, zero_smul]; exact (LinearMap.zero_apply _).symm
    · right; right; right; linear_combination -h1
  · right; left
    have hδ : δ = -2 / (n : K) := by rw [eq_div_iff hn_ne]; linear_combination hroot
    refine ⟨hδ, ⟨1, by omega⟩, eta / (n : K), sl2LinearMap_ext ?_ ?_ ?_⟩
    · simp only [LinearMap.smul_apply, negTwoDivNVec, negTwoDivNLinearMap_one K n hn,
        mkSl2LinearMap_zero, heta, smul_smul]
      congr 1; field_simp
    · simp only [LinearMap.smul_apply, negTwoDivNVec, negTwoDivNLinearMap_one K n hn,
        mkSl2LinearMap_one, hDf0, smul_zero]
    · simp only [LinearMap.smul_apply, negTwoDivNVec, negTwoDivNLinearMap_one K n hn,
        mkSl2LinearMap_two, hmu, hmu_eq, hδ, smul_smul]
      congr 1; field_simp

private theorem homogeneous_classification_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (δ : K) (γ : ℤ) (D : HomogDeltaSub n δ γ)
    (hDe_mem : D.1.1 (slFinTwoBasis K 0) ∈ sl2StdGrading K n (-1 + γ))
    (hDf_mem : D.1.1 (slFinTwoBasis K 1) ∈ sl2StdGrading K n (1 + γ))
    (hDh_mem : D.1.1 (slFinTwoBasis K 2) ∈ sl2StdGrading K n (0 + γ))
    (h21 : Sl2Eq21 δ D.1.1) (h01 : Sl2Eq01 δ D.1.1) (hγ : γ = 0) :
    HomogeneousClassificationProp hn δ γ D := by
  unfold Sl2Eq21 at h21; unfold Sl2Eq01 at h01
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDe0 : D.1.1 (slFinTwoBasis K 0) = 0 := mem_sl2StdGrading_eq_zero (Or.inl (by omega)) hDe_mem
  obtain ⟨mu, hmu⟩ := mem_sl2StdGrading_nat ((show 0 + γ = (0 : ℤ) by omega) ▸ hDh_mem)
  obtain ⟨lam, hlam⟩ := mem_sl2StdGrading_nat ((show 1 + γ = (1 : ℤ) by omega) ▸ hDf_mem)
  rw [hmu, hlam, hDe0, lie_zero, sub_zero, lie_smul, lie_e_basisVector (by omega : 1 ≤ n),
    smul_smul, smul_smul, smul_basisVector_eq_iff (Nat.zero_le n)] at h01
  have hmu_eq : mu = δ * lam := by
    have h1 : ((1 : ℕ) : K) = 1 := Nat.cast_one
    rw [h1, mul_one] at h01; exact h01
  rw [hlam, hmu, lie_smul, lie_smul, lie_h_basisVector, lie_f_basisVector,
    ← neg_smul, smul_smul, smul_smul, smul_smul, ← sub_smul, smul_smul,
    smul_basisVector_eq_iff (by omega : 1 ≤ n)] at h21
  have hquad : lam * (1 - δ) * (2 + (n : K) * δ) = 0 := by
    have h1 : ((1 : ℕ) : K) = 1 := Nat.cast_one
    have h0 : ((0 : ℕ) : K) = 0 := Nat.cast_zero
    rw [h1, h0, sub_zero] at h21
    calc lam * (1 - δ) * (2 + (n : K) * δ)
        = -(-2 * lam - δ * (lam * ((n : K) - 2 * 1) - mu * (n : K))) +
            δ * (n : K) * (mu - δ * lam) := by ring
      _ = 0 := by rw [h21, hmu_eq]; ring
  rcases mul_eq_zero.mp hquad with h12 | hroot
  · rcases mul_eq_zero.mp h12 with rfl | h1
    · left; apply Subtype.ext; apply Subtype.ext
      refine sl2LinearMap_ext hDe0 ?_ ?_
      · rw [hlam, zero_smul]; exact (LinearMap.zero_apply _).symm
      · rw [hmu, hmu_eq, mul_zero, zero_smul]; exact (LinearMap.zero_apply _).symm
    · right; right; right; linear_combination -h1
  · right; left
    have hδ : δ = -2 / (n : K) := by rw [eq_div_iff hn_ne]; linear_combination hroot
    refine ⟨hδ, ⟨n + 1, by omega⟩, -(lam / (n : K)), sl2LinearMap_ext ?_ ?_ ?_⟩
    · simp only [LinearMap.smul_apply, negTwoDivNVec, negTwoDivNLinearMap_n_add_one K n hn,
        mkSl2LinearMap_zero, hDe0, smul_zero]
    · simp only [LinearMap.smul_apply, negTwoDivNVec, negTwoDivNLinearMap_n_add_one K n hn,
        mkSl2LinearMap_one, hlam, smul_smul]
      congr 1; field_simp
    · simp only [LinearMap.smul_apply, negTwoDivNVec, negTwoDivNLinearMap_n_add_one K n hn,
        mkSl2LinearMap_two, hmu, hmu_eq, hδ, smul_smul]
      congr 1; field_simp

private theorem homogeneous_classification_bot {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (δ : K) (γ : ℤ) (D : HomogDeltaSub n δ γ)
    (hDe_mem : D.1.1 (slFinTwoBasis K 0) ∈ sl2StdGrading K n (-1 + γ))
    (hDf_mem : D.1.1 (slFinTwoBasis K 1) ∈ sl2StdGrading K n (1 + γ))
    (hDh_mem : D.1.1 (slFinTwoBasis K 2) ∈ sl2StdGrading K n (0 + γ))
    (h21 : Sl2Eq21 δ D.1.1) (hγ : γ = -1) :
    HomogeneousClassificationProp hn δ γ D := by
  unfold Sl2Eq21 at h21
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDe0 : D.1.1 (slFinTwoBasis K 0) = 0 := mem_sl2StdGrading_eq_zero (Or.inl (by omega)) hDe_mem
  have hDh0 : D.1.1 (slFinTwoBasis K 2) = 0 := mem_sl2StdGrading_eq_zero (Or.inl (by omega)) hDh_mem
  obtain ⟨lam, hlam⟩ := mem_sl2StdGrading_nat ((show 1 + γ = (0 : ℤ) by omega) ▸ hDf_mem)
  rw [hlam, hDh0, lie_zero, sub_zero, lie_smul, lie_h_basisVector, ← neg_smul, smul_smul,
    smul_smul, smul_smul, smul_basisVector_eq_iff (Nat.zero_le n)] at h21
  have hfac : lam * (2 + (n : K) * δ) = 0 := by
    simp only [Nat.cast_zero, mul_zero, sub_zero] at h21
    linear_combination -h21
  rcases mul_eq_zero.mp hfac with rfl | hroot
  · left; apply Subtype.ext; apply Subtype.ext
    refine sl2LinearMap_ext hDe0 ?_ hDh0
    rw [hlam, zero_smul]; exact (LinearMap.zero_apply _).symm
  · right; left
    have hδ : δ = -2 / (n : K) := by rw [eq_div_iff hn_ne]; linear_combination hroot
    refine ⟨hδ, ⟨n + 2, by omega⟩, lam, sl2LinearMap_ext ?_ ?_ ?_⟩
    · simp only [LinearMap.smul_apply, negTwoDivNVec, negTwoDivNLinearMap_n_add_two K n hn,
        mkSl2LinearMap_zero, hDe0, smul_zero]
    · simp only [LinearMap.smul_apply, negTwoDivNVec, negTwoDivNLinearMap_n_add_two K n hn,
        mkSl2LinearMap_one, hlam]
    · simp only [LinearMap.smul_apply, negTwoDivNVec, negTwoDivNLinearMap_n_add_two K n hn,
        mkSl2LinearMap_two, hDh0, smul_zero]

private theorem homogeneous_classification_interior {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (δ : K) (γ : ℤ) (D : HomogDeltaSub n δ γ)
    (hDe_mem : D.1.1 (slFinTwoBasis K 0) ∈ sl2StdGrading K n (-1 + γ))
    (hDf_mem : D.1.1 (slFinTwoBasis K 1) ∈ sl2StdGrading K n (1 + γ))
    (hDh_mem : D.1.1 (slFinTwoBasis K 2) ∈ sl2StdGrading K n (0 + γ))
    (h20 : Sl2Eq20 δ D.1.1) (h21 : Sl2Eq21 δ D.1.1) (h01 : Sl2Eq01 δ D.1.1)
    (hm_low : 1 ≤ γ) (hm_high : γ ≤ (n : ℤ) - 1) :
    HomogeneousClassificationProp hn δ γ D := by
  unfold Sl2Eq20 at h20; unfold Sl2Eq21 at h21; unfold Sl2Eq01 at h01
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : 2 ≤ n := by omega
  set m : ℕ := γ.toNat
  have hm1 : 1 ≤ m := by omega
  have hmn : m + 1 ≤ n := by omega
  have hm_cast : (m : ℤ) = γ := Int.toNat_of_nonneg (by omega)
  obtain ⟨eta, heta⟩ := mem_sl2StdGrading_nat ((show -1 + γ = ((m - 1 : ℕ) : ℤ) by omega) ▸ hDe_mem)
  obtain ⟨lam, hlam⟩ := mem_sl2StdGrading_nat ((show 1 + γ = ((m + 1 : ℕ) : ℤ) by omega) ▸ hDf_mem)
  obtain ⟨mu, hmu⟩ := mem_sl2StdGrading_nat ((show 0 + γ = (m : ℤ) by omega) ▸ hDh_mem)
  have hcast_m1 : ((m - 1 : ℕ) : K) = (m : K) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  have hcast_m_add1 : ((m + 1 : ℕ) : K) = (m : K) + 1 := by push_cast; ring
  rw [heta, hmu, lie_smul, lie_smul, lie_h_basisVector, lie_e_basisVector (by omega : m ≤ n),
    hcast_m1, smul_smul, smul_smul, smul_smul, ← sub_smul, smul_smul,
    smul_basisVector_eq_iff (by omega : m - 1 ≤ n)] at h20
  rw [hlam, hmu, lie_smul, lie_smul, lie_h_basisVector, lie_f_basisVector,
    hcast_m_add1, ← neg_smul, smul_smul, smul_smul, smul_smul, ← sub_smul, smul_smul,
    smul_basisVector_eq_iff (by omega : m + 1 ≤ n)] at h21
  rw [hmu, hlam, heta, lie_smul, lie_smul, lie_e_basisVector (by omega : m + 1 ≤ n),
    lie_f_basisVector, show m + 1 - 1 = m by omega, show m - 1 + 1 = m by omega,
    hcast_m_add1, hcast_m1, smul_smul, smul_smul, ← sub_smul, smul_smul,
    smul_basisVector_eq_iff (by omega : m ≤ n)] at h01
  set PA : K := 2 - δ * ((n : K) - 2 * (m : K) + 2) - δ ^ 2 * (m : K) * ((n : K) - (m : K) + 1)
  set QA : K := δ ^ 2 * (m : K) * ((m : K) + 1)
  set PB : K := 2 + δ * ((n : K) - 2 * (m : K) - 2) - δ ^ 2 * ((n : K) - (m : K)) * ((m : K) + 1)
  set QB : K := δ ^ 2 * ((n : K) - (m : K)) * ((n : K) - (m : K) + 1)
  have heqA : PA * eta + QA * lam = 0 := by
    calc PA * eta + QA * lam
        = (2 * eta - δ * (eta * ((n : K) - 2 * ((m : K) - 1)) - mu * (m : K))) +
            δ * (m : K) * (δ * (lam * ((m : K) + 1) - eta * ((n : K) - ((m : K) - 1))) - mu) := by
          dsimp [PA, QA]; ring
      _ = 0 := by rw [h20, h01]; ring
  have heqB : QB * eta + PB * lam = 0 := by
    dsimp [PB, QB]
    linear_combination -h21 + δ * ((n : K) - (m : K)) * h01
  have hdet := interior_det_factorization (n : K) (m : K) δ
  have hdet_eta : (-(1 - δ) * ((n : K) * δ + 2) * (((n : K) + 2) * δ - 2)) * eta = 0 := by
    rw [← hdet]
    calc (PA * PB - QA * QB) * eta
        = PB * (PA * eta + QA * lam) - QA * (QB * eta + PB * lam) := by ring
      _ = 0 := by rw [heqA, heqB]; ring
  have hdet_lam : (-(1 - δ) * ((n : K) * δ + 2) * (((n : K) + 2) * δ - 2)) * lam = 0 := by
    rw [← hdet]
    calc (PA * PB - QA * QB) * lam
        = PA * (QB * eta + PB * lam) - QB * (PA * eta + QA * lam) := by ring
      _ = 0 := by rw [heqB, heqA]; ring
  by_cases hroots : (1 - δ) * ((n : K) * δ + 2) * (((n : K) + 2) * δ - 2) = 0
  · have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : (m : K) + 1 ≠ 0 := by
      have h : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at h; exact h
    rcases mul_eq_zero.mp hroots with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · right; right; right; linear_combination -h1
      · right; left
        have hδ : δ = -2 / (n : K) := by rw [eq_div_iff hn_ne]; linear_combination h2
        have hQA_ne : QA ≠ 0 := by
          dsimp [QA]; rw [hδ]
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (div_ne_zero (by norm_num) hn_ne)) hm_ne)
            hm1_ne
        have hlam_eq : lam = -(((n : K) - (m : K)) * ((n : K) - (m : K) + 1)) /
            ((m : K) * ((m : K) + 1)) * eta := by
          apply mul_left_cancel₀ hQA_ne
          calc QA * lam = -(PA * eta) := by linear_combination heqA
            _ = QA * (-(((n : K) - (m : K)) * ((n : K) - (m : K) + 1)) /
                ((m : K) * ((m : K) + 1)) * eta) := by
              dsimp [PA, QA]; rw [hδ]; field_simp; ring
        have hmu_eq : mu = (2 * ((m : K) + 1) * ((n : K) - (m : K) + 1)) /
            ((m : K) * ((m : K) + 1)) * eta := by
          rw [h01, hlam_eq, hδ]; field_simp; ring
        have hm_sub_add : m - 1 + 1 = m := by omega
        have hcast_nm : ((n - m : ℕ) : K) = (n : K) - (m : K) := Nat.cast_sub (by omega)
        have hcast_nm1 : ((n - m + 1 : ℕ) : K) = (n : K) - (m : K) + 1 := by
          rw [Nat.cast_add, hcast_nm, Nat.cast_one]
        refine ⟨hδ, ⟨2 + (m - 1), by omega⟩, eta / ((m : K) * ((m : K) + 1)),
          sl2LinearMap_ext ?_ ?_ ?_⟩
        · simp only [LinearMap.smul_apply, negTwoDivNVec,
            negTwoDivNLinearMap_mid K n hn (m - 1) (by omega), hm_sub_add,
            mkSl2LinearMap_zero, heta, smul_smul]
          congr 1; rw [hcast_m_add1]; field_simp
        · simp only [LinearMap.smul_apply, negTwoDivNVec,
            negTwoDivNLinearMap_mid K n hn (m - 1) (by omega), hm_sub_add,
            mkSl2LinearMap_one, hlam, hlam_eq, smul_smul]
          congr 1; rw [hcast_nm, hcast_nm1]; field_simp
        · simp only [LinearMap.smul_apply, negTwoDivNVec,
            negTwoDivNLinearMap_mid K n hn (m - 1) (by omega), hm_sub_add,
            mkSl2LinearMap_two, hmu, hmu_eq, smul_smul]
          congr 1; rw [hcast_m_add1, hcast_nm1]; field_simp
    · right; right; left
      have hn2_ne : (n : K) + 2 ≠ 0 := by
        have h : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at h; exact h
      have hδ : δ = 2 / ((n : K) + 2) := by rw [eq_div_iff hn2_ne]; linear_combination h3
      have hQA_ne : QA ≠ 0 := by
        dsimp [QA]; rw [hδ]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (div_ne_zero two_ne_zero hn2_ne)) hm_ne)
          hm1_ne
      have hlam_eq : lam = -eta := by
        apply mul_left_cancel₀ hQA_ne
        calc QA * lam = -(PA * eta) := by linear_combination heqA
          _ = QA * (-eta) := by dsimp [PA, QA]; rw [hδ]; field_simp; ring
      have hmu_eq : mu = -2 * eta := by rw [h01, hlam_eq, hδ]; field_simp; ring
      have hsub_idx : m - 1 + 1 = m := by omega
      refine ⟨hδ, hn2, ⟨m - 1, by omega⟩, -eta, sl2LinearMap_ext ?_ ?_ ?_⟩
      · rw [LinearMap.smul_apply]; dsimp [twoDivNAddTwoVec, twoDivNAddTwoLinearMap]
        rw [mkSl2LinearMap_zero, heta, neg_smul, neg_one_smul, smul_neg, neg_neg]
      · rw [LinearMap.smul_apply]; dsimp [twoDivNAddTwoVec, twoDivNAddTwoLinearMap]
        rw [mkSl2LinearMap_one, hsub_idx, hlam, hlam_eq, one_smul]
      · rw [LinearMap.smul_apply]; dsimp [twoDivNAddTwoVec, twoDivNAddTwoLinearMap]
        rw [mkSl2LinearMap_two, hsub_idx, hmu, hmu_eq, smul_smul]; congr 1; ring
  · left
    have hdet_ne : -(1 - δ) * ((n : K) * δ + 2) * (((n : K) + 2) * δ - 2) ≠ 0 := fun hc ↦
      hroots (by linear_combination -hc)
    have heta0 : eta = 0 := (mul_eq_zero.mp hdet_eta).resolve_left hdet_ne
    have hlam0 : lam = 0 := (mul_eq_zero.mp hdet_lam).resolve_left hdet_ne
    have hmu0 : mu = 0 := by rw [h01, hlam0, heta0]; ring
    apply Subtype.ext; apply Subtype.ext
    refine sl2LinearMap_ext ?_ ?_ ?_
    · rw [heta, heta0, zero_smul]; exact (LinearMap.zero_apply _).symm
    · rw [hlam, hlam0, zero_smul]; exact (LinearMap.zero_apply _).symm
    · rw [hmu, hmu0, zero_smul]; exact (LinearMap.zero_apply _).symm

private theorem homogeneous_classification_of_one_le {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (δ : K) (γ : ℤ) (D : HomogDeltaSub n δ γ) :
    HomogeneousClassificationProp hn δ γ D := by
  have hDe_mem : D.1.1 (slFinTwoBasis K 0) ∈ sl2StdGrading K n (-1 + γ) :=
    D.2 (-1) (slFinTwoBasis K 0) (basis_mem_basisGrading (slFinTwoBasis K) sl2Weight 0)
  have hDf_mem : D.1.1 (slFinTwoBasis K 1) ∈ sl2StdGrading K n (1 + γ) :=
    D.2 1 (slFinTwoBasis K 1) (basis_mem_basisGrading (slFinTwoBasis K) sl2Weight 1)
  have hDh_mem : D.1.1 (slFinTwoBasis K 2) ∈ sl2StdGrading K n (0 + γ) :=
    D.2 0 (slFinTwoBasis K 2) (basis_mem_basisGrading (slFinTwoBasis K) sl2Weight 2)
  obtain ⟨h20, h21, h01⟩ := (isDeltaDerivation_slFinTwo_iff D.1.1).mp D.1.2
  by_cases hout : γ < -1 ∨ (n : ℤ) + 1 < γ
  · left; apply Subtype.ext; apply Subtype.ext
    exact sl2LinearMap_ext (mem_sl2StdGrading_eq_zero (by omega) hDe_mem)
      (mem_sl2StdGrading_eq_zero (by omega) hDf_mem)
      (mem_sl2StdGrading_eq_zero (by omega) hDh_mem)
  push Not at hout; obtain ⟨hγ_low, hγ_high⟩ := hout
  by_cases hcase1 : γ = (n : ℤ) + 1
  · exact homogeneous_classification_top hn δ γ D hDe_mem hDf_mem hDh_mem h20 hcase1
  by_cases hcase2 : γ = (n : ℤ)
  · exact homogeneous_classification_subtop hn δ γ D hDe_mem hDf_mem hDh_mem h20 h01 hcase2
  by_cases hcase4 : γ = 0
  · exact homogeneous_classification_zero hn δ γ D hDe_mem hDf_mem hDh_mem h21 h01 hcase4
  by_cases hcase5 : γ = -1
  · exact homogeneous_classification_bot hn δ γ D hDe_mem hDf_mem hDh_mem h21 hcase5
  exact homogeneous_classification_interior hn δ γ D hDe_mem hDf_mem hDh_mem h20 h21 h01
    (by omega) (by omega)

end HomogeneousClassification

/-! ### 5. Simplicity of `sl (Fin 2) K` and Killing property -/

section Simplicity

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isSimple_slFinTwo (K : Type*) [Field K] [CharZero K] :
    LieAlgebra.IsSimple K (SpecialLinear.sl (Fin 2) K) where
  eq_bot_or_eq_top J := by
    by_cases hJ : J = ⊥
    · exact Or.inl hJ
    · right
      have hne : ∃ x : SpecialLinear.sl (Fin 2) K, x ∈ J ∧ x ≠ 0 := by
        by_contra! hall; exact hJ ((LieSubmodule.eq_bot_iff J).mpr hall)
      obtain ⟨x, hxJ, hx0⟩ := hne
      let f : J →ₗ⁅K⁆ Matrix (Fin 2) (Fin 2) K :=
        (SpecialLinear.sl (Fin 2) K).incl.comp J.incl
      have hIde : f.IsIdealMorphism := by
        rw [LieHom.isIdealMorphism_iff]; intro A y
        obtain ⟨X, r, rfl⟩ := TauCeti.exists_sl_add_smul_one_eq (R := K) (n := Fin 2)
          (fun _ ↦ isUnit_iff_ne_zero.mpr (by norm_num)) A
        refine ⟨⟨⁅X, (y : SpecialLinear.sl (Fin 2) K)⁆, J.lie_mem y.2⟩, ?_⟩
        simp [f, LieRing.of_associative_ring_bracket, add_mul, mul_add]
      have hx_not_center :
          (x : Matrix (Fin 2) (Fin 2) K) ∉ center K (Matrix (Fin 2) (Fin 2) K) := by
        intro hc
        let _ : Invertible (Fintype.card (Fin 2) : K) := invertibleOfNonzero (by norm_num)
        have hder : (x : Matrix (Fin 2) (Fin 2) K) ∈
            (derivedSeries K (Matrix (Fin 2) (Fin 2) K) 1).toSubmodule := by
          rw [TauCeti.derivedSeries_one_eq_slIdeal K (Fin 2), LieSubmodule.mem_toSubmodule,
            TauCeti.mem_slIdeal_iff]
          exact x.2
        exact hx0 (Subtype.ext
          ((TauCeti.isCompl_center_derivedSeries_one_matrix K (Fin 2)).disjoint.le_bot ⟨hc, hder⟩))
      have hsl_le : TauCeti.slIdeal K (Fin 2) ≤ f.idealRange :=
        TauCeti.slIdeal_le_of_notMem_center f.idealRange (by norm_num)
          (f.mem_idealRange ⟨x, hxJ⟩) hx_not_center
      rw [eq_top_iff]; intro y _
      have hy_mem : (y : Matrix (Fin 2) (Fin 2) K) ∈ f.idealRange :=
        hsl_le ((TauCeti.mem_slIdeal_iff (R := K) (n := Fin 2)).mpr y.2)
      rw [← LieIdeal.mem_toLieSubalgebra, hIde.eq] at hy_mem
      obtain ⟨z, hz⟩ := hy_mem
      exact (Subtype.ext hz : (z.1 : SpecialLinear.sl (Fin 2) K) = y) ▸ z.2
  non_abelian h := by
    have ht := TauCeti.isSl2Triple_single (R := K) (n := Fin 2) (i := (0 : Fin 2)) (j := 1)
      (by decide)
    exact ht.h_ne_zero (ht.lie_e_f.symm.trans (h.trivial
      (⟨Matrix.single (0 : Fin 2) 1 (1 : K), by simp⟩ : SpecialLinear.sl (Fin 2) K)
      (⟨Matrix.single (1 : Fin 2) 0 (1 : K), by simp⟩ : SpecialLinear.sl (Fin 2) K)))

private theorem isKilling_slFinTwo (K : Type*) [Field K] [CharZero K] :
    LieAlgebra.IsKilling K (SpecialLinear.sl (Fin 2) K) := by
  let _ : LieAlgebra.IsSimple K (SpecialLinear.sl (Fin 2) K) := isSimple_slFinTwo K
  exact LieAlgebra.isKilling_of_isSemisimple K (SpecialLinear.sl (Fin 2) K)

end Simplicity

/-! ### 6. Lemma 9: Main classification for `sl (Fin 2) K` and `V(n)` -/

section LemmaNine

/-- **Lemma 9 (parameter vanishing, `arXiv:2211.06645`, Section 3)**:
Over a field `K` of characteristic zero, if `sl (Fin 2) K` admits a nonzero `δ`-derivation into
the irreducible representation `TauCeti.Sl2Std K n` (`V(n)`), then `1 ≤ n` and
`δ ∈ {1, -2 / n, 2 / (n + 2)}`. -/
theorem slFinTwo_deltaDerivationSubmodule_eq_bot_of_ne
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (δ : K)
    (hne : LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
      (TauCeti.Sl2Std K n) δ ≠ ⊥) :
    1 ≤ n ∧ (δ = 1 ∨ δ = -2 / (n : K) ∨ δ = 2 / ((n : K) + 2)) := by
  obtain ⟨D, hDne⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hne)
  have hD1_ne : D.1 ≠ 0 := fun h ↦ hDne (Subtype.ext h)
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · exfalso; exact hD1_ne (eq_zero_of_isDeltaDerivation_zero_dim δ D.1 D.2)
  · refine ⟨hnpos, ?_⟩
    obtain ⟨γ, hγ_ne, hγ_der⟩ := D.2.exists_homogeneousComponent_ne_zero (sl2Grading K)
      (sl2StdGrading K n) hD1_ne
    let Dγ : HomogDeltaSub n δ γ :=
      ⟨⟨LieModule.homogeneousComponent (sl2Grading K) (sl2StdGrading K n) D.1 γ, hγ_der⟩,
        fun _ _ hx ↦ homogeneousComponent_mem_of_mem (sl2Grading K) (sl2StdGrading K n) D.1 γ hx⟩
    rcases homogeneous_classification_of_one_le hnpos δ γ Dγ with
      h0 | ⟨hδ, _, _, _⟩ | ⟨hδ, _, _, _, _⟩ | hδ
    · exfalso; exact hγ_ne (congrArg (fun E ↦ E.1.1) h0)
    · exact Or.inr (Or.inl hδ)
    · exact Or.inr (Or.inr hδ)
    · exact Or.inl hδ

/-- **Lemma 9 (`n = 0` vanishing)**: Since `V(0)` is the one-dimensional trivial module,
`Der_δ(sl (Fin 2) K, V(0)) = 0` for every `δ : K`. -/
theorem slFinTwo_deltaDerivationSubmodule_zero_eq_bot
    {K : Type*} [Field K] [CharZero K] (δ : K) :
    LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
      (TauCeti.Sl2Std K 0) δ = ⊥ := by
  by_contra hne
  have h := (slFinTwo_deltaDerivationSubmodule_eq_bot_of_ne 0 δ hne).1; omega

/-- **Lemma 9(i) (`δ = 1`, inner derivations)**: Over a field `K` of characteristic zero,
every `1`-derivation of `sl (Fin 2) K` into `TauCeti.Sl2Std K n` is inner (`x ↦ ⁅x, v⁆`). -/
theorem slFinTwo_derOne_eq_inner
    {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (D : SpecialLinear.sl (Fin 2) K →ₗ[K] TauCeti.Sl2Std K n)
    (hD : LieModule.IsDeltaDerivation (1 : K) D) :
    ∃ v : TauCeti.Sl2Std K n,
      D = LieModule.innerDeltaDerivation K (SpecialLinear.sl (Fin 2) K) v := by
  let _ : LieAlgebra.IsKilling K (SpecialLinear.sl (Fin 2) K) := isKilling_slFinTwo K
  exact LieModule.exists_eq_inner_of_isDeltaDerivation_one hD

/-- **Lemma 9(i) (`δ = 1`, dimension for `1 ≤ n`)**: For `1 ≤ n`, the space of `1`-derivations
of `sl (Fin 2) K` into `TauCeti.Sl2Std K n` has dimension `n + 1`. -/
theorem slFinTwo_derOne_finrank
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank K
      (LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
        (TauCeti.Sl2Std K n) (1 : K)) = n + 1 := by
  let _ : LieAlgebra.IsKilling K (SpecialLinear.sl (Fin 2) K) := isKilling_slFinTwo K
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmax : LieModule.maxTrivSubmodule K (SpecialLinear.sl (Fin 2) K) (Sl2Std K n) = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    rw [LieModule.mem_maxTrivSubmodule] at hv
    have he : Sl2Std.raise K n v = 0 := by
      rw [← Sl2Std.lie_slFinTwoBasis_zero]; exact hv (slFinTwoBasis K 0)
    have hf : Sl2Std.lower K n v = 0 := by
      rw [← Sl2Std.lie_slFinTwoBasis_one]; exact hv (slFinTwoBasis K 1)
    rw [Sl2Std.eq_smul_basis_zero_of_raise_eq_zero he] at hf ⊢
    rw [map_smul, Sl2Std.lower_basis 0 (by omega : 0 < n)] at hf
    have hcoeff : v 0 * (n : K) = 0 := by
      have h1 := congrFun hf ⟨1, by omega⟩
      simpa only [Sl2Std.smul_apply, Sl2Std.basis_apply, Fin.val_zero, Nat.cast_zero, sub_zero,
        ↓reduceIte, mul_one, Sl2Std.zero_apply] using h1
    rw [(mul_eq_zero.mp hcoeff).resolve_right hn_ne, zero_smul, LieSubmodule.mem_bot]
  rw [← (LieModule.innerDeltaDerivationEquiv K (SpecialLinear.sl (Fin 2) K)
    (Sl2Std K n) hmax).finrank_eq, Sl2Std.finrank_eq]

/-- **Lemma 9(ii) (`δ = -2 / n`, explicit basis)**: For `1 ≤ n`, the `n + 3` explicit
`(-2 / n)`-derivations of weight `-n - 1, -n, -(k + 1) (0 ≤ k < n - 1), 0, 1` form a `K`-basis
of `LieModule.deltaDerivationSubmodule K (sl (Fin 2) K) (TauCeti.Sl2Std K n) (-2 / n)`. -/
noncomputable def sl2NegTwoDivNBasis
    (K : Type*) [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    Basis (Fin (n + 3)) K
      (LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
        (TauCeti.Sl2Std K n) (-2 / (n : K))) := by
  refine Basis.mk (v := negTwoDivNVec hn) ?_ ?_
  · have hindep := LieModule.iSupIndep_homogeneousDeltaDerivationSubmodule K
      (SpecialLinear.sl (Fin 2) K) (Sl2Std K n) (sl2Grading K) (sl2StdGrading K n)
      (-2 / (n : K))
    exact (hindep.comp (negTwoDivNDegree_injective n)).linearIndependent _
      (fun idx ↦ negTwoDivNLinearMap_mem_homogeneous hn idx)
      (fun idx h ↦ negTwoDivNLinearMap_ne_zero idx (congrArg Subtype.val h))
  · rw [← LieModule.iSup_homogeneousDeltaDerivationSubmodule_eq_top K
      (SpecialLinear.sl (Fin 2) K) (Sl2Std K n) (sl2Grading K) (sl2StdGrading K n)
      (-2 / (n : K))]
    refine iSup_le fun γ D hD ↦ ?_
    have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2_ne : (n : K) + 2 ≠ 0 := by
      have h : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at h; exact h
    rcases homogeneous_classification_of_one_le hn (-2 / (n : K)) γ ⟨D, hD⟩ with
      h0 | ⟨_, idx, c, hc⟩ | ⟨hδ_eq, _, _, _, _⟩ | hδ_eq
    · have hD0 : D = 0 := congrArg Subtype.val h0
      rw [hD0]; exact Submodule.zero_mem _
    · have hc' : D = c • negTwoDivNVec hn idx := Subtype.ext hc
      rw [hc']; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨idx, rfl⟩)
    · exfalso
      have hcross : (2 : K) * (n : K) + 2 = 0 := by
        have h1 := congrArg (fun x ↦ x * ((n : K) * ((n : K) + 2))) hδ_eq
        field_simp at h1; linear_combination -h1
      have hpos : ((2 * n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at hpos; exact hpos hcross
    · exfalso
      have hcross : ((n + 2 : ℕ) : K) = 0 := by
        have h1 := congrArg (fun x ↦ x * (n : K)) hδ_eq
        field_simp at h1; push_cast; linear_combination -h1
      exact Nat.cast_ne_zero.mpr (by omega) hcross

/-- Evaluation of `sl2NegTwoDivNBasis` at index `0` (weight `-n - 1`). -/
@[simp]
theorem sl2NegTwoDivNBasis_apply_zero
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    (sl2NegTwoDivNBasis K n hn 0 :
        SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n) =
      (slFinTwoBasis K).constr K ![Sl2Std.basisVector K n n, 0, 0] := by
  rw [sl2NegTwoDivNBasis, Basis.coe_mk]; exact negTwoDivNLinearMap_zero K n hn

/-- Evaluation of `sl2NegTwoDivNBasis` at index `1` (weight `-n`). -/
@[simp]
theorem sl2NegTwoDivNBasis_apply_one
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    (sl2NegTwoDivNBasis K n hn 1 :
        SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n) =
      (slFinTwoBasis K).constr K
        ![(n : K) • Sl2Std.basisVector K n (n - 1), 0, (2 : K) • Sl2Std.basisVector K n n] := by
  rw [sl2NegTwoDivNBasis, Basis.coe_mk]; exact negTwoDivNLinearMap_one K n hn

/-- Evaluation of `sl2NegTwoDivNBasis` at interior index `2 + k` (`k < n - 1`, `m = k + 1`). -/
@[simp]
theorem sl2NegTwoDivNBasis_apply_two_add
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k < n - 1) :
    (sl2NegTwoDivNBasis K n hn ⟨2 + k, by omega⟩ :
        SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n) =
      let m := k + 1
      (slFinTwoBasis K).constr K
        ![(((m : ℕ) : K) * ((m + 1 : ℕ) : K)) • Sl2Std.basisVector K n (m - 1),
          -(((n - m : ℕ) : K) * ((n - m + 1 : ℕ) : K)) • Sl2Std.basisVector K n (m + 1),
          ((2 : K) * ((m + 1 : ℕ) : K) * ((n - m + 1 : ℕ) : K)) • Sl2Std.basisVector K n m] := by
  rw [sl2NegTwoDivNBasis, Basis.coe_mk]; exact negTwoDivNLinearMap_mid K n hn k hk

/-- Evaluation of `sl2NegTwoDivNBasis` at index `n + 1` (weight `0`). -/
@[simp]
theorem sl2NegTwoDivNBasis_apply_n_add_one
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    (sl2NegTwoDivNBasis K n hn ⟨n + 1, by omega⟩ :
        SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n) =
      (slFinTwoBasis K).constr K
        ![0, -(n : K) • Sl2Std.basisVector K n 1, (2 : K) • Sl2Std.basisVector K n 0] := by
  rw [sl2NegTwoDivNBasis, Basis.coe_mk]; exact negTwoDivNLinearMap_n_add_one K n hn

/-- Evaluation of `sl2NegTwoDivNBasis` at index `n + 2` (weight `1`). -/
@[simp]
theorem sl2NegTwoDivNBasis_apply_n_add_two
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    (sl2NegTwoDivNBasis K n hn ⟨n + 2, by omega⟩ :
        SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n) =
      (slFinTwoBasis K).constr K ![0, Sl2Std.basisVector K n 0, 0] := by
  rw [sl2NegTwoDivNBasis, Basis.coe_mk]; exact negTwoDivNLinearMap_n_add_two K n hn

/-- **Lemma 9(ii) (`δ = -2 / n`, dimension)**: For `1 ≤ n`, the space of `(-2 / n)`-derivations
of `sl (Fin 2) K` into `TauCeti.Sl2Std K n` has dimension `n + 3`. -/
theorem slFinTwo_derNegTwoDivN_finrank
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank K
      (LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
        (TauCeti.Sl2Std K n) (-2 / (n : K))) = n + 3 := by
  rw [Module.finrank_eq_card_basis (sl2NegTwoDivNBasis K n hn), Fintype.card_fin]

/-- **Lemma 9(iii) (`δ = 2 / (n + 2)`, explicit basis)**: For `2 ≤ n`, the `n - 1` explicit
`(2 / (n + 2))`-derivations of weight `-(k + 1)` (`0 ≤ k < n - 1`) form a `K`-basis of
`LieModule.deltaDerivationSubmodule K (sl (Fin 2) K) (TauCeti.Sl2Std K n) (2 / (n + 2))`. -/
noncomputable def sl2TwoDivNAddTwoBasis
    (K : Type*) [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) :
    Basis (Fin (n - 1)) K
      (LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
        (TauCeti.Sl2Std K n) (2 / ((n : K) + 2))) := by
  refine Basis.mk (v := twoDivNAddTwoVec n) ?_ ?_
  · have hindep := LieModule.iSupIndep_homogeneousDeltaDerivationSubmodule K
      (SpecialLinear.sl (Fin 2) K) (Sl2Std K n) (sl2Grading K) (sl2StdGrading K n)
      (2 / ((n : K) + 2))
    have hinj : Function.Injective (fun k : Fin (n - 1) ↦ twoDivNAddTwoDegree k.1) := by
      intro i j hij; dsimp [twoDivNAddTwoDegree] at hij; ext; omega
    exact (hindep.comp hinj).linearIndependent _
      (fun k ↦ twoDivNAddTwoLinearMap_mem_homogeneous n k)
      (fun k h ↦ twoDivNAddTwoLinearMap_ne_zero k (congrArg Subtype.val h))
  · rw [← LieModule.iSup_homogeneousDeltaDerivationSubmodule_eq_top K
      (SpecialLinear.sl (Fin 2) K) (Sl2Std K n) (sl2Grading K) (sl2StdGrading K n)
      (2 / ((n : K) + 2))]
    refine iSup_le fun γ D hD ↦ ?_
    have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2_ne : (n : K) + 2 ≠ 0 := by
      have h : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast at h; exact h
    rcases homogeneous_classification_of_one_le (by omega : 1 ≤ n) (2 / ((n : K) + 2)) γ ⟨D, hD⟩
      with h0 | ⟨hδ_eq, _, _, _⟩ | ⟨_, _, k, c, hc⟩ | hδ_eq
    · have hD0 : D = 0 := congrArg Subtype.val h0
      rw [hD0]; exact Submodule.zero_mem _
    · exfalso
      have h1 := congrArg (fun x ↦ x * (((n : K) + 2) * (n : K))) hδ_eq
      have hcross : (2 : K) * (n : K) + 2 = 0 := by field_simp at h1; linear_combination h1
      have hpos : ((2 * n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at hpos; exact hpos hcross
    · rw [(Subtype.ext hc : D = c • twoDivNAddTwoVec n k)]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)
    · exfalso
      have h1 := congrArg (fun x ↦ x * ((n : K) + 2)) hδ_eq
      have hcross : (n : K) = 0 := by field_simp at h1; linear_combination -h1
      exact hn_ne hcross

/-- Evaluation of `sl2TwoDivNAddTwoBasis` at `k : Fin (n - 1)` (`m = k + 1`). -/
@[simp]
theorem sl2TwoDivNAddTwoBasis_apply {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n)
    (k : Fin (n - 1)) :
    (sl2TwoDivNAddTwoBasis K n hn k : SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n) =
      let m := k.1 + 1
      (slFinTwoBasis K).constr K ![(-1 : K) • Sl2Std.basisVector K n (m - 1),
        (1 : K) • Sl2Std.basisVector K n (m + 1), (2 : K) • Sl2Std.basisVector K n m] := by
  simp only [sl2TwoDivNAddTwoBasis, Basis.coe_mk, twoDivNAddTwoVec, twoDivNAddTwoLinearMap,
    mkSl2LinearMap]

/-- **Lemma 9(iii) (`δ = 2 / (n + 2)`, dimension)**: For `2 ≤ n`, the space of
`(2 / (n + 2))`-derivations of `sl (Fin 2) K` into `TauCeti.Sl2Std K n` has dimension `n - 1`. -/
theorem slFinTwo_derTwoDivNAddTwo_finrank
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank K
      (LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
        (TauCeti.Sl2Std K n) (2 / ((n : K) + 2))) = n - 1 := by
  rw [Module.finrank_eq_card_basis (sl2TwoDivNAddTwoBasis K n hn), Fintype.card_fin]

end LemmaNine

/-! ### 7. Adjoint identification `V(2) ≃ sl (Fin 2) K` and general irreducibles -/

section GeneralIrreducible

/-- **Adjoint module identification `V(2) ≃ sl (Fin 2) K`**: Over any field `K` of characteristic
zero, the three-dimensional irreducible `sl (Fin 2) K`-module `TauCeti.Sl2Std K 2` is equivariantly
isomorphic to `sl (Fin 2) K` under the adjoint action. -/
theorem nonempty_sl2StdTwo_lieModuleEquiv_adjoint
    (K : Type*) [Field K] [CharZero K] :
    Nonempty
      (TauCeti.Sl2Std K 2 ≃ₗ⁅K, SpecialLinear.sl (Fin 2) K⁆
        SpecialLinear.sl (Fin 2) K) := by
  let _ : LieAlgebra.IsSimple K (SpecialLinear.sl (Fin 2) K) := isSimple_slFinTwo K
  have htop := toLieSubalgebra_isSl2Triple_single_eq_top (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have _ : LieModule.IsIrreducible K
      ((isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)).toLieSubalgebra K)
      (SpecialLinear.sl (Fin 2) K) :=
    (isIrreducible_iff_of_eq_top htop).2 inferInstance
  have hprim : (isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)).HasPrimitiveVectorWith
      (slFinTwoBasis K 0) ((2 : ℕ) : K) :=
    { ne_zero := (slFinTwoBasis K).ne_zero 0
      lie_h := by rw [Nat.cast_two, ← slFinTwoBasis_two]; exact lie_slFinTwoBasis_two_zero K
      lie_e := by simp only [slFinTwoBasis_zero, lie_self] }
  exact ⟨(lieModuleEquivOfEqTop htop (Sl2Std.lieModuleEquiv hprim)).symm⟩

/-- **Complete classification for finite-dimensional irreducible `sl (Fin 2) K`-modules**:
Over an algebraically closed field `K` of characteristic zero, any finite-dimensional irreducible
`sl (Fin 2) K`-module `V` is equivalent to `TauCeti.Sl2Std K n` for a unique `n : ℕ`, and whenever
`LieModule.deltaDerivationSubmodule K (sl (Fin 2) K) V δ ≠ ⊥`, we have `1 ≤ n` and one of:
1. `δ = 1`, dimension `n + 1`, all `1`-derivations inner;
2. `δ = -2 / n`, dimension `n + 3`;
3. `δ = 2 / (n + 2)` with `2 ≤ n`, dimension `n - 1`. -/
theorem slFinTwo_irred_delta_classification
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V]
    [FiniteDimensional K V]
    [LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K) V]
    (δ : K) :
    ∃! n : ℕ, Nonempty (V ≃ₗ⁅K, SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n) ∧
      (LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K) V δ ≠ ⊥ →
        1 ≤ n ∧
          ((δ = 1 ∧
            Module.finrank K
              (LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K) V δ) =
                n + 1 ∧
            ∀ D : SpecialLinear.sl (Fin 2) K →ₗ[K] V,
              LieModule.IsDeltaDerivation (1 : K) D →
                ∃ v : V, D = LieModule.innerDeltaDerivation K (SpecialLinear.sl (Fin 2) K) v) ∨
           (δ = -2 / (n : K) ∧
            Module.finrank K
              (LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K) V δ) =
                n + 3) ∨
           (δ = 2 / ((n : K) + 2) ∧ 2 ≤ n ∧
            Module.finrank K
              (LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K) V δ) =
                n - 1))) := by
  let _ : LieAlgebra.IsKilling K (SpecialLinear.sl (Fin 2) K) := isKilling_slFinTwo K
  obtain ⟨n, hn_equiv, hn_uniq⟩ := Sl2Std.existsUnique_nonempty_lieModuleEquiv (K := K) V
  refine ⟨n, ⟨hn_equiv, fun hne ↦ ?_⟩, fun n' ⟨hn', _⟩ ↦ hn_uniq n' hn'⟩
  obtain ⟨φ⟩ := hn_equiv
  let e := LieModule.deltaDerivationSubmoduleCongrRight φ δ
  have hne_std : LieModule.deltaDerivationSubmodule K (SpecialLinear.sl (Fin 2) K)
      (TauCeti.Sl2Std K n) δ ≠ ⊥ := by
    intro hbot; apply hne; rw [eq_bot_iff] at hbot ⊢; intro D hD; rw [Submodule.mem_bot]
    have h0 : e ⟨D, hD⟩ = 0 := Subtype.ext (hbot (e ⟨D, hD⟩).2)
    exact congrArg Subtype.val (e.injective (h0.trans (map_zero e).symm))
  obtain ⟨hn1, hcases⟩ := slFinTwo_deltaDerivationSubmodule_eq_bot_of_ne n δ hne_std
  refine ⟨hn1, ?_⟩
  rcases hcases with h1 | h2 | h3
  · refine Or.inl ⟨h1, ?_, fun D hD ↦ LieModule.exists_eq_inner_of_isDeltaDerivation_one hD⟩
    rw [e.finrank_eq, h1, slFinTwo_derOne_finrank n hn1]
  · refine Or.inr (Or.inl ⟨h2, ?_⟩)
    rw [e.finrank_eq, h2, slFinTwo_derNegTwoDivN_finrank n hn1]
  · have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn_eq1 : n = 1 := by omega
      subst hn_eq1
      obtain ⟨D, hDne⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hne_std)
      have hD1_ne : D.1 ≠ 0 := fun h ↦ hDne (Subtype.ext h)
      obtain ⟨γ, hγ_ne, hγ_der⟩ := D.2.exists_homogeneousComponent_ne_zero (sl2Grading K)
        (sl2StdGrading K 1) hD1_ne
      let Dγ : HomogDeltaSub 1 δ γ :=
        ⟨⟨LieModule.homogeneousComponent (sl2Grading K) (sl2StdGrading K 1) D.1 γ, hγ_der⟩,
          fun _ _ hx ↦ homogeneousComponent_mem_of_mem (sl2Grading K) (sl2StdGrading K 1) D.1 γ hx⟩
      rcases homogeneous_classification_of_one_le (le_refl 1) δ γ Dγ with
        h0 | ⟨hδ_neg, _, _, _⟩ | ⟨_, h2le, _, _, _⟩ | hδ_one
      · exact hγ_ne (congrArg (fun E ↦ E.1.1) h0)
      · have hc : (2 : K) / (((1 : ℕ) : K) + 2) = -2 / ((1 : ℕ) : K) := h3.symm.trans hδ_neg
        have hcross : ((4 : ℕ) : K) = 0 := by field_simp at hc; push_cast; linear_combination hc
        exact Nat.cast_ne_zero.mpr (by omega) hcross
      · omega
      · have hc : (2 : K) / (((1 : ℕ) : K) + 2) = 1 := h3.symm.trans hδ_one
        have hcross : ((1 : ℕ) : K) = 0 := by field_simp at hc; linear_combination -hc
        exact Nat.cast_ne_zero.mpr (by omega) hcross
    refine Or.inr (Or.inr ⟨h3, hn2, ?_⟩)
    rw [e.finrank_eq, h3, slFinTwo_derTwoDivNAddTwo_finrank n hn2]

end GeneralIrreducible

end Papers.arxiv_2211_06645

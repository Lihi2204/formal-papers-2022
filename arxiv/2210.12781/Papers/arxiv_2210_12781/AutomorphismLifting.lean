module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Ualbai Umirbaev,
   "Automorphisms of affine Veronese surfaces", arXiv:2210.12781,
   https://arxiv.org/abs/2210.12781. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2210_12781.DerivationExtension
public import Papers.arxiv_2210_12781.DerivationTriangulation
public import Papers.arxiv_2210_12781.RootGrading
public import Papers.arxiv_2210_12781.VeroneseFactorization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lifting Automorphisms of Affine Veronese Surfaces

This module formalizes Theorem `\label{t1}` of Section 6 of Bakhyt Aitzhanova and Ualbai
Umirbaev, "Automorphisms of affine Veronese surfaces" (`arXiv:2210.12781`).

## Main declarations

- `Papers.«arxiv-2210.12781».exists_nGradedTame_veroneseAutHom_eq`: Theorem `\label{t1}` of the
  paper: for `2 ≤ n` over an algebraically closed field `K` of characteristic zero, every
  `K`-algebra automorphism `α` of `veroneseSubalgebra n K` is induced by a tame `n`-graded
  automorphism `τ ∈ nGradedTameSubgroup n K`.
- `Papers.«arxiv-2210.12781».veroneseAutHom_surjective`: surjectivity of
  `veroneseAutHom n (by omega) K` from `nGradedSubgroup n K` to
  `veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K` for `2 ≤ n` over an algebraically closed
  field `K` of characteristic zero.
- `Papers.«arxiv-2210.12781».exists_nontrivial_veroneseAut_lifted`: non-vacuity witness showing
  that a non-identity automorphism of `veroneseSubalgebra 2 ℂ` induced by a nonlinear `2`-graded
  tame shearing lies in the range of `veroneseAutHom`.

## Source correspondence

- Section 6, Theorem `\label{t1}` (`main.tex:554`): `exists_nGradedTame_veroneseAutHom_eq`,
  `veroneseAutHom_surjective`.
-/

@[expose] public section

namespace Papers.arxiv_2210_12781

open MvPolynomial

open scoped Polynomial

section AutomorphismLifting

/-- **Theorem `t1`** (`main.tex:554`, explicit tame `n`-graded form): for `2 ≤ n` over an
algebraically closed field `K` of characteristic zero, every `K`-algebra automorphism `α` of
`veroneseSubalgebra n K` is induced by a tame `n`-graded automorphism
`τ ∈ nGradedTameSubgroup n K`. -/
theorem exists_nGradedTame_veroneseAutHom_eq {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (α : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K) :
    ∃ τ : nGradedTameSubgroup n K, veroneseAutHom n (by omega) K τ.1 = α := by
  let R := MvPolynomial (Fin 2) K
  let D₀ : Derivation K R R := (X 1 : R) • pderiv (R := K) (σ := Fin 2) 0
  have hD₀_nGraded : IsNGradedDerivation n D₀ := by
    rw [isNGradedDerivation_iff]
    refine ⟨?_, ?_⟩
    · have h0 : D₀ (X 0) = X 1 := by
        change (X 1 : R) * pderiv 0 (X 0) = X 1; simp
      rw [h0]; exact X_one_mem_nGradedPiece_one n K
    · have h1 : D₀ (X 1) = 0 := by
        change (X 1 : R) * pderiv 0 (X 1) = 0; simp
      rw [h1]; exact (nGradedPiece n K 1).zero_mem
  have hD₀_lnp : D₀.IsLocallyNilpotent := by
    rw [MvPolynomial.isLocallyNilpotent_iff_forall_X]
    intro k; fin_cases k
    · refine ⟨2, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_one]
      change (X 1 : R) * pderiv 0 ((X 1 : R) * pderiv 0 (X 0)) = 0
      simp
    · refine ⟨1, ?_⟩
      change (X 1 : R) * pderiv 0 (X 1) = 0; simp
  let Dbar : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K) :=
    restrictVeroneseDerivation n K D₀ hD₀_nGraded
  have hDbar_lnp : Dbar.IsLocallyNilpotent :=
    isLocallyNilpotent_restrictVeroneseDerivation n D₀ hD₀_nGraded hD₀_lnp
  let T : Derivation K (veroneseSubalgebra n K) (veroneseSubalgebra n K) :=
    Dbar.conjAlgEquiv α
  have hT_lnp : T.IsLocallyNilpotent := (Dbar.isLocallyNilpotent_conjAlgEquiv_iff α).mpr hDbar_lnp
  let Ttilde : Derivation K R R := extendVeroneseDerivation n hn T
  have hTtilde_nGraded : IsNGradedDerivation n Ttilde :=
    isNGradedDerivation_extendVeroneseDerivation n hn T
  have hTtilde_lnp : Ttilde.IsLocallyNilpotent :=
    isLocallyNilpotent_extendVeroneseDerivation n hn T hT_lnp
  obtain ⟨β, g, hg_mem, hS_eq⟩ :=
    exists_nGradedTame_conjAlgEquiv_eq_symm hn hTtilde_nGraded hTtilde_lnp
  let βbar : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K :=
    veroneseAutHom n (by omega) K β.1
  let φ : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K := α.trans βbar.symm
  let S : Derivation K R R :=
    (Polynomial.aeval (X (1 : Fin 2)) g : R) • pderiv (R := K) (σ := Fin 2) 0
  have hS_conj : Ttilde.conjAlgEquiv β.1.1.symm = S := hS_eq
  have hS_intertwine : ∀ z : veroneseSubalgebra n K,
      S (φ z : R) = (φ (Dbar z) : R) := by
    intro z
    have h1 : S (φ z : R) = β.1.1.symm (Ttilde (β.1.1 (φ z : R))) := by
      rw [← hS_conj, Derivation.conjAlgEquiv_apply, AlgEquiv.symm_symm]
    have hβφ : β.1.1 (φ z : R) = (α z : R) := by
      have hsub : βbar (φ z) = α z := by
        dsimp only [φ]
        rw [AlgEquiv.trans_apply, βbar.apply_symm_apply]
      exact congr_arg Subtype.val hsub
    have hTtilde_α : Ttilde (α z : R) = (T (α z) : R) :=
      extendVeroneseDerivation_apply_coe n hn T (α z)
    have hT_α : T (α z) = α (Dbar z) := by
      dsimp only [T]
      rw [Derivation.conjAlgEquiv_apply, α.symm_apply_apply]
    have hβ_inv : ∀ w : veroneseSubalgebra n K,
        β.1.1.symm (w : R) = (βbar.symm w : R) := fun w ↦ by
      have hsub : βbar (βbar.symm w) = w := βbar.apply_symm_apply w
      have hval : β.1.1 (βbar.symm w : R) = (w : R) := congr_arg Subtype.val hsub
      exact β.1.1.injective (by rw [β.1.1.apply_symm_apply, hval])
    rw [h1, hβφ, hTtilde_α, hT_α, hβ_inv (α (Dbar z))]
    rfl
  let f : ℕ → R := fun i ↦
    if hi : i ≤ n then (φ (veroneseGenElem n K i hi) : R) else 0
  have hf_eq : ∀ (i : ℕ) (hi : i ≤ n), f i = (φ (veroneseGenElem n K i hi) : R) := by
    intro i hi
    simp [f, hi]
  have hderiv_step : ∀ (i : ℕ) (hi : i < n),
      C ((n - i : ℕ) : K) * f (i + 1) =
        Polynomial.aeval (X 1) g * pderiv 0 (f i) := by
    intro i hi
    have hi_le : i ≤ n := Nat.le_of_lt hi
    have hi1_le : i + 1 ≤ n := Nat.succ_le_of_lt hi
    have hDbar_gen : (Dbar (veroneseGenElem n K i hi_le) : R) =
        C ((n - i : ℕ) : K) * (veroneseGenElem n K (i + 1) hi1_le : R) := by
      rw [restrictVeroneseDerivation_apply_coe, veroneseGenElem_coe, veroneseGenElem_coe]
      change (X 1 : R) * pderiv 0 ((X 0 : R) ^ (n - i) * X 1 ^ i) = _
      rw [pderiv_mul, pderiv_zero_pow, pderiv_X_self, mul_one, pderiv_zero_pow,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, mul_zero, add_zero]
      have hsub : n - (i + 1) = n - i - 1 := by omega
      rw [hsub]
      ring
    have hstep := hS_intertwine (veroneseGenElem n K i hi_le)
    have hDbar_sub : Dbar (veroneseGenElem n K i hi_le) =
        ((n - i : ℕ) : K) • veroneseGenElem n K (i + 1) hi1_le := by
      ext1
      rw [hDbar_gen, Subalgebra.coe_smul, smul_eq_C_mul]
    rw [hDbar_sub, map_smul, Subalgebra.coe_smul, smul_eq_C_mul, ← hf_eq (i + 1) hi1_le,
      ← hf_eq i hi_le] at hstep
    exact hstep.symm
  have hderiv_top : Polynomial.aeval (X 1) g * pderiv 0 (f n) = 0 := by
    have hDbar_n : Dbar (veroneseGenElem n K n le_rfl) = 0 := by
      ext1
      rw [restrictVeroneseDerivation_apply_coe, veroneseGenElem_coe, Nat.sub_self, pow_zero,
        one_mul, ZeroMemClass.coe_zero]
      change (X 1 : R) * pderiv 0 ((X 1 : R) ^ n) = 0
      rw [pderiv_zero_pow, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, mul_zero]
    have hstep := hS_intertwine (veroneseGenElem n K n le_rfl)
    rw [hDbar_n, map_zero, ZeroMemClass.coe_zero, ← hf_eq n le_rfl] at hstep
    exact hstep
  have hf_ne : ∀ (i : ℕ) (hi : i ≤ n), f i ≠ 0 := by
    intro i hi h0
    rw [hf_eq i hi] at h0
    have hinj := φ.injective (Subtype.ext (h0.trans (by simp : (0 : R) = (φ 0 : R))))
    have hcoeff := congr_arg (fun z : veroneseSubalgebra n K ↦
      (z : R).coeff (Finsupp.single 0 (n - i) + Finsupp.single 1 i)) hinj
    rw [veroneseGenElem_coe, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_monomial, ite_eq_left rfl, ZeroMemClass.coe_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact one_ne_zero hcoeff
  have hg_ne : (Polynomial.aeval (X (1 : Fin 2)) g : R) ≠ 0 := by
    intro hg0
    have hstep0 := hderiv_step 0 (by omega)
    rw [hg0, zero_mul, Nat.sub_zero, zero_add] at hstep0
    have hn_ne : (C (n : K) : R) ≠ 0 := C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    exact hf_ne 1 (by omega) ((mul_eq_zero.mp hstep0).resolve_left hn_ne)
  have hg_deg0 : degreeOf 0 (Polynomial.aeval (X (1 : Fin 2)) g : R) = 0 :=
    (degreeOf_zero_eq_zero_iff_aeval_X_one _).mpr ⟨g, rfl⟩
  have hfn_pderiv : pderiv 0 (f n) = 0 :=
    (mul_eq_zero.mp hderiv_top).resolve_left hg_ne
  have hfn_deg0 : degreeOf 0 (f n) = 0 :=
    (degreeOf_zero_eq_zero_iff_aeval_X_one (f n)).mpr
      (MvPolynomial.PlaneAutomorphism.exists_aeval_X_one_of_pderiv_zero_eq_zero hfn_pderiv)
  have hf_deg : ∀ k ≤ n, degreeOf 0 (f (n - k)) = k := by
    intro k hk
    induction k with
    | zero => simpa using hfn_deg0
    | succ k ih =>
      have hk_lt : n - (k + 1) < n := by omega
      have hstep := hderiv_step (n - (k + 1)) hk_lt
      have hidx : n - (k + 1) + 1 = n - k := by omega
      have hcoeff_nat : n - (n - (k + 1)) = k + 1 := by omega
      rw [hidx, hcoeff_nat] at hstep
      have hck_ne : (C ((k + 1 : ℕ) : K) : R) ≠ 0 :=
        C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
      have hfnk_ne : f (n - k) ≠ 0 := hf_ne (n - k) (by omega)
      have hpderiv_ne : pderiv 0 (f (n - (k + 1))) ≠ 0 := by
        intro hp0
        rw [hp0, mul_zero] at hstep
        rcases mul_eq_zero.mp hstep with h1 | h2
        · exact hck_ne h1
        · exact hfnk_ne h2
      have hdeg_lhs : degreeOf 0 (C ((k + 1 : ℕ) : K) * f (n - k)) = k := by
        rw [degreeOf_zero_mul hck_ne hfnk_ne, ih (by omega)]
        have hC_deg : degreeOf 0 (C ((k + 1 : ℕ) : K) : R) = 0 := by
          classical
          rw [← Nat.le_zero, degreeOf_le_iff]
          intro d hd
          have hd0 : d = 0 := by
            rw [C_apply, support_monomial] at hd
            split_ifs at hd
            · simp at hd
            · exact Finset.mem_singleton.mp hd
          subst hd0; simp
        omega
      have hdeg_rhs :
          degreeOf 0 (Polynomial.aeval (X 1) g * pderiv 0 (f (n - (k + 1)))) =
            degreeOf 0 (pderiv 0 (f (n - (k + 1)))) := by
        rw [degreeOf_zero_mul hg_ne hpderiv_ne, hg_deg0, zero_add]
      have hdeg_eq := congr_arg (degreeOf 0) hstep
      rw [hdeg_lhs, hdeg_rhs] at hdeg_eq
      have hge1 : 1 ≤ degreeOf 0 (f (n - (k + 1))) := by
        by_contra h0
        have hdeg0 : degreeOf 0 (f (n - (k + 1))) = 0 := by omega
        obtain ⟨P, hP⟩ := (degreeOf_zero_eq_zero_iff_aeval_X_one _).mp hdeg0
        have hp0 : pderiv 0 (f (n - (k + 1))) = 0 := by
          rw [hP]
          clear hP
          induction P using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
          | monomial m c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, algebraMap_eq, pderiv_C_mul, pderiv_zero_pow,
              pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, mul_zero]
        exact hpderiv_ne hp0
      have hdrop := degreeOf_zero_pderiv_zero (f (n - (k + 1))) hge1
      omega
  have hf_pow : ∀ i ≤ n, f i ^ n = f 0 ^ (n - i) * f n ^ i := by
    intro i hi
    rw [hf_eq i hi, hf_eq 0 (Nat.zero_le n), hf_eq n le_rfl]
    have hmap := congr_arg (fun z : veroneseSubalgebra n K ↦ (z : R))
      (congr_arg φ (veroneseGenElem_pow_eq n K i hi))
    simpa [map_pow, map_mul] using hmap
  have hf_quad : ∀ i : ℕ, i + 2 ≤ n → f (i + 1) ^ 2 = f i * f (i + 2) := by
    intro i hi
    rw [hf_eq (i + 1) (by omega), hf_eq i (by omega), hf_eq (i + 2) (by omega),
      ← Subalgebra.coe_pow, ← map_pow φ, ← Subalgebra.coe_mul, ← map_mul φ]
    congr 2
    ext1
    simp only [SubmonoidClass.coe_pow, Subalgebra.coe_mul, veroneseGenElem_coe]
    have h1 : n - (i + 1) + (n - (i + 1)) = (n - i) + (n - (i + 2)) := by omega
    calc
      ((X 0 : R) ^ (n - (i + 1)) * X 1 ^ (i + 1)) ^ 2 =
          (X 0 : R) ^ (n - (i + 1) + (n - (i + 1))) * X 1 ^ ((i + 1) + (i + 1)) := by
        rw [sq, pow_add, pow_add]; ring
      _ = (X 0 : R) ^ ((n - i) + (n - (i + 2))) * X 1 ^ (i + (i + 2)) := by
        rw [h1, show (i + 1) + (i + 1) = i + (i + 2) by omega]
      _ = ((X 0 : R) ^ (n - i) * X 1 ^ i) * ((X 0 : R) ^ (n - (i + 2)) * X 1 ^ (i + 2)) := by
        rw [pow_add, pow_add]; ring
  obtain ⟨p₀, q₀, u, _, hfact⟩ :=
    exists_factor_chain_of_pow_eq hn f (hf_ne 0 (Nat.zero_le n)) (hf_ne 1 (by omega)) hf_pow hf_quad
  have hφ_fact : ∀ (i : ℕ) (hi : i ≤ n), (φ (veroneseGenElem n K i hi) : R) =
      p₀ ^ (n - i) * q₀ ^ i * u :=
    fun i hi ↦ (hf_eq i hi).symm.trans (hfact i hi)
  have hu_unit : IsUnit u := isUnit_of_veroneseGen_eq_mul (by omega) φ hφ_fact
  obtain ⟨c_u, hc_u_ne, hc_u_eq⟩ := (isUnit_mvPolynomial_fin2_iff u).mp hu_unit
  obtain ⟨v, hv_pow⟩ := IsAlgClosed.exists_pow_nat_eq c_u (by omega : 0 < n)
  let p : R := C v * p₀
  let q : R := C v * q₀
  have hφ_pq : ∀ (i : ℕ) (hi : i ≤ n), (φ (veroneseGenElem n K i hi) : R) =
      p ^ (n - i) * q ^ i := by
    intro i hi
    rw [hφ_fact i hi, ← hc_u_eq, ← hv_pow]
    dsimp only [p, q]
    rw [mul_pow, mul_pow]
    have hsum : (n - i) + i = n := Nat.sub_add_cancel hi
    calc
      p₀ ^ (n - i) * q₀ ^ i * C (v ^ n) =
          C (v ^ ((n - i) + i)) * (p₀ ^ (n - i) * q₀ ^ i) := by rw [hsum]; ring
      _ = C (v ^ (n - i)) * p₀ ^ (n - i) * (C (v ^ i) * q₀ ^ i) := by
          rw [pow_add, map_mul]; ring
      _ = (C v) ^ (n - i) * p₀ ^ (n - i) * ((C v) ^ i * q₀ ^ i) := by
          rw [map_pow, map_pow]
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h0 := hφ_pq 0 (Nat.zero_le n)
    rw [hp0, Nat.sub_zero, zero_pow (by omega : n ≠ 0), zero_mul, ← hf_eq 0 (Nat.zero_le n)] at h0
    exact hf_ne 0 (Nat.zero_le n) h0
  have hq_ne : q ≠ 0 := by
    intro hq0
    have h0 := hφ_pq n le_rfl
    rw [hq0, zero_pow (by omega : n ≠ 0), mul_zero, ← hf_eq n le_rfl] at h0
    exact hf_ne n le_rfl h0
  have hp_deg0 : degreeOf 0 p = 1 := by
    have h0 := hφ_pq 0 (Nat.zero_le n)
    rw [Nat.sub_zero, pow_zero, mul_one, ← hf_eq 0 (Nat.zero_le n)] at h0
    have hdeg := congr_arg (degreeOf 0) h0
    rw [degreeOf_zero_pow hp_ne n] at hdeg
    have hf0_deg := hf_deg n le_rfl
    rw [Nat.sub_self] at hf0_deg
    rw [hf0_deg] at hdeg
    nlinarith
  have hq_deg0 : degreeOf 0 q = 0 := by
    have h0 := hφ_pq n le_rfl
    rw [Nat.sub_self, pow_zero, one_mul, ← hf_eq n le_rfl] at h0
    have hdeg := congr_arg (degreeOf 0) h0
    rw [degreeOf_zero_pow hq_ne n, hfn_deg0] at hdeg
    nlinarith
  obtain ⟨a, B, ha_ne, hp_lin⟩ :=
    exists_linear_X_zero_of_veroneseGen_eq (by omega) φ hp_deg0 hq_deg0 hφ_pq
  have hpn_mem_zero : p ^ n ∈ nGradedPiece n K 0 := by
    have h0 := hφ_pq 0 (Nat.zero_le n)
    rw [Nat.sub_zero, pow_zero, mul_one] at h0
    rw [← h0]
    exact (mem_nGradedPiece_zero_iff_mem_veroneseSubalgebra n K _).mpr
      (φ (veroneseGenElem n K 0 (Nat.zero_le n))).2
  obtain ⟨i_p, hp_piece⟩ :=
    mem_nGradedPiece_of_pow_mem_zero (by omega) (Nat.cast_ne_zero.mpr (by omega)) hpn_mem_zero
  have hip_one : i_p = 1 := by
    have hc : p.coeff (Finsupp.single 0 1) = a := by
      rw [hp_lin, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X,
        ite_eq_left rfl, mul_one, MvPolynomial.PlaneAutomorphism.coeff_aeval_X_one,
        ite_eq_right (by simp), add_zero]
    have hmem : Finsupp.single 0 1 ∈ p.support := mem_support_iff.mpr (by rw [hc]; exact ha_ne)
    have hdeg := hp_piece _ hmem
    simpa [Finsupp.degree_single] using hdeg.symm
  rw [hip_one] at hp_piece
  have hB_piece : Polynomial.aeval (X 1) B ∈ nGradedPiece n K 1 := by
    have hsub : p - C a * X 0 ∈ nGradedPiece n K 1 := by
      refine (nGradedPiece n K 1).sub_mem hp_piece ?_
      rw [← smul_eq_C_mul]
      exact (nGradedPiece n K 1).smul_mem a (X_zero_mem_nGradedPiece_one n K)
    have heq : p - C a * X 0 = Polynomial.aeval (X 1) B := by rw [hp_lin]; ring
    rwa [← heq]
  let γ : nGradedTameSubgroup n K := nGradedElementary_X_one n K a ha_ne B hB_piece
  let γbar : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K :=
    veroneseAutHom n (by omega) K γ.1
  let ψ : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K := φ.trans γbar.symm
  have hγ_q : γ.1.1.symm q = q := by
    obtain ⟨Q, hqQ⟩ := (degreeOf_zero_eq_zero_iff_aeval_X_one q).mp hq_deg0
    rw [hqQ]
    clear hqQ
    induction Q using Polynomial.induction_on' with
    | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add, hu₁, hu₂]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, γ.1.1.symm.commutes]
      have hX1 : γ.1.1.symm (X 1) = X 1 := by
        apply γ.1.1.injective
        rw [γ.1.1.apply_symm_apply]
        exact (nGradedElementary_X_one_apply_X_one n K a ha_ne B hB_piece).symm
      rw [hX1]
  have hψ_gen : ∀ (i : ℕ) (hi : i ≤ n), (ψ (veroneseGenElem n K i hi) : R) =
      (X 0 : R) ^ (n - i) * q ^ i := by
    intro i hi
    have hval : γ.1.1 (ψ (veroneseGenElem n K i hi) : R) =
        (φ (veroneseGenElem n K i hi) : R) := by
      have hsub : γbar (ψ (veroneseGenElem n K i hi)) = φ (veroneseGenElem n K i hi) := by
        dsimp only [ψ]
        rw [AlgEquiv.trans_apply, γbar.apply_symm_apply]
      exact congr_arg Subtype.val hsub
    apply γ.1.1.injective
    rw [hval, hφ_pq i hi, map_mul, map_pow, map_pow]
    have hp_fwd : γ.1.1 (X 0) = p := by
      rw [hp_lin]; exact nGradedElementary_X_one_apply_X_zero n K a ha_ne B hB_piece
    have hq_fwd : γ.1.1 q = q := by
      conv_lhs => rw [← hγ_q]
      exact γ.1.1.apply_symm_apply q
    rw [hp_fwd, hq_fwd]
  obtain ⟨e, he_ne, hq_lin⟩ := exists_scalar_X_one_of_veroneseGen_eq hn ψ hq_deg0 hψ_gen
  let δ : nGradedTameSubgroup n K :=
    nGradedElementary_X_zero n K e he_ne 0 (by simp)
  let δbar : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K :=
    veroneseAutHom n (by omega) K δ.1
  have hψ_eq_δ : ψ = δbar := by
    apply AlgEquiv.ext
    intro x
    ext1
    suffices h : ∀ z : R, (hz : z ∈ veroneseSubalgebra n K) →
        (ψ ⟨z, hz⟩ : R) = (δbar ⟨z, hz⟩ : R) from h x.1 x.2
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨j, rfl⟩
      have hj : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
      have hgen_eq : (⟨(X 0 : R) ^ (n - j.1) * X 1 ^ j.1,
          Algebra.subset_adjoin ⟨j, rfl⟩⟩ : veroneseSubalgebra n K) =
          veroneseGenElem n K j.1 hj := rfl
      rw [hgen_eq, hψ_gen j.1 hj]
      simp only [δbar, veroneseAutHom_apply_coe, veroneseGenElem_coe, map_mul, map_pow,
        δ, nGradedElementary_X_zero_apply_X_zero, nGradedElementary_X_zero_apply_X_one,
        Polynomial.aeval_zero, add_zero, hq_lin]
    | algebraMap c =>
      have hc_eq : (⟨algebraMap K R c, (veroneseSubalgebra n K).algebraMap_mem c⟩ :
          veroneseSubalgebra n K) = algebraMap K (veroneseSubalgebra n K) c := rfl
      rw [hc_eq, ψ.commutes, δbar.commutes]
    | add y₁ y₂ hy₁ hy₂ hiy₁ hiy₂ =>
      have ha_eq : (⟨y₁ + y₂, add_mem hy₁ hy₂⟩ : veroneseSubalgebra n K) =
          ⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩ := Subtype.ext rfl
      rw [ha_eq, map_add, map_add, Subalgebra.coe_add, Subalgebra.coe_add, hiy₁, hiy₂]
    | mul y₁ y₂ hy₁ hy₂ hiy₁ hiy₂ =>
      have ha_eq : (⟨y₁ * y₂, mul_mem hy₁ hy₂⟩ : veroneseSubalgebra n K) =
          ⟨y₁, hy₁⟩ * ⟨y₂, hy₂⟩ := Subtype.ext rfl
      rw [ha_eq, map_mul, map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, hiy₁, hiy₂]
  refine ⟨β * γ * δ, ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
  change (βbar * γbar) * δbar = α
  rw [← hψ_eq_δ]
  apply AlgEquiv.ext
  intro x
  change βbar (γbar (ψ x)) = α x
  dsimp only [ψ, φ]
  rw [AlgEquiv.trans_apply, γbar.apply_symm_apply, AlgEquiv.trans_apply, βbar.apply_symm_apply]

/-- **Theorem `t1`** (`main.tex:554`, surjectivity of the restriction homomorphism): for `2 ≤ n`
over an algebraically closed field `K` of characteristic zero, the restriction homomorphism
`veroneseAutHom n (by omega) K` from `nGradedSubgroup n K` to
`veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K` is surjective. -/
theorem veroneseAutHom_surjective {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    Function.Surjective (veroneseAutHom n (by omega) K) := by
  intro α
  obtain ⟨τ, hτ⟩ := exists_nGradedTame_veroneseAutHom_eq hn α
  exact ⟨τ.1, hτ⟩

end AutomorphismLifting

/-! ### Non-vacuity benchmark witness on V_2 over C -/

section BenchmarkWitnesses

/-- Non-vacuity witness: over `ℂ` for `n = 2`, the nonlinear `2`-graded tame automorphism
`(X_0, X_1 + X_0^3)` induces a non-identity automorphism of `veroneseSubalgebra 2 ℂ`
in the range of `veroneseAutHom`. -/
theorem exists_nontrivial_veroneseAut_lifted :
    ∃ (α : veroneseSubalgebra 2 ℂ ≃ₐ[ℂ] veroneseSubalgebra 2 ℂ)
      (τ : nGradedTameSubgroup 2 ℂ),
      α ≠ AlgEquiv.refl ∧ veroneseAutHom 2 (by decide) ℂ τ.1 = α := by
  have hX03 :
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ 3 : Polynomial ℂ) ∈
        nGradedPiece 2 ℂ 1 := by
    rw [map_pow, Polynomial.aeval_X, pow_succ, pow_two]
    have hmul := nGradedPiece_mul 2 ℂ (1 + 1) 1
      (nGradedPiece_mul 2 ℂ 1 1 (X_zero_mem_nGradedPiece_one 2 ℂ)
        (X_zero_mem_nGradedPiece_one 2 ℂ))
      (X_zero_mem_nGradedPiece_one 2 ℂ)
    have h111 : (1 + 1 + 1 : ZMod 2) = 1 := by decide
    rwa [h111] at hmul
  let τ : nGradedTameSubgroup 2 ℂ :=
    nGradedElementary_X_zero 2 ℂ 1 one_ne_zero (Polynomial.X ^ 3) hX03
  let α : veroneseSubalgebra 2 ℂ ≃ₐ[ℂ] veroneseSubalgebra 2 ℂ :=
    veroneseAutHom 2 (by decide) ℂ τ.1
  refine ⟨α, τ, ?_, rfl⟩
  intro hrefl
  have hgen := congr_arg (fun f : veroneseSubalgebra 2 ℂ ≃ₐ[ℂ] veroneseSubalgebra 2 ℂ ↦
    (f (veroneseGenElem 2 ℂ 2 le_rfl) : MvPolynomial (Fin 2) ℂ)) hrefl
  simp only [α, veroneseAutHom_apply_coe, veroneseGenElem_coe, Nat.sub_self, pow_zero, one_mul,
    AlgEquiv.coe_refl, id_eq, map_pow, τ, nGradedElementary_X_zero_apply_X_one, C_1] at hgen
  have hev := congr_arg (eval ![1, 0]) hgen
  simp at hev

end BenchmarkWitnesses

end Papers.arxiv_2210_12781

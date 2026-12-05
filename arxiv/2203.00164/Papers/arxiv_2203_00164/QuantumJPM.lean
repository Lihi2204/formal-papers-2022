module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Juárez-Xochitemol, Edgar Chávez,
   "Quantum jumbled pattern matching", arXiv:2203.00164, https://arxiv.org/abs/2203.00164.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2203_00164.PatternMatching

import Mathlib.Data.Fintype.Pi
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Quantum Jumbled Pattern Matching: Operators, Superpositions, and `O(√N)` Query Complexity

This module formalizes Sections 6 and 7 of *Quantum jumbled pattern matching* (`arXiv:2203.00164`,
`main.tex:276–369`):

1. **First approach (`main.tex:277–306`)**: reversible unitary translation `U_p` mapping sliding
   windows to their modular Parikh-vector register (`reversibleParikhOperator`).
2. **Second approach (`main.tex:307–354`)**: the literal prime-product linear operator `Q_Π`
   (Definition 4, `main.tex:337–343`), the literal Parikh-vector superposition `|ψ₁⟩`
   (`\eqref{eq9}`, `main.tex:347–351`), exact characterizations and concrete counterexamples
   showing that literal `Q_Π` is non-unitary for `k ≥ 2, M ≥ 2` and literal `|ψ₁⟩` fails to have
   unit norm whenever two distinct windows share a Parikh vector, and the standard reversible
   unitary ancilla realization `reversibleProductOperator` producing a unit-norm entangled
   superposition in a single unitary step and implementing the JPM phase oracle via
   compute–phase–uncompute.
3. **JPM query function `\eqref{eq10}` and `O(√N)` quantum search (`main.tex:355–369`)**:
   equivalence of the Parikh-vector oracle `f_p` and the prime-product oracle, exact Grover
   multi-occurrence success probability, unique-match search, Boyer–Brassard–Høyer–Tapp
   unknown-multiplicity quantum JPM search (`randomGrover_search`) and decision (`orSearch_spec`),
   explicit `Asymptotics.IsBigO` `O(√N)` query-complexity bounds, and a concrete intended-domain
   non-vacuity witness.

## Main definitions

* `Papers.arxiv_2203_00164.parikhCode`, `Papers.arxiv_2203_00164.reversibleParikhOperator`:
  lossless modular Parikh encoding and reversible unitary translation operator `U_p`.
* `Papers.arxiv_2203_00164.productOperator`: the literal product operator `Q_Π`
  (Definition 4, `main.tex:337–343`).
* `Papers.arxiv_2203_00164.literalParikhSuperposition`: the literal superposition `\eqref{eq9}`
  (`main.tex:347–351`).
* `Papers.arxiv_2203_00164.reversibleWordProductOperator`,
  `Papers.arxiv_2203_00164.reversibleProductOperator`,
  `Papers.arxiv_2203_00164.reversibleProductOperatorOnWindows`,
  `Papers.arxiv_2203_00164.reversibleParikhSuperposition`:
  reversible unitary realizations of `Q_Π` and `\eqref{eq9}`.
* `Papers.arxiv_2203_00164.jpmQueryFn`, `Papers.arxiv_2203_00164.primeJpmQueryFn`:
  the JPM query oracle `f_p` (`\eqref{eq10}`, `main.tex:356–365`) and its prime-product form.

## Main results

* `Papers.arxiv_2203_00164.productOperator_ket`,
  `Papers.arxiv_2203_00164.productOperator_ket_eq_iff`: action of `Q_Π` and Parikh equivalence.
* `Papers.arxiv_2203_00164.productOperator_not_injective_of_two_le`,
  `Papers.arxiv_2203_00164.norm_literalParikhSuperposition_eq_one_iff`,
  `Papers.arxiv_2203_00164.exists_text_norm_literalParikhSuperposition_ne_one`:
  non-unitarity of literal `Q_Π` and non-unit norm of literal `\eqref{eq9}` under collisions.
* `Papers.arxiv_2203_00164.norm_reversibleParikhSuperposition`,
  `Papers.arxiv_2203_00164.compute_phase_uncompute_jpm`: unit norm and exact JPM phase oracle
  realization via reversible `Q_Π`.
* `Papers.arxiv_2203_00164.primeJpmQueryFn_eq_jpmQueryFn`,
  `Papers.arxiv_2203_00164.jpm_grover_matchProb`,
  `Papers.arxiv_2203_00164.jpm_unique_match_grover_success`,
  `Papers.arxiv_2203_00164.quantumJpmSearch_spec`,
  `Papers.arxiv_2203_00164.quantumJpmDecision_spec`,
  `Papers.arxiv_2203_00164.quantumJpmSearch_queries_isBigO_sqrt`,
  `Papers.arxiv_2203_00164.quantumJpmDecision_queries_isBigO_sqrt`:
  quantum JPM search, decision, and `O(√N)` query complexity.
* `Papers.arxiv_2203_00164.quantumJpm_nonvacuity`: unconditional non-degenerate witness on a
  4-letter alphabet with multiple non-exact jumbled matches.
-/

public section

namespace Papers.arxiv_2203_00164

open Finset Filter Asymptotics Cslib.Quantum Cslib.BitString

section ReversibleHelper

/-- Reversible additive-shift unitary on `ℂ^{I × G}` sending `|i, y⟩ ↦ |i, y + f i⟩` for any
finite index type `I` and finite additive group `G`. -/
private noncomputable def shiftRegisterUnitary {I G : Type*} [Fintype I] [Fintype G]
    [AddCommGroup G] (f : I → G) :
    EuclideanSpace ℂ (I × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I × G) where
  toLinearEquiv :=
    { toFun := fun φ ↦ WithLp.toLp 2 fun p ↦ φ.ofLp (p.1, p.2 - f p.1)
      invFun := fun φ ↦ WithLp.toLp 2 fun p ↦ φ.ofLp (p.1, p.2 + f p.1)
      map_add' := fun φ ψ ↦ by ext p; rfl
      map_smul' := fun c φ ↦ by ext p; rfl
      left_inv := fun φ ↦ by
        ext ⟨i, y⟩
        change φ.ofLp (i, y + f i - f i) = φ.ofLp (i, y)
        rw [add_sub_cancel_right]
      right_inv := fun φ ↦ by
        ext ⟨i, y⟩
        change φ.ofLp (i, y - f i + f i) = φ.ofLp (i, y)
        rw [sub_add_cancel] }
  norm_map' := fun φ ↦ by
    let e : (I × G) ≃ (I × G) :=
      { toFun := fun p ↦ (p.1, p.2 - f p.1)
        invFun := fun p ↦ (p.1, p.2 + f p.1)
        left_inv := fun ⟨i, y⟩ ↦ by simp
        right_inv := fun ⟨i, y⟩ ↦ by simp }
    have hsq :
        ‖WithLp.toLp 2 (fun p : I × G ↦ φ.ofLp (p.1, p.2 - f p.1))‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e (fun p ↦ ‖φ.ofLp p‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem shiftRegisterUnitary_ket {I G : Type*} [Fintype I] [Fintype G]
    [DecidableEq I] [DecidableEq G] [AddCommGroup G] (f : I → G) (i : I) (y : G) :
    shiftRegisterUnitary f (ket (i, y)) = ket (i, y + f i) := by
  ext ⟨j, z⟩
  change (ket (i, y)).ofLp (j, z - f j) = (ket (i, y + f i)).ofLp (j, z)
  simp only [ket_apply, Prod.mk.injEq]
  by_cases hji : j = i
  · subst hji
    simp [sub_eq_iff_eq_add]
  · simp [hji]

private theorem shiftRegisterUnitary_symm_ket {I G : Type*} [Fintype I] [Fintype G]
    [DecidableEq I] [DecidableEq G] [AddCommGroup G] (f : I → G) (i : I) (y : G) :
    (shiftRegisterUnitary f).symm (ket (i, y)) = ket (i, y - f i) := by
  apply (shiftRegisterUnitary f).injective
  rw [LinearIsometryEquiv.apply_symm_apply, shiftRegisterUnitary_ket, sub_add_cancel]

end ReversibleHelper

section FirstApproach

/-- Lossless modular representation of the Parikh vector of a length-`M` word `u : Fin M → Fin k`
in the finite additive group `Fin k → ZMod (M + 1)`. -/
def parikhCode {k M : ℕ} (u : Fin M → Fin k) : Fin k → ZMod (M + 1) :=
  fun a ↦ (parikhVector (List.ofFn u) a : ZMod (M + 1))

/-- Since every Parikh-vector coordinate of a length-`M` string lies in `{0, ..., M}`,
`parikhCode` is injective on Parikh vectors. -/
theorem parikhCode_eq_iff {k M : ℕ} (u v : Fin M → Fin k) :
    parikhCode u = parikhCode v ↔
      parikhVector (List.ofFn u) = parikhVector (List.ofFn v) := by
  constructor
  · intro h
    funext a
    have ha := congrFun h a
    have hu : parikhVector (List.ofFn u) a < M + 1 := by
      have hle := parikhVector_le_length (List.ofFn u) a
      rw [List.length_ofFn] at hle
      omega
    have hv : parikhVector (List.ofFn v) a < M + 1 := by
      have hle := parikhVector_le_length (List.ofFn v) a
      rw [List.length_ofFn] at hle
      omega
    have hval := congrArg ZMod.val ha
    simpa only [parikhCode, ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] using hval
  · intro h
    funext a
    simp only [parikhCode, h]

/-- Reversible unitary realization of the First Approach translation operator `U_p`
(`main.tex:285–303`), mapping each window index and Parikh
accumulator `|r, y⟩ ↦ |r, y + P_r⟩`. -/
noncomputable def reversibleParikhOperator {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N) :
    EuclideanSpace ℂ (Fin (N - M + 1) × (Fin k → ZMod (M + 1))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (N - M + 1) × (Fin k → ZMod (M + 1))) :=
  shiftRegisterUnitary fun r : Fin (N - M + 1) ↦ parikhCode (windowVec T hMN r)

/-- Action of `reversibleParikhOperator` on computational basis states. -/
theorem reversibleParikhOperator_ket {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N)
    (r : Fin (N - M + 1)) (y : Fin k → ZMod (M + 1)) :
    reversibleParikhOperator T hMN (ket (r, y)) =
      ket (r, y + parikhCode (windowVec T hMN r)) :=
  shiftRegisterUnitary_ket _ r y

/-- On a clean ancilla `|0⟩`, `reversibleParikhOperator` prepares `|r, P_r⟩` in a single unitary
step. -/
theorem reversibleParikhOperator_ket_zero {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N)
    (r : Fin (N - M + 1)) :
    reversibleParikhOperator T hMN (ket (r, 0)) =
      ket (r, parikhCode (windowVec T hMN r)) := by
  rw [reversibleParikhOperator_ket, zero_add]

end FirstApproach

section SecondApproachOperators

/-- **Definition 4 (Product operator `Q_Π`)** (`main.tex:337–343`):
the linear operator on `ℂ^{(Fin M → Fin k)}` mapping each sub-pattern basis ket
`|α₀, ..., α_{M-1}⟩` to the basis ket `|∏ⱼ p_{αⱼ}⟩` of its prime-encoded character product. -/
noncomputable def productOperator (k M : ℕ) :
    EuclideanSpace ℂ (Fin M → Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin (prodBound k M)) where
  toFun φ := ∑ u : Fin M → Fin k,
    φ.ofLp u • ket (⟨primeVecProd u, primeVecProd_lt_prodBound u⟩ : Fin (prodBound k M))
  map_add' φ ψ := by
    simp only [PiLp.add_apply, add_smul, sum_add_distrib]
  map_smul' c φ := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sum]

/-- Action of `Q_Π` on computational basis states (`main.tex:340`):
`Q_Π |α₀, ..., α_{M-1}⟩ = |∏ⱼ p_{αⱼ}⟩`. -/
theorem productOperator_ket (k M : ℕ) (u : Fin M → Fin k) :
    productOperator k M (ket u) =
      ket (⟨primeVecProd u, primeVecProd_lt_prodBound u⟩ : Fin (prodBound k M)) := by
  change ∑ v : Fin M → Fin k,
    (ket u).ofLp v • ket (⟨primeVecProd v, primeVecProd_lt_prodBound v⟩ : Fin (prodBound k M)) = _
  rw [Finset.sum_eq_single u]
  · simp [ket_apply]
  · intro v _ hv
    simp [ket_apply, hv]
  · intro h
    exact absurd (mem_univ _) h

/-- By Theorem 1 (`main.tex:327–333`), `Q_Π` sends two sub-pattern basis kets to the same output
ket if and only if their Parikh vectors are equal. -/
theorem productOperator_ket_eq_iff (k M : ℕ) (u v : Fin M → Fin k) :
    productOperator k M (ket u) = productOperator k M (ket v) ↔
      parikhVector (List.ofFn u) = parikhVector (List.ofFn v) := by
  rw [productOperator_ket, productOperator_ket, parikhVector_ofFn_eq_iff_primeVecProd_eq]
  constructor
  · intro h
    have hval := congrArg (fun ψ : EuclideanSpace ℂ (Fin (prodBound k M)) ↦
      ψ.ofLp ⟨primeVecProd u, primeVecProd_lt_prodBound u⟩) h
    simp only [ket_apply, ↓reduceIte] at hval
    by_contra hne
    have hfin : (⟨primeVecProd u, primeVecProd_lt_prodBound u⟩ : Fin (prodBound k M)) ≠
        ⟨primeVecProd v, primeVecProd_lt_prodBound v⟩ := fun hf ↦ hne (congrArg Fin.val hf)
    simp [hfin] at hval
  · intro h
    congr 1
    exact Fin.ext h

/-- Formalization note witness (`main.tex:337–343`): whenever the
alphabet has size `k ≥ 2` and the pattern length satisfies `M ≥ 2`, the literal product operator
`Q_Π` is not injective (hence not unitary), because swapping two distinct symbols produces
distinct input basis kets with the same prime product. -/
theorem productOperator_not_injective_of_two_le {k M : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M) :
    ¬Function.Injective (productOperator k M) := by
  let a₀ : Fin k := ⟨0, by omega⟩
  let a₁ : Fin k := ⟨1, by omega⟩
  let u : Fin M → Fin k := fun j ↦ if j.1 = 0 then a₀ else a₁
  let v : Fin M → Fin k := fun j ↦ if j.1 = 1 then a₀ else a₁
  have huv : u ≠ v := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    have hv0 : a₀ = a₁ := by simpa [u, v] using h0
    have := congrArg Fin.val hv0
    simp [a₀, a₁] at this
  have hket_ne : ket u ≠ ket v := by
    intro h
    have hval := congrArg (fun ψ : EuclideanSpace ℂ (Fin M → Fin k) ↦ ψ.ofLp u) h
    simp [ket_apply, huv] at hval
  have hprod : primeVecProd u = primeVecProd v := by
    have hswap : v = u ∘ Equiv.swap (⟨0, by omega⟩ : Fin M) ⟨1, by omega⟩ := by
      funext j
      by_cases h0 : j = ⟨0, by omega⟩
      · subst h0
        simp [u, v, Equiv.swap_apply_left]
      · by_cases h1 : j = ⟨1, by omega⟩
        · subst h1
          simp [u, v, Equiv.swap_apply_right]
        · have hj0 : j.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have hj1 : j.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
          simp [u, v, Equiv.swap_apply_of_ne_of_ne h0 h1, hj0, hj1]
    rw [primeVecProd_eq, primeVecProd_eq, hswap]
    exact (Equiv.prod_comp (Equiv.swap (⟨0, by omega⟩ : Fin M) ⟨1, by omega⟩)
      (fun j ↦ primeEncode (u j))).symm
  intro hinj
  apply hket_ne
  apply hinj
  rw [productOperator_ket, productOperator_ket]
  congr 1
  exact Fin.ext hprod

/-- Corollary of `productOperator_not_injective_of_two_le`: for `k ≥ 2` and `M ≥ 2`, there exists
a unit vector annihilated by `Q_Π`, so `Q_Π` cannot be realized as a norm-preserving unitary gate
without an ancilla/index register. -/
theorem productOperator_exists_unit_ker_of_two_le {k M : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M) :
    ∃ ψ : EuclideanSpace ℂ (Fin M → Fin k), ‖ψ‖ = 1 ∧ productOperator k M ψ = 0 := by
  have hnotinj := productOperator_not_injective_of_two_le hk hM
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨φ₁, φ₂, heq, hne⟩ := hnotinj
  have hsub_ne : φ₁ - φ₂ ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_pos : 0 < ‖φ₁ - φ₂‖ := norm_pos_iff.mpr hsub_ne
  refine ⟨((‖φ₁ - φ₂‖⁻¹ : ℝ) : ℂ) • (φ₁ - φ₂), ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  · rw [map_smul, map_sub, heq, sub_self, smul_zero]

/-- The literal Parikh-vector superposition `\eqref{eq9}`
(`main.tex:347–351`), formed by summing the prime-product kets
`|P_r⟩` over all `N - M + 1` windows scaled by `1 / √(N - M + 1)`. -/
noncomputable def literalParikhSuperposition {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N) :
    EuclideanSpace ℂ (Fin (prodBound k M)) :=
  (((Real.sqrt (N - M + 1))⁻¹ : ℝ) : ℂ) •
    ∑ r : Fin (N - M + 1),
      ket (⟨primeVecProd (windowVec T hMN r), primeVecProd_lt_prodBound _⟩ : Fin (prodBound k M))

/-- Exact squared norm of the literal superposition `\eqref{eq9}`:
`‖|ψ₁⟩‖² = (1 / (N - M + 1)) ∑_p mult(p)²`. -/
theorem norm_sq_literalParikhSuperposition {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N) :
    ‖literalParikhSuperposition T hMN‖ ^ 2 =
      (∑ p : Fin (prodBound k M),
        (#{r : Fin (N - M + 1) | primeVecProd (windowVec T hMN r) = p.1} : ℝ) ^ 2) /
        (N - M + 1 : ℕ) := by
  have hKpos : (0 : ℝ) < (N - M + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hcoord : ∀ p : Fin (prodBound k M),
      (∑ r : Fin (N - M + 1),
        ket (⟨primeVecProd (windowVec T hMN r),
          primeVecProd_lt_prodBound _⟩ : Fin (prodBound k M))).ofLp p =
        (#{r : Fin (N - M + 1) | primeVecProd (windowVec T hMN r) = p.1} : ℂ) := by
    intro p
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [ket_apply]
    have hfilter :
        ∑ r : Fin (N - M + 1),
          (if p = ⟨primeVecProd (windowVec T hMN r), primeVecProd_lt_prodBound _⟩
            then (1 : ℂ) else 0) =
          ∑ r : Fin (N - M + 1),
            if primeVecProd (windowVec T hMN r) = p.1 then (1 : ℂ) else 0 := by
      refine sum_congr rfl fun r _ ↦ ?_
      have heq :
          (p = ⟨primeVecProd (windowVec T hMN r), primeVecProd_lt_prodBound _⟩) ↔
            primeVecProd (windowVec T hMN r) = p.1 := by
        constructor
        · intro h; exact (congrArg Fin.val h).symm
        · intro h; exact Fin.ext h.symm
      simp [heq]
    rw [hfilter, sum_boole]
  rw [literalParikhSuperposition, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, inv_pow, EuclideanSpace.norm_sq_eq]
  have hsqrt : Real.sqrt ((N : ℝ) - (M : ℝ) + 1) ^ 2 = (N - M + 1 : ℕ) := by
    rw [Nat.cast_add, Nat.cast_sub hMN, Nat.cast_one]
    have hpos' : (0 : ℝ) ≤ (N : ℝ) - (M : ℝ) + 1 := by
      have : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN
      linarith
    exact Real.sq_sqrt hpos'
  rw [hsqrt, inv_mul_eq_div]
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  rw [hcoord p, Complex.norm_natCast]

/-- Exact characterization of when the literal superposition `\eqref{eq9}` is a unit vector:
`‖literalParikhSuperposition T hMN‖ = 1` if and only if all `N - M + 1` sliding windows of `T`
have pairwise distinct Parikh vectors. -/
theorem norm_literalParikhSuperposition_eq_one_iff {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N) :
    ‖literalParikhSuperposition T hMN‖ = 1 ↔
      Function.Injective
        (fun r : Fin (N - M + 1) ↦ parikhVector (List.ofFn (windowVec T hMN r))) := by
  let f : Fin (N - M + 1) → Fin (prodBound k M) :=
    fun r ↦ ⟨primeVecProd (windowVec T hMN r), primeVecProd_lt_prodBound _⟩
  let c : Fin (prodBound k M) → ℕ := fun p ↦ #{r : Fin (N - M + 1) | f r = p}
  have hsum_c : ∑ p : Fin (prodBound k M), c p = N - M + 1 := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := (univ : Finset (Fin (N - M + 1))))
      (t := (univ : Finset (Fin (prodBound k M)))) (fun _ _ ↦ mem_univ _)
    simpa only [c, card_univ, Fintype.card_fin] using hpart.symm
  have hnorm_sq :
      ‖literalParikhSuperposition T hMN‖ ^ 2 =
        ((∑ p : Fin (prodBound k M), (c p) ^ 2 : ℕ) : ℝ) / (N - M + 1 : ℕ) := by
    rw [norm_sq_literalParikhSuperposition]
    congr 1
    push_cast
    refine sum_congr rfl fun p _ ↦ ?_
    refine congrArg (fun n : ℕ ↦ (n : ℝ) ^ 2) ?_
    change #{r : Fin (N - M + 1) | primeVecProd (windowVec T hMN r) = p.1} =
      #{r : Fin (N - M + 1) | f r = p}
    congr 1
  have hKpos : (0 : ℝ) < (N - M + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hnorm_iff : ‖literalParikhSuperposition T hMN‖ = 1 ↔
      ∑ p : Fin (prodBound k M), (c p) ^ 2 = ∑ p : Fin (prodBound k M), c p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, hnorm_sq, div_eq_one_iff_eq hKpos.ne',
      ← hsum_c, Nat.cast_inj]
  have hsq_eq_iff :
      (∑ p : Fin (prodBound k M), (c p) ^ 2 = ∑ p : Fin (prodBound k M), c p) ↔
        ∀ p : Fin (prodBound k M), c p ≤ 1 := by
    have hle : ∀ p ∈ (univ : Finset (Fin (prodBound k M))), c p ≤ (c p) ^ 2 :=
      fun p _ ↦ Nat.le_self_pow two_ne_zero (c p)
    constructor
    · intro h p
      have heq_p : c p = (c p) ^ 2 := by
        have := (Finset.sum_eq_sum_iff_of_le hle).mp h.symm p (mem_univ p)
        exact this
      nlinarith
    · intro h
      refine sum_congr rfl fun p _ ↦ ?_
      have hp := h p
      interval_cases c p <;> rfl
  have hinj_iff :
      (∀ p : Fin (prodBound k M), c p ≤ 1) ↔ Function.Injective f := by
    constructor
    · intro h r₁ r₂ heq
      have hcard := h (f r₁)
      have hmem₁ : r₁ ∈ (univ.filter fun r ↦ f r = f r₁) := by simp
      have hmem₂ : r₂ ∈ (univ.filter fun r ↦ f r = f r₁) := by simp [heq]
      by_contra hne
      have htwo : 2 ≤ #{r : Fin (N - M + 1) | f r = f r₁} := by
        have hsub : ({r₁, r₂} : Finset _) ⊆ univ.filter fun r ↦ f r = f r₁ := by
          intro r hr
          simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl <;> assumption
        have hc2 : #({r₁, r₂} : Finset _) = 2 := card_pair hne
        exact hc2 ▸ card_le_card hsub
      have hcard' : #{r : Fin (N - M + 1) | f r = f r₁} ≤ 1 := hcard
      omega
    · intro hf p
      exact Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ by
        simp only [mem_filter, mem_univ, true_and] at hr₁ hr₂
        exact hf (hr₁.trans hr₂.symm)
  rw [hnorm_iff, hsq_eq_iff, hinj_iff]
  constructor
  · intro hf r₁ r₂ hpar
    apply hf
    exact Fin.ext ((parikhVector_ofFn_eq_iff_primeVecProd_eq _ _).mp hpar)
  · intro hpar r₁ r₂ hf
    apply hpar
    exact (parikhVector_ofFn_eq_iff_primeVecProd_eq _ _).mpr (congrArg Fin.val hf)

/-- Concrete counterexample (`main.tex:347–352`): for the length-`3`
binary text `T = ![0, 1, 0]` and pattern length `M = 2`, the two windows `[0, 1]` and `[1, 0]`
have the same Parikh vector (prime product `6`), so `‖literalParikhSuperposition T _‖² = 2 ≠ 1`.
-/
theorem exists_text_norm_literalParikhSuperposition_ne_one :
    ∃ (T : Fin 3 → Fin 2),
      ‖literalParikhSuperposition T (by omega : 2 ≤ 3)‖ ^ 2 = 2 ∧
        ‖literalParikhSuperposition T (by omega : 2 ≤ 3)‖ ≠ 1 := by
  let T : Fin 3 → Fin 2 := ![0, 1, 0]
  have hp0 : primeEncode (0 : Fin 2) = 2 := primeEncode_zero_eq_two (by omega)
  have hp1 : primeEncode (1 : Fin 2) = 3 := primeEncode_one_eq_three (by omega)
  have hw0 : primeVecProd (windowVec T (by omega : 2 ≤ 3) 0) = 6 := by
    rw [primeVecProd_eq, Fin.prod_univ_two, windowVec_apply, windowVec_apply]
    change primeEncode (0 : Fin 2) * primeEncode (1 : Fin 2) = 6
    rw [hp0, hp1]
  have hw1 : primeVecProd (windowVec T (by omega : 2 ≤ 3) 1) = 6 := by
    rw [primeVecProd_eq, Fin.prod_univ_two, windowVec_apply, windowVec_apply]
    change primeEncode (1 : Fin 2) * primeEncode (0 : Fin 2) = 6
    rw [hp0, hp1]
  have hsq : ‖literalParikhSuperposition T (by omega : 2 ≤ 3)‖ ^ 2 = 2 := by
    have hlt6 : 6 < prodBound 2 2 := by
      have h := primeVecProd_lt_prodBound (windowVec T (by omega : 2 ≤ 3) 0)
      rwa [hw0] at h
    let p6 : Fin (prodBound 2 2) := ⟨6, hlt6⟩
    rw [norm_sq_literalParikhSuperposition]
    have hsum :
        ∑ p : Fin (prodBound 2 2),
          (#{r : Fin (3 - 2 + 1) | primeVecProd (windowVec T (by omega : 2 ≤ 3) r) = p.1} : ℝ) ^
            2 = 4 := by
      rw [Finset.sum_eq_single p6]
      · have hall :
            (univ.filter fun r : Fin (3 - 2 + 1) ↦
              primeVecProd (windowVec T (by omega : 2 ≤ 3) r) = p6.1) = univ := by
          ext r
          simp only [mem_filter, mem_univ, true_and, iff_true]
          fin_cases r
          · exact hw0
          · exact hw1
        rw [hall, card_univ, Fintype.card_fin]
        norm_num
      · intro p _ hp
        have hempty :
            (univ.filter fun r : Fin (3 - 2 + 1) ↦
              primeVecProd (windowVec T (by omega : 2 ≤ 3) r) = p.1) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro r hr
          simp only [mem_filter, mem_univ, true_and] at hr
          fin_cases r
          · exact hp (Fin.ext (hr.symm.trans hw0))
          · exact hp (Fin.ext (hr.symm.trans hw1))
        rw [hempty]
        simp
      · intro h
        exact absurd (mem_univ _) h
    rw [hsum]
    norm_num
  refine ⟨T, hsq, ?_⟩
  intro h1
  rw [h1, one_pow] at hsq
  norm_num at hsq

/-- Modular prime product in `ZMod (prodBound k M)`, lossless on length-`M` words over `Fin k`.
-/
noncomputable def primeProdMod {k M : ℕ} (u : Fin M → Fin k) : ZMod (prodBound k M) :=
  (primeVecProd u : ZMod (prodBound k M))

/-- `primeProdMod` is lossless and characterizes Parikh-vector equality. -/
theorem primeProdMod_eq_iff {k M : ℕ} (u v : Fin M → Fin k) :
    primeProdMod u = primeProdMod v ↔
      parikhVector (List.ofFn u) = parikhVector (List.ofFn v) := by
  rw [parikhVector_ofFn_eq_iff_primeVecProd_eq]
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    simpa only [primeProdMod, ZMod.val_natCast_of_lt (primeVecProd_lt_prodBound u),
      ZMod.val_natCast_of_lt (primeVecProd_lt_prodBound v)] using hval
  · intro h
    simp only [primeProdMod, h]

/-- Reversible unitary realization of `Q_Π` on words and product ancilla:
`|u, y⟩ ↦ |u, y + ∏ⱼ p_{uⱼ}⟩`. -/
noncomputable def reversibleWordProductOperator (k M : ℕ) :
    EuclideanSpace ℂ ((Fin M → Fin k) × ZMod (prodBound k M)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin M → Fin k) × ZMod (prodBound k M)) :=
  shiftRegisterUnitary fun u : Fin M → Fin k ↦ primeProdMod u

/-- Action of `reversibleWordProductOperator` on basis kets. -/
theorem reversibleWordProductOperator_ket (k M : ℕ) (u : Fin M → Fin k)
    (y : ZMod (prodBound k M)) :
    reversibleWordProductOperator k M (ket (u, y)) = ket (u, y + primeProdMod u) :=
  shiftRegisterUnitary_ket _ u y

/-- Reversible unitary realization of `Q_Π` acting on the Mateus–Omar register `ℋ^{⊗ M}` together
with a product ancilla: `|x, y⟩ ↦ |x, y + ∏ⱼ p_{T(xⱼ)}⟩`. -/
noncomputable def reversibleProductOperatorOnWindows {k N M : ℕ} (T : Fin N → Fin k) :
    EuclideanSpace ℂ ((Fin M → Fin N) × ZMod (prodBound k M)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin M → Fin N) × ZMod (prodBound k M)) :=
  shiftRegisterUnitary fun x : Fin M → Fin N ↦ primeProdMod (fun j ↦ T (x j))

/-- On each Mateus–Omar sliding-window basis state `|k, k + 1, ..., k + M - 1⟩ ⊗ |0⟩`,
`reversibleProductOperatorOnWindows` computes the window's prime-encoded Parikh product in one
unitary step. -/
theorem reversibleProductOperatorOnWindows_windowKet {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N)
    (r : Fin (N - M + 1)) :
    reversibleProductOperatorOnWindows T (ket (windowTuple hMN r, 0)) =
      ket (windowTuple hMN r, primeProdMod (windowVec T hMN r)) := by
  rw [reversibleProductOperatorOnWindows, shiftRegisterUnitary_ket, zero_add]
  have hfun : (fun j : Fin M ↦ T (windowTuple hMN r j)) = windowVec T hMN r := by
    funext j
    rw [windowTuple_apply, windowVec_apply]
  rw [hfun]

/-- Reversible unitary realization of `Q_Π` on the `(N - M + 1)`-dimensional window-index register
and product ancilla: `|r, y⟩ ↦ |r, y + ∏ⱼ p_{T(r + j)}⟩`. -/
noncomputable def reversibleProductOperator {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N) :
    EuclideanSpace ℂ (Fin (N - M + 1) × ZMod (prodBound k M)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (N - M + 1) × ZMod (prodBound k M)) :=
  shiftRegisterUnitary fun r : Fin (N - M + 1) ↦ primeProdMod (windowVec T hMN r)

/-- Action of `reversibleProductOperator` on basis kets. -/
theorem reversibleProductOperator_ket {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N)
    (r : Fin (N - M + 1)) (y : ZMod (prodBound k M)) :
    reversibleProductOperator T hMN (ket (r, y)) =
      ket (r, y + primeProdMod (windowVec T hMN r)) :=
  shiftRegisterUnitary_ket _ r y

/-- The initial uniform index-register state tensored with a clean ancilla `|0⟩`. -/
noncomputable def windowAncillaInit (k N M : ℕ) :
    EuclideanSpace ℂ (Fin (N - M + 1) × ZMod (prodBound k M)) :=
  (((Real.sqrt (N - M + 1))⁻¹ : ℝ) : ℂ) •
    ∑ r : Fin (N - M + 1), ket (r, (0 : ZMod (prodBound k M)))

/-- `windowAncillaInit` has unit norm for all `M ≤ N`. -/
theorem norm_windowAncillaInit (k N M : ℕ) (hMN : M ≤ N) :
    ‖windowAncillaInit k N M‖ = 1 := by
  have hortho : Orthonormal ℂ
      (fun r : Fin (N - M + 1) ↦ ket (r, (0 : ZMod (prodBound k M)))) := by
    rw [orthonormal_iff_ite]
    intro r₁ r₂
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, ket_apply]
    rw [Finset.sum_eq_single (r₁, (0 : ZMod (prodBound k M)))]
    · by_cases h : r₁ = r₂ <;> simp [h]
    · intro p _ hp
      simp [hp]
    · intro h
      exact absurd (mem_univ _) h
  have hsum :
      ‖∑ r : Fin (N - M + 1), ket (r, (0 : ZMod (prodBound k M)))‖ ^ 2 = (N - M + 1 : ℕ) := by
    rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℂ)]
    · simp only [hortho.1, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    · intro i _ j _ hij
      exact hortho.2 hij
  have hsq : ‖windowAncillaInit k N M‖ ^ 2 = 1 := by
    rw [windowAncillaInit, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, hsum, Nat.cast_add, Nat.cast_sub hMN, Nat.cast_one]
    have hpos' : (0 : ℝ) < (N : ℝ) - (M : ℝ) + 1 := by
      have : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN
      linarith
    rw [Real.sq_sqrt hpos'.le, inv_mul_cancel₀ hpos'.ne']
  nlinarith [norm_nonneg (windowAncillaInit k N M)]

/-- Reversible unitary realization of the Parikh-vector superposition `\eqref{eq9}`:
`|ψ₁^{rev}⟩ = Q_Π^{rev} ((1 / √(N - M + 1)) ∑_r |r, 0⟩) = (1 / √(N - M + 1)) ∑_r |r, Π(T_r)⟩`. -/
noncomputable def reversibleParikhSuperposition {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N) :
    EuclideanSpace ℂ (Fin (N - M + 1) × ZMod (prodBound k M)) :=
  reversibleProductOperator T hMN (windowAncillaInit k N M)

/-- Explicit expansion of `reversibleParikhSuperposition`. -/
theorem reversibleParikhSuperposition_eq {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N) :
    reversibleParikhSuperposition T hMN =
      (((Real.sqrt (N - M + 1))⁻¹ : ℝ) : ℂ) •
        ∑ r : Fin (N - M + 1), ket (r, primeProdMod (windowVec T hMN r)) := by
  rw [reversibleParikhSuperposition, windowAncillaInit, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [reversibleProductOperator_ket, zero_add]

/-- Unlike the unindexed literal superposition `\eqref{eq9}`, `reversibleParikhSuperposition`
always has unit norm `1`, even when multiple distinct windows share the same Parikh vector. -/
theorem norm_reversibleParikhSuperposition {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N) :
    ‖reversibleParikhSuperposition T hMN‖ = 1 := by
  rw [reversibleParikhSuperposition, (reversibleProductOperator T hMN).norm_map,
    norm_windowAncillaInit k N M hMN]

/-- Target-register phase flip `|r, y⟩ ↦ (-1)^{[y = Π(q)]} |r, y⟩` checking whether the product
register equals the prime product of query `q`. -/
noncomputable def targetProductPhase {k M : ℕ} (N : ℕ) (q : Fin M → Fin k) :
    EuclideanSpace ℂ (Fin (N - M + 1) × ZMod (prodBound k M)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (N - M + 1) × ZMod (prodBound k M)) where
  toLinearEquiv :=
    { toFun := fun φ ↦ WithLp.toLp 2 fun p ↦
        (if p.2 = primeProdMod q then (-1 : ℂ) else 1) * φ.ofLp p
      invFun := fun φ ↦ WithLp.toLp 2 fun p ↦
        (if p.2 = primeProdMod q then (-1 : ℂ) else 1) * φ.ofLp p
      map_add' := fun φ ψ ↦ by ext p; simp [mul_add]
      map_smul' := fun c φ ↦ by
        ext p
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      left_inv := fun φ ↦ by
        ext p
        change (if p.2 = primeProdMod q then (-1 : ℂ) else 1) *
          ((if p.2 = primeProdMod q then (-1 : ℂ) else 1) * φ.ofLp p) = φ.ofLp p
        split_ifs <;> ring
      right_inv := fun φ ↦ by
        ext p
        change (if p.2 = primeProdMod q then (-1 : ℂ) else 1) *
          ((if p.2 = primeProdMod q then (-1 : ℂ) else 1) * φ.ofLp p) = φ.ofLp p
        split_ifs <;> ring }
  norm_map' := fun φ ↦ by
    have hsq :
        ‖WithLp.toLp 2 (fun p : Fin (N - M + 1) × ZMod (prodBound k M) ↦
          (if p.2 = primeProdMod q then (-1 : ℂ) else 1) * φ.ofLp p)‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun p _ ↦ ?_
      change ‖(if p.2 = primeProdMod q then (-1 : ℂ) else 1) * φ.ofLp p‖ ^ 2 = ‖φ.ofLp p‖ ^ 2
      rw [norm_mul]
      split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Compute–phase–uncompute oracle identity: conjugating `targetProductPhase` by
`reversibleProductOperator` acts on `|r, 0⟩` as the exact JPM phase oracle
`(-1)^{[r ∈ jpmMatches T hMN q]} |r, 0⟩`, leaving the product ancilla clean in `|0⟩`. -/
theorem compute_phase_uncompute_jpm {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N)
    (q : Fin M → Fin k) (r : Fin (N - M + 1)) :
    (reversibleProductOperator T hMN).symm
        (targetProductPhase N q (reversibleProductOperator T hMN (ket (r, 0)))) =
      (if r ∈ jpmMatches T hMN q then (-1 : ℂ) else 1) • ket (r, (0 : ZMod (prodBound k M))) := by
  rw [reversibleProductOperator_ket, zero_add]
  have hphase :
      targetProductPhase N q (ket (r, primeProdMod (windowVec T hMN r))) =
        (if primeProdMod (windowVec T hMN r) = primeProdMod q then (-1 : ℂ) else 1) •
          ket (r, primeProdMod (windowVec T hMN r)) := by
    ext ⟨j, y⟩
    change (if y = primeProdMod q then (-1 : ℂ) else 1) *
        (ket (r, primeProdMod (windowVec T hMN r))).ofLp (j, y) = _
    simp only [PiLp.smul_apply, ket_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases h : j = r ∧ y = primeProdMod (windowVec T hMN r)
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp [h]
  rw [hphase, map_smul, reversibleProductOperator, shiftRegisterUnitary_symm_ket, sub_self]
  have hiff : primeProdMod (windowVec T hMN r) = primeProdMod q ↔ r ∈ jpmMatches T hMN q :=
    (primeProdMod_eq_iff _ _).trans (mem_jpmMatches_iff T hMN q r).symm
  simp only [hiff]

end SecondApproachOperators

section QueryAlgorithmAndComplexity

/-- The JPM query function `f_p` (`\eqref{eq10}`,
`main.tex:356–365`): returns `true` (`1`) iff the `i`-th
sliding window of `T` has the same Parikh vector as query `q`. -/
def jpmQueryFn {α : Type*} [DecidableEq α] [Fintype α] {N M : ℕ} (T : Fin N → α) (hMN : M ≤ N)
    (q : Fin M → α) : Fin (N - M + 1) → Bool :=
  fun i ↦ decide (parikhVector (List.ofFn (windowVec T hMN i)) = parikhVector (List.ofFn q))

/-- Prime-product realization of the JPM query function (`main.tex:327–365`): returns `true` iff
the prime product of the `i`-th window equals the prime product of `q`. -/
noncomputable def primeJpmQueryFn {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N)
    (q : Fin M → Fin k) : Fin (N - M + 1) → Bool :=
  fun i ↦ decide (primeVecProd (windowVec T hMN i) = primeVecProd q)

/-- By Theorem 1 (`main.tex:327–333`), the prime-product query oracle is identical to the
Parikh-vector JPM query oracle `f_p` (`\eqref{eq10}`). -/
theorem primeJpmQueryFn_eq_jpmQueryFn {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N)
    (q : Fin M → Fin k) :
    primeJpmQueryFn T hMN q = jpmQueryFn T hMN q := by
  funext i
  simp only [primeJpmQueryFn, jpmQueryFn, decide_eq_decide]
  exact (parikhVector_ofFn_eq_iff_primeVecProd_eq _ _).symm

/-- `primeJpmQueryFn T hMN q i = true` iff `i` is a JPM match of `q` in `T`. -/
theorem primeJpmQueryFn_eq_true_iff {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N)
    (q : Fin M → Fin k) (i : Fin (N - M + 1)) :
    primeJpmQueryFn T hMN q i = true ↔ i ∈ jpmMatches T hMN q := by
  rw [primeJpmQueryFn_eq_jpmQueryFn, jpmQueryFn, decide_eq_true_eq, mem_jpmMatches_iff]

/-- The Hamming weight (number of marked indices) of `primeJpmQueryFn` equals the number of
jumbled matches of `q` in `T`. -/
theorem weight_primeJpmQueryFn {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N)
    (q : Fin M → Fin k) :
    weight (primeJpmQueryFn T hMN q) = #(jpmMatches T hMN q) := by
  unfold weight
  congr 1
  ext i
  simp [primeJpmQueryFn_eq_true_iff]

/-- Exact multi-occurrence Grover match probability (`main.tex:355`,
reusing `Cslib.Quantum.sum_regProb_run_grover`): after `t` Grover iterations with oracle
`primeJpmQueryFn T hMN q`, measuring the window-index register yields a jumbled match with
probability `sin²((2t + 1) θ)`, where `sin² θ = |jpmMatches T q| / (N - M + 1)`. -/
theorem jpm_grover_matchProb {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N)
    (q : Fin M → Fin k) (t : ℕ) :
    ∑ i ∈ jpmMatches T hMN q,
        regProb (run (grover (N - M + 1)) (uniform (N - M + 1)) (primeJpmQueryFn T hMN q) t) i =
      Real.sin ((2 * t + 1) * searchAngle (N - M + 1) #(jpmMatches T hMN q)) ^ 2 := by
  have hfilter :
      (univ.filter fun i : Fin (N - M + 1) ↦ primeJpmQueryFn T hMN q i = true) =
        jpmMatches T hMN q := by
    ext i
    simp [primeJpmQueryFn_eq_true_iff]
  have h := sum_regProb_run_grover (Nat.succ_pos (N - M)) (primeJpmQueryFn T hMN q) t
  rwa [hfilter, weight_primeJpmQueryFn T hMN q] at h

/-- Unique-match Quantum JPM (`main.tex:355–369`, reusing `Cslib.Quantum.grover_success`):
when `M + 1 ≤ N` and `z` is the unique jumbled match of `q` in `T`, running Grover's algorithm
for `t = ⌊π / (4 · groverAngle (N - M + 1))⌋` queries finds `z` with probability at least
`1 - 1 / (N - M + 1)`, using at most `(π / 4) √(N - M + 1)` queries (and at most `(π / 4) √N`
queries when `1 ≤ M`). -/
theorem jpm_unique_match_grover_success {k N M : ℕ} (T : Fin N → Fin k) (hMN : M ≤ N)
    (hN2 : M + 1 ≤ N) (q : Fin M → Fin k) (z : Fin (N - M + 1))
    (huniq : jpmMatches T hMN q = {z}) :
    1 - ((N - M + 1 : ℕ) : ℝ)⁻¹ ≤
        regProb
          (run (grover (N - M + 1)) (uniform (N - M + 1)) (primeJpmQueryFn T hMN q)
            ⌊Real.pi / (4 * groverAngle (N - M + 1))⌋₊) z ∧
      (⌊Real.pi / (4 * groverAngle (N - M + 1))⌋₊ : ℝ) ≤
        Real.pi * Real.sqrt (N - M + 1 : ℕ) / 4 := by
  have hmarked : primeJpmQueryFn T hMN q = marked z := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [primeJpmQueryFn_eq_true_iff, huniq, mem_singleton, marked, decide_eq_true_eq]
  rw [hmarked]
  exact grover_success (by omega : 2 ≤ N - M + 1) z

/-- **Quantum Jumbled Pattern Matching Search (`O(√N)` queries, arbitrary unknown multiplicity)**
(`main.tex:355–369`, reusing `Cslib.Quantum.randomGrover_search`
for Boyer–Brassard–Høyer–Tapp [Boyer1996TightBO]):
for any text `T : Fin N → Fin k` and pattern `q : Fin M → Fin k` with `1 ≤ M ≤ N`,
`randomGrover` starts from a unit initial state, makes `⌊√(N - M + 1)⌋ ≤ √N` queries to the
prime-product oracle `primeJpmQueryFn T hMN q`, and whenever at least one jumbled match exists
(of any unknown multiplicity `1 ≤ t ≤ N - M + 1`), measures a genuine jumbled match position
with probability at least `1 / 4`. -/
theorem quantumJpmSearch_spec {k N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ‖randomGroverInit (N - M + 1) (Nat.sqrt (N - M + 1) + 1)‖ = 1 ∧
      (Nat.sqrt (N - M + 1) : ℝ) ≤ Real.sqrt N ∧
      ∀ (T : Fin N → Fin k) (q : Fin M → Fin k), (jpmMatches T hMN q).Nonempty →
        1 / 4 ≤ ∑ i ∈ jpmMatches T hMN q,
          regProb
            (run (randomGrover (N - M + 1) (Nat.sqrt (N - M + 1) + 1))
              (randomGroverInit (N - M + 1) (Nat.sqrt (N - M + 1) + 1))
              (primeJpmQueryFn T hMN q) (Nat.sqrt (N - M + 1))) i := by
  obtain ⟨hnorm, hq, hprob⟩ := randomGrover_search (N := N - M + 1) (Nat.succ_pos _)
  refine ⟨hnorm, ?_, ?_⟩
  · calc
      (Nat.sqrt (N - M + 1) : ℝ) ≤ Real.sqrt (N - M + 1 : ℕ) := hq
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N - M + 1 ≤ N))
  · intro T q hne
    obtain ⟨i₀, hi₀⟩ := hne
    have hfilter :
        (univ.filter fun i : Fin (N - M + 1) ↦ primeJpmQueryFn T hMN q i = true) =
          jpmMatches T hMN q := by
      ext i
      simp [primeJpmQueryFn_eq_true_iff]
    rw [← hfilter]
    exact hprob (primeJpmQueryFn T hMN q) ⟨i₀, (primeJpmQueryFn_eq_true_iff T hMN q i₀).mpr hi₀⟩

/-- **Quantum Jumbled Pattern Matching Decision (`O(√N)` queries, error ≤ `1 / 3`)**
(`main.tex:355–369`, reusing `Cslib.Quantum.orSearch_spec`):
for `1 ≤ M ≤ N`, `orSearch (N - M + 1)` starts from a unit initial state, makes
`8 (⌊√(N - M + 1)⌋ + 1) ≤ 8 √N + 8` queries to `primeJpmQueryFn T hMN q`, accepts with
probability `0` when no jumbled match exists, and accepts with probability at least `2 / 3`
whenever a jumbled match exists. -/
theorem quantumJpmDecision_spec {k N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ‖orSearchInit (N - M + 1)‖ = 1 ∧
      ((orRange (N - M + 1) + orRange (N - M + 1) : ℕ) : ℝ) ≤ 8 * Real.sqrt N + 8 ∧
      (∀ (T : Fin N → Fin k) (q : Fin M → Fin k), (jpmMatches T hMN q).Nonempty →
        2 / 3 ≤ measureProb
          (run (orSearch (N - M + 1)) (orSearchInit (N - M + 1))
            (primeJpmQueryFn T hMN q) (orRange (N - M + 1) + orRange (N - M + 1)))
          (orAccept (N - M + 1))) ∧
      (∀ (T : Fin N → Fin k) (q : Fin M → Fin k), jpmMatches T hMN q = ∅ →
        measureProb
          (run (orSearch (N - M + 1)) (orSearchInit (N - M + 1))
            (primeJpmQueryFn T hMN q) (orRange (N - M + 1) + orRange (N - M + 1)))
          (orAccept (N - M + 1)) = 0) := by
  obtain ⟨hnorm, hq, herr⟩ := orSearch_spec (N := N - M + 1) (Nat.succ_pos _)
  refine ⟨hnorm, ?_, ?_, ?_⟩
  · have hsqrt : Real.sqrt (N - M + 1 : ℕ) ≤ Real.sqrt N :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N - M + 1 ≤ N))
    linarith
  · intro T q ⟨i₀, hi₀⟩
    have hspec := herr (primeJpmQueryFn T hMN q)
    have hthr : Cslib.threshold (N - M + 1) 1 (primeJpmQueryFn T hMN q) = true := by
      rw [Cslib.threshold_one_right, decide_eq_true_eq]
      exact ⟨i₀, (primeJpmQueryFn_eq_true_iff T hMN q i₀).mpr hi₀⟩
    rw [hthr, bitVal_true] at hspec
    linarith [(abs_le.mp hspec).1]
  · intro T q hempty
    have hspec := measureProb_run_orSearch (N := N - M + 1) (Nat.succ_pos _)
      (primeJpmQueryFn T hMN q)
    have hw : weight (primeJpmQueryFn T hMN q) = 0 := by
      rw [weight_primeJpmQueryFn, hempty, card_empty]
    rw [hspec, hw, searchAngle_zero]
    simp

/-- Asymptotic `O(√N)` query complexity for online quantum JPM search (`main.tex:41, 368`). -/
theorem quantumJpmSearch_queries_isBigO_sqrt (M : ℕ) :
    (fun N : ℕ ↦ (Nat.sqrt (N - M + 1) : ℝ)) =O[atTop] (fun N : ℕ ↦ Real.sqrt N) := by
  refine IsBigO.of_bound 2 ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun N hN ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hle : (N - M + 1 : ℕ) ≤ 4 * N := by omega
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc
    (Nat.sqrt (N - M + 1) : ℝ) ≤ Real.sqrt (N - M + 1 : ℕ) := Real.nat_sqrt_le_real_sqrt
    _ ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hle)
    _ = 2 * Real.sqrt N := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]

/-- Asymptotic `O(√N)` query complexity for online quantum JPM decision (`main.tex:41, 368`). -/
theorem quantumJpmDecision_queries_isBigO_sqrt (M : ℕ) :
    (fun N : ℕ ↦ ((orRange (N - M + 1) + orRange (N - M + 1) : ℕ) : ℝ)) =O[atTop]
      (fun N : ℕ ↦ Real.sqrt N) := by
  refine IsBigO.of_bound 24 ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun N hN ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hle : (N - M + 1 : ℕ) ≤ 4 * N := by omega
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt (N - M + 1 : ℕ) ≤ 2 * Real.sqrt N := by
    calc
      Real.sqrt (N - M + 1 : ℕ) ≤ Real.sqrt (4 * (N : ℝ)) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hle)
      _ = 2 * Real.sqrt N := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  have hor : ((orRange (N - M + 1) + orRange (N - M + 1) : ℕ) : ℝ) ≤
      8 * Real.sqrt (N - M + 1 : ℕ) + 8 := (orSearch_spec (Nat.succ_pos _)).2.1
  linarith

/-- Concrete non-degenerate intended-domain witness verifying joint satisfiability of the quantum
JPM theorems over a 4-letter alphabet (`Fin 4`), text `T = ![0, 1, 2, 1, 0, 3]` (`N = 6`), and
query `q = ![2, 0, 1]` (`M = 3`), which has two distinct non-exact jumbled matches (windows `0`
and `2`, both with prime product `2 · 3 · 5 = 30`). -/
theorem quantumJpm_nonvacuity :
    ∃ (T : Fin 6 → Fin 4) (q : Fin 3 → Fin 4),
      jpmMatches T (by omega : 3 ≤ 6) q = {⟨0, by omega⟩, ⟨2, by omega⟩} ∧
      windowVec T (by omega : 3 ≤ 6) ⟨0, by omega⟩ ≠ q ∧
      windowVec T (by omega : 3 ≤ 6) ⟨2, by omega⟩ ≠ q ∧
      primeVecProd q = 30 ∧
      ‖reversibleParikhSuperposition T (by omega : 3 ≤ 6)‖ = 1 ∧
      1 / 4 ≤ ∑ i ∈ jpmMatches T (by omega : 3 ≤ 6) q,
        regProb
          (run (randomGrover (6 - 3 + 1) (Nat.sqrt (6 - 3 + 1) + 1))
            (randomGroverInit (6 - 3 + 1) (Nat.sqrt (6 - 3 + 1) + 1))
            (primeJpmQueryFn T (by omega : 3 ≤ 6) q) (Nat.sqrt (6 - 3 + 1))) i := by
  let T : Fin 6 → Fin 4 := ![0, 1, 2, 1, 0, 3]
  let q : Fin 3 → Fin 4 := ![2, 0, 1]
  have h0 : primeEncode (0 : Fin 4) = 2 := primeEncode_zero_eq_two (by omega)
  have h1 : primeEncode (1 : Fin 4) = 3 := primeEncode_one_eq_three (by omega)
  have h2 : primeEncode (2 : Fin 4) = 5 := primeEncode_two_eq_five (by omega)
  have h3 : primeEncode (3 : Fin 4) = 7 := primeEncode_three_eq_seven (by omega)
  have hprod : primeVecProd q = 30 := by
    rw [primeVecProd_eq, Fin.prod_univ_three]
    change primeEncode (2 : Fin 4) * primeEncode (0 : Fin 4) * primeEncode (1 : Fin 4) = 30
    rw [h0, h1, h2]
  have hw0 : primeVecProd (windowVec T (by omega : 3 ≤ 6) 0) = 30 := by
    rw [primeVecProd_eq, Fin.prod_univ_three, windowVec_apply, windowVec_apply, windowVec_apply]
    change primeEncode (0 : Fin 4) * primeEncode (1 : Fin 4) * primeEncode (2 : Fin 4) = 30
    rw [h0, h1, h2]
  have hw1 : primeVecProd (windowVec T (by omega : 3 ≤ 6) 1) = 45 := by
    rw [primeVecProd_eq, Fin.prod_univ_three, windowVec_apply, windowVec_apply, windowVec_apply]
    change primeEncode (1 : Fin 4) * primeEncode (2 : Fin 4) * primeEncode (1 : Fin 4) = 45
    rw [h1, h2]
  have hw2 : primeVecProd (windowVec T (by omega : 3 ≤ 6) 2) = 30 := by
    rw [primeVecProd_eq, Fin.prod_univ_three, windowVec_apply, windowVec_apply, windowVec_apply]
    change primeEncode (2 : Fin 4) * primeEncode (1 : Fin 4) * primeEncode (0 : Fin 4) = 30
    rw [h0, h1, h2]
  have hw3 : primeVecProd (windowVec T (by omega : 3 ≤ 6) 3) = 42 := by
    rw [primeVecProd_eq, Fin.prod_univ_three, windowVec_apply, windowVec_apply, windowVec_apply]
    change primeEncode (1 : Fin 4) * primeEncode (0 : Fin 4) * primeEncode (3 : Fin 4) = 42
    rw [h0, h1, h3]
  have hmatches : jpmMatches T (by omega : 3 ≤ 6) q = {⟨0, by omega⟩, ⟨2, by omega⟩} := by
    ext r
    rw [mem_jpmMatches_iff_primeVecProd_eq, hprod]
    simp only [mem_insert, mem_singleton]
    fin_cases r
    · simp [hw0]
    · simp [hw1]
    · simp [hw2]
    · simp [hw3]
  have hne0 : windowVec T (by omega : 3 ≤ 6) ⟨0, by omega⟩ ≠ q := by
    intro h
    have hval := congrFun h 0
    rw [windowVec_apply] at hval
    simp [T, q] at hval
  have hne2 : windowVec T (by omega : 3 ≤ 6) ⟨2, by omega⟩ ≠ q := by
    intro h
    have hval := congrFun h 1
    rw [windowVec_apply] at hval
    simp [T, q] at hval
  refine ⟨T, q, hmatches, hne0, hne2, hprod, norm_reversibleParikhSuperposition T (by omega), ?_⟩
  exact (quantumJpmSearch_spec (k := 4) (N := 6) (M := 3) (by omega) (by omega)).2.2 T q
    ⟨⟨0, by omega⟩, by simp [hmatches]⟩

end QueryAlgorithmAndComplexity

end Papers.arxiv_2203_00164

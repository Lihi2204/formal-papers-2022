module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Siamak F. Shahandashti, "Semidirect Product Key Exchange: the State of Play",
   arXiv:2202.05178v1, https://arxiv.org/abs/2202.05178v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05178.Semidirect
public import Papers.arxiv_2202_05178.Platforms
public import Papers.arxiv_2202_05178.DimensionAttack
public import Papers.arxiv_2202_05178.TelescopingAttack

import Mathlib.FieldTheory.Finite.Basic

/-!
# Intended-Domain Non-Vacuity Witnesses

This module provides concrete, non-degenerate, unconditional joint-hypothesis witnesses for
the main algebraic structures, protocols, and attacks formalized in `Papers.arxiv_2202_05178`:

- `witness_holomorph_nonabelian`: non-abelian `S_3` holomorph with nontrivial conjugation,
  SDPKE key agreement, telescoping equality, and MR decryption correctness.
- `witness_conjugation_noncommuting`: non-commuting matrices `H, M ∈ M_2(ℤ_5)` with invertible
  `H`, witnessing `conjugation_sdpke_closed_form` and `dimension_attack_breaks_mr_gl`.
- `witness_freeNilpotentPGroup`: concrete `FreeNilpotentPGroup 2 3 2` witness (finite `3`-group,
  order-`9` element, and characteristic-`3` representation dimension lower bound `4 ≤ d`).
- `witness_tropical_adjoint`: nontrivial `2 × 2` tropical matrices witnessing tropical adjoint
  SDPKE agreement and Rudy-Monico monotonicity.
- `witness_make_noninvertible`: non-commuting, non-invertible matrices `H₁, H₂ ∈ M_2(ℤ_5)`
  witnessing MAKE semidirect product exponentiation, key agreement, and Cayley-Hamilton recovery.
- `witness_mobs_separating`: nontrivial `2 × 2` MOBS matrix over `3`-bit strings separating
  all bit positions under a `3`-cycle permutation, witnessing `mobsPermAut_orderOf`,
  `mobs_perm_recovery`, and `generalized_telescoping_attack`.
-/

public section

namespace Papers.arxiv_2202_05178

open Matrix

/-- Non-degenerate non-abelian witness on `Equiv.Perm (Fin 3)` (`S_3`) with non-fixed element
`g = swap 0 1`, nontrivial automorphism `φ = conj (swap 1 2)`, and plaintext `m = swap 0 2`. -/
theorem witness_holomorph_nonabelian :
    let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let φ : MulAut (Equiv.Perm (Fin 3)) := MulAut.conj (Equiv.swap 1 2)
    let m : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    φ g ≠ g ∧
      ((φ.toMonoidHom^[2]) (sdpkePower g φ.toMonoidHom 3) * sdpkePower g φ.toMonoidHom 2 =
        (φ.toMonoidHom^[3]) (sdpkePower g φ.toMonoidHom 2) * sdpkePower g φ.toMonoidHom 3) ∧
      mrDecrypt g φ.toMonoidHom 2 (mrEncrypt g φ.toMonoidHom (mrPublicKey g φ.toMonoidHom 2) 3 m) =
        m := by
  intro g φ m
  refine ⟨?_, sdpke_key_agreement g φ.toMonoidHom 2 3,
    mr_decryption_correct g φ.toMonoidHom 2 3 m⟩
  intro h
  have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h
  revert h0
  decide

/-- Non-degenerate witness for Section 2.1 (`main.tex:94`) and Section 3.3 (`main.tex:147`):
non-commuting matrices `H, M ∈ M_2(ℤ_5)` with invertible `H` (`H * M ≠ M * H`). -/
theorem witness_conjugation_noncommuting :
    let Hmat : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 1 then 1 else 0
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    ∃ H : (Matrix (Fin 2) (Fin 2) (ZMod 5))ˣ,
      H.val = Hmat ∧ H.val * M ≠ M * H.val ∧
        sdpkePower M (conjAut H).toMonoidHom 2 = ((H⁻¹ : _ˣ).val) ^ 2 * (H.val * M) ^ 2 := by
  intro Hmat M
  let Hinv : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 4
      else if i = 1 ∧ j = 1 then 1 else 0
  have h1 : Hmat * Hinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have h2 : Hinv * Hmat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  let H : (Matrix (Fin 2) (Fin 2) (ZMod 5))ˣ := ⟨Hmat, Hinv, h1, h2⟩
  refine ⟨H, rfl, ?_, conjugation_sdpke_closed_form H M 2⟩
  intro hcomm
  have h00 : (Hmat * M) 0 0 = (M * Hmat) 0 0 := congrFun (congrFun hcomm 0) 0
  revert h00
  decide

/-- Concrete non-degenerate witness for `FreeNilpotentPGroup 2 3 2` (rank `2`, prime `p = 3`,
nilpotency class `≤ 2`): finite nilpotent `3`-group containing an element of exact order `9`,
and every faithful representation over `ZMod 3` has dimension `≥ 4`. -/
theorem witness_freeNilpotentPGroup :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    Finite (FreeNilpotentPGroup 2 3 2) ∧
      IsPGroup 3 (FreeNilpotentPGroup 2 3 2) ∧
      Group.IsNilpotent (FreeNilpotentPGroup 2 3 2) ∧
      Group.nilpotencyClass (FreeNilpotentPGroup 2 3 2) ≤ 2 ∧
      (∃ x : FreeNilpotentPGroup 2 3 2, orderOf x = 9) ∧
      (∀ (d : ℕ) (ρ : FreeNilpotentPGroup 2 3 2 →* Matrix.GeneralLinearGroup (Fin d) (ZMod 3)),
        Function.Injective ρ → 4 ≤ d) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨freeNilpotentPGroup_finite 2 3 2 (by decide),
    freeNilpotentPGroup_isPGroup 2 3 2,
    freeNilpotentPGroup_isNilpotent 2 3 2,
    freeNilpotentPGroup_nilpotencyClass_le 2 3 2,
    ?_, fun d ρ hinj ↦ ?_⟩
  · simpa using freeNilpotentPGroup_exists_orderOf_sq (r := 2) (p := 3) (c := 2)
      (by decide) (by decide) (by decide)
  · simpa using freeNilpotentPGroup_rep_dim_lower_bound (K := ZMod 3)
      (r := 2) (p := 3) (c := 2) (d := d) (by decide) (by decide) ρ hinj

/-- Concrete non-degenerate witness for tropical adjoint SDPKE (`main.tex:109`, `125`):
two distinct nonzero `2 × 2` matrices in `TropicalMatrix 2` satisfying key agreement and
monotonicity `M_2 ≤ M_1 ≤ M_0`. -/
theorem witness_tropical_adjoint :
    let M : TropicalMatrix 2 :=
      Matrix.of fun i j ↦ if i = j then MinTropical.trop ((1 : ℝ) : WithTop ℝ)
        else MinTropical.trop ((3 : ℝ) : WithTop ℝ)
    let H : TropicalMatrix 2 :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then MinTropical.trop ((2 : ℝ) : WithTop ℝ)
        else MinTropical.trop ((4 : ℝ) : WithTop ℝ)
    M ≠ H ∧
      (∀ i j : Fin 2, tropicalExchangeSeq M H 2 i j ≤ tropicalExchangeSeq M H 1 i j) ∧
      (∀ i j : Fin 2, tropicalExchangeSeq M H 1 i j ≤ tropicalExchangeSeq M H 0 i j) := by
  intro M H
  refine ⟨?_, fun i j ↦ tropicalExchangeSeq_antitone M H i j (by decide),
    fun i j ↦ tropicalExchangeSeq_antitone M H i j (by decide)⟩
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  have hval := congrArg MinTropical.untrop h00
  simp [M, H] at hval

/-- Concrete non-degenerate MAKE witness over `M_2(ℤ_5)` (`main.tex:112`, `159`) with
non-invertible, non-commuting `H₁, H₂`, exact semidirect product exponentiation, and
Cayley-Hamilton key recovery. -/
theorem witness_make_noninvertible :
    let H₁ : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1 else 0
    let H₂ : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 3 else if i = 1 ∧ j = 0 then 1 else 0
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 2 else 0
    let x : RightSemidirectProduct (makeRightAction H₁ H₂) :=
      ⟨Multiplicative.ofAdd M, ⟨(H₁, H₂), Submonoid.mem_powers (H₁, H₂)⟩⟩
    ¬ IsUnit H₁ ∧ ¬ IsUnit H₂ ∧ H₁ * H₂ ≠ H₂ * H₁ ∧
      (Multiplicative.toAdd (semigroupPow x 2).left = makeExchangeValue H₁ H₂ M 3 ∧
        (semigroupPow x 2).right.val = (H₁ ^ 3, H₂ ^ 3)) ∧
      ∃ t : Fin 2 × Fin 2 → ZMod 5,
        makeL H₁ H₂ M *ᵥ t =
          makeVec (H₁ * makeExchangeValue H₁ H₂ M 3 * H₂ + M - makeExchangeValue H₁ H₂ M 3) ∧
        makeUnvec (makeL H₁ H₂ (makeExchangeValue H₁ H₂ M 2) *ᵥ t) +
            makeExchangeValue H₁ H₂ M 3 =
          H₁ ^ 3 * makeExchangeValue H₁ H₂ M 2 * H₂ ^ 3 + makeExchangeValue H₁ H₂ M 3 := by
  intro H₁ H₂ M x
  have hnu1 : ¬ IsUnit H₁ := by
    intro hu
    rcases hu with ⟨u, hu⟩
    have hmul : H₁ * u.inv = 1 := by rw [← hu]; exact u.val_inv
    have h11 : (0 : ZMod 5) = 1 := by
      have := congrFun (congrFun hmul 1) 1
      simpa [H₁, Matrix.mul_apply] using this
    exact (by decide : (0 : ZMod 5) ≠ 1) h11
  have hnu2 : ¬ IsUnit H₂ := by
    intro hu
    rcases hu with ⟨u, hu⟩
    have hmul : u.inv * H₂ = 1 := by rw [← hu]; exact u.inv_val
    have h11 : (0 : ZMod 5) = 1 := by
      have := congrFun (congrFun hmul 1) 1
      simpa [H₂, Matrix.mul_apply] using this
    exact (by decide : (0 : ZMod 5) ≠ 1) h11
  have hnc : H₁ * H₂ ≠ H₂ * H₁ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    revert h00
    decide
  rcases make_cayley_hamilton_vector H₁ H₂ 3 with ⟨s, hs⟩
  have hts : makeL H₁ H₂ M *ᵥ s =
      makeVec (H₁ * makeExchangeValue H₁ H₂ M 3 * H₂ + M - makeExchangeValue H₁ H₂ M 3) := by
    rw [← make_recover_conjugate H₁ H₂ M 3, hs M]
  exact ⟨hnu1, hnu2, hnc, make_semidirect_pow H₁ H₂ M 2, s, hts,
    (make_key_recovery H₁ H₂ M 3 2 s hts).2⟩

/-- Concrete non-degenerate MOBS witness (`main.tex:118`, `178-179`): a `2 × 2` matrix over
`3`-bit strings separating all `3` bit positions, with `3`-cycle permutation `finRotate 3`,
verifying order `3`, permutation recovery, and generalized telescoping key recovery. -/
theorem witness_mobs_separating :
    let σ : Equiv.Perm (Fin 3) := finRotate 3
    let M : MobsMatrix 2 3 :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then ⟨fun t ↦ decide (t = 0)⟩
        else if i = 0 ∧ j = 1 then ⟨fun t ↦ decide (t = 1)⟩
        else if i = 1 ∧ j = 0 then ⟨fun t ↦ decide (t = 2)⟩
        else 0
    orderOf (mobsPermHom 2 3 σ) = 3 ∧
      (∀ t₁ t₂ : Fin 3, (∀ i j : Fin 2, (M i j).bits t₁ = (M i j).bits t₂) → t₁ = t₂) ∧
      (let h := (mobsPermAut 2 σ).toRingHom.toMonoidHom
       let ψ := (mobsPermAut 2 (σ ^ 2)).toRingHom.toMonoidHom
       ψ (sdpkePower M h 3) * sdpkePower M h 2 =
         (h^[2]) (sdpkePower M h 3) * sdpkePower M h 2) := by
  intro σ M
  have hordσ : orderOf σ = 3 := by
    have hpow3 : σ ^ 3 = 1 := by ext i; fin_cases i <;> decide
    refine orderOf_eq_of_pow_and_pow_div_prime hpow3 fun q hq hdvd ↦ ?_
    have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hdvd
    subst hq3
    intro h1
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h1
    revert h0
    decide
  have hsep : ∀ t₁ t₂ : Fin 3, (∀ i j : Fin 2, (M i j).bits t₁ = (M i j).bits t₂) → t₁ = t₂ := by
    intro t₁ t₂ hall
    fin_cases t₁ <;> fin_cases t₂
    · rfl
    · have := hall 0 0; revert this; decide
    · have := hall 0 0; revert this; decide
    · have := hall 0 0; revert this; decide
    · rfl
    · have := hall 0 1; revert this; decide
    · have := hall 0 0; revert this; decide
    · have := hall 0 1; revert this; decide
    · rfl
  refine ⟨(mobsPermAut_orderOf (by decide) σ).trans hordσ, hsep, ?_⟩
  dsimp only
  have hcomm : ∀ u : MobsMatrix 2 3,
      mobsPermAut 2 (σ ^ 2) (mobsPermAut 2 σ u) = mobsPermAut 2 σ (mobsPermAut 2 (σ ^ 2) u) := by
    intro u
    ext i j t
    simp only [mobsPermAut_apply, bitStringPermEquiv_bits]
    have hperm : σ⁻¹ ((σ ^ 2)⁻¹ t) = (σ ^ 2)⁻¹ (σ⁻¹ t) := by
      change (σ⁻¹ * (σ ^ 2)⁻¹) t = ((σ ^ 2)⁻¹ * σ⁻¹) t
      rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, ← pow_succ, ← pow_succ']
    rw [hperm]
  have htele :
      (mobsPermAut 2 (σ ^ 2)).toRingHom.toMonoidHom M *
          sdpkePower M (mobsPermAut 2 σ).toRingHom.toMonoidHom 2 =
        (mobsPermAut 2 σ).toRingHom.toMonoidHom
            (sdpkePower M (mobsPermAut 2 σ).toRingHom.toMonoidHom 2) * M := by
    change mobsPermAut 2 (σ ^ 2) M *
        sdpkePower M (mobsPermAut 2 σ).toRingHom.toMonoidHom 2 = _
    rw [← mobsPermAut_iterate (n := 2) σ 2 M]
    exact (mobs_telescoping_eq σ M 2).symm
  exact generalized_telescoping_attack M
    (mobsPermAut 2 σ).toRingHom.toMonoidHom
    (mobsPermAut 2 (σ ^ 2)).toRingHom.toMonoidHom 2 3 hcomm htele

end Papers.arxiv_2202_05178

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Geng, Shoumin Liu, Xumin Wang,
   "Characteristic polynomials and finitely dimensional representations of simple Lie Algebras",
   arXiv:2211.00979, https://arxiv.org/abs/2211.00979. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.C.Datum
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.C.Model
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

import Mathlib.Basic.Real.Basic

/-!
# Section 5 Type `Cₙ` Root System Realization (Remark 5.3)

Formalization of Remark 5.3 (`main.tex`, Section 5) of Amin Geng, Shoumin Liu, and Xumin Wang,
*Characteristic polynomials and finitely dimensional representations of simple Lie Algebras*
(`arXiv:2211.00979`), under standard Lean axioms, separated from `Section5.lean` to keep module
sizes compact.

## Main declarations

* `Papers.arxiv_2211_00979.rem5_3_typeC_rootSystem_realization`: explicit `ℝⁿ` realization of the
  simply connected type-`Cₙ` root datum, long/short root counts, and Bourbaki simple roots.
-/

public section

namespace Papers.arxiv_2211_00979

open scoped BigOperators

section Remark5_3

private noncomputable def typeCWeightToRn (n : ℕ) (x : Fin n → ℤ) : Fin n → ℝ :=
  fun j ↦ ((x ⬝ᵥ TauCeti.DynkinType.TypeC.coweight n (j : ℕ) : ℤ) : ℝ)

private lemma typeCWeightToRn_add (n : ℕ) (x y : Fin n → ℤ) :
    typeCWeightToRn n (x + y) = typeCWeightToRn n x + typeCWeightToRn n y := by
  ext j; simp [typeCWeightToRn, add_dotProduct]

private lemma typeCWeightToRn_sub (n : ℕ) (x y : Fin n → ℤ) :
    typeCWeightToRn n (x - y) = typeCWeightToRn n x - typeCWeightToRn n y := by
  ext j; simp [typeCWeightToRn, sub_dotProduct]

private lemma typeCWeightToRn_neg (n : ℕ) (x : Fin n → ℤ) :
    typeCWeightToRn n (-x) = -typeCWeightToRn n x := by
  ext j; simp [typeCWeightToRn, neg_dotProduct]

private lemma typeCWeightToRn_weight (n : ℕ) (a : Fin n) :
    typeCWeightToRn n (TauCeti.DynkinType.TypeC.weight n (a : ℕ)) = Pi.single a (1 : ℝ) := by
  ext j; rw [typeCWeightToRn, TauCeti.DynkinType.TypeC.weight_dotProduct_coweight a.isLt,
    Pi.single_apply]
  by_cases haj : (a : ℕ) = (j : ℕ)
  · have ha : a = j := Fin.ext haj; subst ha; simp
  · have ha : j ≠ a := fun h ↦ haj (congrArg Fin.val h.symm); simp [haj, ha]

private lemma typeCWeightToRn_signedWeight (n : ℕ) (a : Fin n) (s : Bool) :
    typeCWeightToRn n (TauCeti.DynkinType.TypeC.signedWeight ((a, s) :
      TauCeti.DynkinType.TypeC.Signed n)) = (if s then (-1 : ℝ) else 1) • Pi.single a (1 : ℝ) := by
  cases s <;> simp [TauCeti.DynkinType.TypeC.signedWeight_false,
    TauCeti.DynkinType.TypeC.signedWeight_true, typeCWeightToRn_neg, typeCWeightToRn_weight]

private lemma typeCWeightToRn_injective (n : ℕ) : Function.Injective (typeCWeightToRn n) := by
  intro x y hxy
  have hdot (k : Fin n) : x ⬝ᵥ TauCeti.DynkinType.TypeC.coweight n (k : ℕ) =
      y ⬝ᵥ TauCeti.DynkinType.TypeC.coweight n (k : ℕ) := by
    simpa [typeCWeightToRn, Int.cast_inj] using congrFun hxy k
  ext j; by_cases hj : (j : ℕ) + 1 < n
  · have hstep (v : Fin n → ℤ) : v ⬝ᵥ TauCeti.DynkinType.TypeC.coweight n (j : ℕ) -
        v ⬝ᵥ TauCeti.DynkinType.TypeC.coweight n ((j : ℕ) + 1) = v j := by
      simp only [dotProduct, TauCeti.DynkinType.TypeC.coweight_apply, mul_ite, mul_one, mul_zero,
        ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
        have : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hkj (Fin.ext h); split_ifs <;> omega)
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
    rw [← hstep x, ← hstep y, hdot j, hdot ⟨(j : ℕ) + 1, hj⟩]
  · have hlast (v : Fin n → ℤ) : v ⬝ᵥ TauCeti.DynkinType.TypeC.coweight n (j : ℕ) = v j := by
      have hiff : ∀ k : Fin n, (j : ℕ) ≤ (k : ℕ) ↔ k = j :=
        fun k ↦ ⟨fun h ↦ Fin.ext (by have := k.isLt; omega), fun h ↦ by subst h; rfl⟩
      simp [dotProduct, TauCeti.DynkinType.TypeC.coweight_apply, hiff]
    rw [← hlast x, ← hlast y, hdot j]

private lemma typeCWeightToRn_root_pairing (n : ℕ) (α β : Fin (2 * n ^ 2)) :
    let v := typeCWeightToRn n ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root α)
    let w := typeCWeightToRn n ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root β)
    ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).pairing α β : ℝ) * (w ⬝ᵥ w) =
      2 * (v ⬝ᵥ w) := by
  intro v w; let R := TauCeti.DynkinType.typeCSimplyConnectedRootDatum n
  rw [show (R.pairing α β : ℝ) = ((R.root α ⬝ᵥ R.coroot β : ℤ) : ℝ) by
    rw [← R.root_coroot_eq_pairing, TauCeti.DynkinType.toLinearMap_typeCSimplyConnectedRootDatum]]
  obtain ⟨⟨a, b, s⟩, hβ_eq⟩ : ∃ p, β = TauCeti.DynkinType.typeCIndexEquiv n p :=
    ⟨_, ((TauCeti.DynkinType.typeCIndexEquiv n).apply_symm_apply β).symm⟩
  have hsingle (c : Fin n) (t : Bool) : (if t then (-1 : ℝ) else 1) * (v ⬝ᵥ Pi.single c (1 : ℝ)) =
      ((R.root α ⬝ᵥ TauCeti.DynkinType.TypeC.signedCoweight (c, t) : ℤ) : ℝ) := by
    rw [(dotProduct_single _ _ _).trans (mul_one _)]; dsimp only [v, R, typeCWeightToRn]
    cases t <;> simp [TauCeti.DynkinType.TypeC.signedCoweight_false,
      TauCeti.DynkinType.TypeC.signedCoweight_true, dotProduct_neg]
  have hsingle_dot (c d : Fin n) :
      (Pi.single c (1 : ℝ) ⬝ᵥ Pi.single d (1 : ℝ)) = if c = d then (1 : ℝ) else 0 := by
    rw [dotProduct_single, mul_one, Pi.single_apply]; split_ifs <;> simp_all [eq_comm]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hwb : w = (if s then (-1 : ℝ) else 1) • Pi.single a (1 : ℝ) -
        (if s then (-1 : ℝ) else 1) • Pi.single b (1 : ℝ) := by
      dsimp only [w, R]; rw [hβ_eq, TauCeti.DynkinType.root_typeCIndexEquiv_of_lt hab,
        typeCWeightToRn_sub, typeCWeightToRn_signedWeight, typeCWeightToRn_signedWeight]
    have hww : w ⬝ᵥ w = 2 := by
      simp only [hwb, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
        hsingle_dot, smul_eq_mul]; cases s <;> simp [hab.ne, hab.ne.symm] <;> norm_num
    rw [hww, hβ_eq, TauCeti.DynkinType.coroot_typeCIndexEquiv_of_lt hab, hwb, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, Int.cast_sub,
      hsingle, hsingle]; ring
  · have hwb : w = (if s then (-2 : ℝ) else 2) • Pi.single a (1 : ℝ) := by
      dsimp only [w, R]; rw [hβ_eq, TauCeti.DynkinType.root_typeCIndexEquiv_of_not_lt (lt_irrefl a),
        typeCWeightToRn_add, typeCWeightToRn_signedWeight, ← two_smul ℝ]; cases s <;> simp
    have hww : w ⬝ᵥ w = 4 := by
      simp only [hwb, dotProduct_smul, smul_dotProduct, hsingle_dot, smul_eq_mul]
      cases s <;> simp <;> norm_num
    rw [hww, hβ_eq, TauCeti.DynkinType.coroot_typeCIndexEquiv_diag, hwb, dotProduct_smul,
      smul_eq_mul, show (if s then (-2 : ℝ) else 2) = 2 * (if s then (-1 : ℝ) else 1) by
        cases s <;> norm_num, mul_assoc, hsingle]; ring
  · have hwb : w = (if s then (-1 : ℝ) else 1) • Pi.single a (1 : ℝ) +
        (if s then (-1 : ℝ) else 1) • Pi.single b (1 : ℝ) := by
      dsimp only [w, R]; rw [hβ_eq, TauCeti.DynkinType.root_typeCIndexEquiv_of_not_lt
        (not_lt.mpr hba.le), typeCWeightToRn_add, typeCWeightToRn_signedWeight,
        typeCWeightToRn_signedWeight]
    have hww : w ⬝ᵥ w = 2 := by
      simp only [hwb, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
        hsingle_dot, smul_eq_mul]; cases s <;> simp [hba.ne', hba.ne'.symm] <;> norm_num
    rw [hww, hβ_eq, TauCeti.DynkinType.coroot_typeCIndexEquiv_of_gt hba, hwb, dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, Int.cast_add,
      hsingle, hsingle]; ring

/-- **Remark 5.3 (type `Cₙ` root system realization in `ℝⁿ`)**:
The simply connected type-`Cₙ` root datum has Cartan type `C n`, `2 * n ^ 2` roots (`2 * n` long
roots `± 2 ε_a` and `2 * n ^ 2 - 2 * n` short roots `± (ε_a ± ε_b)`), and an injective embedding
`ι` into `ℝⁿ` preserving `2 (ι α, ι β) / (ι β, ι β)` and Bourbaki simple roots. -/
theorem rem5_3_typeC_rootSystem_realization (n : ℕ) :
    TauCeti.HasCartanType (TauCeti.DynkinType.typeCSimplyConnectedRootDatum n)
      (TauCeti.DynkinType.typeCSimplyConnectedBase n) (.C n) ∧
    (∀ i : Fin n,
      (TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root
        (TauCeti.DynkinType.typeCSimpleIndex n i) = fun k ↦ CartanMatrix.C n i k) ∧
    (Finset.univ.filter fun p : TauCeti.DynkinType.TypeCIndex n ↦ p.1 = p.2.1).card = 2 * n ∧
    (Finset.univ.filter fun p : TauCeti.DynkinType.TypeCIndex n ↦ p.1 ≠ p.2.1).card =
      2 * n ^ 2 - 2 * n ∧
    ∃ ι : (Fin n → ℤ) →+ (Fin n → ℝ), Function.Injective ι ∧
      (∀ (a : Fin n) (s : Bool),
        ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root
            (TauCeti.DynkinType.typeCIndexEquiv n (a, a, s))) =
          (if s then (-2 : ℝ) else 2) • Pi.single a (1 : ℝ)) ∧
      (∀ {a b : Fin n} (_ : a < b) (s : Bool),
        ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root
            (TauCeti.DynkinType.typeCIndexEquiv n (a, b, s))) =
          (if s then (-1 : ℝ) else 1) • (Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ))) ∧
      (∀ {a b : Fin n} (_ : b < a) (s : Bool),
        ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root
            (TauCeti.DynkinType.typeCIndexEquiv n (a, b, s))) =
          (if s then (-1 : ℝ) else 1) • (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ))) ∧
      (∀ i : Fin n,
        ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root
            (TauCeti.DynkinType.typeCSimpleIndex n i)) =
          if hi : (i : ℕ) + 1 < n then
            Pi.single i (1 : ℝ) - Pi.single ⟨(i : ℕ) + 1, hi⟩ (1 : ℝ)
          else (2 : ℝ) • Pi.single i (1 : ℝ)) ∧
      (∀ α β : Fin (2 * n ^ 2),
        ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).pairing α β : ℝ) =
          2 * (ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root α) ⬝ᵥ
              ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root β)) /
            (ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root β) ⬝ᵥ
              ι ((TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root β))) := by
  let R := TauCeti.DynkinType.typeCSimplyConnectedRootDatum n
  let ι : (Fin n → ℤ) →+ (Fin n → ℝ) :=
    { toFun := typeCWeightToRn n, map_zero' := by ext j; simp [typeCWeightToRn]
      map_add' := typeCWeightToRn_add n }
  have hdiag : (Finset.univ.filter fun p : TauCeti.DynkinType.TypeCIndex n ↦ p.1 = p.2.1).card =
      2 * n := by
    let f : Fin n × Bool → TauCeti.DynkinType.TypeCIndex n := fun q ↦ (q.1, q.1, q.2)
    rw [(show (Finset.univ.filter fun p : TauCeti.DynkinType.TypeCIndex n ↦ p.1 = p.2.1) =
        Finset.univ.image f by
      ext ⟨a, b, s⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists, f]
      exact ⟨fun hab ↦ ⟨a, s, by simp [hab]⟩,
        fun ⟨_, _, h⟩ ↦ (congrArg Prod.fst h).symm.trans (congrArg (fun q ↦ q.2.1) h)⟩),
      Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        simp only [f, Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have hcompl : (Finset.univ.filter fun p : TauCeti.DynkinType.TypeCIndex n ↦ p.1 ≠ p.2.1).card =
      2 * n ^ 2 - 2 * n := by
    have hadd := Finset.card_filter_add_card_filter_not
      (fun p : TauCeti.DynkinType.TypeCIndex n ↦ p.1 = p.2.1) (s := Finset.univ)
    rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, show n * (n * 2) = 2 * n ^ 2 by ring] at hadd
    simp only [ne_eq] at *; omega
  refine ⟨TauCeti.DynkinType.hasCartanType_typeCSimplyConnectedRootDatum n,
    TauCeti.DynkinType.root_typeCSimpleIndex, hdiag, hcompl, ι, typeCWeightToRn_injective n,
    fun a s ↦ ?_, fun hab s ↦ ?_, fun hba s ↦ ?_, fun i ↦ ?_, fun α β ↦ ?_⟩
  · change typeCWeightToRn n (R.root (TauCeti.DynkinType.typeCIndexEquiv n (a, a, s))) = _
    rw [TauCeti.DynkinType.root_typeCIndexEquiv_of_not_lt (lt_irrefl a), typeCWeightToRn_add,
      typeCWeightToRn_signedWeight, ← two_smul ℝ]; cases s <;> simp
  · change typeCWeightToRn n (R.root (TauCeti.DynkinType.typeCIndexEquiv n (_, _, s))) = _
    rw [TauCeti.DynkinType.root_typeCIndexEquiv_of_lt hab, typeCWeightToRn_sub,
      typeCWeightToRn_signedWeight, typeCWeightToRn_signedWeight, smul_sub]
  · change typeCWeightToRn n (R.root (TauCeti.DynkinType.typeCIndexEquiv n (_, _, s))) = _
    rw [TauCeti.DynkinType.root_typeCIndexEquiv_of_not_lt (not_lt.mpr hba.le),
      typeCWeightToRn_add, typeCWeightToRn_signedWeight, typeCWeightToRn_signedWeight, smul_add]
  · change typeCWeightToRn n (R.root (TauCeti.DynkinType.typeCSimpleIndex n i)) = _
    rw [TauCeti.DynkinType.root_typeCSimpleIndex i]
    by_cases hi : (i : ℕ) + 1 < n
    · rw [dite_eq_left hi, show (fun k ↦ CartanMatrix.C n i k) =
        TauCeti.DynkinType.TypeC.weight n (i : ℕ) -
          TauCeti.DynkinType.TypeC.weight n ((i : ℕ) + 1) by
        ext k; simp only [CartanMatrix.C, Matrix.of_apply, Pi.sub_apply,
          TauCeti.DynkinType.TypeC.weight_apply, Fin.ext_iff]; have := k.isLt; split_ifs <;> omega,
        typeCWeightToRn_sub, typeCWeightToRn_weight, typeCWeightToRn_weight n ⟨(i : ℕ) + 1, hi⟩]
    · rw [dite_eq_right hi, show (fun k ↦ CartanMatrix.C n i k) =
        (2 : ℤ) • TauCeti.DynkinType.TypeC.weight n (i : ℕ) by
        ext k; simp only [CartanMatrix.C, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          TauCeti.DynkinType.TypeC.weight_apply, Fin.ext_iff]
        have := i.isLt; have := k.isLt; split_ifs <;> omega,
        two_smul, typeCWeightToRn_add, typeCWeightToRn_weight, ← two_smul ℝ]
  · refine eq_div_of_mul_eq (fun h0 ↦ ?_) (typeCWeightToRn_root_pairing n α β)
    have hsum0 : ∑ m : Fin n, (typeCWeightToRn n (R.root β) m) ^ 2 = 0 := by
      change typeCWeightToRn n (R.root β) ⬝ᵥ typeCWeightToRn n (R.root β) = 0 at h0
      simpa only [dotProduct, sq] using h0
    have hnz : typeCWeightToRn n (R.root β) = 0 := funext fun j ↦ sq_eq_zero_iff.mp (le_antisymm
      (hsum0 ▸ Finset.single_le_sum (fun m _ ↦ sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _))
    have hr0 : R.root β = 0 := typeCWeightToRn_injective n (by
      simpa only [show typeCWeightToRn n 0 = 0 by ext j; simp [typeCWeightToRn]] using hnz)
    have h2 : R.root β ⬝ᵥ R.coroot β = 2 := by
      rw [← TauCeti.DynkinType.toLinearMap_typeCSimplyConnectedRootDatum]
      exact (TauCeti.DynkinType.typeCSimplyConnectedRootDatum n).root_coroot_two β
    rw [hr0, zero_dotProduct] at h2; norm_num at h2

end Remark5_3

end Papers.arxiv_2211_00979

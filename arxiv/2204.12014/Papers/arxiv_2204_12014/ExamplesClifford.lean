module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Bender, Debraj Chakrabarti,
   "Polarization identities", arXiv:2204.12014, https://arxiv.org/abs/2204.12014, DOI:
   https://doi.org/10.1016/j.laa.2023.02.006. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12014.MainTheorems
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Examples: Real Clifford Algebras

This module formalizes Section 5.3 (Real Clifford algebras `C_{p,q}`, Proposition 5.5) of
Chase Bender and Debraj Chakrabarti, *Polarization identities* (`arXiv:2204.12014`):

- The real Clifford `$*$-algebra` `RealCliffordAlg p q` wrapping
  `CliffordAlgebra (TauCeti.realCliffordForm p q)` with the involution `e_i^* = e_i` (`i < p`)
  and `e_i^* = -e_i` (`p ≤ i`), generator relations (`cliffordGen_sq_of_lt`,
  `cliffordGen_sq_of_le`, `cliffordGen_mul_anticomm`, `star_cliffordGen_of_lt`,
  `star_cliffordGen_of_le`), and ordered products `cliffordBasisProd p q I`.
- The finite unitary subgroup `cliffordUnitSubgroup p q` (`G_{p,q} = {±e_I}`), polarizability
  (`isPolarizable_realCliffordAlg`), second moment (`algebraSecondMoment_realCliffordAlg`),
  denominator bound `≥ 1 / 2` (`one_add_cliffordCoeff_ge_half`), and **Proposition 5.5**
  (`polarizationConst_realCliffordAlg`).

## Main declarations

* `Papers.arxiv_2204_12014.RealCliffordAlg`,
  `Papers.arxiv_2204_12014.cliffordGen`,
  `Papers.arxiv_2204_12014.cliffordBasisProd`,
  `Papers.arxiv_2204_12014.cliffordUnitSubgroup`,
  `Papers.arxiv_2204_12014.isPolarizable_realCliffordAlg`,
  `Papers.arxiv_2204_12014.isPolarizing_cliffordUnitSubgroup`,
  `Papers.arxiv_2204_12014.algebraSecondMoment_realCliffordAlg`,
  `Papers.arxiv_2204_12014.one_add_cliffordCoeff_ge_half`,
  `Papers.arxiv_2204_12014.polarizationConst_realCliffordAlg`

## Source correspondence

* `polarization.tex` (`arXiv:2204.12014`):
  - Subsection 5.3, Proposition 5.5 (lines 1540–1583).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Topology

namespace Papers.arxiv_2204_12014

/-! ### Section 5.3: Real Clifford `$*$-algebras` (`\mathsf{C}_{p,q}`) -/

section CliffordAlgebras

/-- Linear sign-flip isometry on `ℝ^{p+q}` sending `v_i ↦ v_i` for `i < p` and `v_i ↦ -v_i` for
`p ≤ i`, preserving `TauCeti.realCliffordForm p q`. -/
noncomputable def cliffordSignFlip (p q : ℕ) :
    TauCeti.realCliffordForm p q →qᵢ TauCeti.realCliffordForm p q where
  toFun v i := TauCeti.realCliffordWeight p q i * v i
  map_add' u v := funext fun i ↦ mul_add _ _ _
  map_smul' r v := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  map_app' v := by
    simp only [TauCeti.realCliffordForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw := TauCeti.realCliffordWeight_mul_self p q i
    calc TauCeti.realCliffordWeight p q i *
          (TauCeti.realCliffordWeight p q i * v i * (TauCeti.realCliffordWeight p q i * v i))
        = TauCeti.realCliffordWeight p q i *
          ((TauCeti.realCliffordWeight p q i * TauCeti.realCliffordWeight p q i) *
            (v i * v i)) := by ring
      _ = TauCeti.realCliffordWeight p q i * (v i * v i) := by rw [hw, one_mul]

private lemma cliffordSignFlip_comp_self (p q : ℕ) :
    (cliffordSignFlip p q).comp (cliffordSignFlip p q) =
      QuadraticMap.Isometry.id (TauCeti.realCliffordForm p q) := by
  ext v i
  change TauCeti.realCliffordWeight p q i * (TauCeti.realCliffordWeight p q i * v i) = v i
  rw [← mul_assoc, TauCeti.realCliffordWeight_mul_self, one_mul]

private lemma reverse_map_comm {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (f : Q₁ →qᵢ Q₂) (x : CliffordAlgebra Q₁) :
    CliffordAlgebra.reverse (CliffordAlgebra.map f x) =
      CliffordAlgebra.map f (CliffordAlgebra.reverse x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul a b ha hb =>
      rw [map_mul, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse.map_mul, map_mul,
        ha, hb]
  | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, ha, hb]

/-- The real Clifford `$*$-algebra` `\mathsf{C}_{p,q}` of signature `(p, q)` (Section 5.3),
wrapping `CliffordAlgebra (TauCeti.realCliffordForm p q)` with the involution determined by
`e_i^* = e_i` for `i < p` and `e_i^* = -e_i` for `p ≤ i`, and carrying the `ℝ`-module topology. -/
@[ext]
structure RealCliffordAlg (p q : ℕ) where
  /-- Construct an element of `RealCliffordAlg p q` from `CliffordAlgebra`. -/
  ofCliffordAlgebra ::
  /-- The underlying element of `CliffordAlgebra (TauCeti.realCliffordForm p q)`. -/
  val : CliffordAlgebra (TauCeti.realCliffordForm p q)

namespace RealCliffordAlg

section AlgebraicStructure

variable {p q : ℕ}

instance instZero : Zero (RealCliffordAlg p q) := ⟨⟨0⟩⟩
instance instOne : One (RealCliffordAlg p q) := ⟨⟨1⟩⟩
instance instAdd : Add (RealCliffordAlg p q) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (RealCliffordAlg p q) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (RealCliffordAlg p q) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instMul : Mul (RealCliffordAlg p q) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩
instance instSMulNat : SMul ℕ (RealCliffordAlg p q) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instSMulInt : SMul ℤ (RealCliffordAlg p q) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instPowNat : Pow (RealCliffordAlg p q) ℕ := ⟨fun x n ↦ ⟨x.val ^ n⟩⟩
instance instNatCast : NatCast (RealCliffordAlg p q) := ⟨fun n ↦ ⟨n⟩⟩
instance instIntCast : IntCast (RealCliffordAlg p q) := ⟨fun n ↦ ⟨n⟩⟩
instance instSMulReal : SMul ℝ (RealCliffordAlg p q) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

@[simp] theorem val_ofCliffordAlgebra (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    (ofCliffordAlgebra x).val = x := rfl
@[simp] theorem val_zero : (0 : RealCliffordAlg p q).val = 0 := rfl
@[simp] theorem val_one : (1 : RealCliffordAlg p q).val = 1 := rfl
@[simp] theorem val_add (x y : RealCliffordAlg p q) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : RealCliffordAlg p q) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : RealCliffordAlg p q) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_mul (x y : RealCliffordAlg p q) : (x * y).val = x.val * y.val := rfl
@[simp] theorem val_smul (r : ℝ) (x : RealCliffordAlg p q) : (r • x).val = r • x.val := rfl
@[simp] theorem val_pow (x : RealCliffordAlg p q) (n : ℕ) : (x ^ n).val = x.val ^ n := rfl

instance instRing : Ring (RealCliffordAlg p q) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  neg_add_cancel a := by ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  add_comm a b := by ext; exact add_comm _ _
  left_distrib a b c := by ext; exact left_distrib _ _ _
  right_distrib a b c := by ext; exact right_distrib _ _ _
  zero_mul a := by ext; exact zero_mul _
  mul_zero a := by ext; exact mul_zero _
  mul_assoc a b c := by ext; exact mul_assoc _ _ _
  one_mul a := by ext; exact one_mul _
  mul_one a := by ext; exact mul_one _
  npow n a := a ^ n
  npow_zero a := by ext; exact pow_zero _
  npow_succ n a := by ext; exact pow_succ _ _
  natCast_zero := by ext; exact Nat.cast_zero
  natCast_succ n := by ext; exact Nat.cast_succ n
  intCast_ofNat n := by ext; exact Int.cast_natCast n
  intCast_negSucc n := by ext; exact Int.cast_negSucc n

instance instModuleReal : Module ℝ (RealCliffordAlg p q) where
  one_smul a := by ext; exact one_smul ℝ _
  mul_smul r s a := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r a b := by ext; exact smul_add r _ _
  add_smul r s a := by ext; exact add_smul r s _
  zero_smul a := by ext; exact zero_smul ℝ _

instance instAlgebraReal : Algebra ℝ (RealCliffordAlg p q) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) r⟩
      map_one' := by ext; exact map_one _
      map_mul' := fun r s ↦ by ext; exact map_mul _ r s
      map_zero' := by ext; exact map_zero _
      map_add' := fun r s ↦ by ext; exact map_add _ r s }
  commutes' r a := by ext; exact Algebra.commutes r a.val
  smul_def' r a := by ext; exact Algebra.smul_def r a.val

end AlgebraicStructure

/-- Canonical `ℝ`-algebra isomorphism between `RealCliffordAlg p q` and
`CliffordAlgebra (TauCeti.realCliffordForm p q)`. -/
def toCliffordAlgebraEquiv (p q : ℕ) :
    RealCliffordAlg p q ≃ₐ[ℝ] CliffordAlgebra (TauCeti.realCliffordForm p q) where
  toFun := val
  invFun := ofCliffordAlgebra
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

section StarAndTopology

variable {p q : ℕ}

noncomputable instance instStarRing : StarRing (RealCliffordAlg p q) where
  star x := ⟨CliffordAlgebra.reverse (CliffordAlgebra.map (cliffordSignFlip p q) x.val)⟩
  star_involutive x := by
    ext
    change CliffordAlgebra.reverse (CliffordAlgebra.map (cliffordSignFlip p q)
      (CliffordAlgebra.reverse (CliffordAlgebra.map (cliffordSignFlip p q) x.val))) = x.val
    rw [← reverse_map_comm, CliffordAlgebra.reverse_reverse, ← AlgHom.comp_apply,
      CliffordAlgebra.map_comp_map, cliffordSignFlip_comp_self, CliffordAlgebra.map_id,
      AlgHom.id_apply]
  star_mul x y := by
    ext
    change CliffordAlgebra.reverse
      (CliffordAlgebra.map (cliffordSignFlip p q) (x.val * y.val)) = _
    rw [map_mul, CliffordAlgebra.reverse.map_mul]
    rfl
  star_add x y := by
    ext
    change CliffordAlgebra.reverse
      (CliffordAlgebra.map (cliffordSignFlip p q) (x.val + y.val)) = _
    rw [map_add, map_add]
    rfl

instance instStarModuleReal : StarModule ℝ (RealCliffordAlg p q) where
  star_smul r x := by
    ext
    rw [star_trivial r]
    change CliffordAlgebra.reverse (CliffordAlgebra.map (cliffordSignFlip p q) (r • x.val)) =
      r • CliffordAlgebra.reverse (CliffordAlgebra.map (cliffordSignFlip p q) x.val)
    rw [map_smul, map_smul]

instance instTopologicalSpace : TopologicalSpace (RealCliffordAlg p q) :=
  moduleTopology ℝ (RealCliffordAlg p q)

instance instIsModuleTopology : IsModuleTopology ℝ (RealCliffordAlg p q) :=
  ⟨rfl⟩

noncomputable instance instFiniteDimensional : FiniteDimensional ℝ (RealCliffordAlg p q) := by
  have hpos : 0 < Module.finrank ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) := by
    rw [TauCeti.finrank_cliffordAlgebra_realCliffordForm]
    positivity
  have _ : FiniteDimensional ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) :=
    Module.finite_of_finrank_pos hpos
  exact Module.Finite.equiv (toCliffordAlgebraEquiv p q).symm.toLinearEquiv

end StarAndTopology

end RealCliffordAlg

/-- Dimension `\dim_\mathbb{R} \mathsf{C}_{p,q} = 2^{p+q}` (Section 5.3, line 1540). -/
theorem finrank_realCliffordAlg (p q : ℕ) :
    Module.finrank ℝ (RealCliffordAlg p q) = 2 ^ (p + q) := by
  rw [(RealCliffordAlg.toCliffordAlgebraEquiv p q).toLinearEquiv.finrank_eq,
    TauCeti.finrank_cliffordAlgebra_realCliffordForm]

/-- The `i`-th canonical Clifford generator `e_i ∈ \mathsf{C}_{p,q}` (`i : Fin (p + q)`). -/
noncomputable def cliffordGen (p q : ℕ) (i : Fin (p + q)) : RealCliffordAlg p q :=
  ⟨CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (Pi.single i 1)⟩

/-- Generator squaring relation `e_i^2 = w_i • 1` (`+1` for `i < p`, `-1` for `p ≤ i`). -/
theorem cliffordGen_sq (p q : ℕ) (i : Fin (p + q)) :
    cliffordGen p q i ^ 2 = TauCeti.realCliffordWeight p q i • (1 : RealCliffordAlg p q) := by
  ext
  change (CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (Pi.single i 1)) ^ 2 =
    TauCeti.realCliffordWeight p q i • (1 : CliffordAlgebra (TauCeti.realCliffordForm p q))
  rw [sq, CliffordAlgebra.ι_sq_scalar, TauCeti.realCliffordForm_apply_single, one_pow, mul_one,
    Algebra.algebraMap_eq_smul_one]

/-- Generator relation `e_i^2 = 1` for `i < p` (Section 5.3, line 1542). -/
theorem cliffordGen_sq_of_lt {p q : ℕ} {i : Fin (p + q)} (hi : (i : ℕ) < p) :
    cliffordGen p q i ^ 2 = 1 := by
  rw [cliffordGen_sq, TauCeti.realCliffordWeight_of_lt hi, one_smul]

/-- Generator relation `e_j^2 = -1` for `p ≤ j` (Section 5.3, line 1543). -/
theorem cliffordGen_sq_of_le {p q : ℕ} {i : Fin (p + q)} (hi : p ≤ (i : ℕ)) :
    cliffordGen p q i ^ 2 = -1 := by
  rw [cliffordGen_sq, TauCeti.realCliffordWeight_of_le hi, neg_one_smul]

/-- Generator anticommutation `e_i e_j = -e_j e_i` for `i ≠ j` (Section 5.3, line 1544). -/
theorem cliffordGen_mul_anticomm {p q : ℕ} {i j : Fin (p + q)} (hij : i ≠ j) :
    cliffordGen p q i * cliffordGen p q j = -(cliffordGen p q j * cliffordGen p q i) := by
  have hsum :
      cliffordGen p q i * cliffordGen p q j + cliffordGen p q j * cliffordGen p q i = 0 := by
    ext
    change CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (Pi.single i 1) *
        CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (Pi.single j 1) +
        CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (Pi.single j 1) *
        CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (Pi.single i 1) = 0
    rw [CliffordAlgebra.ι_mul_ι_add_swap,
      (TauCeti.isOrtho_realCliffordForm_single hij 1 1).polar_eq_zero, map_zero]
  exact eq_neg_of_add_eq_zero_left hsum

/-- Involution on generators: `e_i^* = w_i • e_i`. -/
theorem star_cliffordGen (p q : ℕ) (i : Fin (p + q)) :
    star (cliffordGen p q i) = TauCeti.realCliffordWeight p q i • cliffordGen p q i := by
  ext
  change CliffordAlgebra.reverse (CliffordAlgebra.map (cliffordSignFlip p q)
      (CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (Pi.single i 1))) =
    TauCeti.realCliffordWeight p q i •
      CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (Pi.single i 1)
  rw [CliffordAlgebra.map_apply_ι, CliffordAlgebra.reverse_ι]
  have hflip : cliffordSignFlip p q (Pi.single i (1 : ℝ)) =
      TauCeti.realCliffordWeight p q i • Pi.single i (1 : ℝ) := by
    funext j
    change TauCeti.realCliffordWeight p q j * (Pi.single i (1 : ℝ) : Fin (p + q) → ℝ) j =
      TauCeti.realCliffordWeight p q i * (Pi.single i (1 : ℝ) : Fin (p + q) → ℝ) j
    by_cases hji : j = i
    · subst hji; rfl
    · simp [Pi.single_eq_of_ne hji]
  rw [hflip, map_smul]

/-- Involution on positive generators: `e_i^* = e_i` for `i < p` (Section 5.3, line 1546). -/
theorem star_cliffordGen_of_lt {p q : ℕ} {i : Fin (p + q)} (hi : (i : ℕ) < p) :
    star (cliffordGen p q i) = cliffordGen p q i := by
  rw [star_cliffordGen, TauCeti.realCliffordWeight_of_lt hi, one_smul]

/-- Involution on negative generators: `e_i^* = -e_i` for `p ≤ i` (Section 5.3, line 1546). -/
theorem star_cliffordGen_of_le {p q : ℕ} {i : Fin (p + q)} (hi : p ≤ (i : ℕ)) :
    star (cliffordGen p q i) = -cliffordGen p q i := by
  rw [star_cliffordGen, TauCeti.realCliffordWeight_of_le hi, neg_one_smul]

/-- Every canonical generator `e_i` is unitary in `RealCliffordAlg p q`. -/
theorem cliffordGen_mem_unitary (p q : ℕ) (i : Fin (p + q)) :
    cliffordGen p q i ∈ unitary (RealCliffordAlg p q) := by
  rw [Unitary.mem_iff, star_cliffordGen, smul_mul_assoc, mul_smul_comm, ← sq, cliffordGen_sq,
    smul_smul, TauCeti.realCliffordWeight_mul_self, one_smul]
  exact ⟨rfl, rfl⟩

/-- Ordered product `e_I = e_{i_1} e_{i_2} \cdots e_{i_r}` for `I = {i_1 < ... < i_r} ⊆ Fin (p + q)`
(Section 5.3, line 1548). -/
noncomputable def cliffordBasisProd (p q : ℕ) (I : Finset (Fin (p + q))) : RealCliffordAlg p q :=
  ((I.sort (· ≤ ·)).map (cliffordGen p q)).prod

private noncomputable def cliffordListProd (p q : ℕ) (l : List (Fin (p + q))) :
    RealCliffordAlg p q :=
  (l.map (cliffordGen p q)).prod

private lemma cliffordListProd_mem_unitary (p q : ℕ) (l : List (Fin (p + q))) :
    cliffordListProd p q l ∈ unitary (RealCliffordAlg p q) := by
  induction l with
  | nil => exact Submonoid.one_mem _
  | cons a t ih =>
      simpa [cliffordListProd] using Submonoid.mul_mem _ (cliffordGen_mem_unitary p q a) ih

/-- Every ordered basis product `e_I` is unitary in `RealCliffordAlg p q`. -/
theorem cliffordBasisProd_mem_unitary (p q : ℕ) (I : Finset (Fin (p + q))) :
    cliffordBasisProd p q I ∈ unitary (RealCliffordAlg p q) :=
  cliffordListProd_mem_unitary p q (I.sort (· ≤ ·))

private lemma cliffordGen_mul_listProd_comm {p q : ℕ} (a : Fin (p + q)) (l : List (Fin (p + q)))
    (ha : a ∉ l) :
    cliffordGen p q a * cliffordListProd p q l =
      ((-1 : ℝ) ^ l.length) • (cliffordListProd p q l * cliffordGen p q a) := by
  induction l with
  | nil => simp [cliffordListProd]
  | cons b t ih =>
      have hab : a ≠ b := fun h ↦ ha (h ▸ List.mem_cons_self)
      have hat : a ∉ t := fun h ↦ ha (List.mem_cons_of_mem b h)
      simp only [cliffordListProd, List.map_cons, List.prod_cons, List.length_cons]
      calc cliffordGen p q a * (cliffordGen p q b * cliffordListProd p q t)
          = (cliffordGen p q a * cliffordGen p q b) * cliffordListProd p q t :=
              (mul_assoc _ _ _).symm
        _ = (-(cliffordGen p q b * cliffordGen p q a)) * cliffordListProd p q t := by
              rw [cliffordGen_mul_anticomm hab]
        _ = -(cliffordGen p q b * (cliffordGen p q a * cliffordListProd p q t)) := by
              rw [neg_mul, mul_assoc]
        _ = -(cliffordGen p q b * (((-1 : ℝ) ^ t.length) •
              (cliffordListProd p q t * cliffordGen p q a))) := by
              rw [ih hat]
        _ = ((-1 : ℝ) ^ (t.length + 1)) •
              (cliffordGen p q b * cliffordListProd p q t * cliffordGen p q a) := by
              rw [mul_smul_comm, ← neg_one_smul ℝ, smul_smul, pow_succ', mul_assoc]

private lemma cliffordListProd_sq {p q : ℕ} (l : List (Fin (p + q))) (hnd : l.Nodup) :
    cliffordListProd p q l ^ 2 =
      ((-1 : ℝ) ^ (l.length * (l.length + 1) / 2 +
        (l.countP fun i ↦ decide (i.val < p)))) • (1 : RealCliffordAlg p q) := by
  induction l with
  | nil => simp [cliffordListProd]
  | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hat, ht⟩
      have hcomm := cliffordGen_mul_listProd_comm a t hat
      have hsq : cliffordListProd p q (a :: t) ^ 2 =
          ((-1 : ℝ) ^ t.length) • (cliffordGen p q a ^ 2 * cliffordListProd p q t ^ 2) := by
        simp only [cliffordListProd, List.map_cons, List.prod_cons, sq]
        calc cliffordGen p q a * cliffordListProd p q t *
              (cliffordGen p q a * cliffordListProd p q t)
            = cliffordGen p q a * (cliffordListProd p q t * cliffordGen p q a) *
                cliffordListProd p q t := by simp only [mul_assoc]
          _ = cliffordGen p q a *
                (((-1 : ℝ) ^ t.length) • (cliffordGen p q a * cliffordListProd p q t)) *
                cliffordListProd p q t := by
                have hinv : cliffordListProd p q t * cliffordGen p q a =
                    ((-1 : ℝ) ^ t.length) • (cliffordGen p q a * cliffordListProd p q t) := by
                  rw [hcomm, smul_smul, ← mul_pow]
                  norm_num
                rw [hinv]
          _ = ((-1 : ℝ) ^ t.length) •
                (cliffordGen p q a * cliffordGen p q a *
                  (cliffordListProd p q t * cliffordListProd p q t)) := by
                simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      rw [hsq, ih ht, cliffordGen_sq, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, smul_smul]
      congr 1
      have htri : (t.length + 1) * (t.length + 1 + 1) / 2 =
          t.length * (t.length + 1) / 2 + (t.length + 1) := by
        have h1 : (t.length + 1) * (t.length + 1 + 1) =
            t.length * (t.length + 1) + 2 * (t.length + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      simp only [List.length_cons, List.countP_cons, htri]
      by_cases ha : a.val < p
      · rw [TauCeti.realCliffordWeight_of_lt ha, decide_eq_true ha]
        simp only [ite_true, mul_one]
        rw [show t.length * (t.length + 1) / 2 + (t.length + 1) +
            ((t.countP fun i ↦ decide (i.val < p)) + 1) =
            (t.length + (t.length * (t.length + 1) / 2 +
              (t.countP fun i ↦ decide (i.val < p)))) + 2 by omega]
        simp only [pow_add]
        norm_num
      · have hle : p ≤ a.val := Nat.le_of_not_lt ha
        rw [TauCeti.realCliffordWeight_of_le hle, decide_eq_false ha]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [show t.length * (t.length + 1) / 2 + (t.length + 1) +
            (t.countP fun i ↦ decide (i.val < p)) =
            (t.length + 1) + (t.length * (t.length + 1) / 2 +
              (t.countP fun i ↦ decide (i.val < p))) by omega]
        simp only [pow_add, pow_succ]

/-- **Section 5.3 (lines 1559–1564)**: for every `I ⊆ Fin (p + q)`,
`e_I^2 = (-1)^(k(k+1)/2 + ℓ) • 1` where `k = |I|` and `ℓ = |I ∩ {i < p}|`. -/
theorem cliffordBasisProd_sq (p q : ℕ) (I : Finset (Fin (p + q))) :
    cliffordBasisProd p q I ^ 2 =
      ((-1 : ℝ) ^ (I.card * (I.card + 1) / 2 + (I.filter fun i ↦ i.val < p).card)) •
        (1 : RealCliffordAlg p q) := by
  unfold cliffordBasisProd
  change cliffordListProd p q (I.sort (· ≤ ·)) ^ 2 = _
  rw [cliffordListProd_sq (I.sort (· ≤ ·)) (I.sort_nodup (· ≤ ·)), I.length_sort]
  have hcount : (I.sort (· ≤ ·)).countP (fun i ↦ decide (i.val < p)) =
      (I.filter fun i ↦ i.val < p).card := by
    rw [List.countP_eq_length_filter]
    have hnodup : ((I.sort (· ≤ ·)).filter fun i ↦ decide (i.val < p)).Nodup :=
      (I.sort_nodup (· ≤ ·)).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i
    simp
  rw [hcount]

private lemma cliffordGen_mul_listProd_sorted {p q : ℕ} (a : Fin (p + q))
    (l : List (Fin (p + q))) (hsort : l.Pairwise (· < ·)) :
    ∃ (ε : ℤˣ) (l' : List (Fin (p + q))),
      l'.Pairwise (· < ·) ∧ (∀ x ∈ l', x = a ∨ x ∈ l) ∧
        cliffordGen p q a * cliffordListProd p q l = (ε : ℝ) • cliffordListProd p q l' := by
  induction l with
  | nil =>
      refine ⟨1, [a], List.pairwise_singleton _ _, fun x hx ↦ Or.inl (List.mem_singleton.mp hx), ?_⟩
      simp [cliffordListProd]
  | cons b t ih =>
      rw [List.pairwise_cons] at hsort
      rcases hsort with ⟨hbt, ht⟩
      rcases lt_trichotomy a b with hab | rfl | hba
      · refine ⟨1, a :: b :: t, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
          List.pairwise_cons.mpr ⟨hbt, ht⟩⟩, fun x hx ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hxt
          · exact hab
          · exact lt_trans hab (hbt x hxt)
        · rcases List.mem_cons.mp hx with rfl | hxt
          · exact Or.inl rfl
          · exact Or.inr hxt
        · simp [cliffordListProd]
      · refine ⟨if (a : ℕ) < p then 1 else -1, t, ht,
          fun x hx ↦ Or.inr (List.mem_cons_of_mem a hx), ?_⟩
        simp only [cliffordListProd, List.map_cons, List.prod_cons, ← mul_assoc, ← sq,
          cliffordGen_sq, smul_mul_assoc, one_mul]
        by_cases ha : (a : ℕ) < p
        · simp [ha]
        · simp [ha, TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt ha)]
      · obtain ⟨ε, t', ht'_sort, ht'_sub, heq⟩ := ih ht
        refine ⟨-ε, b :: t', List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ht'_sort⟩, fun x hx ↦ ?_, ?_⟩
        · rcases ht'_sub x hx with rfl | hxt
          · exact hba
          · exact hbt x hxt
        · rcases List.mem_cons.mp hx with rfl | hxt'
          · exact Or.inr List.mem_cons_self
          · rcases ht'_sub x hxt' with rfl | hxt
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem b hxt)
        · simp only [cliffordListProd, List.map_cons, List.prod_cons]
          calc cliffordGen p q a * (cliffordGen p q b * cliffordListProd p q t)
              = (cliffordGen p q a * cliffordGen p q b) * cliffordListProd p q t :=
                  (mul_assoc _ _ _).symm
            _ = (-(cliffordGen p q b * cliffordGen p q a)) * cliffordListProd p q t := by
                  rw [cliffordGen_mul_anticomm (ne_of_gt hba)]
            _ = -(cliffordGen p q b * (cliffordGen p q a * cliffordListProd p q t)) := by
                  rw [neg_mul, mul_assoc]
            _ = -(cliffordGen p q b * ((ε : ℝ) • cliffordListProd p q t')) := by rw [heq]
            _ = (((-ε : ℤˣ) : ℤ) : ℝ) • (cliffordGen p q b * cliffordListProd p q t') := by
                  rw [mul_smul_comm, ← neg_smul]
                  simp

private lemma sort_eq_of_pairwise_lt {p q : ℕ} (l : List (Fin (p + q)))
    (hsort : l.Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l := by
  have hle : l.Pairwise (· ≤ ·) := hsort.imp le_of_lt
  have hnd : l.Nodup := hsort.imp ne_of_lt
  have hperm : (l.toFinset.sort (· ≤ ·)).Perm l :=
    (List.perm_ext_iff_of_nodup (l.toFinset.sort_nodup (· ≤ ·)) hnd).mpr fun x ↦ by
      simp [Finset.mem_sort]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
    (l.toFinset.pairwise_sort (· ≤ ·)) hle

private lemma cliffordGen_mul_basisProd {p q : ℕ} (a : Fin (p + q)) (I : Finset (Fin (p + q))) :
    ∃ (ε : ℤˣ) (J : Finset (Fin (p + q))),
      cliffordGen p q a * cliffordBasisProd p q I = (ε : ℝ) • cliffordBasisProd p q J := by
  have hsort : (I.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((I.pairwise_sort (· ≤ ·)).and (I.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  obtain ⟨ε, l', hl'_sort, _, heq⟩ := cliffordGen_mul_listProd_sorted a (I.sort (· ≤ ·)) hsort
  refine ⟨ε, l'.toFinset, ?_⟩
  unfold cliffordBasisProd
  rw [sort_eq_of_pairwise_lt l' hl'_sort]
  exact heq

private lemma cliffordBasisProd_mul_basisProd {p q : ℕ} (I J : Finset (Fin (p + q))) :
    ∃ (ε : ℤˣ) (K : Finset (Fin (p + q))),
      cliffordBasisProd p q I * cliffordBasisProd p q J = (ε : ℝ) • cliffordBasisProd p q K := by
  have hlist : ∀ (l : List (Fin (p + q))) (J : Finset (Fin (p + q))),
      ∃ (ε : ℤˣ) (K : Finset (Fin (p + q))),
        cliffordListProd p q l * cliffordBasisProd p q J = (ε : ℝ) • cliffordBasisProd p q K := by
    intro l
    induction l with
    | nil =>
        intro J
        exact ⟨1, J, by simp [cliffordListProd]⟩
    | cons a t ih =>
        intro J
        obtain ⟨ε₁, K₁, h1⟩ := ih J
        obtain ⟨ε₂, K₂, h2⟩ := cliffordGen_mul_basisProd a K₁
        refine ⟨ε₁ * ε₂, K₂, ?_⟩
        change cliffordGen p q a * cliffordListProd p q t * cliffordBasisProd p q J = _
        rw [mul_assoc, h1, mul_smul_comm, h2, smul_smul]
        simp
  exact hlist (I.sort (· ≤ ·)) J

private lemma star_cliffordBasisProd_exists {p q : ℕ} (I : Finset (Fin (p + q))) :
    ∃ ε : ℤˣ, star (cliffordBasisProd p q I) = (ε : ℝ) • cliffordBasisProd p q I := by
  let k := I.card * (I.card + 1) / 2 + (I.filter fun i ↦ i.val < p).card
  let ε : ℤˣ := (-1 : ℤˣ) ^ k
  have hsq : cliffordBasisProd p q I ^ 2 = (ε : ℝ) • (1 : RealCliffordAlg p q) := by
    rw [cliffordBasisProd_sq]
    congr 1
    simp [ε, k]
  refine ⟨ε, ?_⟩
  have hmul : cliffordBasisProd p q I * ((ε : ℝ) • cliffordBasisProd p q I) = 1 := by
    rw [mul_smul_comm, ← sq, hsq, smul_smul]
    have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or ε with h | h <;> simp [h]
    rw [hε, one_smul]
  calc star (cliffordBasisProd p q I)
      = star (cliffordBasisProd p q I) * 1 := (mul_one _).symm
    _ = star (cliffordBasisProd p q I) *
          (cliffordBasisProd p q I * ((ε : ℝ) • cliffordBasisProd p q I)) := by rw [hmul]
    _ = (star (cliffordBasisProd p q I) * cliffordBasisProd p q I) *
          ((ε : ℝ) • cliffordBasisProd p q I) := (mul_assoc _ _ _).symm
    _ = (ε : ℝ) • cliffordBasisProd p q I := by
          rw [(Unitary.mem_iff.mp (cliffordBasisProd_mem_unitary p q I)).1, one_mul]

/-- The finite unitary subgroup `G_{p,q} = {±e_I : I ⊆ Fin (p + q)}` of
`unitary (RealCliffordAlg p q)` (Section 5.3, line 1551). -/
noncomputable def cliffordUnitSubgroup (p q : ℕ) : Subgroup (unitary (RealCliffordAlg p q)) where
  carrier := {u | ∃ (ε : ℤˣ) (I : Finset (Fin (p + q))),
    (u : RealCliffordAlg p q) = (ε : ℝ) • cliffordBasisProd p q I}
  one_mem' := ⟨1, ∅, by simp [cliffordBasisProd]⟩
  mul_mem' {u v} hu hv := by
    rcases hu with ⟨ε₁, I, hI⟩
    rcases hv with ⟨ε₂, J, hJ⟩
    obtain ⟨ε₃, K, hK⟩ := cliffordBasisProd_mul_basisProd I J
    refine ⟨ε₁ * ε₂ * ε₃, K, ?_⟩
    change (u : RealCliffordAlg p q) * (v : RealCliffordAlg p q) = _
    rw [hI, hJ, smul_mul_assoc, mul_smul_comm, hK, smul_smul, smul_smul]
    congr 1
    simp [mul_assoc]
  inv_mem' {u} hu := by
    rcases hu with ⟨ε₁, I, hI⟩
    obtain ⟨ε₂, hstar⟩ := star_cliffordBasisProd_exists I
    refine ⟨ε₁ * ε₂, I, ?_⟩
    have hinv : ((u⁻¹ : unitary (RealCliffordAlg p q)) : RealCliffordAlg p q) =
        star (u : RealCliffordAlg p q) := by
      rw [← Unitary.star_eq_inv, Unitary.coe_star]
    rw [hinv, hI, star_smul, star_trivial, hstar, smul_smul]
    congr 1
    simp

theorem mem_cliffordUnitSubgroup_iff {p q : ℕ} {u : unitary (RealCliffordAlg p q)} :
    u ∈ cliffordUnitSubgroup p q ↔
      ∃ (ε : ℤˣ) (I : Finset (Fin (p + q))),
        (u : RealCliffordAlg p q) = (ε : ℝ) • cliffordBasisProd p q I :=
  Iff.rfl

private lemma span_cliffordBasisProd_eq_top (p q : ℕ) :
    Submodule.span ℝ (Set.range (cliffordBasisProd p q)) = ⊤ := by
  let S : Subalgebra ℝ (RealCliffordAlg p q) :=
    { carrier := Submodule.span ℝ (Set.range (cliffordBasisProd p q))
      one_mem' := Submodule.subset_span ⟨∅, by simp [cliffordBasisProd]⟩
      mul_mem' := fun {x y} hx hy ↦ by
        refine Submodule.span_induction (p := fun x _ ↦ x * y ∈
            Submodule.span ℝ (Set.range (cliffordBasisProd p q))) ?_
          (by simp) (fun a b _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
          (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hx
        rintro _ ⟨I, rfl⟩
        refine Submodule.span_induction (p := fun y _ ↦ cliffordBasisProd p q I * y ∈
            Submodule.span ℝ (Set.range (cliffordBasisProd p q))) ?_
          (by simp) (fun a b _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
          (fun r a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha) hy
        rintro _ ⟨J, rfl⟩
        obtain ⟨ε, K, hK⟩ := cliffordBasisProd_mul_basisProd I J
        rw [hK]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨K, rfl⟩)
      zero_mem' := Submodule.zero_mem _
      add_mem' := Submodule.add_mem _
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨∅, by simp [cliffordBasisProd]⟩) }
  rw [eq_top_iff]
  suffices hmem : ∀ x : RealCliffordAlg p q, x ∈ S from fun x _ ↦ hmem x
  intro x
  induction h : x.val using CliffordAlgebra.induction generalizing x with
  | algebraMap r =>
      have hx : x = algebraMap ℝ (RealCliffordAlg p q) r := by ext; exact h
      rw [hx]; exact S.algebraMap_mem r
  | ι v =>
      have hv : v = ∑ i : Fin (p + q), v i • Pi.single i (1 : ℝ) := by
        funext j; simp [Pi.single_apply]
      have hx : x = ∑ i : Fin (p + q), v i • cliffordGen p q i := by
        ext
        conv_lhs => rw [h, hv, map_sum]
        simp only [map_smul]
        change _ = (RealCliffordAlg.toCliffordAlgebraEquiv p q)
          (∑ i : Fin (p + q), v i • cliffordGen p q i)
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ rfl
      rw [hx]
      refine S.sum_mem fun i _ ↦ S.smul_mem ?_ (v i)
      have hi : cliffordGen p q i = cliffordBasisProd p q {i} := by
        simp [cliffordBasisProd]
      rw [hi]
      exact Submodule.subset_span ⟨{i}, rfl⟩
  | mul a b ha hb =>
      have hx : x = (⟨a⟩ : RealCliffordAlg p q) * ⟨b⟩ := by ext; exact h
      rw [hx]
      exact S.mul_mem (ha ⟨a⟩ rfl) (hb ⟨b⟩ rfl)
  | add a b ha hb =>
      have hx : x = (⟨a⟩ : RealCliffordAlg p q) + ⟨b⟩ := by ext; exact h
      rw [hx]
      exact S.add_mem (ha ⟨a⟩ rfl) (hb ⟨b⟩ rfl)

private lemma linearIndependent_cliffordBasisProd (p q : ℕ) :
    LinearIndependent ℝ (cliffordBasisProd p q) := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank
    (le_of_eq (span_cliffordBasisProd_eq_top p q).symm) ?_
  rw [finrank_realCliffordAlg, Fintype.card_finset, Fintype.card_fin]

private noncomputable def cliffordUnitEquiv (p q : ℕ) :
    ℤˣ × Finset (Fin (p + q)) ≃ cliffordUnitSubgroup p q :=
  Equiv.ofBijective
    (fun s ↦ ⟨⟨(s.1 : ℝ) • cliffordBasisProd p q s.2, Unitary.mem_iff.mpr
      ⟨by
        rw [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
          (Unitary.mem_iff.mp (cliffordBasisProd_mem_unitary p q s.2)).1]
        have hsq : ((s.1 : ℤ) : ℝ) * ((s.1 : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or s.1 with h | h <;> simp [h]
        rw [hsq, one_smul],
       by
        rw [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
          (Unitary.mem_iff.mp (cliffordBasisProd_mem_unitary p q s.2)).2]
        have hsq : ((s.1 : ℤ) : ℝ) * ((s.1 : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or s.1 with h | h <;> simp [h]
        rw [hsq, one_smul]⟩⟩, ⟨s.1, s.2, rfl⟩⟩)
    ⟨by
      intro ⟨ε₁, I⟩ ⟨ε₂, J⟩ heq
      have hval : (ε₁ : ℝ) • cliffordBasisProd p q I = (ε₂ : ℝ) • cliffordBasisProd p q J :=
        congrArg (fun u : cliffordUnitSubgroup p q ↦ (u.1 : RealCliffordAlg p q)) heq
      have hli := linearIndependent_cliffordBasisProd p q
      have hIJ : I = J := by
        by_contra hne
        have hcomb : ((ε₁ : ℤ) : ℝ) • cliffordBasisProd p q I +
            (-((ε₂ : ℤ) : ℝ)) • cliffordBasisProd p q J = 0 := by
          rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero]
          exact hval
        have h0 := Fintype.linearIndependent_iff.mp hli
          (fun K ↦ if K = I then ((ε₁ : ℤ) : ℝ) else if K = J then -((ε₂ : ℤ) : ℝ) else 0)
          (by
            rw [Finset.sum_eq_add I J hne (fun K _ ⟨hKI, hKJ⟩ ↦ by simp [hKI, hKJ])
              (fun h ↦ absurd (Finset.mem_univ I) h) (fun h ↦ absurd (Finset.mem_univ J) h)]
            simpa [Ne.symm hne, neg_smul] using hcomb) I
        simp at h0
      subst hIJ
      have hε : ((ε₁ : ℤ) : ℝ) = ((ε₂ : ℤ) : ℝ) := by
        have hsub : (((ε₁ : ℤ) : ℝ) - ((ε₂ : ℤ) : ℝ)) • cliffordBasisProd p q I = 0 := by
          rw [sub_smul, sub_eq_zero]; exact hval
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hli.ne_zero I))
      have hεz : ε₁ = ε₂ := Units.ext (by exact_mod_cast hε)
      exact Prod.ext hεz rfl,
     by
      rintro ⟨u, ε, I, hu⟩
      exact ⟨(ε, I), Subtype.ext (Subtype.ext hu.symm)⟩⟩

private lemma generatesStarAlgebra_cliffordUnitSubgroup (p q : ℕ) :
    GeneratesStarAlgebra (cliffordUnitSubgroup p q) := by
  rw [generatesStarAlgebra_iff_span_eq_top, eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span ℝ (Set.range (cliffordBasisProd p q)) := by
    rw [span_cliffordBasisProd_eq_top]; trivial
  refine Submodule.span_mono ?_ hx
  rintro _ ⟨I, rfl⟩
  exact ⟨(cliffordUnitEquiv p q (1, I)).1, (cliffordUnitEquiv p q (1, I)).2, by
    change ((1 : ℤˣ) : ℝ) • cliffordBasisProd p q I = cliffordBasisProd p q I
    simp⟩

/-- **Section 5.3 (line 1552)**: for all `p, q : ℕ`, the real Clifford `$*$-algebra`
`RealCliffordAlg p q` is polarizable. -/
theorem isPolarizable_realCliffordAlg (p q : ℕ) : IsPolarizable (RealCliffordAlg p q) := by
  have _ : Finite (cliffordUnitSubgroup p q) := Finite.of_equiv _ (cliffordUnitEquiv p q)
  exact isPolarizable_of_generatesStarAlgebra (cliffordUnitSubgroup p q)
    (generatesStarAlgebra_cliffordUnitSubgroup p q)

/-- The finite unitary subgroup `cliffordUnitSubgroup p q` (`G_{p,q}`) is polarizing in
`RealCliffordAlg p q`. -/
theorem isPolarizing_cliffordUnitSubgroup (p q : ℕ) :
    IsPolarizing (cliffordUnitSubgroup p q) := by
  have _ : Finite (cliffordUnitSubgroup p q) := Finite.of_equiv _ (cliffordUnitEquiv p q)
  have hcomp : CompactSpace (cliffordUnitSubgroup p q) := inferInstance
  rw [isPolarizing_iff]
  refine ⟨hcomp, (generatesStarAlgebra_iff_span_eq_top _).mp
    (generatesStarAlgebra_cliffordUnitSubgroup p q), ?_⟩
  have hneg : (⟨-1, neg_one_mem_unitary (RealCliffordAlg p q)⟩ : unitary (RealCliffordAlg p q)) ∈
      cliffordUnitSubgroup p q :=
    ⟨-1, ∅, by simp [cliffordBasisProd]⟩
  simpa [unitaryMoment_def] using
    unitaryMoment_one_eq_zero_of_neg_one_mem (cliffordUnitSubgroup p q) hneg

private lemma neg_one_pow_tri_eq_re (k : ℕ) :
    (-1 : ℝ) ^ (k * (k + 1) / 2) = ((1 + Complex.I) * Complex.I ^ k).re := by
  have hmod : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  set q := k / 4
  set r := k % 4
  have hr : r < 4 := Nat.mod_lt k (by norm_num)
  have htri : (4 * q + r) * (4 * q + r + 1) / 2 =
      r * (r + 1) / 2 + 2 * (4 * q ^ 2 + 2 * q * r + q) := by
    have h1 : (4 * q + r) * (4 * q + r + 1) =
        r * (r + 1) + 2 * (2 * (4 * q ^ 2 + 2 * q * r + q)) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  have hI4 : Complex.I ^ (4 * q + r) = Complex.I ^ r := by
    rw [pow_add, pow_mul, show Complex.I ^ 4 = 1 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num, one_pow, one_mul]
  rw [hmod, htri, pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one, hI4]
  interval_cases r <;> simp [pow_succ, Complex.mul_re]

private lemma one_add_I_eq_polar :
    (1 : ℂ) + Complex.I = (Real.sqrt 2 : ℂ) * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Complex.ext <;> simp [div_eq_mul_inv] <;> ring_nf <;>
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num

private lemma one_sub_I_eq_polar :
    (1 : ℂ) - Complex.I = (Real.sqrt 2 : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) := by
  rw [show -(Real.pi / 4 : ℝ) * Complex.I = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Complex.ext <;> simp [div_eq_mul_inv] <;> ring_nf <;>
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num

private lemma clifford_sum_eval (p q : ℕ) :
    (2 ^ (p + q) : ℝ)⁻¹ *
      ∑ I : Finset (Fin (p + q)),
        (-1 : ℝ) ^ (I.card * (I.card + 1) / 2 + (I.filter fun i ↦ i.val < p).card) =
      (2 : ℝ) ^ (-((p + q : ℝ) - 1) / 2) * Real.cos (((p : ℝ) - (q : ℝ) - 1) * Real.pi / 4) := by
  have hterm : ∀ I : Finset (Fin (p + q)),
      (-1 : ℝ) ^ (I.card * (I.card + 1) / 2 + (I.filter fun i ↦ i.val < p).card) =
        ((1 + Complex.I) *
          ∏ i ∈ I, (if (i : ℕ) < p then -Complex.I else Complex.I)).re := by
    intro I
    rw [pow_add, neg_one_pow_tri_eq_re]
    set ℓ := (I.filter fun i ↦ i.val < p).card
    have hprod : (∏ i ∈ I, (if (i : ℕ) < p then -Complex.I else Complex.I)) =
        (-1 : ℂ) ^ ℓ * Complex.I ^ I.card := by
      have hsplit : ∀ i : Fin (p + q),
          (if (i : ℕ) < p then -Complex.I else Complex.I) =
            (if (i : ℕ) < p then (-1 : ℂ) else 1) * Complex.I := by
        intro i; split_ifs <;> simp
      simp_rw [hsplit]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const,
        Finset.prod_const_one, mul_one]
    rw [hprod, ← mul_assoc, mul_right_comm, show (-1 : ℂ) ^ ℓ = (((-1 : ℝ) ^ ℓ : ℝ) : ℂ) by simp,
      Complex.re_mul_ofReal]
  simp_rw [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum]
  have hpowerset :
      ∑ I : Finset (Fin (p + q)), ∏ i ∈ I, (if (i : ℕ) < p then -Complex.I else Complex.I) =
        ∏ i : Fin (p + q), (1 + if (i : ℕ) < p then -Complex.I else Complex.I) := by
    rw [Finset.prod_one_add]
    change ∑ I : Finset (Fin (p + q)), _ = ∑ I ∈ (Finset.univ : Finset (Fin (p + q))).powerset, _
    exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  rw [hpowerset, Fin.prod_univ_add]
  have hp_prod : ∏ i : Fin p, (1 + if ((Fin.castAdd q i : Fin (p + q)) : ℕ) < p
      then -Complex.I else Complex.I) = (1 - Complex.I) ^ p := by
    have : ∀ i : Fin p, (1 + if ((Fin.castAdd q i : Fin (p + q)) : ℕ) < p
        then -Complex.I else Complex.I) = 1 - Complex.I := fun i ↦ by
      rw [Fin.val_castAdd, ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h, ← sub_eq_add_neg]
    simp_rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hq_prod : ∏ j : Fin q, (1 + if ((Fin.natAdd p j : Fin (p + q)) : ℕ) < p
      then -Complex.I else Complex.I) = (1 + Complex.I) ^ q := by
    have : ∀ j : Fin q, (1 + if ((Fin.natAdd p j : Fin (p + q)) : ℕ) < p
        then -Complex.I else Complex.I) = 1 + Complex.I := fun j ↦ by
      rw [Fin.val_natAdd, ite_eq_right_iff.mpr fun h ↦ by omega]
    simp_rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hp_prod, hq_prod, mul_left_comm, ← pow_succ', one_sub_I_eq_polar, one_add_I_eq_polar,
    mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  have hexp_arg :
      (p : ℂ) * (-(Real.pi / 4 : ℝ) * Complex.I) +
        ((q + 1 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) * Complex.I) =
      ((((q : ℝ) + 1 - (p : ℝ)) * Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp_arg, Complex.exp_mul_I, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hcos_part :
      (Complex.cos ((((q : ℝ) + 1 - (p : ℝ)) * Real.pi / 4 : ℝ) : ℂ) +
        Complex.sin ((((q : ℝ) + 1 - (p : ℝ)) * Real.pi / 4 : ℝ) : ℂ) * Complex.I).re =
      Real.cos (((p : ℝ) - (q : ℝ) - 1) * Real.pi / 4) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [show ((q : ℝ) + 1 - (p : ℝ)) * Real.pi / 4 = -(((p : ℝ) - (q : ℝ) - 1) * Real.pi / 4) by
      ring, Real.cos_neg]
  rw [hcos_part, ← mul_assoc]
  congr 1
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hsqrt : Real.sqrt 2 ^ (p + (q + 1)) = (2 : ℝ) ^ (((p + q + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
    congr 1
    push_cast
    ring
  rw [hsqrt, ← Real.rpow_natCast (2 : ℝ) (p + q), ← Real.rpow_neg h2pos.le,
    ← Real.rpow_add h2pos]
  congr 1
  push_cast
  ring

/-- **Section 5.3 (lines 1566–1578)**: the second moment of `RealCliffordAlg p q` is the scalar
multiple `2^(-(p+q-1)/2) cos((p-q-1)π/4) • 1`. -/
theorem algebraSecondMoment_realCliffordAlg (p q : ℕ) :
    algebraSecondMoment (RealCliffordAlg p q) =
      ((2 : ℝ) ^ (-((p + q : ℝ) - 1) / 2) *
        Real.cos (((p : ℝ) - (q : ℝ) - 1) * Real.pi / 4)) • (1 : RealCliffordAlg p q) := by
  have _ : Finite (cliffordUnitSubgroup p q) := Finite.of_equiv _ (cliffordUnitEquiv p q)
  have _ : Fintype (cliffordUnitSubgroup p q) := Fintype.ofFinite _
  have _ : CompactSpace (cliffordUnitSubgroup p q) := inferInstance
  have _ : IsTopologicalGroup (unitary (RealCliffordAlg p q)) :=
    isTopologicalGroup_unitary (RealCliffordAlg p q)
  have _ : T2Space (RealCliffordAlg p q) := t2Space_of_isModuleTopology (RealCliffordAlg p q)
  have _ : T2Space (cliffordUnitSubgroup p q) := inferInstance
  rw [← unitaryMoment_two_eq_algebraSecondMoment (generatesStarAlgebra_cliffordUnitSubgroup p q),
    unitaryMoment_def, haarIntegral_fintype, ← Fintype.card_congr (cliffordUnitEquiv p q),
    ← Equiv.sum_comp (cliffordUnitEquiv p q)]
  have hcard : (Fintype.card (ℤˣ × Finset (Fin (p + q))) : ℝ) = 2 * (2 ^ (p + q) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    have hz : Fintype.card ℤˣ = 2 := by decide
    rw [hz]
    push_cast
    ring
  have hsum :
      (∑ s : ℤˣ × Finset (Fin (p + q)),
        ((cliffordUnitEquiv p q s).1 : RealCliffordAlg p q) ^ 2) =
      (2 : ℝ) • ∑ I : Finset (Fin (p + q)), cliffordBasisProd p q I ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (ε : ℤˣ) (I : Finset (Fin (p + q))),
        ((cliffordUnitEquiv p q (ε, I)).1 : RealCliffordAlg p q) ^ 2 =
          cliffordBasisProd p q I ^ 2 := fun ε I ↦ by
      change ((ε : ℝ) • cliffordBasisProd p q I) ^ 2 = cliffordBasisProd p q I ^ 2
      rw [sq, sq, smul_mul_assoc, mul_smul_comm, smul_smul]
      have hsq : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or ε with h | h <;> simp [h]
      rw [hsq, one_smul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ]
    have hz : Fintype.card ℤˣ = 2 := by decide
    rw [hz, show (2 : ℕ) • ∑ I : Finset (Fin (p + q)), cliffordBasisProd p q I ^ 2 =
      (2 : ℝ) • ∑ I : Finset (Fin (p + q)), cliffordBasisProd p q I ^ 2 by
        rw [two_smul, two_smul]]
  rw [hcard, hsum, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    mul_one]
  simp_rw [cliffordBasisProd_sq]
  rw [← Finset.sum_smul, smul_smul, clifford_sum_eval]

/-- For all `p, q : ℕ`, the scalar denominator
`1 + 2^(-(p+q-1)/2) cos((p-q-1)π/4)` in Proposition 5.5 is bounded below by `1 / 2`. -/
theorem one_add_cliffordCoeff_ge_half (p q : ℕ) :
    (1 / 2 : ℝ) ≤ 1 + (2 : ℝ) ^ (-((p + q : ℝ) - 1) / 2) *
      Real.cos (((p : ℝ) - (q : ℝ) - 1) * Real.pi / 4) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  by_cases h3 : 3 ≤ p + q
  · have hexp : -((p + q : ℝ) - 1) / 2 ≤ -1 := by
      have h3R : (3 : ℝ) ≤ (p : ℝ) + (q : ℝ) := by exact_mod_cast h3
      linarith
    have hrpow : (2 : ℝ) ^ (-((p + q : ℝ) - 1) / 2) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have h2inv : (2 : ℝ) ^ (-1 : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [h2inv] at hrpow
    have hnonneg : 0 ≤ (2 : ℝ) ^ (-((p + q : ℝ) - 1) / 2) := (Real.rpow_pos_of_pos h2pos _).le
    have hcos : -1 ≤ Real.cos (((p : ℝ) - (q : ℝ) - 1) * Real.pi / 4) := Real.neg_one_le_cos _
    nlinarith
  · have hle2 : p + q ≤ 2 := by omega
    have hcases : (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨
        (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨ (p = 0 ∧ q = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hval : (2 : ℝ) ^ (-(((0 : ℕ) + (0 : ℕ) : ℝ) - 1) / 2) *
          Real.cos ((((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - 1) * Real.pi / 4) = 1 := by
        norm_num
        rw [neg_div, Real.cos_neg, Real.cos_pi_div_four, ← Real.sqrt_eq_rpow]
        field_simp
        exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    · have hval : (2 : ℝ) ^ (-(((1 : ℕ) + (0 : ℕ) : ℝ) - 1) / 2) *
          Real.cos ((((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - 1) * Real.pi / 4) = 1 := by
        norm_num
      linarith
    · have hval : (2 : ℝ) ^ (-(((0 : ℕ) + (1 : ℕ) : ℝ) - 1) / 2) *
          Real.cos ((((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - 1) * Real.pi / 4) = 0 := by
        norm_num
        rw [show -(2 * Real.pi) / 4 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
      linarith
    · have hval : (2 : ℝ) ^ (-(((2 : ℕ) + (0 : ℕ) : ℝ) - 1) / 2) *
          Real.cos ((((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - 1) * Real.pi / 4) = 1 / 2 := by
        norm_num
        rw [Real.rpow_neg h2pos.le, ← Real.sqrt_eq_rpow]
        have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr h2pos
        field_simp [hsq]
      linarith
    · have hval : (2 : ℝ) ^ (-(((1 : ℕ) + (1 : ℕ) : ℝ) - 1) / 2) *
          Real.cos ((((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - 1) * Real.pi / 4) = 1 / 2 := by
        norm_num
        rw [neg_div, Real.cos_neg, Real.cos_pi_div_four, Real.rpow_neg h2pos.le,
          ← Real.sqrt_eq_rpow]
        have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr h2pos
        field_simp [hsq]
      linarith
    · have hval : (2 : ℝ) ^ (-(((0 : ℕ) + (2 : ℕ) : ℝ) - 1) / 2) *
          Real.cos ((((0 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - 1) * Real.pi / 4) = -(1 / 2) := by
        norm_num
        rw [show -(3 * Real.pi) / 4 = -(Real.pi - Real.pi / 4) by ring, Real.cos_neg,
          Real.cos_pi_sub, Real.cos_pi_div_four, Real.rpow_neg h2pos.le, ← Real.sqrt_eq_rpow]
        have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr h2pos
        field_simp [hsq]
      linarith

/-- **Proposition 5.5**: for all `p, q : ℕ`, the polarization constant of the real Clifford
`$*$-algebra` `RealCliffordAlg p q` is
`(1 + 2^(-(p+q-1)/2) cos((p-q-1)π/4))⁻¹ • 1`. -/
theorem polarizationConst_realCliffordAlg (p q : ℕ) :
    polarizationConst (RealCliffordAlg p q) =
      (1 + (2 : ℝ) ^ (-((p + q : ℝ) - 1) / 2) *
        Real.cos (((p : ℝ) - (q : ℝ) - 1) * Real.pi / 4))⁻¹ • (1 : RealCliffordAlg p q) := by
  let c : ℝ := 1 + (2 : ℝ) ^ (-((p + q : ℝ) - 1) / 2) *
    Real.cos (((p : ℝ) - (q : ℝ) - 1) * Real.pi / 4)
  have hc0 : c ≠ 0 := by linarith [one_add_cliffordCoeff_ge_half p q]
  let u : (RealCliffordAlg p q)ˣ :=
    { val := c • (1 : RealCliffordAlg p q)
      inv := c⁻¹ • (1 : RealCliffordAlg p q)
      val_inv := by
        rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
      inv_val := by
        rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, inv_mul_cancel₀ hc0, one_smul] }
  rw [polarizationConst_def, algebraSecondMoment_realCliffordAlg]
  have h1 : (1 : RealCliffordAlg p q) +
      ((2 : ℝ) ^ (-((p + q : ℝ) - 1) / 2) *
        Real.cos (((p : ℝ) - (q : ℝ) - 1) * Real.pi / 4)) • (1 : RealCliffordAlg p q) =
      (u : RealCliffordAlg p q) := by
    change (1 : RealCliffordAlg p q) + _ = c • (1 : RealCliffordAlg p q)
    calc (1 : RealCliffordAlg p q) +
          ((2 : ℝ) ^ (-((p + q : ℝ) - 1) / 2) *
            Real.cos (((p : ℝ) - (q : ℝ) - 1) * Real.pi / 4)) • (1 : RealCliffordAlg p q)
        = (1 : ℝ) • (1 : RealCliffordAlg p q) +
            ((2 : ℝ) ^ (-((p + q : ℝ) - 1) / 2) *
              Real.cos (((p : ℝ) - (q : ℝ) - 1) * Real.pi / 4)) •
              (1 : RealCliffordAlg p q) := by
            rw [one_smul]
      _ = c • (1 : RealCliffordAlg p q) := (add_smul _ _ _).symm
  rw [h1, Ring.inverse_unit]
  rfl

end CliffordAlgebras

end Papers.arxiv_2204_12014

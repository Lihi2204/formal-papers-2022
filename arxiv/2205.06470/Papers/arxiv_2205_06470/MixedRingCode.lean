module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pramod Kumar Kewat, Nilay Kumar Mondal, "A
   class of few-Lee weight $\mathbb{Z}_2[u]$-linear codes using simplicial complexes and minimal
   codes via Gray map", arXiv:2205.06470 (v2), https://arxiv.org/abs/2205.06470. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LeeGray
public import PaperLib.InformationTheory.Coding.SimplicialComplex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Mixed-Alphabet $\mathbb{Z}_2\mathbb{Z}_2[u]$ Linear Codes from Simplicial Complexes

This module formalizes Section 2 and Equation (2) of Pramod Kumar Kewat and Nilay Kumar Mondal,
*A class of few-Lee weight $\mathbb{Z}_2[u]$-linear codes using simplicial complexes and minimal
codes via Gray map* (`arXiv:2205.06470v2`):

1. **Mixed alphabet ring $\mathcal{R} = \mathbb{Z}_2\mathbb{Z}_2[u]$ and module $\mathcal{R}^m$**:
   `MixedRing` and `MixedWord m` equipped with componentwise addition,
   `DualNumber (ZMod 2)`-module structure `(y + u z) • (p, q + u r) = (y p, y q + u (y r + z q))`,
   triple coordinate decomposition `(p, q, r) ∈ (Fin m → ZMod 2)³`, and cardinality `2 ^ (3 * m)`.
2. **Mixed inner product, defining set $L$, and code $C_L$**:
   `mixedInner a b = u ⟨a.bin, b.bin⟩ + ⟨a.dual, b.dual⟩`, the simplicial-complex complement
   defining set `definingSet D E F ⊆ MixedWord m` of cardinality
   `(2 ^ m - 2 ^ D.card) * (2 ^ m - 2 ^ E.card) * (2 ^ m - 2 ^ F.card)`, and the linear code
   `simplicialMixedCode D E F = LinearMap.range (codewordMap D E F)` over `DualNumber (ZMod 2)`.
3. **Character-sum Lee weight formula (Eq. (2))**:
   exact closed-form character evaluation `two_mul_leeWeight_codewordMap` in `ℤ` and
   `leeWeight_codewordMap_eq` in `ℚ` expressing `wt_L(c_a)` in terms of `kroneckerZero`
   ($\delta_{0,\cdot}$) and `TauCeti.disjointChar` ($\chi(\mathrm{supp}(\cdot) \mid S)$),
   together with paper-level expositions of the Chang–Hyun generating-polynomial and
   disjointness-counting lemmas.

## Main declarations

* `MixedRing`, `MixedWord`, `MixedWord.ofTriple`, `MixedWord.dualFst`, `MixedWord.dualSnd`,
  `MixedWord.tripleEquiv`, `card_mixedWord`.
* `mixedInner`, `mixedInner_fst`, `mixedInner_snd`, `mixedInner_smul_left`.
* `definingSet`, `mem_definingSet`, `card_definingSet`, `definingSetEquiv`.
* `codewordMap`, `simplicialMixedCode`, `mem_simplicialMixedCode_iff`.
* `kroneckerZero`, `two_mul_leeWeight_codewordMap`, `leeWeight_codewordMap_eq`.

## Source correspondence

* Section 2.1: `MixedRing`, `MixedWord`, `TauCeti.IsSimplicialComplex`,
  `TauCeti.IsMaximalSimplicialElement`, `TauCeti.singleGenSimplicialComplex`,
  `TauCeti.card_singleGenSimplicialComplex`.
* Section 2.2: `TauCeti.grayMap`, `TauCeti.leeWeight`, `TauCeti.leeDist`,
  `TauCeti.hammingDist_grayMap`, `mixedInner`, `definingSet`, `card_definingSet`, `codewordMap`,
  `simplicialMixedCode`.
* Section 2.3 (Equation (1), Lemma 2.1, Lemma 2.2): `TauCeti.simplicialGenPoly`,
  `simplicialGenPoly_add_compl_eq`, `simplicialGenPoly_singleGen_eq`,
  `card_nonempty_disjoint_eq`, `card_not_disjoint_eq`, `card_nonempty_disjoint_two_eq`,
  `card_not_disjoint_two_eq`, `symmDiffPairCount_one_zero_eq`, `symmDiffPairCount_one_one_eq`,
  `symmDiffPairCount_one_two_eq`.
* Section 3 (Equation (2)): `two_mul_leeWeight_codewordMap`, `leeWeight_codewordMap_eq`.
-/

public section

namespace Papers.arxiv_2205_06470

open Finset TauCeti
open PaperLib.InformationTheory.Coding (wordSupport)

/-! ### 1. Mixed-Alphabet Ring $\mathcal{R} = \mathbb{Z}_2\mathbb{Z}_2[u]$ and $\mathcal{R}^m$ -/

/-- The mixed-alphabet ring $\mathcal{R} = \mathbb{Z}_2 \mathbb{Z}_2[u]$ consisting of pairs
`(x, y + u z)` with `x ∈ ZMod 2` and `y + u z ∈ DualNumber (ZMod 2)`. -/
@[ext]
structure MixedRing where
  /-- Binary coordinate `x ∈ ZMod 2`. -/
  bin : ZMod 2
  /-- Dual-number coordinate `y + u z ∈ DualNumber (ZMod 2)`. -/
  dual : DualNumber (ZMod 2)

instance instDecidableEqMixedRing : DecidableEq MixedRing := fun a b ↦
  decidable_of_iff (a.bin = b.bin ∧ a.dual.fst = b.dual.fst ∧ a.dual.snd = b.dual.snd) (by
    rw [MixedRing.ext_iff, TrivSqZeroExt.ext_iff])

instance instZeroMixedRing : Zero MixedRing := ⟨⟨0, 0⟩⟩
instance instAddMixedRing : Add MixedRing := ⟨fun a b ↦ ⟨a.bin + b.bin, a.dual + b.dual⟩⟩
instance instNegMixedRing : Neg MixedRing := ⟨fun a ↦ ⟨-a.bin, -a.dual⟩⟩
instance instSubMixedRing : Sub MixedRing := ⟨fun a b ↦ ⟨a.bin - b.bin, a.dual - b.dual⟩⟩

instance instAddCommGroupMixedRing : AddCommGroup MixedRing where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := MixedRing.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := MixedRing.ext (zero_add _) (zero_add _)
  add_zero _ := MixedRing.ext (add_zero _) (add_zero _)
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel _ := MixedRing.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := MixedRing.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := MixedRing.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance instSMulMixedRing : SMul (DualNumber (ZMod 2)) MixedRing :=
  ⟨fun α a ↦ ⟨α.fst * a.bin, α * a.dual⟩⟩

instance instModuleMixedRing : Module (DualNumber (ZMod 2)) MixedRing where
  one_smul _ := MixedRing.ext (one_mul _) (one_mul _)
  mul_smul α β a := MixedRing.ext
    (by change (α * β).fst * a.bin = α.fst * (β.fst * a.bin)
        rw [TrivSqZeroExt.fst_mul, mul_assoc])
    (mul_assoc α β a.dual)
  smul_zero _ := MixedRing.ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := MixedRing.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul α β a := MixedRing.ext
    (by change (α + β).fst * a.bin = α.fst * a.bin + β.fst * a.bin
        rw [TrivSqZeroExt.fst_add, add_mul])
    (add_mul α β a.dual)
  zero_smul _ := MixedRing.ext (zero_mul _) (zero_mul _)

/-- Mixed-alphabet vectors `MixedWord m` representing $\mathcal{R}^m = \{(p, q + u r) \mid
p, q, r \in \mathbb{Z}_2^m\}$. -/
@[ext]
structure MixedWord (m : ℕ) where
  /-- Binary vector component `p ∈ Fin m → ZMod 2`. -/
  bin : Fin m → ZMod 2
  /-- Dual-number vector component `q + u r ∈ Fin m → DualNumber (ZMod 2)`. -/
  dual : Fin m → DualNumber (ZMod 2)

instance instDecidableEqMixedWord (m : ℕ) : DecidableEq (MixedWord m) := fun a b ↦
  decidable_of_iff
    (a.bin = b.bin ∧ ∀ i, (a.dual i).fst = (b.dual i).fst ∧ (a.dual i).snd = (b.dual i).snd)
    (by
      rw [MixedWord.ext_iff, funext_iff (f := a.dual)]
      simp_rw [TrivSqZeroExt.ext_iff])

namespace MixedWord

/-- Construct a `MixedWord m` from three binary vectors `(p, q, r)` representing `(p, q + u r)`. -/
def ofTriple {m : ℕ} (p q r : Fin m → ZMod 2) : MixedWord m where
  bin := p
  dual := fun i ↦ TrivSqZeroExt.inl (q i) + TrivSqZeroExt.inr (r i)

/-- The `1`-part `q : Fin m → ZMod 2` of the dual-number component `q + u r`. -/
def dualFst {m : ℕ} (a : MixedWord m) : Fin m → ZMod 2 :=
  fun i ↦ (a.dual i).fst

/-- The `u`-part `r : Fin m → ZMod 2` of the dual-number component `q + u r`. -/
def dualSnd {m : ℕ} (a : MixedWord m) : Fin m → ZMod 2 :=
  fun i ↦ (a.dual i).snd

@[simp]
theorem ofTriple_bin {m : ℕ} (p q r : Fin m → ZMod 2) : (ofTriple p q r).bin = p := by
  rfl

@[simp]
theorem ofTriple_dual {m : ℕ} (p q r : Fin m → ZMod 2) (i : Fin m) :
    (ofTriple p q r).dual i = TrivSqZeroExt.inl (q i) + TrivSqZeroExt.inr (r i) := by
  rfl

@[simp]
theorem ofTriple_dualFst {m : ℕ} (p q r : Fin m → ZMod 2) :
    (ofTriple p q r).dualFst = q := by
  ext i
  simp [dualFst]

@[simp]
theorem ofTriple_dualSnd {m : ℕ} (p q r : Fin m → ZMod 2) :
    (ofTriple p q r).dualSnd = r := by
  ext i
  simp [dualSnd]

@[simp]
theorem ofTriple_bin_dualFst_dualSnd {m : ℕ} (a : MixedWord m) :
    ofTriple a.bin a.dualFst a.dualSnd = a := by
  refine MixedWord.ext rfl (funext fun i ↦ ?_)
  exact TrivSqZeroExt.inl_fst_add_inr_snd_eq (a.dual i)

theorem ofTriple_injective {m : ℕ} :
    Function.Injective (fun t : (Fin m → ZMod 2) × (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
      ofTriple t.1 t.2.1 t.2.2) := by
  rintro ⟨p₁, q₁, r₁⟩ ⟨p₂, q₂, r₂⟩ h
  have hp : p₁ = p₂ := by simpa using congrArg bin h
  have hq : q₁ = q₂ := by simpa using congrArg dualFst h
  have hr : r₁ = r₂ := by simpa using congrArg dualSnd h
  subst hp hq hr
  rfl

/-- Explicit equivalence between `MixedWord m` and triples `(p, q, r)` of binary vectors. -/
def tripleEquiv (m : ℕ) :
    MixedWord m ≃ (Fin m → ZMod 2) × (Fin m → ZMod 2) × (Fin m → ZMod 2) where
  toFun a := (a.bin, a.dualFst, a.dualSnd)
  invFun t := ofTriple t.1 t.2.1 t.2.2
  left_inv a := ofTriple_bin_dualFst_dualSnd a
  right_inv t := by
    rcases t with ⟨p, q, r⟩
    simp

instance instFintype (m : ℕ) : Fintype (MixedWord m) :=
  Fintype.ofEquiv _ (tripleEquiv m).symm

instance instZero (m : ℕ) : Zero (MixedWord m) := ⟨⟨0, 0⟩⟩
instance instAdd (m : ℕ) : Add (MixedWord m) := ⟨fun a b ↦ ⟨a.bin + b.bin, a.dual + b.dual⟩⟩
instance instNeg (m : ℕ) : Neg (MixedWord m) := ⟨fun a ↦ ⟨-a.bin, -a.dual⟩⟩
instance instSub (m : ℕ) : Sub (MixedWord m) := ⟨fun a b ↦ ⟨a.bin - b.bin, a.dual - b.dual⟩⟩

instance instAddCommGroup (m : ℕ) : AddCommGroup (MixedWord m) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := MixedWord.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := MixedWord.ext (zero_add _) (zero_add _)
  add_zero _ := MixedWord.ext (add_zero _) (add_zero _)
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel _ := MixedWord.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := MixedWord.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := MixedWord.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance instSMul (m : ℕ) : SMul (DualNumber (ZMod 2)) (MixedWord m) :=
  ⟨fun α a ↦ ⟨fun i ↦ α.fst * a.bin i, α • a.dual⟩⟩

instance instModule (m : ℕ) : Module (DualNumber (ZMod 2)) (MixedWord m) where
  one_smul _ := MixedWord.ext (funext fun _ ↦ one_mul _) (one_smul _ _)
  mul_smul α β a := MixedWord.ext
    (funext fun i ↦ by
      change (α * β).fst * a.bin i = α.fst * (β.fst * a.bin i)
      rw [TrivSqZeroExt.fst_mul, mul_assoc])
    (mul_smul α β a.dual)
  smul_zero _ := MixedWord.ext (funext fun _ ↦ mul_zero _) (smul_zero _)
  smul_add α a b := MixedWord.ext (funext fun _ ↦ mul_add _ _ _) (smul_add α a.dual b.dual)
  add_smul α β a := MixedWord.ext
    (funext fun i ↦ by
      change (α + β).fst * a.bin i = α.fst * a.bin i + β.fst * a.bin i
      rw [TrivSqZeroExt.fst_add, add_mul])
    (add_smul α β a.dual)
  zero_smul a := MixedWord.ext (funext fun _ ↦ zero_mul _) (zero_smul (DualNumber (ZMod 2)) a.dual)

@[simp]
theorem zero_bin {m : ℕ} : (0 : MixedWord m).bin = 0 :=
  rfl

@[simp]
theorem zero_dual {m : ℕ} : (0 : MixedWord m).dual = 0 :=
  rfl

@[simp]
theorem zero_dualFst {m : ℕ} : (0 : MixedWord m).dualFst = 0 := by rfl

@[simp]
theorem zero_dualSnd {m : ℕ} : (0 : MixedWord m).dualSnd = 0 := by rfl

@[simp]
theorem add_bin {m : ℕ} (a b : MixedWord m) : (a + b).bin = a.bin + b.bin :=
  rfl

@[simp]
theorem add_dual {m : ℕ} (a b : MixedWord m) : (a + b).dual = a.dual + b.dual :=
  rfl

@[simp]
theorem add_dualFst {m : ℕ} (a b : MixedWord m) :
    (a + b).dualFst = a.dualFst + b.dualFst := by
  ext i
  simp [dualFst]

@[simp]
theorem add_dualSnd {m : ℕ} (a b : MixedWord m) :
    (a + b).dualSnd = a.dualSnd + b.dualSnd := by
  ext i
  simp [dualSnd]

@[simp]
theorem smul_bin {m : ℕ} (α : DualNumber (ZMod 2)) (a : MixedWord m) :
    (α • a).bin = α.fst • a.bin :=
  rfl

@[simp]
theorem smul_dual {m : ℕ} (α : DualNumber (ZMod 2)) (a : MixedWord m) :
    (α • a).dual = α • a.dual :=
  rfl

@[simp]
theorem eq_zero_iff_triple {m : ℕ} (a : MixedWord m) :
    a = 0 ↔ a.bin = 0 ∧ a.dualFst = 0 ∧ a.dualSnd = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h1, h2, h3⟩
    rw [← ofTriple_bin_dualFst_dualSnd a, h1, h2, h3]
    refine MixedWord.ext rfl (funext fun i ↦ ?_)
    simp

/-- Coordinatewise equivalence between `MixedWord m` and `Fin m → MixedRing`. -/
def piEquiv (m : ℕ) : MixedWord m ≃ₗ[DualNumber (ZMod 2)] (Fin m → MixedRing) where
  toFun a i := ⟨a.bin i, a.dual i⟩
  invFun f := ⟨fun i ↦ (f i).bin, fun i ↦ (f i).dual⟩
  left_inv _ := MixedWord.ext rfl rfl
  right_inv _ := funext fun _ ↦ MixedRing.ext rfl rfl
  map_add' _ _ := funext fun _ ↦ MixedRing.ext rfl rfl
  map_smul' _ _ := funext fun _ ↦ MixedRing.ext rfl rfl

end MixedWord

/-- The mixed word space $\mathcal{R}^m$ has cardinality `2 ^ (3 * m)`. -/
theorem card_mixedWord (m : ℕ) : Fintype.card (MixedWord m) = 2 ^ (3 * m) := by
  rw [Fintype.card_congr (MixedWord.tripleEquiv m), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
  ring

/-! ### 2. Inner Product, Defining Set $L$, and Code $C_L$ -/

/-- The mixed inner product `((w₁, w'₁) · (w₂, w'₂)) = u ⟨w₁, w₂⟩ + ⟨w'₁, w'₂⟩` on `MixedWord m`. -/
def mixedInner {m : ℕ} (a b : MixedWord m) : DualNumber (ZMod 2) :=
  DualNumber.eps * TrivSqZeroExt.inl (a.bin ⬝ᵥ b.bin) + a.dual ⬝ᵥ b.dual

theorem mixedInner_def {m : ℕ} (a b : MixedWord m) :
    mixedInner a b = DualNumber.eps * TrivSqZeroExt.inl (a.bin ⬝ᵥ b.bin) + a.dual ⬝ᵥ b.dual := by
  rfl

private lemma dualNumber_mul_fst (x y : DualNumber (ZMod 2)) :
    (x * y).fst = x.fst * y.fst :=
  TrivSqZeroExt.fst_mul x y

private lemma dualNumber_mul_snd (x y : DualNumber (ZMod 2)) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := by
  rw [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul, add_comm]

private lemma dualNumber_dotProduct_fst {m : ℕ} (u v : Fin m → DualNumber (ZMod 2)) :
    (u ⬝ᵥ v).fst = (fun i ↦ (u i).fst) ⬝ᵥ (fun i ↦ (v i).fst) := by
  simp [dotProduct, TrivSqZeroExt.fst_sum]

private lemma dualNumber_dotProduct_snd {m : ℕ} (u v : Fin m → DualNumber (ZMod 2)) :
    (u ⬝ᵥ v).snd =
      (fun i ↦ (u i).fst) ⬝ᵥ (fun i ↦ (v i).snd) +
        (fun i ↦ (u i).snd) ⬝ᵥ (fun i ↦ (v i).fst) := by
  simp only [dotProduct, TrivSqZeroExt.snd_sum, dualNumber_mul_snd, Finset.sum_add_distrib]

@[simp]
theorem mixedInner_fst {m : ℕ} (a b : MixedWord m) :
    (mixedInner a b).fst = a.dualFst ⬝ᵥ b.dualFst := by
  rw [mixedInner_def, TrivSqZeroExt.fst_add, dualNumber_mul_fst, DualNumber.fst_eps, zero_mul,
    zero_add, dualNumber_dotProduct_fst]
  rfl

@[simp]
theorem mixedInner_snd {m : ℕ} (a b : MixedWord m) :
    (mixedInner a b).snd =
      a.bin ⬝ᵥ b.bin + a.dualFst ⬝ᵥ b.dualSnd + a.dualSnd ⬝ᵥ b.dualFst := by
  rw [mixedInner_def, TrivSqZeroExt.snd_add, dualNumber_mul_snd, DualNumber.fst_eps,
    DualNumber.snd_eps, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, mul_zero, one_mul, zero_add,
    dualNumber_dotProduct_snd, add_assoc]
  rfl

theorem mixedInner_fst_add_snd {m : ℕ} (a b : MixedWord m) :
    (mixedInner a b).fst + (mixedInner a b).snd =
      a.bin ⬝ᵥ b.bin + (a.dualFst + a.dualSnd) ⬝ᵥ b.dualFst + a.dualFst ⬝ᵥ b.dualSnd := by
  rw [mixedInner_fst, mixedInner_snd, add_dotProduct]
  ring

theorem mixedInner_add_left {m : ℕ} (a₁ a₂ b : MixedWord m) :
    mixedInner (a₁ + a₂) b = mixedInner a₁ b + mixedInner a₂ b := by
  rw [mixedInner_def, MixedWord.add_bin, MixedWord.add_dual, add_dotProduct, add_dotProduct,
    TrivSqZeroExt.inl_add, mul_add, mixedInner_def, mixedInner_def]
  abel

private lemma eps_mul_inl_smul (α : DualNumber (ZMod 2)) (x : ZMod 2) :
    DualNumber.eps * TrivSqZeroExt.inl (α.fst * x) =
      α * (DualNumber.eps * TrivSqZeroExt.inl x) := by
  apply TrivSqZeroExt.ext <;> simp

theorem mixedInner_smul_left {m : ℕ} (α : DualNumber (ZMod 2)) (a b : MixedWord m) :
    mixedInner (α • a) b = α * mixedInner a b := by
  rw [mixedInner_def, MixedWord.smul_bin, MixedWord.smul_dual, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, eps_mul_inl_smul, ← mul_add, ← mixedInner_def]

/-- The defining set `L = {(t₁, t₂ + u t₃) | t₁ ∈ Δ_Dᶜ, t₂ ∈ Δ_Eᶜ, t₃ ∈ Δ_Fᶜ}` in `MixedWord m`. -/
def definingSet {m : ℕ} (D E F : Finset (Fin m)) : Finset (MixedWord m) :=
  ((singleGenSimplicialComplex D)ᶜ ×ˢ (singleGenSimplicialComplex E)ᶜ ×ˢ
      (singleGenSimplicialComplex F)ᶜ).image
    (fun t ↦ MixedWord.ofTriple t.1 t.2.1 t.2.2)

theorem definingSet_def {m : ℕ} (D E F : Finset (Fin m)) :
    definingSet D E F =
      ((singleGenSimplicialComplex D)ᶜ ×ˢ (singleGenSimplicialComplex E)ᶜ ×ˢ
          (singleGenSimplicialComplex F)ᶜ).image
        (fun t ↦ MixedWord.ofTriple t.1 t.2.1 t.2.2) := by
  rfl

@[simp, grind =]
theorem mem_definingSet {m : ℕ} {D E F : Finset (Fin m)} {l : MixedWord m} :
    l ∈ definingSet D E F ↔
      l.bin ∈ (singleGenSimplicialComplex D)ᶜ ∧
        l.dualFst ∈ (singleGenSimplicialComplex E)ᶜ ∧
        l.dualSnd ∈ (singleGenSimplicialComplex F)ᶜ := by
  simp only [definingSet, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨t₁, t₂, t₃, ⟨ht₁, ht₂, ht₃⟩, rfl⟩
    simp [ht₁, ht₂, ht₃]
  · rintro ⟨hl₁, hl₂, hl₃⟩
    exact ⟨l.bin, l.dualFst, l.dualSnd, ⟨hl₁, hl₂, hl₃⟩,
      MixedWord.ofTriple_bin_dualFst_dualSnd l⟩

/-- The defining set `L` has cardinality
`(2 ^ m - 2 ^ D.card) * (2 ^ m - 2 ^ E.card) * (2 ^ m - 2 ^ F.card)`. -/
theorem card_definingSet {m : ℕ} (D E F : Finset (Fin m)) :
    (definingSet D E F).card =
      (2 ^ m - 2 ^ D.card) * (2 ^ m - 2 ^ E.card) * (2 ^ m - 2 ^ F.card) := by
  rw [definingSet_def, Finset.card_image_of_injective _ MixedWord.ofTriple_injective,
    Finset.card_product, Finset.card_product, card_compl_singleGenSimplicialComplex,
    card_compl_singleGenSimplicialComplex, card_compl_singleGenSimplicialComplex, mul_assoc]

/-- Equivalence between coordinates in `definingSet D E F` and triples `(t₁, t₂, t₃)` in
`(singleGenSimplicialComplex D)ᶜ × (singleGenSimplicialComplex E)ᶜ ×
(singleGenSimplicialComplex F)ᶜ`. -/
def definingSetEquiv {m : ℕ} (D E F : Finset (Fin m)) :
    {l // l ∈ definingSet D E F} ≃
      {t₁ // t₁ ∈ (singleGenSimplicialComplex D)ᶜ} ×
        {t₂ // t₂ ∈ (singleGenSimplicialComplex E)ᶜ} ×
        {t₃ // t₃ ∈ (singleGenSimplicialComplex F)ᶜ} where
  toFun l :=
    ⟨⟨l.1.bin, (mem_definingSet.mp l.2).1⟩,
     ⟨l.1.dualFst, (mem_definingSet.mp l.2).2.1⟩,
     ⟨l.1.dualSnd, (mem_definingSet.mp l.2).2.2⟩⟩
  invFun t :=
    ⟨MixedWord.ofTriple t.1.1 t.2.1.1 t.2.2.1,
      mem_definingSet.mpr ⟨by simp, by simp, by simp⟩⟩
  left_inv l := Subtype.ext (MixedWord.ofTriple_bin_dualFst_dualSnd l.1)
  right_inv t := by
    rcases t with ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩, ⟨t₃, h₃⟩⟩
    ext <;> simp

/-- The `DualNumber (ZMod 2)`-linear encoding map `a ↦ ((a · l))_{l ∈ L}`. -/
def codewordMap {m : ℕ} (D E F : Finset (Fin m)) :
    MixedWord m →ₗ[DualNumber (ZMod 2)]
      ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2)) where
  toFun a l := mixedInner a l.1
  map_add' a₁ a₂ := funext fun l ↦ mixedInner_add_left a₁ a₂ l.1
  map_smul' α a := funext fun l ↦ mixedInner_smul_left α a l.1

@[simp]
theorem codewordMap_apply {m : ℕ} (D E F : Finset (Fin m)) (a : MixedWord m)
    (l : {l // l ∈ definingSet D E F}) :
    codewordMap D E F a l = mixedInner a l.1 := by rfl

/-- The linear code `C_L` over `DualNumber (ZMod 2)` defined by simplicial complexes generated by
single maximal elements with supports `D, E, F ⊆ Fin m`. -/
def simplicialMixedCode {m : ℕ} (D E F : Finset (Fin m)) :
    LinearCode (DualNumber (ZMod 2)) {l // l ∈ definingSet D E F} :=
  LinearMap.range (codewordMap D E F)

theorem simplicialMixedCode_def {m : ℕ} (D E F : Finset (Fin m)) :
    simplicialMixedCode D E F = LinearMap.range (codewordMap D E F) := by
  rfl

@[simp, grind =]
theorem mem_simplicialMixedCode_iff {m : ℕ} {D E F : Finset (Fin m)}
    {c : {l // l ∈ definingSet D E F} → DualNumber (ZMod 2)} :
    c ∈ simplicialMixedCode D E F ↔ ∃ a : MixedWord m, codewordMap D E F a = c :=
  LinearMap.mem_range

/-! ### 3. Generating Polynomial and Disjointness Lemmas (Section 2.3) -/

/-- Complement identity for the Chang–Hyun generating polynomial. -/
theorem simplicialGenPoly_add_compl_eq {m : ℕ} (Δ : Finset (Fin m → ZMod 2)) :
    simplicialGenPoly Δ + simplicialGenPoly Δᶜ =
      ∏ i : Fin m, (1 + (MvPolynomial.X i : MvPolynomial (Fin m) ℤ)) :=
  simplicialGenPoly_add_compl Δ

/-- Generating polynomial factorization for a single-generator binary simplicial complex. -/
theorem simplicialGenPoly_singleGen_eq {m : ℕ} (S : Finset (Fin m)) :
    simplicialGenPoly (singleGenSimplicialComplex S) =
      ∏ i ∈ S, (1 + (MvPolynomial.X i : MvPolynomial (Fin m) ℤ)) :=
  simplicialGenPoly_singleGenSimplicialComplex S

/-- Number of nonempty subsets of `Fin m` disjoint from `D`. -/
theorem card_nonempty_disjoint_eq {m : ℕ} (D : Finset (Fin m)) :
    (Finset.univ.filter fun X : Finset (Fin m) ↦ X.Nonempty ∧ disjointChar X D = 1).card =
      2 ^ (m - D.card) - 1 :=
  card_filter_nonempty_disjoint D

/-- Number of subsets of `Fin m` not disjoint from `D`. -/
theorem card_not_disjoint_eq {m : ℕ} (D : Finset (Fin m)) :
    (Finset.univ.filter fun X : Finset (Fin m) ↦ disjointChar X D = 0).card =
      2 ^ m - 2 ^ (m - D.card) :=
  card_filter_not_disjoint D

/-- Number of nonempty subsets of `Fin m` disjoint from both `D` and `E`. -/
theorem card_nonempty_disjoint_two_eq {m : ℕ} (D E : Finset (Fin m)) :
    (Finset.univ.filter fun X : Finset (Fin m) ↦
        X.Nonempty ∧ disjointChar X D * disjointChar X E = 1).card =
      2 ^ (m - (D ∪ E).card) - 1 :=
  card_filter_nonempty_disjoint_two D E

/-- Number of subsets of `Fin m` intersecting at least one of `D` or `E`. -/
theorem card_not_disjoint_two_eq {m : ℕ} (D E : Finset (Fin m)) :
    (Finset.univ.filter fun X : Finset (Fin m) ↦
        disjointChar X D * disjointChar X E = 0).card =
      2 ^ m - 2 ^ (m - (D ∪ E).card) :=
  card_filter_not_disjoint_two D E

/-- Closed-form count `T₀` in `ℤ` for symmetric-difference disjointness pairs. -/
theorem symmDiffPairCount_one_zero_eq (m : ℕ) (D E : Finset (Fin m)) :
    (symmDiffPairCount m D E 1 0 : ℤ) =
      (2 : ℤ) ^ m * ((2 : ℤ) ^ (m - E.card) - 1) +
        (2 : ℤ) ^ (m - D.card) *
          (1 + (2 : ℤ) ^ (m - (D ∪ E).card) - (2 : ℤ) ^ (m + 1 - E.card)) :=
  symmDiffPairCount_one_zero m D E

/-- Closed-form count `T₁` in `ℤ` for symmetric-difference disjointness pairs. -/
theorem symmDiffPairCount_one_one_eq (m : ℕ) (D E : Finset (Fin m)) :
    (symmDiffPairCount m D E 1 1 : ℤ) =
      2 * ((2 : ℤ) ^ (m - D.card) - 1) *
        ((2 : ℤ) ^ (m - E.card) - (2 : ℤ) ^ (m - (D ∪ E).card)) :=
  symmDiffPairCount_one_one m D E

/-- Closed-form count `T₂` in `ℤ` for symmetric-difference disjointness pairs. -/
theorem symmDiffPairCount_one_two_eq (m : ℕ) (D E : Finset (Fin m)) :
    (symmDiffPairCount m D E 1 2 : ℤ) =
      ((2 : ℤ) ^ (m - D.card) - 2) * ((2 : ℤ) ^ (m - (D ∪ E).card) - 1) :=
  symmDiffPairCount_one_two m D E

/-! ### 4. Character-Sum Lee Weight Formula (Equation (2)) -/

/-- Kronecker delta indicator `δ_{0, x}` in `ℤ`, equal to `1` when `x = 0` and `0` otherwise. -/
def kroneckerZero {α : Type*} [DecidableEq α] [Zero α] (x : α) : ℤ :=
  if x = 0 then 1 else 0

theorem kroneckerZero_def {α : Type*} [DecidableEq α] [Zero α] (x : α) :
    kroneckerZero x = if x = 0 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem kroneckerZero_zero {α : Type*} [DecidableEq α] [Zero α] :
    kroneckerZero (0 : α) = 1 := by
  simp [kroneckerZero]

@[simp, grind =]
theorem kroneckerZero_of_ne_zero {α : Type*} [DecidableEq α] [Zero α] {x : α} (hx : x ≠ 0) :
    kroneckerZero x = 0 := by
  simp [kroneckerZero, hx]

private lemma sum_compl_negOnePow_eq_kronecker {m : ℕ} (S : Finset (Fin m))
    (p : Fin m → ZMod 2) :
    (∑ t ∈ (singleGenSimplicialComplex S)ᶜ, (-1 : ℤ) ^ (p ⬝ᵥ t).val) =
      (2 : ℤ) ^ m * kroneckerZero p -
        (2 : ℤ) ^ S.card * disjointChar (wordSupport p) S := by
  rw [sum_negOnePow_dotProduct_compl_singleGenSimplicialComplex]
  by_cases hp : p = 0 <;> simp [hp, kroneckerZero]

private lemma sum_definingSet_triple_prod {m : ℕ} (D E F : Finset (Fin m))
    (g₁ g₂ g₃ : (Fin m → ZMod 2) → ℤ) :
    (∑ l : {l // l ∈ definingSet D E F}, g₁ l.1.bin * g₂ l.1.dualFst * g₃ l.1.dualSnd) =
      (∑ t₁ ∈ (singleGenSimplicialComplex D)ᶜ, g₁ t₁) *
        (∑ t₂ ∈ (singleGenSimplicialComplex E)ᶜ, g₂ t₂) *
        (∑ t₃ ∈ (singleGenSimplicialComplex F)ᶜ, g₃ t₃) := by
  have hrew : (∑ l : {l // l ∈ definingSet D E F}, g₁ l.1.bin * g₂ l.1.dualFst * g₃ l.1.dualSnd) =
      ∑ l : {l // l ∈ definingSet D E F},
        g₁ ((definingSetEquiv D E F l).1).1 *
          g₂ ((definingSetEquiv D E F l).2.1).1 *
          g₃ ((definingSetEquiv D E F l).2.2).1 := rfl
  rw [hrew, Fintype.sum_equiv (definingSetEquiv D E F) _
    (fun t ↦ g₁ t.1.1 * g₂ t.2.1.1 * g₃ t.2.2.1) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Finset.sum_coe_sort, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Character-sum formula for twice the Lee weight `2 * wt_L(c_a)` in `ℤ` (Equation (2)). -/
theorem two_mul_leeWeight_codewordMap {m : ℕ} (D E F : Finset (Fin m)) (a : MixedWord m) :
    2 * (leeWeight (codewordMap D E F a) : ℤ) =
      2 * ((definingSet D E F).card : ℤ) -
        ((2 : ℤ) ^ m * kroneckerZero a.bin -
          (2 : ℤ) ^ D.card * disjointChar (wordSupport a.bin) D) *
        ((2 : ℤ) ^ m * kroneckerZero a.dualSnd -
          (2 : ℤ) ^ E.card * disjointChar (wordSupport a.dualSnd) E) *
        ((2 : ℤ) ^ m * kroneckerZero a.dualFst -
          (2 : ℤ) ^ F.card * disjointChar (wordSupport a.dualFst) F) -
        ((2 : ℤ) ^ m * kroneckerZero a.bin -
          (2 : ℤ) ^ D.card * disjointChar (wordSupport a.bin) D) *
        ((2 : ℤ) ^ m * kroneckerZero (a.dualFst + a.dualSnd) -
          (2 : ℤ) ^ E.card * disjointChar (wordSupport (a.dualFst + a.dualSnd)) E) *
        ((2 : ℤ) ^ m * kroneckerZero a.dualFst -
          (2 : ℤ) ^ F.card * disjointChar (wordSupport a.dualFst) F) := by
  rw [two_mul_leeWeight_eq, Fintype.card_coe]
  have hsum1 :
      (∑ l : {l // l ∈ definingSet D E F}, (-1 : ℤ) ^ (codewordMap D E F a l).snd.val) =
        ((2 : ℤ) ^ m * kroneckerZero a.bin -
          (2 : ℤ) ^ D.card * disjointChar (wordSupport a.bin) D) *
        ((2 : ℤ) ^ m * kroneckerZero a.dualSnd -
          (2 : ℤ) ^ E.card * disjointChar (wordSupport a.dualSnd) E) *
        ((2 : ℤ) ^ m * kroneckerZero a.dualFst -
          (2 : ℤ) ^ F.card * disjointChar (wordSupport a.dualFst) F) := by
    have hterm : ∀ l : {l // l ∈ definingSet D E F},
        (-1 : ℤ) ^ (codewordMap D E F a l).snd.val =
          (-1 : ℤ) ^ (a.bin ⬝ᵥ l.1.bin).val *
            (-1 : ℤ) ^ (a.dualSnd ⬝ᵥ l.1.dualFst).val *
            (-1 : ℤ) ^ (a.dualFst ⬝ᵥ l.1.dualSnd).val := by
      intro l
      rw [codewordMap_apply, mixedInner_snd, negOnePow_zmod2_add, negOnePow_zmod2_add]
      ring
    simp_rw [hterm]
    rw [sum_definingSet_triple_prod D E F
      (fun t₁ ↦ (-1 : ℤ) ^ (a.bin ⬝ᵥ t₁).val)
      (fun t₂ ↦ (-1 : ℤ) ^ (a.dualSnd ⬝ᵥ t₂).val)
      (fun t₃ ↦ (-1 : ℤ) ^ (a.dualFst ⬝ᵥ t₃).val),
      sum_compl_negOnePow_eq_kronecker D a.bin,
      sum_compl_negOnePow_eq_kronecker E a.dualSnd,
      sum_compl_negOnePow_eq_kronecker F a.dualFst]
  have hsum2 : (∑ l : {l // l ∈ definingSet D E F},
      (-1 : ℤ) ^ ((codewordMap D E F a l).fst + (codewordMap D E F a l).snd).val) =
      ((2 : ℤ) ^ m * kroneckerZero a.bin -
        (2 : ℤ) ^ D.card * disjointChar (wordSupport a.bin) D) *
      ((2 : ℤ) ^ m * kroneckerZero (a.dualFst + a.dualSnd) -
        (2 : ℤ) ^ E.card * disjointChar (wordSupport (a.dualFst + a.dualSnd)) E) *
      ((2 : ℤ) ^ m * kroneckerZero a.dualFst -
        (2 : ℤ) ^ F.card * disjointChar (wordSupport a.dualFst) F) := by
    have hterm : ∀ l : {l // l ∈ definingSet D E F},
        (-1 : ℤ) ^ ((codewordMap D E F a l).fst + (codewordMap D E F a l).snd).val =
          (-1 : ℤ) ^ (a.bin ⬝ᵥ l.1.bin).val *
            (-1 : ℤ) ^ ((a.dualFst + a.dualSnd) ⬝ᵥ l.1.dualFst).val *
            (-1 : ℤ) ^ (a.dualFst ⬝ᵥ l.1.dualSnd).val := by
      intro l
      rw [codewordMap_apply, mixedInner_fst_add_snd, negOnePow_zmod2_add, negOnePow_zmod2_add]
    simp_rw [hterm]
    rw [sum_definingSet_triple_prod D E F
      (fun t₁ ↦ (-1 : ℤ) ^ (a.bin ⬝ᵥ t₁).val)
      (fun t₂ ↦ (-1 : ℤ) ^ ((a.dualFst + a.dualSnd) ⬝ᵥ t₂).val)
      (fun t₃ ↦ (-1 : ℤ) ^ (a.dualFst ⬝ᵥ t₃).val),
      sum_compl_negOnePow_eq_kronecker D a.bin,
      sum_compl_negOnePow_eq_kronecker E (a.dualFst + a.dualSnd),
      sum_compl_negOnePow_eq_kronecker F a.dualFst]
  rw [hsum1, hsum2]

/-- Exact rational Lee weight formula (Equation (2)) for `codewordMap D E F a`. -/
theorem leeWeight_codewordMap_eq {m : ℕ} (D E F : Finset (Fin m)) (a : MixedWord m) :
    (leeWeight (codewordMap D E F a) : ℚ) =
      ((definingSet D E F).card : ℚ) -
        (1 / 2 : ℚ) *
          (((2 : ℚ) ^ m * (kroneckerZero a.bin : ℚ) -
            (2 : ℚ) ^ D.card * (disjointChar (wordSupport a.bin) D : ℚ)) *
          ((2 : ℚ) ^ m * (kroneckerZero a.dualSnd : ℚ) -
            (2 : ℚ) ^ E.card * (disjointChar (wordSupport a.dualSnd) E : ℚ)) *
          ((2 : ℚ) ^ m * (kroneckerZero a.dualFst : ℚ) -
            (2 : ℚ) ^ F.card * (disjointChar (wordSupport a.dualFst) F : ℚ))) -
        (1 / 2 : ℚ) *
          (((2 : ℚ) ^ m * (kroneckerZero a.bin : ℚ) -
            (2 : ℚ) ^ D.card * (disjointChar (wordSupport a.bin) D : ℚ)) *
          ((2 : ℚ) ^ m * (kroneckerZero (a.dualFst + a.dualSnd) : ℚ) -
            (2 : ℚ) ^ E.card *
              (disjointChar (wordSupport (a.dualFst + a.dualSnd)) E : ℚ)) *
          ((2 : ℚ) ^ m * (kroneckerZero a.dualFst : ℚ) -
            (2 : ℚ) ^ F.card * (disjointChar (wordSupport a.dualFst) F : ℚ))) := by
  have hcast : (2 : ℚ) * (leeWeight (codewordMap D E F a) : ℚ) =
      (((2 * (leeWeight (codewordMap D E F a) : ℤ) : ℤ)) : ℚ) := by
    push_cast
    ring
  rw [two_mul_leeWeight_codewordMap D E F a] at hcast
  push_cast at hcast
  linarith

attribute [nolint defsWithUnderscore]
  MixedRing.bin MixedRing.dual instDecidableEqMixedRing instZeroMixedRing
  instAddMixedRing instNegMixedRing instSubMixedRing instAddCommGroupMixedRing
  instSMulMixedRing instModuleMixedRing MixedWord.bin MixedWord.dual
  instDecidableEqMixedWord MixedWord.ofTriple MixedWord.dualFst MixedWord.dualSnd
  MixedWord.tripleEquiv MixedWord.instFintype MixedWord.instZero MixedWord.instAdd
  MixedWord.instNeg MixedWord.instSub MixedWord.instAddCommGroup MixedWord.instSMul
  MixedWord.instModule MixedWord.piEquiv mixedInner definingSet definingSetEquiv
  codewordMap simplicialMixedCode kroneckerZero

end Papers.arxiv_2205_06470

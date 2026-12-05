module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Hines, "From a conjecture of Collatz
   to Thompson's group F, via a conjunction of Girard", arXiv:2202.04443,
   https://arxiv.org/abs/2202.04443. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04443.Basic
public import PaperLib.CategoryTheory.Operad.Basic
public import PaperLib.CategoryTheory.Operad.SyntaxTree
public import Mathlib.Basic.PEquiv
public import Mathlib.CategoryTheory.SingleObj

import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Endomorphism Operad, Free Planar Operad, Symmetric Inverse Monoid, and $\mu_{(k)}$

Formalization of Section 3 of Peter M. Hines, *"From a conjecture of Collatz to Thompson's group
$\mathcal{F}$, via a conjunction of Girard"* (`arXiv:2202.04443`), using standard Lean axioms:
$\mathrm{Endo}(\mathcal{S}(\mathbb{N}))$ (`L404-406`), free planar operad on $\star,\star_3$
(`freeOperad-lem`, `L408-412`), $\mathcal{I}(\mathbb{N})$ and the Collatz natural transformation
(`L500-513`), and generalized conjunctions $\mu_{(k)}$ (`stark-def`, `L520-527`).

## Formalization Notes
- Section 3.2 (`arXiv_version.tex:511`): prints `succ . Cz_R(k) = Cz_L(k) . succ`, reversing
  `Cz_L` and `Cz_R` relative to `Cz_L => Cz_R` (`L505`) and `1 + lambda^K(n) = rho^K(n + 1)`
  (`L508-509`); the true identity is `succ * Cz_L(k) = Cz_R(k) * succ` (`czSucc_mul_czLeft`).
- Lemma `freeOperad-lem` (`L408-412`): planar freeness holds at all arities
  (`evalStarTree_injective`) and symmetric injectivity holds for arities `< 6`
  (`starOperadHom_injective_of_lt_six`), failing at arity 6 (`starOperadHom_not_injective_six`).
-/

public section

namespace Papers.arxiv_2202_04443

open CategoryTheory

/-! ### 1. Generalized Conjunction $\mu_{(k)}$ -/

private lemma muK_inv_aux {k : ℕ} (hk : 0 < k) (F G : Fin k → Equiv.Perm ℕ)
    (hFG : ∀ r x, G r (F r x) = x) (n : ℕ) :
    let y := k * F ⟨n % k, Nat.mod_lt n hk⟩ (n / k) + n % k
    k * G ⟨y % k, Nat.mod_lt y hk⟩ (y / k) + y % k = n := by
  intro y; have hlt := Nat.mod_lt n hk
  have hmod : y % k = n % k := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hdiv : y / k = F ⟨n % k, hlt⟩ (n / k) := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hlt, Nat.add_zero]
  rw [show (⟨y % k, Nat.mod_lt y hk⟩ : Fin k) = ⟨n % k, hlt⟩ from Fin.ext hmod,
    hdiv, hFG, hmod, Nat.div_add_mod]

/-- Generalized `k`-ary conjunction $\mu_{(k)}(F) \in \mathcal{S}(\mathbb{N})$ for `0 < k`,
acting as `F (n % k)` on the residue class `k * ℕ + (n % k)`. -/
def muK (k : ℕ) (hk : 0 < k) (F : Fin k → Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun n := k * F ⟨n % k, Nat.mod_lt n hk⟩ (n / k) + n % k
  invFun n := k * (F ⟨n % k, Nat.mod_lt n hk⟩)⁻¹ (n / k) + n % k
  left_inv := muK_inv_aux hk F (fun r ↦ (F r)⁻¹) fun r x ↦ (F r).symm_apply_apply x
  right_inv := muK_inv_aux hk (fun r ↦ (F r)⁻¹) F fun r x ↦ (F r).apply_symm_apply x

/-- Pointwise evaluation formula for `muK`. -/
theorem muK_apply (k : ℕ) (hk : 0 < k) (F : Fin k → Equiv.Perm ℕ) (n : ℕ) :
    muK k hk F n = k * F ⟨n % k, Nat.mod_lt n hk⟩ (n / k) + n % k := by rfl

/-- Evaluation of `muK` on a residue-class representative `k * q + r.val`. -/
@[simp] theorem muK_mul_add (k : ℕ) (hk : 0 < k) (F : Fin k → Equiv.Perm ℕ)
    (q : ℕ) (r : Fin k) : muK k hk F (k * q + r.val) = k * F r q + r.val := by
  have hmod : (k * q + r.val) % k = r.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  rw [muK_apply, show (⟨(k * q + r.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = r from Fin.ext hmod,
    show (k * q + r.val) / k = q by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero],
    hmod]

/-- `muK` preserves the identity tuple. -/
@[simp] theorem muK_one (k : ℕ) (hk : 0 < k) : muK k hk (1 : Fin k → Equiv.Perm ℕ) = 1 := by
  ext n; rw [muK_apply, Pi.one_apply, Equiv.Perm.one_apply, Equiv.Perm.one_apply, Nat.div_add_mod]

/-- Functoriality of `muK`: `muK k hk (F * G) = muK k hk F * muK k hk G`. -/
theorem muK_mul (k : ℕ) (hk : 0 < k) (F G : Fin k → Equiv.Perm ℕ) :
    muK k hk (F * G) = muK k hk F * muK k hk G := by
  ext n; let r : Fin k := ⟨n % k, Nat.mod_lt n hk⟩; rw [(Nat.div_add_mod n k).symm]
  change muK k hk (F * G) (k * (n / k) + r.val) = muK k hk F (muK k hk G (k * (n / k) + r.val))
  rw [muK_mul_add, muK_mul_add, muK_mul_add, Pi.mul_apply, Equiv.Perm.mul_apply]

/-- Generalized conjunction $\mu_{(k)}$ as a group homomorphism. -/
def muKHom (k : ℕ) (hk : 0 < k) : (Fin k → Equiv.Perm ℕ) →* Equiv.Perm ℕ where
  toFun := muK k hk
  map_one' := muK_one k hk
  map_mul' := muK_mul k hk

/-- Evaluation of `muKHom`. -/
@[simp] theorem muKHom_apply (k : ℕ) (hk : 0 < k) (F : Fin k → Equiv.Perm ℕ) :
    muKHom k hk F = muK k hk F := by rfl

/-- Injectivity of `muKHom k hk` for every `0 < k`. -/
theorem muKHom_injective (k : ℕ) (hk : 0 < k) : Function.Injective (muKHom k hk) := fun F G h ↦ by
  funext r; ext q; have hq := DFunLike.congr_fun h (k * q + r.val)
  simp only [muKHom_apply, muK_mul_add] at hq
  exact Nat.mul_left_cancel hk (Nat.add_right_cancel hq)

/-- At `k = 1`, `muKHom 1` is evaluation at `0`. -/
theorem muKHom_one (F : Fin 1 → Equiv.Perm ℕ) : muKHom 1 Nat.one_pos F = F 0 := by
  ext n; rw [muKHom_apply, muK_apply,
    show (⟨n % 1, Nat.mod_lt n Nat.one_pos⟩ : Fin 1) = 0 from Subsingleton.elim _ _,
    Nat.mod_one, Nat.div_one, Nat.one_mul, Nat.add_zero]

/-- At `k = 2`, `muKHom 2` coincides with Girard's binary conjunction `⋆`. -/
theorem muKHom_two (F : Fin 2 → Equiv.Perm ℕ) : muKHom 2 (by omega) F = F 0 ⋆ F 1 := by
  ext n; rw [muKHom_apply, muK_apply, girardStar_apply]; split_ifs with h
  · rw [show (⟨n % 2, Nat.mod_lt n (by omega)⟩ : Fin 2) = 0 from Fin.ext h, h, Nat.add_zero]
  · have h1 : n % 2 = 1 := by omega
    rw [show (⟨n % 2, Nat.mod_lt n (by omega)⟩ : Fin 2) = 1 from Fin.ext h1, h1]

/-- At `k = 3`, `muKHom 3` coincides with the ternary conjunction `starThree`. -/
theorem muKHom_three (F : Fin 3 → Equiv.Perm ℕ) :
    muKHom 3 (by omega) F = starThree (F 0) (F 1) (F 2) := by
  ext n; rw [muKHom_apply, muK_apply, starThree_apply]; split_ifs with h0 h1
  · rw [show (⟨n % 3, Nat.mod_lt n (by omega)⟩ : Fin 3) = 0 from Fin.ext h0, h0, Nat.add_zero]
  · rw [show (⟨n % 3, Nat.mod_lt n (by omega)⟩ : Fin 3) = 1 from Fin.ext h1, h1]
  · have h2 : n % 3 = 2 := by omega
    rw [show (⟨n % 3, Nat.mod_lt n (by omega)⟩ : Fin 3) = 2 from Fin.ext h2, h2]

/-! ### 2. Endomorphism Operad of $\mathcal{S}(\mathbb{N})$ and Free Planar Operad -/

/-- The symmetric endomorphism operad $\mathrm{Endo}(\mathcal{S}(\mathbb{N}))$ in
$(\mathbf{Grp}, \times)$, with `I`-ary operations `(I → Equiv.Perm ℕ) →* Equiv.Perm ℕ`. -/
@[expose] def permEndoOperad : Operad.{0} where
  Op I := (I → Equiv.Perm ℕ) →* Equiv.Perm ℕ
  unit := { toFun := fun f ↦ f PUnit.unit, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  reindex e θ :=
    { toFun := fun f ↦ θ (fun i ↦ f (e.symm i)), map_one' := θ.map_one
      map_mul' := fun f g ↦ θ.map_mul (fun i ↦ f (e.symm i)) (fun i ↦ g (e.symm i)) }
  comp θ φ :=
    { toFun := fun f ↦ θ (fun i ↦ φ i (fun j ↦ f ⟨i, j⟩))
      map_one' := by change θ (fun i ↦ φ i 1) = 1; simp only [map_one]; exact θ.map_one
      map_mul' := fun f g ↦ by
        have h : (fun i ↦ φ i (fun j ↦ (f * g) ⟨i, j⟩)) =
            (fun i ↦ φ i (fun j ↦ f ⟨i, j⟩)) * (fun i ↦ φ i (fun j ↦ g ⟨i, j⟩)) :=
          funext fun i ↦ (φ i).map_mul (fun j ↦ f ⟨i, j⟩) (fun j ↦ g ⟨i, j⟩)
        change θ (fun i ↦ φ i (fun j ↦ (f * g) ⟨i, j⟩)) = _; rw [h, θ.map_mul] }
  reindex_refl _ := MonoidHom.ext fun _ ↦ rfl
  reindex_trans _ _ _ := MonoidHom.ext fun _ ↦ rfl
  comp_assoc _ _ _ := MonoidHom.ext fun _ ↦ rfl
  unit_comp _ := MonoidHom.ext fun _ ↦ rfl
  comp_unit _ := MonoidHom.ext fun _ ↦ rfl
  reindex_comp {I I'} _ _ σ {J} _ θ φ := MonoidHom.ext fun f ↦ by
    change θ (fun i ↦ φ (σ (σ.symm i)) (fun j ↦ f ⟨σ.symm i, j⟩)) =
      θ (fun i ↦ φ i (fun j ↦ f ((Equiv.sigmaCongrLeft σ).symm ⟨i, j⟩)))
    congr 1; funext i; have hi := σ.apply_symm_apply i
    generalize hσ : σ.symm i = i' at hi ⊢; subst hi; congr 1; funext j; congr 1
    apply (Equiv.sigmaCongrLeft σ).injective; simp [Equiv.sigmaCongrLeft_apply]
  comp_reindex _ _ _ := MonoidHom.ext fun _ ↦ rfl

/-- Underlying group homomorphism of an operation in `permEndoOperad`. -/
@[expose] def permEndoToHom {I : Type} [Finite I] (θ : permEndoOperad.Op I) :
    (I → Equiv.Perm ℕ) →* Equiv.Perm ℕ := θ

/-- Evaluation of the unit operation of `permEndoOperad`. -/
@[simp] theorem permEndoOperad_unit_apply (f : PUnit → Equiv.Perm ℕ) :
    permEndoToHom permEndoOperad.unit f = f PUnit.unit := by rfl

/-- Evaluation of a reindexed operation in `permEndoOperad`. -/
@[simp] theorem permEndoOperad_reindex_apply {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (θ : permEndoOperad.Op I) (f : I' → Equiv.Perm ℕ) :
    permEndoToHom (permEndoOperad.reindex e θ) f =
      permEndoToHom θ (fun i ↦ f (e.symm i)) := by rfl

/-- Evaluation of a composed operation in `permEndoOperad`. -/
@[simp] theorem permEndoOperad_comp_apply {I : Type} [Finite I]
    {J : I → Type} [∀ i, Finite (J i)] (θ : permEndoOperad.Op I)
    (φ : ∀ i, permEndoOperad.Op (J i)) (f : (Σ i, J i) → Equiv.Perm ℕ) :
    permEndoToHom (permEndoOperad.comp θ φ) f =
      permEndoToHom θ (fun i ↦ permEndoToHom (φ i) (fun j ↦ f ⟨i, j⟩)) := by rfl

/-- Girard's binary conjunction `⋆` as a binary operation in `permEndoOperad`. -/
def girardStarOperadOp : (Fin 2 → Equiv.Perm ℕ) →* Equiv.Perm ℕ where
  toFun f := f 0 ⋆ f 1
  map_one' := girardStar_one_one
  map_mul' f g := girardStar_mul (f 0) (f 1) (g 0) (g 1)

/-- Evaluation formula for `girardStarOperadOp`. -/
@[simp] theorem girardStarOperadOp_apply (f : Fin 2 → Equiv.Perm ℕ) :
    girardStarOperadOp f = f 0 ⋆ f 1 := by rfl

/-- Injectivity of `girardStarOperadOp`. -/
theorem girardStarOperadOp_injective : Function.Injective girardStarOperadOp := fun f g h ↦
  muKHom_injective 2 (by omega) (by rw [muKHom_two, muKHom_two]; exact h)

/-- Ternary generalized conjunction `⋆₃` as a ternary operation in `permEndoOperad`. -/
def starThreeOperadOp : (Fin 3 → Equiv.Perm ℕ) →* Equiv.Perm ℕ where
  toFun f := starThree (f 0) (f 1) (f 2)
  map_one' := starThree_one
  map_mul' f g := starThree_mul (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)

/-- Evaluation formula for `starThreeOperadOp`. -/
@[simp] theorem starThreeOperadOp_apply (f : Fin 3 → Equiv.Perm ℕ) :
    starThreeOperadOp f = starThree (f 0) (f 1) (f 2) := by rfl

/-- Injectivity of `starThreeOperadOp`. -/
theorem starThreeOperadOp_injective : Function.Injective starThreeOperadOp := fun f g h ↦
  muKHom_injective 3 (by omega) (by rw [muKHom_three, muKHom_three]; exact h)

/-- Graded generator signature for the operad generated by `⋆` (arity 2) and `⋆₃` (arity 3). -/
inductive StarGen : ℕ → Type 0
  /-- Binary generator representing Girard's conjunction `⋆`. -/
  | two : StarGen 2
  /-- Ternary generator representing the ternary conjunction `⋆₃`. -/
  | three : StarGen 3

/-- Assignment of `StarGen` generators to their operations in `permEndoOperad`. -/
def starGenToOperad : ∀ n : ℕ, StarGen n → permEndoOperad.Op (Fin n)
  | _, .two => girardStarOperadOp
  | _, .three => starThreeOperadOp

/-- `starGenToOperad` sends `.two` to `girardStarOperadOp`. -/
@[simp] theorem starGenToOperad_two : starGenToOperad 2 .two = girardStarOperadOp := by rfl

/-- `starGenToOperad` sends `.three` to `starThreeOperadOp`. -/
@[simp] theorem starGenToOperad_three : starGenToOperad 3 .three = starThreeOperadOp := by rfl

private lemma starGen_pos : ∀ {n : ℕ}, StarGen n → 0 < n
  | _, .two => by omega
  | _, .three => by omega
private lemma starGenToOperad_eq_muK :
    ∀ {n : ℕ} (g : StarGen n), permEndoToHom (starGenToOperad n g) = muKHom n (starGen_pos g)
  | _, .two => MonoidHom.ext fun f ↦ (muKHom_two f).symm
  | _, .three => MonoidHom.ext fun f ↦ (muKHom_three f).symm

/-- Universal operad morphism `Operad.planarFree StarGen ⟶ permEndoOperad`. -/
noncomputable def starOperadHom : Operad.planarFree StarGen ⟶ permEndoOperad :=
  Operad.planarFreeLift starGenToOperad

/-- Definitional expansion of `starOperadHom`. -/
theorem starOperadHom_def : starOperadHom = Operad.planarFreeLift starGenToOperad := by rfl

/-- Left-to-right leaf count of a syntax tree over `StarGen`. -/
@[expose] def starLeafCount : Operad.SyntaxTree StarGen → ℕ
  | .leaf => 1
  | .node .two c => starLeafCount (c 0) + starLeafCount (c 1)
  | .node .three c => starLeafCount (c 0) + starLeafCount (c 1) + starLeafCount (c 2)

/-- Leaf count of `SyntaxTree.leaf` is `1`. -/
@[simp] theorem starLeafCount_leaf : starLeafCount .leaf = 1 := by rfl

/-- Leaf count of a binary node is the sum of its two child leaf counts. -/
@[simp] theorem starLeafCount_node_two (c : Fin 2 → Operad.SyntaxTree StarGen) :
    starLeafCount (.node .two c) = starLeafCount (c 0) + starLeafCount (c 1) := by rfl

/-- Leaf count of a ternary node is the sum of its three child leaf counts. -/
@[simp] theorem starLeafCount_node_three (c : Fin 3 → Operad.SyntaxTree StarGen) :
    starLeafCount (.node .three c) =
      starLeafCount (c 0) + starLeafCount (c 1) + starLeafCount (c 2) := by rfl

/-- Every syntax tree over `StarGen` has strictly positive leaf count. -/
theorem starLeafCount_pos : ∀ t : Operad.SyntaxTree StarGen, 0 < starLeafCount t
  | .leaf => Nat.one_pos
  | .node .two c => Nat.add_pos_left (starLeafCount_pos (c 0)) _
  | .node .three c => Nat.add_pos_left (Nat.add_pos_left (starLeafCount_pos (c 0)) _) _

private def finAddEquiv (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) where
  toFun | .inl i => ⟨i.val, Nat.lt_add_right b i.isLt⟩
        | .inr j => ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩
  invFun i := if h : i.val < a then .inl ⟨i.val, h⟩ else .inr ⟨i.val - a, by omega⟩
  left_inv | .inl i => by dsimp only; simp [i.isLt]
           | .inr j => by dsimp only; simp [show ¬(a + j.val < a) by omega]
  right_inv i := by
    dsimp only; by_cases h : i.val < a
    · simp only [h, dite_true]
    · simp only [h, dite_false]; ext; dsimp only; omega
private def sigmaFinTwoEquiv (α : Fin 2 → Type) : (Σ k : Fin 2, α k) ≃ α 0 ⊕ α 1 where
  toFun | ⟨⟨0, _⟩, x⟩ => .inl x | ⟨⟨1, _⟩, x⟩ => .inr x
  invFun | .inl x => ⟨0, x⟩ | .inr x => ⟨1, x⟩
  left_inv := by rintro ⟨⟨k, hk⟩, x⟩; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
  right_inv | .inl _ => rfl | .inr _ => rfl
private def sigmaFinThreeEquiv (α : Fin 3 → Type) : (Σ k : Fin 3, α k) ≃ (α 0 ⊕ α 1) ⊕ α 2 where
  toFun | ⟨⟨0, _⟩, x⟩ => .inl (.inl x) | ⟨⟨1, _⟩, x⟩ => .inl (.inr x) | ⟨⟨2, _⟩, x⟩ => .inr x
  invFun | .inl (.inl x) => ⟨0, x⟩ | .inl (.inr x) => ⟨1, x⟩ | .inr x => ⟨2, x⟩
  left_inv := by
    rintro ⟨⟨k, hk⟩, x⟩; rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> rfl
  right_inv | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl

/-- Canonical left-to-right bijection `t.Leaves ≃ Fin (starLeafCount t)`. -/
def starLeavesFin : (t : Operad.SyntaxTree StarGen) → t.Leaves ≃ Fin (starLeafCount t)
  | .leaf =>
      { toFun := fun _ ↦ ⟨0, Nat.one_pos⟩, invFun := fun _ ↦ PUnit.unit, left_inv := fun _ ↦ rfl
        right_inv := fun i ↦ Fin.ext (by
          change 0 = i.val; have := i.isLt; simp only [starLeafCount_leaf] at this; omega) }
  | .node .two c => (sigmaFinTwoEquiv fun k ↦ (c k).Leaves).trans
      ((Equiv.sumCongr (starLeavesFin (c 0)) (starLeavesFin (c 1))).trans (finAddEquiv _ _))
  | .node .three c => (sigmaFinThreeEquiv fun k ↦ (c k).Leaves).trans
      ((Equiv.sumCongr ((Equiv.sumCongr (starLeavesFin (c 0)) (starLeavesFin (c 1))).trans
        (finAddEquiv _ _)) (starLeavesFin (c 2))).trans (finAddEquiv _ _))

/-- Ordered planar evaluation of `t : Operad.SyntaxTree StarGen` in `permEndoOperad`. -/
noncomputable def evalStarTree (t : Operad.SyntaxTree StarGen) :
    (Fin (starLeafCount t) → Equiv.Perm ℕ) →* Equiv.Perm ℕ :=
  permEndoToHom (starOperadHom.app (Operad.planarFreeMk t (starLeavesFin t).symm))

/-- Definitional expansion of `evalStarTree` in terms of `starOperadHom`. -/
theorem evalStarTree_def (t : Operad.SyntaxTree StarGen) :
    evalStarTree t =
      permEndoToHom (starOperadHom.app (Operad.planarFreeMk t (starLeavesFin t).symm)) := by rfl

/-- `evalStarTree` on `SyntaxTree.leaf` evaluates its single input permutation. -/
@[simp] theorem evalStarTree_leaf (f : Fin 1 → Equiv.Perm ℕ) :
    evalStarTree .leaf f = f 0 := by rfl

/-- `evalStarTree` on a binary node applies Girard's conjunction `⋆` to its child evaluations. -/
theorem evalStarTree_node_two (c : Fin 2 → Operad.SyntaxTree StarGen)
    (f : Fin (starLeafCount (.node .two c)) → Equiv.Perm ℕ) :
    evalStarTree (.node .two c) f =
      evalStarTree (c 0) (fun i ↦ f ⟨i.val, Nat.lt_add_right _ i.isLt⟩) ⋆
        evalStarTree (c 1) (fun j ↦ f ⟨starLeafCount (c 0) + j.val,
          Nat.add_lt_add_left j.isLt _⟩) := by rfl

/-- `evalStarTree` on a ternary node applies `starThree` to its three child evaluations. -/
theorem evalStarTree_node_three (c : Fin 3 → Operad.SyntaxTree StarGen)
    (f : Fin (starLeafCount (.node .three c)) → Equiv.Perm ℕ) :
    evalStarTree (.node .three c) f = starThree
      (evalStarTree (c 0) (fun i ↦ f ⟨i.val, by dsimp [starLeafCount]; omega⟩))
      (evalStarTree (c 1) (fun j ↦ f ⟨starLeafCount (c 0) + j.val,
        by dsimp [starLeafCount]; omega⟩))
      (evalStarTree (c 2) (fun k ↦ f ⟨starLeafCount (c 0) + starLeafCount (c 1) + k.val,
        by dsimp [starLeafCount]; omega⟩)) := by rfl

/-! #### Leaf Invariants, Planar Freeness, Bounded-Arity Injectivity, and Arity-6 Collision -/

private noncomputable abbrev evalTree (t : Operad.SyntaxTree StarGen) :
    (t.Leaves → Equiv.Perm ℕ) →* Equiv.Perm ℕ :=
  permEndoToHom (Operad.SyntaxTree.eval starGenToOperad t)
private def leafStride : (t : Operad.SyntaxTree StarGen) → t.Leaves → ℕ
  | .leaf, _ => 1
  | .node (n := n) _ c, ⟨k, ℓ⟩ => n * leafStride (c k) ℓ
private def leafOffset : (t : Operad.SyntaxTree StarGen) → t.Leaves → ℕ
  | .leaf, _ => 0
  | .node (n := n) _ c, ⟨k, ℓ⟩ => n * leafOffset (c k) ℓ + k.val
private def firstLeaf : (t : Operad.SyntaxTree StarGen) → t.Leaves
  | .leaf => PUnit.unit
  | .node g c => ⟨⟨0, starGen_pos g⟩, firstLeaf (c ⟨0, starGen_pos g⟩)⟩
private lemma leafStride_pos : ∀ (t : Operad.SyntaxTree StarGen) (ℓ : t.Leaves),
    0 < leafStride t ℓ
  | .leaf, _ => Nat.one_pos
  | .node g c, ⟨k, ℓ⟩ => Nat.mul_pos (starGen_pos g) (leafStride_pos (c k) ℓ)
private lemma leafOffset_lt_stride : ∀ (t : Operad.SyntaxTree StarGen) (ℓ : t.Leaves),
    leafOffset t ℓ < leafStride t ℓ
  | .leaf, _ => Nat.one_pos
  | .node (n := n) _ c, ⟨k, ℓ⟩ => by
      have h := leafOffset_lt_stride (c k) ℓ; dsimp only [leafOffset, leafStride]
      have h1 := Nat.add_lt_add_left k.isLt (n * leafOffset (c k) ℓ)
      have h2 := Nat.mul_le_mul_left n h; rw [Nat.mul_succ] at h2; omega
private lemma leafOffset_firstLeaf : ∀ (t : Operad.SyntaxTree StarGen),
    leafOffset t (firstLeaf t) = 0
  | .leaf => rfl
  | .node g c => by
      dsimp only [firstLeaf, leafOffset]
      rw [leafOffset_firstLeaf (c ⟨0, starGen_pos g⟩), Nat.mul_zero, Nat.add_zero]
private lemma starLeavesFin_firstLeaf : ∀ (t : Operad.SyntaxTree StarGen),
    (starLeavesFin t (firstLeaf t)).val = 0
  | .leaf => rfl
  | .node .two c => starLeavesFin_firstLeaf (c 0)
  | .node .three c => starLeavesFin_firstLeaf (c 0)
private noncomputable def singleAt {I : Type} (ℓ : I) (σ : Equiv.Perm ℕ) : I → Equiv.Perm ℕ := by
  classical exact fun q ↦ if q = ℓ then σ else 1
private lemma singleAt_self {I : Type} (ℓ : I) (σ : Equiv.Perm ℕ) : singleAt ℓ σ ℓ = σ := by
  classical simp [singleAt]
private lemma singleAt_ne {I : Type} {ℓ q : I} (h : q ≠ ℓ) (σ : Equiv.Perm ℕ) :
    singleAt ℓ σ q = 1 := by classical simp [singleAt, h]

private lemma muK_singleAt_step {k M r : ℕ} (hk : 0 < k) (d : Fin k)
    (g σ : Equiv.Perm ℕ) (hg : ∀ q, g q = if q % M = r then M * σ (q / M) + r else q) (x : ℕ) :
    muK k hk (singleAt d g) x =
      if x % (k * M) = k * r + d.val then (k * M) * σ (x / (k * M)) + (k * r + d.val) else x := by
  have hx : x = k * (x / k) + x % k := (Nat.div_add_mod x k).symm
  rw [muK_apply, show x % (k * M) = k * ((x / k) % M) + x % k by rw [Nat.mod_mul, Nat.add_comm],
    ← Nat.div_div_eq_div_mul]
  by_cases hd : (⟨x % k, Nat.mod_lt x hk⟩ : Fin k) = d
  · rw [hd, singleAt_self, hg (x / k)]; have hxk : x % k = d.val := congrArg Fin.val hd
    split_ifs with ha hb hc
    · rw [hxk, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    · exact absurd (by rw [ha, hxk]) hb
    · exact absurd (Nat.mul_left_cancel hk (Nat.add_right_cancel (hxk ▸ hc))) ha
    · exact hx.symm
  · rw [singleAt_ne hd, Equiv.Perm.one_apply]; split_ifs with hb
    · have hmodk := congrArg (· % k) hb
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt x hk),
        Nat.mod_eq_of_lt d.isLt] at hmodk; exact absurd (Fin.ext hmodk) hd
    · exact hx.symm

private lemma eval_singleAt :
    ∀ (t : Operad.SyntaxTree StarGen) (ℓ : t.Leaves) (σ : Equiv.Perm ℕ) (x : ℕ),
      evalTree t (singleAt ℓ σ) x =
        if x % leafStride t ℓ = leafOffset t ℓ then
          leafStride t ℓ * σ (x / leafStride t ℓ) + leafOffset t ℓ
        else x
  | .leaf, ℓ, σ, x => by
      have h : (PUnit.unit : Operad.SyntaxTree.leaf.Leaves) = ℓ := Subsingleton.elim _ _
      change singleAt ℓ σ PUnit.unit x = _; rw [h, singleAt_self]
      simp [leafStride, leafOffset, Nat.mod_one]
  | .node (n := n) g c, ⟨k, ℓ⟩, σ, x => by
      change permEndoToHom (starGenToOperad n g) (fun j ↦ evalTree (c j)
        (fun q ↦ singleAt (⟨k, ℓ⟩ : (Operad.SyntaxTree.node g c).Leaves) σ ⟨j, q⟩)) x = _
      rw [starGenToOperad_eq_muK g, muKHom_apply]
      have harg : (fun j : Fin n ↦ evalTree (c j)
          (fun q ↦ singleAt (⟨k, ℓ⟩ : (Operad.SyntaxTree.node g c).Leaves) σ ⟨j, q⟩)) =
          singleAt k (evalTree (c k) (singleAt ℓ σ)) := funext fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; rw [singleAt_self]; congr 1; funext q; by_cases hq : q = ℓ
          · subst hq; rw [singleAt_self, singleAt_self]
          · have hne : (⟨j, q⟩ : (Operad.SyntaxTree.node g c).Leaves) ≠ ⟨j, ℓ⟩ :=
              fun heq ↦ hq (eq_of_heq (Sigma.mk.inj heq).2)
            rw [singleAt_ne hne, singleAt_ne hq]
        · rw [singleAt_ne hjk, show (fun q : (c j).Leaves ↦
              singleAt (⟨k, ℓ⟩ : (Operad.SyntaxTree.node g c).Leaves) σ ⟨j, q⟩) = 1 from
            funext fun _ ↦ singleAt_ne (I := (Operad.SyntaxTree.node g c).Leaves)
              (fun heq ↦ hjk (Sigma.mk.inj heq).1) σ, map_one]
      exact (congrArg (fun F ↦ muK n (starGen_pos g) F x) harg).trans
        (muK_singleAt_step (starGen_pos g) k _ σ (eval_singleAt (c k) ℓ σ) x)

private lemma eval_singleAt_swap (t : Operad.SyntaxTree StarGen) (ℓ : t.Leaves) :
    evalTree t (singleAt ℓ (Equiv.swap 0 1)) =
      Equiv.swap (leafOffset t ℓ) (leafStride t ℓ + leafOffset t ℓ) := by
  ext x; rw [eval_singleAt]; have hM := leafStride_pos t ℓ; have hr := leafOffset_lt_stride t ℓ
  set M := leafStride t ℓ; set r := leafOffset t ℓ; split_ifs with hmod
  · have hx : x = M * (x / M) + r := by rw [← hmod, Nat.div_add_mod]
    by_cases h0 : x / M = 0
    · rw [h0, Nat.mul_zero, Nat.zero_add] at hx
      rw [h0, hx, Equiv.swap_apply_left, Equiv.swap_apply_left]; omega
    · by_cases h1 : x / M = 1
      · rw [h1, Nat.mul_one] at hx
        rw [h1, hx, Equiv.swap_apply_right, Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne
          (fun heq ↦ h0 (by rw [heq, Nat.div_eq_of_lt hr]))
          (fun heq ↦ by have hd := Nat.add_div_left r hM; rw [Nat.div_eq_of_lt hr] at hd
                        rw [heq] at h1; omega), ← hx]
  · rw [Equiv.swap_apply_of_ne_of_ne (fun heq ↦ hmod (by rw [heq, Nat.mod_eq_of_lt hr]))
      (fun heq ↦ hmod (by rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hr]))]

private lemma leaf_invariants_eq_of_equiv {t₁ t₂ : Operad.SyntaxTree StarGen}
    (σ : t₁.Leaves ≃ t₂.Leaves) (h : ∀ f, evalTree t₁ f = evalTree t₂ (f ∘ σ.symm))
    (ℓ : t₁.Leaves) :
    leafStride t₁ ℓ = leafStride t₂ (σ ℓ) ∧ leafOffset t₁ ℓ = leafOffset t₂ (σ ℓ) := by
  have hswap := h (singleAt ℓ (Equiv.swap 0 1))
  rw [show singleAt ℓ (Equiv.swap 0 1) ∘ σ.symm = singleAt (σ ℓ) (Equiv.swap 0 1) from
    funext fun q ↦ by
      by_cases hq : q = σ ℓ
      · subst hq; simp [Function.comp_apply, singleAt_self]
      · simp [Function.comp_apply, singleAt_ne hq,
          singleAt_ne (fun heq : σ.symm q = ℓ ↦ hq (by rw [← heq, Equiv.apply_symm_apply]))],
    eval_singleAt_swap, eval_singleAt_swap] at hswap
  have hM₁ := leafStride_pos t₁ ℓ; have hM₂ := leafStride_pos t₂ (σ ℓ)
  set r₁ := leafOffset t₁ ℓ; set M₁ := leafStride t₁ ℓ
  set r₂ := leafOffset t₂ (σ ℓ); set M₂ := leafStride t₂ (σ ℓ)
  have hr₁ : Equiv.swap r₂ (M₂ + r₂) r₁ = M₁ + r₁ := by rw [← hswap, Equiv.swap_apply_left]
  have hMr₁ : Equiv.swap r₂ (M₂ + r₂) (M₁ + r₁) = r₁ := by rw [← hswap, Equiv.swap_apply_right]
  have h1 : r₁ = r₂ ∨ r₁ = M₂ + r₂ := by
    by_contra hc; push Not at hc; rw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2] at hr₁; omega
  have h2 : M₁ + r₁ = r₂ ∨ M₁ + r₁ = M₂ + r₂ := by
    by_contra hc; push Not at hc; rw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2] at hMr₁; omega
  omega

private lemma sigma_mk_eqRec {ι : Type} {α : ι → Type} {k : ι} (p : Σ j, α j) (hp : p.1 = k) :
    (⟨k, hp ▸ p.2⟩ : Σ j, α j) = p := by cases p; subst hp; rfl
private lemma eqRec_snd_of_eq {ι : Type} {α : ι → Type} {k : ι} {x : α k}
    {p : Σ j, α j} (hp : p.1 = k) (hpx : p = ⟨k, x⟩) : hp ▸ p.2 = x := by subst hpx; rfl
private lemma sigma_symm_fst {m : ℕ} {α β : Fin m → Type} (σ : (Σ k, α k) ≃ (Σ k, β k))
    (h : ∀ k x, (σ ⟨k, x⟩).1 = k) (k : Fin m) (y : β k) : (σ.symm ⟨k, y⟩).1 = k := by
  have h1 := h (σ.symm ⟨k, y⟩).1 (σ.symm ⟨k, y⟩).2; rw [Sigma.eta, Equiv.apply_symm_apply] at h1
  exact h1.symm
private def sigmaEquivFiber {m : ℕ} {α β : Fin m → Type} (σ : (Σ k, α k) ≃ (Σ k, β k))
    (h : ∀ k x, (σ ⟨k, x⟩).1 = k) (k : Fin m) : α k ≃ β k where
  toFun x := (h k x) ▸ (σ ⟨k, x⟩).2
  invFun y := (sigma_symm_fst σ h k y) ▸ (σ.symm ⟨k, y⟩).2
  left_inv x := eqRec_snd_of_eq _ (by rw [sigma_mk_eqRec _ (h k x), Equiv.symm_apply_apply])
  right_inv y := eqRec_snd_of_eq _
    (by rw [sigma_mk_eqRec _ (sigma_symm_fst σ h k y), Equiv.apply_symm_apply])
private lemma sigmaEquivFiber_mk {m : ℕ} {α β : Fin m → Type} (σ : (Σ k, α k) ≃ (Σ k, β k))
    (h : ∀ k x, (σ ⟨k, x⟩).1 = k) (k : Fin m) (x : α k) :
    (⟨k, sigmaEquivFiber σ h k x⟩ : Σ j, β j) = σ ⟨k, x⟩ := sigma_mk_eqRec (σ ⟨k, x⟩) (h k x)
private lemma sigmaEquivFiber_symm_mk {m : ℕ} {α β : Fin m → Type}
    (σ : (Σ k, α k) ≃ (Σ k, β k)) (h : ∀ k x, (σ ⟨k, x⟩).1 = k) (k : Fin m) (y : β k) :
    (⟨k, (sigmaEquivFiber σ h k).symm y⟩ : Σ j, α j) = σ.symm ⟨k, y⟩ :=
  σ.injective (by rw [Equiv.apply_symm_apply, ← sigmaEquivFiber_mk σ h k, Equiv.apply_symm_apply])
private lemma eval_node_child_eq {m : ℕ} {g : StarGen m}
    (c₁ c₂ : Fin m → Operad.SyntaxTree StarGen)
    (σ : (Operad.SyntaxTree.node g c₁).Leaves ≃ (Operad.SyntaxTree.node g c₂).Leaves)
    (hb : ∀ k x, (σ ⟨k, x⟩).1 = k)
    (heval : ∀ f, evalTree (.node g c₁) f = evalTree (.node g c₂) (f ∘ σ.symm))
    (k : Fin m) (f : (c₁ k).Leaves → Equiv.Perm ℕ) :
    evalTree (c₁ k) f = evalTree (c₂ k) (f ∘ (sigmaEquivFiber σ hb k).symm) := by
  let F : (Operad.SyntaxTree.node g c₁).Leaves → Equiv.Perm ℕ :=
    fun p ↦ if hp : p.1 = k then f (hp ▸ p.2) else 1
  have hF := heval F
  change permEndoToHom (starGenToOperad m g) _ = permEndoToHom (starGenToOperad m g) _ at hF
  rw [starGenToOperad_eq_muK g] at hF
  have hinj := congrFun (muKHom_injective m (starGen_pos g) hF) k
  rw [show (fun x : (c₁ k).Leaves ↦ F ⟨k, x⟩) = f from funext fun _ ↦ by simp [F],
    show (fun y : (c₂ k).Leaves ↦ (F ∘ σ.symm) ⟨k, y⟩) = f ∘ (sigmaEquivFiber σ hb k).symm from
      funext fun y ↦ by
        change F (σ.symm ⟨k, y⟩) = _
        rw [show σ.symm ⟨k, y⟩ = ⟨k, (sigmaEquivFiber σ hb k).symm y⟩ from
          (sigmaEquivFiber_symm_mk σ hb k y).symm]; simp [F]] at hinj
  exact hinj

private lemma leafCount_eq_of_equiv {t₁ t₂ : Operad.SyntaxTree StarGen}
    (σ : t₁.Leaves ≃ t₂.Leaves) : starLeafCount t₁ = starLeafCount t₂ := by
  simpa only [Fintype.card_fin] using
    Fintype.card_congr ((starLeavesFin t₁).symm.trans (σ.trans (starLeavesFin t₂)))
private lemma leafCount_node_ge_two : ∀ {n : ℕ} (g : StarGen n)
    (c : Fin n → Operad.SyntaxTree StarGen), 2 ≤ starLeafCount (.node g c)
  | _, .two, c => by
      have := starLeafCount_pos (c 0); have := starLeafCount_pos (c 1)
      dsimp [starLeafCount]; omega
  | _, .three, c => by
      have := starLeafCount_pos (c 0); have := starLeafCount_pos (c 1)
      have := starLeafCount_pos (c 2); dsimp [starLeafCount]; omega
private lemma block_of_same_gen {n : ℕ} (g : StarGen n)
    (c₁ c₂ : Fin n → Operad.SyntaxTree StarGen)
    (σ : (Operad.SyntaxTree.node g c₁).Leaves ≃ (Operad.SyntaxTree.node g c₂).Leaves)
    (heval : ∀ f, evalTree (.node g c₁) f = evalTree (.node g c₂) (f ∘ σ.symm)) :
    ∀ k x, (σ ⟨k, x⟩).1 = k := fun k x ↦ by
  have ho := (leaf_invariants_eq_of_equiv σ heval ⟨k, x⟩).2
  cases hp : σ ⟨k, x⟩ with | mk j y =>
  rw [hp] at ho; dsimp only [leafOffset] at ho
  have hmod := congrArg (· % n) ho
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
  exact Fin.ext hmod.symm
private lemma eval_symm {t₁ t₂ : Operad.SyntaxTree StarGen} (σ : t₁.Leaves ≃ t₂.Leaves)
    (heval : ∀ f, evalTree t₁ f = evalTree t₂ (f ∘ σ.symm)) (f : t₂.Leaves → Equiv.Perm ℕ) :
    evalTree t₂ f = evalTree t₁ (f ∘ σ) := by
  have h1 := heval (f ∘ σ)
  rw [show (f ∘ σ) ∘ σ.symm = f from funext fun q ↦ congrArg f (σ.apply_symm_apply q)] at h1
  exact h1.symm

private lemma eval_injective_of_sep
    (P : ∀ (t₁ t₂ : Operad.SyntaxTree StarGen), (t₁.Leaves ≃ t₂.Leaves) → Prop)
    (hsym : ∀ {t₁ t₂} (σ : t₁.Leaves ≃ t₂.Leaves), P t₁ t₂ σ → P t₂ t₁ σ.symm)
    (hchild : ∀ {n} (g : StarGen n) (c₁ c₂ : Fin n → Operad.SyntaxTree StarGen)
      (σ : (Operad.SyntaxTree.node g c₁).Leaves ≃ (Operad.SyntaxTree.node g c₂).Leaves)
      (hb : ∀ k x, (σ ⟨k, x⟩).1 = k),
      P (.node g c₁) (.node g c₂) σ → ∀ k, P (c₁ k) (c₂ k) (sigmaEquivFiber σ hb k))
    (hsep : ∀ (c₁ : Fin 2 → Operad.SyntaxTree StarGen) (c₂ : Fin 3 → Operad.SyntaxTree StarGen)
      (σ : (Operad.SyntaxTree.node .two c₁).Leaves ≃ (Operad.SyntaxTree.node .three c₂).Leaves),
      P (.node .two c₁) (.node .three c₂) σ →
      (∀ f, evalTree (.node .two c₁) f = evalTree (.node .three c₂) (f ∘ σ.symm)) → False) :
    ∀ {t₁ t₂ : Operad.SyntaxTree StarGen} (σ : t₁.Leaves ≃ t₂.Leaves), P t₁ t₂ σ →
      (∀ f, evalTree t₁ f = evalTree t₂ (f ∘ σ.symm)) →
      ∃ ht : t₁ = t₂, ∀ ℓ : t₁.Leaves, σ ℓ = cast (congrArg Operad.SyntaxTree.Leaves ht) ℓ
  | .leaf, .leaf, _, _, _ => ⟨rfl, fun _ ↦ rfl⟩
  | .leaf, .node g c, σ, _, _ | .node g c, .leaf, σ, _, _ => by
      have := leafCount_eq_of_equiv σ; have := leafCount_node_ge_two g c; simp at *; omega
  | .node .two c₁, .node .three c₂, σ, hP, heval => (hsep c₁ c₂ σ hP heval).elim
  | .node .three c₁, .node .two c₂, σ, hP, heval =>
      (hsep c₂ c₁ σ.symm (hsym σ hP) (eval_symm σ heval)).elim
  | .node .two c₁, .node .two c₂, σ, hP, heval => by
      have hb := block_of_same_gen .two c₁ c₂ σ heval
      have hr := fun k ↦ eval_injective_of_sep P hsym hchild hsep (sigmaEquivFiber σ hb k)
        (hchild .two c₁ c₂ σ hb hP k) (eval_node_child_eq c₁ c₂ σ hb heval k)
      obtain rfl : c₁ = c₂ := funext fun k ↦ (hr k).1
      exact ⟨rfl, fun ⟨k, x⟩ ↦ by
        rw [show σ ⟨k, x⟩ = ⟨k, sigmaEquivFiber σ hb k x⟩ from (sigmaEquivFiber_mk σ hb k x).symm,
          (hr k).2 x]; rfl⟩
  | .node .three c₁, .node .three c₂, σ, hP, heval => by
      have hb := block_of_same_gen .three c₁ c₂ σ heval
      have hr := fun k ↦ eval_injective_of_sep P hsym hchild hsep (sigmaEquivFiber σ hb k)
        (hchild .three c₁ c₂ σ hb hP k) (eval_node_child_eq c₁ c₂ σ hb heval k)
      obtain rfl : c₁ = c₂ := funext fun k ↦ (hr k).1
      exact ⟨rfl, fun ⟨k, x⟩ ↦ by
        rw [show σ ⟨k, x⟩ = ⟨k, sigmaEquivFiber σ hb k x⟩ from (sigmaEquivFiber_mk σ hb k x).symm,
          (hr k).2 x]; rfl⟩

private lemma planar_two_ne_three (c₁ : Fin 2 → Operad.SyntaxTree StarGen)
    (c₂ : Fin 3 → Operad.SyntaxTree StarGen)
    (σ : (Operad.SyntaxTree.node .two c₁).Leaves ≃ (Operad.SyntaxTree.node .three c₂).Leaves)
    (hord : ∀ ℓ, (starLeavesFin (.node .three c₂) (σ ℓ)).val =
      (starLeavesFin (.node .two c₁) ℓ).val)
    (heval : ∀ f, evalTree (.node .two c₁) f = evalTree (.node .three c₂) (f ∘ σ.symm)) :
    False := by
  have hinv := leaf_invariants_eq_of_equiv σ heval
  have hpos1 : starLeafCount (c₁ 0) ≤ starLeafCount (c₂ 0) := by
    let ℓ₁ : (Operad.SyntaxTree.node .three c₂).Leaves := ⟨1, firstLeaf (c₂ 1)⟩
    have h1 := (hinv (σ.symm ℓ₁)).2; have hv := hord (σ.symm ℓ₁)
    rw [Equiv.apply_symm_apply] at h1 hv
    cases hp : σ.symm ℓ₁ with | mk k x =>
    rw [hp] at h1 hv; dsimp [leafOffset, ℓ₁] at h1; rw [leafOffset_firstLeaf] at h1
    obtain rfl : k = 1 := Fin.ext (by omega)
    change starLeafCount (c₂ 0) + (starLeavesFin (c₂ 1) (firstLeaf (c₂ 1))).val =
      starLeafCount (c₁ 0) + (starLeavesFin (c₁ 1) x).val at hv
    rw [starLeavesFin_firstLeaf] at hv; omega
  have hpos2 : starLeafCount (c₂ 0) + starLeafCount (c₂ 1) < starLeafCount (c₁ 0) := by
    let ℓ₂ : (Operad.SyntaxTree.node .three c₂).Leaves := ⟨2, firstLeaf (c₂ 2)⟩
    have h2 := (hinv (σ.symm ℓ₂)).2; have hv := hord (σ.symm ℓ₂)
    rw [Equiv.apply_symm_apply] at h2 hv
    cases hp : σ.symm ℓ₂ with | mk k x =>
    rw [hp] at h2 hv; dsimp [leafOffset, ℓ₂] at h2; rw [leafOffset_firstLeaf] at h2
    obtain rfl : k = 0 := Fin.ext (by omega)
    have := (starLeavesFin (c₁ 0) x).isLt
    change starLeafCount (c₂ 0) + starLeafCount (c₂ 1) +
      (starLeavesFin (c₂ 2) (firstLeaf (c₂ 2))).val = (starLeavesFin (c₁ 0) x).val at hv
    rw [starLeavesFin_firstLeaf] at hv; omega
  have := starLeafCount_pos (c₂ 1); omega

/-- **Planar freeness** across all arities: two `SyntaxTree StarGen` trees with equal leaf count
and equal ordered evaluations in `permEndoOperad` are identical. -/
theorem evalStarTree_injective {t₁ t₂ : Operad.SyntaxTree StarGen}
    (hcount : starLeafCount t₁ = starLeafCount t₂)
    (h : ∀ f : Fin (starLeafCount t₁) → Equiv.Perm ℕ,
      evalStarTree t₁ f = evalStarTree t₂ (f ∘ Fin.cast hcount.symm)) : t₁ = t₂ := by
  let σ : t₁.Leaves ≃ t₂.Leaves :=
    (starLeavesFin t₁).trans ((Fin.castOrderIso hcount).toEquiv.trans (starLeavesFin t₂).symm)
  refine (eval_injective_of_sep (fun a b τ ↦ ∀ ℓ, (starLeavesFin b (τ ℓ)).val =
      (starLeavesFin a ℓ).val)
    (fun τ hord ℓ ↦ by
      have := hord (τ.symm ℓ); rw [Equiv.apply_symm_apply] at this; exact this.symm)
    ?_ planar_two_ne_three σ (fun ℓ ↦ by simp [σ]) ?_).1
  · intro n g c₁ c₂ τ hb hord k x; have hv := hord ⟨k, x⟩
    rw [show τ ⟨k, x⟩ = ⟨k, sigmaEquivFiber τ hb k x⟩ from
      (sigmaEquivFiber_mk τ hb k x).symm] at hv
    cases g with
    | two =>
      have := leafCount_eq_of_equiv (sigmaEquivFiber τ hb 0)
      rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
      · exact hv
      · change starLeafCount (c₂ 0) + _ = starLeafCount (c₁ 0) + _ at hv; omega
    | three =>
      have := leafCount_eq_of_equiv (sigmaEquivFiber τ hb 0)
      have := leafCount_eq_of_equiv (sigmaEquivFiber τ hb 1)
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl
      · exact hv
      · change starLeafCount (c₂ 0) + _ = starLeafCount (c₁ 0) + _ at hv; omega
      · change starLeafCount (c₂ 0) + starLeafCount (c₂ 1) + _ =
          starLeafCount (c₁ 0) + starLeafCount (c₁ 1) + _ at hv; omega
  · intro f; have hf := h (f ∘ (starLeavesFin t₁).symm)
    change evalTree t₁ (fun ℓ ↦ (f ∘ (starLeavesFin t₁).symm) (starLeavesFin t₁ ℓ)) = _ at hf
    rwa [show (fun ℓ ↦ (f ∘ (starLeavesFin t₁).symm) (starLeavesFin t₁ ℓ)) = f from
      funext fun _ ↦ by simp] at hf

private lemma three_dvd_all_strides_le_leafCount : ∀ (t : Operad.SyntaxTree StarGen),
    (∀ ℓ : t.Leaves, 3 ∣ leafStride t ℓ) → 3 ≤ starLeafCount t
  | .leaf, h => by have := h PUnit.unit; simp only [leafStride] at this; omega
  | .node .two c, h => by
      have := three_dvd_all_strides_le_leafCount (c 0) fun ℓ ↦ by
        have := h ⟨0, ℓ⟩; dsimp [leafStride] at this; omega
      dsimp [starLeafCount]; omega
  | .node .three c, _ => by
      have := starLeafCount_pos (c 0); have := starLeafCount_pos (c 1)
      have := starLeafCount_pos (c 2); dsimp [starLeafCount]; omega
private lemma equiv_two_ne_three_of_lt_six (c₁ : Fin 2 → Operad.SyntaxTree StarGen)
    (c₂ : Fin 3 → Operad.SyntaxTree StarGen)
    (σ : (Operad.SyntaxTree.node .two c₁).Leaves ≃ (Operad.SyntaxTree.node .three c₂).Leaves)
    (hlt : starLeafCount (.node .two c₁) < 6)
    (heval : ∀ f, evalTree (.node .two c₁) f = evalTree (.node .three c₂) (f ∘ σ.symm)) :
    False := by
  have hinv := leaf_invariants_eq_of_equiv σ heval
  have h3all : ∀ k (ℓ : (c₁ k).Leaves), 3 ∣ leafStride (c₁ k) ℓ := fun k ℓ ↦ by
    have hst := (hinv ⟨k, ℓ⟩).1
    cases hp : σ ⟨k, ℓ⟩ with | mk j y => rw [hp] at hst; dsimp [leafStride] at hst; omega
  have := three_dvd_all_strides_le_leafCount (c₁ 0) (h3all 0)
  have := three_dvd_all_strides_le_leafCount (c₁ 1) (h3all 1); dsimp [starLeafCount] at hlt; omega

/-- Symmetric equivariant injectivity of `starOperadHom` on all arities `n < 6`. -/
theorem starOperadHom_injective_of_lt_six {n : ℕ} (hn : n < 6) :
    Function.Injective (starOperadHom.app (I := Fin n)) := by
  rintro ⟨t₁, b₁⟩ ⟨t₂, b₂⟩ h; let σ : t₁.Leaves ≃ t₂.Leaves := b₁.symm.trans b₂
  have hlt : starLeafCount t₁ < 6 := by
    have := Fintype.card_congr (b₁.trans (starLeavesFin t₁)); simp only [Fintype.card_fin] at this
    omega
  have heval : ∀ f, evalTree t₁ f = evalTree t₂ (f ∘ σ.symm) := fun f ↦ by
    have happ := congrArg (fun θ : permEndoOperad.Op (Fin n) ↦ permEndoToHom θ (f ∘ b₁)) h
    change evalTree t₁ (fun ℓ ↦ (f ∘ b₁) (b₁.symm ℓ)) = evalTree t₂ (f ∘ σ.symm) at happ
    rwa [show (fun ℓ ↦ (f ∘ b₁) (b₁.symm ℓ)) = f from funext fun _ ↦ by simp] at happ
  obtain ⟨ht, hσ⟩ := eval_injective_of_sep (fun a _ _ ↦ starLeafCount a < 6)
    (fun τ hP ↦ leafCount_eq_of_equiv τ ▸ hP)
    (fun g _ _ _ _ hP k ↦ by cases g <;> fin_cases k <;> dsimp [starLeafCount] at hP ⊢ <;> omega)
    equiv_two_ne_three_of_lt_six σ hlt heval
  subst ht
  exact congrArg (Sigma.mk t₁) (Equiv.ext fun k ↦ by have := hσ (b₁ k); simpa [σ] using this.symm)

/-- Exact arity-6 symmetric interchange identity between `girardStar` and `starThree`. -/
theorem girardStar_starThree_eq_starThree_girardStar (f₀ f₁ f₂ f₃ f₄ f₅ : Equiv.Perm ℕ) :
    (starThree f₀ f₁ f₂) ⋆ (starThree f₃ f₄ f₅) = starThree (f₀ ⋆ f₄) (f₃ ⋆ f₂) (f₁ ⋆ f₅) := by
  ext n; simp only [girardStar_apply, starThree_apply]; split_ifs <;> try omega
  all_goals have hd : n / 2 / 3 = n / 3 / 2 := by omega
  all_goals (rw [hd]; omega)

/-- `starOperadHom` fails injectivity at arity 6 via the interchange identity. -/
theorem starOperadHom_not_injective_six :
    ¬ Function.Injective (starOperadHom.app (I := Fin 6)) := by
  let t₁ : Operad.SyntaxTree StarGen := .node .two (fun _ ↦ .node .three (fun _ ↦ .leaf))
  let t₂ : Operad.SyntaxTree StarGen := .node .three (fun _ ↦ .node .two (fun _ ↦ .leaf))
  let σ : Fin 6 ≃ Fin 6 := (Equiv.swap (1 : Fin 6) 4).trans (Equiv.swap 2 3)
  let θ₁ : (Operad.planarFree StarGen).Op (Fin 6) :=
    Operad.planarFreeMk t₁ (starLeavesFin t₁).symm
  let θ₂ : (Operad.planarFree StarGen).Op (Fin 6) :=
    (Operad.planarFree StarGen).reindex σ (Operad.planarFreeMk t₂ (starLeavesFin t₂).symm)
  intro hinj
  cases congrArg Sigma.fst (hinj (show starOperadHom.app θ₁ = starOperadHom.app θ₂ from
    MonoidHom.ext fun f ↦ girardStar_starThree_eq_starThree_girardStar _ _ _ _ _ _))

/-! ### 3. Symmetric Inverse Monoid $\mathcal{I}(\mathbb{N})$ and Collatz Nat. Transformation -/

/-- The symmetric inverse monoid $\mathcal{I}(\mathbb{N})$ of partial bijections on $\mathbb{N}$,
with functional composition multiplication `(f * g) a = (g a).bind f`. -/
@[ext] structure SymmInvNat where
  /-- Underlying partial equivalence `ℕ ≃. ℕ`. -/
  toPEquiv : PEquiv ℕ ℕ

/-- Monoid structure on `SymmInvNat` under functional composition, matching `Equiv.Perm.mul_apply`
and `CategoryTheory.SingleObj.comp_as_mul`. -/
instance : Monoid SymmInvNat where
  one := ⟨PEquiv.refl ℕ⟩
  mul f g := ⟨g.toPEquiv.trans f.toPEquiv⟩
  mul_assoc f g h := SymmInvNat.ext (PEquiv.trans_assoc h.toPEquiv g.toPEquiv f.toPEquiv).symm
  one_mul f := SymmInvNat.ext (PEquiv.trans_refl f.toPEquiv)
  mul_one f := SymmInvNat.ext (PEquiv.refl_trans f.toPEquiv)

/-- Evaluation of `1 : SymmInvNat` on `n : ℕ`. -/
@[simp] theorem SymmInvNat.one_apply (n : ℕ) : (1 : SymmInvNat).toPEquiv n = some n := by rfl

/-- Evaluation of `f * g` in `SymmInvNat` on `n : ℕ`. -/
@[simp] theorem SymmInvNat.mul_apply (f g : SymmInvNat) (n : ℕ) :
    (f * g).toPEquiv n = (g.toPEquiv n).bind f.toPEquiv := by rfl

/-- Canonical monoid embedding `Equiv.Perm ℕ →* SymmInvNat`. -/
def ofPermHom : Equiv.Perm ℕ →* SymmInvNat where
  toFun f := ⟨f.toPEquiv⟩
  map_one' := rfl
  map_mul' _ _ := SymmInvNat.ext (PEquiv.ext fun _ ↦ rfl)

/-- Evaluation formula for `ofPermHom`. -/
@[simp] theorem ofPermHom_apply (f : Equiv.Perm ℕ) (n : ℕ) :
    (ofPermHom f).toPEquiv n = some (f n) := by rfl

/-- Injectivity of `ofPermHom : Equiv.Perm ℕ →* SymmInvNat`. -/
theorem ofPermHom_injective : Function.Injective ofPermHom := fun f g h ↦ by
  ext n; simpa only [ofPermHom_apply, Option.some.injEq] using
    congrArg (fun x : SymmInvNat ↦ x.toPEquiv n) h

/-- Partial successor map `succ ∈ SymmInvNat` (`n ↦ some (n + 1)`). -/
def succPartial : SymmInvNat where
  toPEquiv :=
    { toFun := fun n ↦ some (n + 1)
      invFun := fun n ↦ if n = 0 then none else some (n - 1)
      inv := fun _ _ ↦ by split_ifs <;> simp <;> omega }

/-- Forward evaluation of `succPartial`. -/
@[simp] theorem succPartial_apply (n : ℕ) : succPartial.toPEquiv n = some (n + 1) := by rfl

/-- Inverse evaluation of `succPartial`. -/
@[simp] theorem succPartial_symm_apply (n : ℕ) :
    succPartial.toPEquiv.symm n = if n = 0 then none else some (n - 1) := by rfl

private def powPermHom (g : Equiv.Perm ℕ) : Multiplicative ℕ →* SymmInvNat where
  toFun k := ofPermHom (g ^ Multiplicative.toAdd k)
  map_one' := by simp
  map_mul' a b := by
    change ofPermHom (g ^ (Multiplicative.toAdd a + Multiplicative.toAdd b)) = _
    rw [pow_add, map_mul]

/-- Left Collatz homomorphism $\mathrm{Cz}_L : (\mathbb{N}, +) \to \mathcal{I}(\mathbb{N})$. -/
def czLeft : Multiplicative ℕ →* SymmInvNat := powPermHom lambda

/-- Evaluation formula for `czLeft`. -/
@[simp] theorem czLeft_apply (k : Multiplicative ℕ) :
    czLeft k = ofPermHom (lambda ^ Multiplicative.toAdd k) := by rfl

/-- Right Collatz homomorphism $\mathrm{Cz}_R : (\mathbb{N}, +) \to \mathcal{I}(\mathbb{N})$. -/
def czRight : Multiplicative ℕ →* SymmInvNat := powPermHom rho

/-- Evaluation formula for `czRight`. -/
@[simp] theorem czRight_apply (k : Multiplicative ℕ) :
    czRight k = ofPermHom (rho ^ Multiplicative.toAdd k) := by rfl

/-- Functor `SingleObj (Multiplicative ℕ) ⥤ SingleObj SymmInvNat` corresponding to `czLeft`. -/
def czLeftFunctor : SingleObj (Multiplicative ℕ) ⥤ SingleObj SymmInvNat := czLeft.toFunctor

/-- Functor `SingleObj (Multiplicative ℕ) ⥤ SingleObj SymmInvNat` corresponding to `czRight`. -/
def czRightFunctor : SingleObj (Multiplicative ℕ) ⥤ SingleObj SymmInvNat := czRight.toFunctor

/-- Naturality equation `succPartial * czLeft k = czRight k * succPartial` in `SymmInvNat`. -/
theorem czSucc_mul_czLeft (k : Multiplicative ℕ) :
    succPartial * czLeft k = czRight k * succPartial := by
  apply SymmInvNat.ext; apply PEquiv.ext; intro n
  simp only [SymmInvNat.mul_apply, czLeft_apply, czRight_apply, ofPermHom_apply,
    succPartial_apply, Option.bind_some, Option.some.injEq]
  exact lambda_pow_succ_eq (Multiplicative.toAdd k) n

/-- Natural transformation `czLeftFunctor ⟶ czRightFunctor` with component `succPartial`. -/
def czSuccNatTrans : czLeftFunctor ⟶ czRightFunctor :=
  SingleObj.natTrans succPartial fun k ↦ czSucc_mul_czLeft k

/-- Unique component of `czSuccNatTrans` is `succPartial`. -/
@[simp] theorem czSuccNatTrans_app (x : SingleObj (Multiplicative ℕ)) :
    czSuccNatTrans.app x = succPartial := by rfl

end Papers.arxiv_2202_04443

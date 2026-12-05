module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Narayan Padhan, Ibrahem Yakzan Hasan,
   Sushree Sangeeta Pradhan, "On the dimension of non-abelian tensor square of Lie
   superalgebras", arXiv:2209.09514 (v1), https://arxiv.org/abs/2209.09514v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2209_09514.HeisenbergModels
public import Papers.arxiv_2209_09514.NonabelianTensor

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Non-Abelian Tensor Squares of Even-Center Heisenberg Lie Superalgebras

This module establishes the general abelian-model and abelianization-reduction isomorphisms for
non-abelian tensor squares and computes `H ⊗ H` (under the canonical mutual adjoint actions) for
all even-center Heisenberg Lie superalgebras `H_c(m, n)` and `H(m, n)`, from Section 4 of Padhan,
Hasan, and Pradhan, *On the dimension of non-abelian tensor square of Lie superalgebras*
(`arXiv:2209.09514v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_09514.abelianModelTensorSquareEquivOfEq`,
  `Papers.arxiv_2209_09514.tensorSquareEquivAbelianizationOfKillDerived`,
  `Papers.arxiv_2209_09514.tensorSquareEquivAbelianizationOfKillDerived_tmul`: general tensor
  square isomorphisms for abelian Lie superalgebras and for Lie superalgebras whose derived
  subalgebra annihilates `tmul` on both sides.
- `Papers.arxiv_2209_09514.diagEvenTensorSquareEquivAbelianization`,
  `Papers.arxiv_2209_09514.diagEvenTensorSquareEquivAbelianModel`,
  `Papers.arxiv_2209_09514.hasSuperdim_diagEvenTensorSquare_of_two_le`,
  `Papers.arxiv_2209_09514.evenHeisenbergTensorSquareEquivAbelianization`,
  `Papers.arxiv_2209_09514.evenHeisenbergTensorSquareEquivAbelianModel`,
  `Papers.arxiv_2209_09514.hasSuperdim_evenHeisenbergTensorSquare_of_two_le`: when `2 ≤ m + n`
  (and `∀ j, c j ≠ 0`), `H_c(m, n) ⊗ H_c(m, n)` is isomorphic to its abelianized tensor square and
  to `A(4 * m ^ 2 + n ^ 2 | 4 * m * n)`, with total dimension `(2 * m + n) ^ 2`.
- `Papers.arxiv_2209_09514.evenHeisenbergOneZeroTensorEquiv`,
  `Papers.arxiv_2209_09514.hasSuperdim_evenHeisenbergOneZeroTensorSquare`: explicit Lie
  superalgebra isomorphism `H(1, 0) ⊗ H(1, 0) ≃ A(6 | 0)` of superdimension `(6 | 0)`.
- `Papers.arxiv_2209_09514.evenHeisenbergZeroOneTensorEquiv`,
  `Papers.arxiv_2209_09514.hasSuperdim_evenHeisenbergZeroOneTensorSquare`,
  `Papers.arxiv_2209_09514.evenHeisenbergZeroOneTensorSquare_zmod3`: explicit Lie superalgebra
  isomorphism `H(0, 1) ⊗ H(0, 1) ≃ A(1 | 0)` when `(3 : F) ≠ 0`, together with the sharpness
  witness `H(0, 1) ⊗ H(0, 1) ≃ A(1 | 1)` over `ZMod 3`.

## Source correspondence

- Section 4, Proposition 4.4 (`\label{prop444}`, lines 556–576) of
  `main.tex` (`arXiv:2209.09514v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09514

/-! ### Internal helpers -/

section InternalHelpers

private lemma fin0_eq {α : Type*} (a b : Fin 0 → α) : a = b := funext fun k ↦ Fin.elim0 k
private lemma one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := by decide
private lemma three_zmod3 : (3 : ZMod 3) = 0 := by decide
private lemma two_zmod3 : (2 : ZMod 3) = -1 := by decide

private lemma hasSuperdim_of_equiv_local {F L M : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup M] [Module F M] {ℒ : ZMod 2 → Submodule F L} {ℳ : ZMod 2 → Submodule F M}
    [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ] [LieSuperalgebra F ℒ]
    [LieSuperalgebra F ℳ] (e : Equiv ℒ ℳ) {a b : ℕ} (h : HasSuperdim F ℳ a b) :
    HasSuperdim F ℒ a b := by
  rwa [hasSuperdim_def, (e.pieceLinearEquiv 0).finrank_eq, (e.pieceLinearEquiv 1).finrank_eq]

private lemma finrank_of_equiv_abelianModel {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ] {a b : ℕ}
    (e : Equiv ℒ (abelianModelGrading F a b)) : Module.finrank F L = a + b :=
  e.toLinearEquiv.finrank_eq.trans (hasSuperdim_abelianModel F a b).finrank_eq

private lemma exists_ne_fin {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : ∃ j : Fin k, j ≠ i := by
  by_cases hi : i.1 = 0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv : (1 : ℕ) = i.1 := congrArg Fin.val h; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h).symm⟩

private lemma diagEven_bracket_x₂_x₁ {R : Type*} [CommRing R] {m n : ℕ} {c : Fin n → R}
    (i j : Fin m) :
    LieSuperalgebra.bracket (diagEvenHeisenbergGrading R m n c)
      (diagEvenX₂ R i : DiagEvenHeisenberg R m n c) (diagEvenX₁ R j) =
      if j = i then -diagEvenZ R else 0 := by
  rw [LieSuperalgebra.bracket_skew (diagEvenX₂_mem_zero R i) (diagEvenX₁_mem_zero R j),
    Superalgebra.koszulSign_zero_left, one_smul, diagEven_bracket_x₁_x₂]
  split_ifs <;> simp

private lemma diagEven_bracket_y_x₁ {R : Type*} [CommRing R] {m n : ℕ} {c : Fin n → R}
    (j : Fin n) (i : Fin m) : LieSuperalgebra.bracket (diagEvenHeisenbergGrading R m n c)
      (diagEvenY R j : DiagEvenHeisenberg R m n c) (diagEvenX₁ R i) = 0 := by
  ext <;> simp

private lemma diagEven_bracket_y_x₂ {R : Type*} [CommRing R] {m n : ℕ} {c : Fin n → R}
    (j : Fin n) (i : Fin m) : LieSuperalgebra.bracket (diagEvenHeisenbergGrading R m n c)
      (diagEvenY R j : DiagEvenHeisenberg R m n c) (diagEvenX₂ R i) = 0 := by
  ext <;> simp

private lemma sum_mul_single_prod {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a : α × β → R) :
    (∑ p : α × β, a p • fun x : α × β ↦
      Pi.single (M := fun _ ↦ R) p.1 1 x.1 * Pi.single (M := fun _ ↦ R) p.2 1 x.2) = a := by
  funext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hbx; split_ifs with h1 h2
    · exact False.elim (hbx (Prod.ext h2.symm h1.symm))
    · rfl
    · rfl
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

private lemma sum_single_prod_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (i : α) (j : β) (g : α × β → M) :
    (∑ p : α × β, (Pi.single (M := fun _ ↦ R) i 1 p.1 *
      Pi.single (M := fun _ ↦ R) j 1 p.2) • g p) = g (i, j) := by
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp; simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]; split_ifs with h1 h2
    · exact False.elim (hp (Prod.ext h2 h1))
    · simp
    · simp
  · intro h; exact False.elim (h (Finset.mem_univ (i, j)))

private lemma abelModel_linear_ext {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {p q : ℕ} {g₁ g₂ : AbelianModel R p q →ₗ[R] M}
    (h0 : ∀ i : Fin p, g₁ (Pi.single i 1, 0) = g₂ (Pi.single i 1, 0))
    (h1 : ∀ j : Fin q, g₁ (0, Pi.single j 1) = g₂ (0, Pi.single j 1)) : g₁ = g₂ := by
  refine LinearMap.ext fun u ↦ ?_
  have hu : u = (∑ i : Fin p, u.1 i • ((Pi.single i 1, 0) : AbelianModel R p q)) +
      ∑ j : Fin q, u.2 j • ((0, Pi.single j 1) : AbelianModel R p q) :=
    Prod.ext (funext fun _ ↦ by simp [Prod.fst_sum, Pi.single_apply])
      (funext fun _ ↦ by simp [Prod.snd_sum, Pi.single_apply])
  rw [hu, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, h0 i])
    (Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, h1 j])

/-- Canonical Lie superalgebra isomorphism `A(p | q) ⊗ A(p | q) ≃ A(a | b)` whenever
`p * p + q * q = a` and `p * q + q * p = b`, over any commutative ring `R`. -/
noncomputable def abelianModelTensorSquareEquivOfEq (R : Type*) [CommRing R] {p q a b : ℕ}
    (ha : p * p + q * q = a) (hb : p * q + q * p = b) :
    Equiv (nonabelianTensorGrading (adjointAction (abelianModelGrading R p q))
      (adjointAction (abelianModelGrading R p q))) (abelianModelGrading R a b) :=
  let ad := adjointAction (abelianModelGrading R p q)
  let eEven : ((Fin p × Fin p → R) × (Fin q × Fin q → R)) ≃ₗ[R] (Fin a → R) :=
    (((LinearEquiv.funCongrLeft R R finProdFinEquiv.symm).prodCongr
      (LinearEquiv.funCongrLeft R R finProdFinEquiv.symm)).trans
      (finAddArrowEquiv R (p * p) (q * q))).trans
      (LinearEquiv.funCongrLeft R R (finCongr ha.symm))
  let eOdd : ((Fin p × Fin q → R) × (Fin q × Fin p → R)) ≃ₗ[R] (Fin b → R) :=
    (((LinearEquiv.funCongrLeft R R finProdFinEquiv.symm).prodCongr
      (LinearEquiv.funCongrLeft R R finProdFinEquiv.symm)).trans
      (finAddArrowEquiv R (p * q) (q * p))).trans
      (LinearEquiv.funCongrLeft R R (finCongr hb.symm))
  let fRaw : AbelianModel R p q → AbelianModel R p q →
      ((Fin p × Fin p → R) × (Fin q × Fin q → R)) ×
      ((Fin p × Fin q → R) × (Fin q × Fin p → R)) := fun u v ↦
    ((fun x ↦ u.1 x.1 * v.1 x.2, fun x ↦ u.2 x.1 * v.2 x.2),
     (fun x ↦ u.1 x.1 * v.2 x.2, fun x ↦ u.2 x.1 * v.1 x.2))
  let f : AbelianModel R p q →ₗ[R] AbelianModel R p q →ₗ[R] AbelianModel R a b :=
    LinearMap.mk₂ R (fun u v ↦ (eEven (fRaw u v).1, eOdd (fRaw u v).2))
      (fun _ _ _ ↦ Prod.ext
        ((congrArg eEven <|
          Prod.ext (funext fun _ ↦ add_mul _ _ _) (funext fun _ ↦ add_mul _ _ _)).trans
          (map_add eEven _ _))
        ((congrArg eOdd <|
          Prod.ext (funext fun _ ↦ add_mul _ _ _) (funext fun _ ↦ add_mul _ _ _)).trans
          (map_add eOdd _ _)))
      (fun r _ _ ↦ Prod.ext
        ((congrArg eEven <|
          Prod.ext (funext fun _ ↦ mul_assoc r _ _) (funext fun _ ↦ mul_assoc r _ _)).trans
          (map_smul eEven r _))
        ((congrArg eOdd <|
          Prod.ext (funext fun _ ↦ mul_assoc r _ _) (funext fun _ ↦ mul_assoc r _ _)).trans
          (map_smul eOdd r _)))
      (fun _ _ _ ↦ Prod.ext
        ((congrArg eEven <|
          Prod.ext (funext fun _ ↦ mul_add _ _ _) (funext fun _ ↦ mul_add _ _ _)).trans
          (map_add eEven _ _))
        ((congrArg eOdd <|
          Prod.ext (funext fun _ ↦ mul_add _ _ _) (funext fun _ ↦ mul_add _ _ _)).trans
          (map_add eOdd _ _)))
      (fun r _ _ ↦ Prod.ext
        ((congrArg eEven <|
          Prod.ext (funext fun _ ↦ mul_left_comm _ r _) (funext fun _ ↦ mul_left_comm _ r _)).trans
          (map_smul eEven r _))
        ((congrArg eOdd <|
          Prod.ext (funext fun _ ↦ mul_left_comm _ r _) (funext fun _ ↦ mul_left_comm _ r _)).trans
          (map_smul eOdd r _)))
  have hf : IsLieSuperpairing ad ad (abelianModelGrading R a b) f := by
    have hab : ∀ u v : AbelianModel R p q, ad u v = 0 := fun _ _ ↦ rfl
    refine ⟨?_, fun _ _ _ _ _ _ _ ↦ by rw [abelianModel_bracket_apply, hab, hab, map_zero,
        LinearMap.zero_apply, map_zero, map_zero, smul_zero, sub_self],
      fun _ _ _ _ _ _ _ _ _ ↦ by rw [abelianModel_bracket_apply, hab, hab, map_zero, map_zero,
        LinearMap.zero_apply, smul_zero, LinearMap.zero_apply, smul_zero, sub_self],
      fun _ _ _ _ _ _ _ _ ↦ by rw [hab, map_zero, LinearMap.zero_apply,
        abelianModel_bracket_apply, smul_zero, neg_zero]⟩
    intro i j u v hu hv; rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · rw [zero_add]; refine (Superalgebra.mem_prodGrading_zero_iff R _ _).mpr ?_; change eOdd _ = 0
      rw [show (fRaw u v).2 = (0, 0) from Prod.ext (funext fun _ ↦ by
        simp [fRaw, (Superalgebra.mem_prodGrading_zero_iff R _ _).mp hv]) (funext fun _ ↦ by
        simp [fRaw, (Superalgebra.mem_prodGrading_zero_iff R _ _).mp hu]), Prod.mk_zero_zero,
        map_zero]
    · rw [zero_add]; refine (Superalgebra.mem_prodGrading_one_iff R _ _).mpr ?_; change eEven _ = 0
      rw [show (fRaw u v).1 = (0, 0) from Prod.ext (funext fun _ ↦ by
        simp [fRaw, (Superalgebra.mem_prodGrading_one_iff R _ _).mp hv]) (funext fun _ ↦ by
        simp [fRaw, (Superalgebra.mem_prodGrading_zero_iff R _ _).mp hu]), Prod.mk_zero_zero,
        map_zero]
    · rw [add_zero]; refine (Superalgebra.mem_prodGrading_one_iff R _ _).mpr ?_; change eEven _ = 0
      rw [show (fRaw u v).1 = (0, 0) from Prod.ext (funext fun _ ↦ by
        simp [fRaw, (Superalgebra.mem_prodGrading_one_iff R _ _).mp hu]) (funext fun _ ↦ by
        simp [fRaw, (Superalgebra.mem_prodGrading_zero_iff R _ _).mp hv]), Prod.mk_zero_zero,
        map_zero]
    · rw [one_add_one_zmod2]; refine (Superalgebra.mem_prodGrading_zero_iff R _ _).mpr ?_
      change eOdd _ = 0; rw [show (fRaw u v).2 = (0, 0) from Prod.ext (funext fun _ ↦ by
        simp [fRaw, (Superalgebra.mem_prodGrading_one_iff R _ _).mp hu]) (funext fun _ ↦ by
        simp [fRaw, (Superalgebra.mem_prodGrading_one_iff R _ _).mp hv]), Prod.mk_zero_zero,
        map_zero]
  let fwd := nonabelianTensorLift hf
  let bwdRaw : (((Fin p × Fin p → R) × (Fin q × Fin q → R)) ×
      ((Fin p × Fin q → R) × (Fin q × Fin p → R))) →ₗ[R] NonabelianTensor ad ad :=
    { toFun := fun w ↦
        (∑ x : Fin p × Fin p, w.1.1 x • tmul ad ad (Pi.single x.1 1, 0) (Pi.single x.2 1, 0)) +
        (∑ x : Fin q × Fin q, w.1.2 x • tmul ad ad (0, Pi.single x.1 1) (0, Pi.single x.2 1)) +
        (∑ x : Fin p × Fin q, w.2.1 x • tmul ad ad (Pi.single x.1 1, 0) (0, Pi.single x.2 1)) +
        ∑ x : Fin q × Fin p, w.2.2 x • tmul ad ad (0, Pi.single x.1 1) (Pi.single x.2 1, 0)
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply, smul_add] }
  let bwd : AbelianModel R a b →ₗ[R] NonabelianTensor ad ad :=
    bwdRaw.comp (eEven.symm.prodCongr eOdd.symm).toLinearMap
  let lhsMap : AbelianModel R p q →ₗ[R] AbelianModel R p q →ₗ[R] NonabelianTensor ad ad :=
    { toFun := fun u ↦ (bwd.comp fwd.toLinearMap).comp (tmul ad ad u)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  have hcomp_tmul : lhsMap = tmul ad ad := by
    have hstep : ∀ u v : AbelianModel R p q, bwd (fwd (tmul ad ad u v)) = bwdRaw (fRaw u v) :=
      fun u v ↦ by
        dsimp only [fwd, bwd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.prodCongr_apply, Prod.map_apply]
        rw [nonabelianTensorLift_tmul]
        change bwdRaw (eEven.symm (eEven (fRaw u v).1), eOdd.symm (eOdd (fRaw u v).2)) = _
        rw [eEven.symm_apply_apply, eOdd.symm_apply_apply]
    refine abelModel_linear_ext (fun i ↦ abelModel_linear_ext (fun j ↦ ?_) (fun j ↦ ?_))
      (fun i ↦ abelModel_linear_ext (fun j ↦ ?_) (fun j ↦ ?_)) <;>
      (change bwd (fwd (tmul ad ad _ _)) = _; rw [hstep]
       dsimp only [bwdRaw, fRaw, LinearMap.coe_mk, AddHom.coe_mk]
       simp only [Pi.zero_apply, zero_mul, mul_zero, zero_smul, Finset.sum_const_zero, zero_add,
         add_zero]
       exact sum_single_prod_smul _ _ _)
  ⟨LinearEquiv.ofLinearMap fwd.toLinearMap bwd
    (LinearMap.ext fun ⟨w0, w1⟩ ↦ by
      obtain ⟨⟨a00, a11⟩, rfl⟩ := eEven.surjective w0
      obtain ⟨⟨a01, a10⟩, rfl⟩ := eOdd.surjective w1
      change fwd (bwdRaw ((eEven.symm (eEven (a00, a11))), (eOdd.symm (eOdd (a01, a10))))) =
        (eEven (a00, a11), eOdd (a01, a10))
      rw [eEven.symm_apply_apply, eOdd.symm_apply_apply]
      dsimp only [bwdRaw, LinearMap.coe_mk, AddHom.coe_mk, fwd]
      simp only [map_add, map_sum, map_smul, nonabelianTensorLift_tmul]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, f, fRaw, LinearMap.mk₂_apply,
          Pi.zero_apply, mul_zero, zero_mul]
        have h00 : (∑ x : Fin p × Fin p, a00 x • eEven (fun y ↦ Pi.single (M := fun _ ↦ R) x.1 1 y.1
            * Pi.single (M := fun _ ↦ R) x.2 1 y.2, 0)) = eEven (a00, 0) := by
          simp only [← map_smul, ← map_sum]; exact congrArg eEven <| Prod.ext
            (by simpa [Prod.fst_sum] using sum_mul_single_prod a00) (by simp [Prod.snd_sum])
        have h11 : (∑ x : Fin q × Fin q, a11 x • eEven (0, fun y ↦ Pi.single (M := fun _ ↦ R) x.1 1
            y.1 * Pi.single (M := fun _ ↦ R) x.2 1 y.2)) = eEven (0, a11) := by
          simp only [← map_smul, ← map_sum]; exact congrArg eEven <| Prod.ext
            (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum] using sum_mul_single_prod a11)
        have hz0 : eEven (0, 0) = 0 := by rw [Prod.mk_zero_zero, map_zero]
        simp only [show (fun _ : Fin q × Fin q ↦ (0 : R)) = 0 from rfl,
          show (fun _ : Fin p × Fin p ↦ (0 : R)) = 0 from rfl, h00, h11, hz0, smul_zero,
          Finset.sum_const_zero, add_zero, ← map_add, Prod.mk_add_mk, zero_add]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, f, fRaw, LinearMap.mk₂_apply,
          Pi.zero_apply, mul_zero, zero_mul]
        have h01 : (∑ x : Fin p × Fin q, a01 x • eOdd (fun y ↦ Pi.single (M := fun _ ↦ R) x.1 1 y.1
            * Pi.single (M := fun _ ↦ R) x.2 1 y.2, 0)) = eOdd (a01, 0) := by
          simp only [← map_smul, ← map_sum]; exact congrArg eOdd <| Prod.ext
            (by simpa [Prod.fst_sum] using sum_mul_single_prod a01) (by simp [Prod.snd_sum])
        have h10 : (∑ x : Fin q × Fin p, a10 x • eOdd (0, fun y ↦ Pi.single (M := fun _ ↦ R) x.1 1
            y.1 * Pi.single (M := fun _ ↦ R) x.2 1 y.2)) = eOdd (0, a10) := by
          simp only [← map_smul, ← map_sum]; exact congrArg eOdd <| Prod.ext
            (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum] using sum_mul_single_prod a10)
        have hz0 : eOdd (0, 0) = 0 := by rw [Prod.mk_zero_zero, map_zero]
        simp only [show (fun _ : Fin q × Fin p ↦ (0 : R)) = 0 from rfl,
          show (fun _ : Fin p × Fin q ↦ (0 : R)) = 0 from rfl, h01, h10, hz0, smul_zero,
          Finset.sum_const_zero, zero_add, add_zero, ← map_add, Prod.mk_add_mk])
    (nonabelianTensor_linearMap_ext fun u v ↦
      LinearMap.congr_fun (LinearMap.congr_fun hcomp_tmul u) v),
   fwd.isHomogeneous_zero, fwd.map_bracket⟩

/-- Canonical Lie superalgebra isomorphism `L ⊗ L ≃ (L / [L, L]) ⊗ (L / [L, L])` whenever `[L, L]`
vanishes in both arguments of `tmul`. -/
noncomputable def tensorSquareEquivAbelianizationOfKillDerived {R L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ]
    (hKillL : ∀ w ∈ LieSuperalgebra.derivedSubmodule ℒ, ∀ v : L,
      tmul (adjointAction ℒ) (adjointAction ℒ) w v = 0)
    (hKillR : ∀ u : L, ∀ w ∈ LieSuperalgebra.derivedSubmodule ℒ,
      tmul (adjointAction ℒ) (adjointAction ℒ) u w = 0) :
    Equiv (nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ))
      (nonabelianTensorGrading (adjointAction (abelianizationGrading ℒ))
        (adjointAction (abelianizationGrading ℒ))) :=
  let ad := adjointAction ℒ
  let adAb := adjointAction (abelianizationGrading ℒ)
  let I := LieSuperalgebra.derivedSubmodule ℒ
  have hact : ∀ x y : L,
      mkAbelianization ℒ (ad x y) = adAb (mkAbelianization ℒ x) (mkAbelianization ℒ y) :=
    (mkAbelianization ℒ).map_bracket
  let fwd : Hom (nonabelianTensorGrading ad ad) (nonabelianTensorGrading adAb adAb) :=
    nonabelianTensorMap (mkAbelianization ℒ) (mkAbelianization ℒ) hact hact
  let gRight : L →ₗ[R] Group.Abelianization ℒ →ₗ[R] NonabelianTensor ad ad :=
    { toFun := fun x ↦ I.liftQ (tmul ad ad x) fun y hy ↦ hKillR x y hy
      map_add' := fun x₁ x₂ ↦ LinearMap.ext <| Quotient.ind fun y ↦ by
        change tmul ad ad (x₁ + x₂) y = tmul ad ad x₁ y + tmul ad ad x₂ y
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun r x ↦ LinearMap.ext <| Quotient.ind fun y ↦ by
        change tmul ad ad (r • x) y = r • tmul ad ad x y; rw [map_smul, LinearMap.smul_apply] }
  let g : Group.Abelianization ℒ →ₗ[R] Group.Abelianization ℒ →ₗ[R] NonabelianTensor ad ad :=
    I.liftQ gRight fun x hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext <| Quotient.ind fun y ↦
      hKillL x hx y
  have hg : IsLieSuperpairing adAb adAb (nonabelianTensorGrading ad ad) g := by
    have hg_mk : ∀ x y : L, g (I.mkQ x) (I.mkQ y) = tmul ad ad x y := fun _ _ ↦ rfl
    have hab : ∀ q₁ q₂ : Group.Abelianization ℒ, adAb q₁ q₂ = 0 := isAbelian_abelianization ℒ
    refine ⟨?_, fun _ _ q₁ q₂ _ _ _ ↦ by
        rw [isAbelian_abelianization ℒ q₁ q₂, hab, hab, map_zero, LinearMap.zero_apply, map_zero,
          map_zero, smul_zero, sub_self],
      fun _ _ _ _ q₂ q₃ _ _ _ ↦ by
        rw [isAbelian_abelianization ℒ q₂ q₃, hab, hab, map_zero, map_zero, LinearMap.zero_apply,
          smul_zero, LinearMap.zero_apply, smul_zero, sub_self], ?_⟩
    · rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; rw [hg_mk]; exact tmul_mem_grading ad ad hx hy
    · rintro i j _ _ q₁' q₂' ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      refine Submodule.Quotient.induction_on I q₁' fun x' ↦
        Submodule.Quotient.induction_on I q₂' fun y' ↦ ?_
      change g (adAb _ _) (adAb _ _) = -(Superalgebra.koszulSign i j •
        LieSuperalgebra.bracket (nonabelianTensorGrading ad ad)
          (g (I.mkQ x) (I.mkQ y)) (g (I.mkQ x') (I.mkQ y')))
      rw [hab, map_zero, LinearMap.zero_apply, hg_mk, hg_mk,
        bracket_tmul_of_mem ad ad x' y' hx hy, adjointAction_apply,
        hKillL _ (LieSuperalgebra.bracket_mem_derivedSubmodule ℒ y x) _,
        smul_zero, neg_zero, smul_zero, neg_zero]
  let bwd := nonabelianTensorLift hg
  ⟨LinearEquiv.ofLinearMap fwd.toLinearMap bwd.toLinearMap
    (nonabelianTensor_linearMap_ext fun q₁ q₂ ↦
      Submodule.Quotient.induction_on I q₁ fun x ↦ Submodule.Quotient.induction_on I q₂ fun y ↦ by
        change fwd (bwd (tmul adAb adAb (mkAbelianization ℒ x) (mkAbelianization ℒ y))) = _
        dsimp only [fwd, bwd]; rw [nonabelianTensorLift_tmul]
        exact nonabelianTensorMap_tmul (mkAbelianization ℒ) (mkAbelianization ℒ) hact hact x y)
    (nonabelianTensor_linearMap_ext fun x y ↦ by
      change bwd (fwd (tmul ad ad x y)) = tmul ad ad x y
      dsimp only [fwd, bwd]; rw [nonabelianTensorMap_tmul, nonabelianTensorLift_tmul]; rfl),
   fwd.isHomogeneous_zero, fwd.map_bracket⟩

@[simp, grind =]
theorem tensorSquareEquivAbelianizationOfKillDerived_tmul {R L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ]
    (hKillL : ∀ w ∈ LieSuperalgebra.derivedSubmodule ℒ, ∀ v : L,
      tmul (adjointAction ℒ) (adjointAction ℒ) w v = 0)
    (hKillR : ∀ u : L, ∀ w ∈ LieSuperalgebra.derivedSubmodule ℒ,
      tmul (adjointAction ℒ) (adjointAction ℒ) u w = 0) (u v : L) :
    tensorSquareEquivAbelianizationOfKillDerived ℒ hKillL hKillR
      (tmul (adjointAction ℒ) (adjointAction ℒ) u v) =
    tmul (adjointAction (abelianizationGrading ℒ)) (adjointAction (abelianizationGrading ℒ))
      (mkAbelianization ℒ u) (mkAbelianization ℒ v) :=
  nonabelianTensorMap_tmul (mkAbelianization ℒ) (mkAbelianization ℒ)
    (mkAbelianization ℒ).map_bracket (mkAbelianization ℒ).map_bracket u v

private lemma tmul_bracket_eq_zero_of_comm {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {i j k : ZMod 2} {a b u : L} (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) (hu : u ∈ ℒ k)
    (hau : LieSuperalgebra.bracket ℒ a u = 0) (hbu : LieSuperalgebra.bracket ℒ b u = 0) :
    tmul (adjointAction ℒ) (adjointAction ℒ) (LieSuperalgebra.bracket ℒ a b) u = 0 ∧
    tmul (adjointAction ℒ) (adjointAction ℒ) u (LieSuperalgebra.bracket ℒ a b) = 0 := by
  constructor
  · rw [tmul_bracket_left_of_mem _ _ u ha hb, adjointAction_apply, adjointAction_apply, hau, hbu,
      map_zero, map_zero, smul_zero, sub_self]
  · rw [tmul_bracket_right_of_mem _ _ hu ha hb, adjointAction_apply, adjointAction_apply, hau, hbu,
      map_zero, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, smul_zero, sub_self]

end InternalHelpers

/-! ### 1. Even-Center Heisenberg Lie Superalgebras for `2 ≤ m + n` (Proposition 4.4, Part 1) -/

section DiagEvenTwoLe

section DiagEvenVanishing

variable {F : Type*} [Field F] {m n : ℕ} {c : Fin n → F}

/-- In `H_c(m, n) ⊗ H_c(m, n)`, the pure central tensor `z ⊗ z` vanishes whenever `1 ≤ m + n`
and `∀ j, c j ≠ 0`. -/
theorem tmul_diagEvenZ_diagEvenZ (hmn : 1 ≤ m + n) (hc : ∀ j : Fin n, c j ≠ 0) :
    tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
      (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenZ F) (diagEvenZ F) = 0 := by
  rcases Nat.lt_or_ge 0 m with hm | hm
  · let i0 : Fin m := ⟨0, hm⟩
    have hz : LieSuperalgebra.bracket (diagEvenHeisenbergGrading F m n c)
        (diagEvenX₁ F i0) (diagEvenX₂ F i0) = diagEvenZ F := by
      rw [diagEven_bracket_x₁_x₂, ite_eq_left rfl]
    have h := (tmul_bracket_eq_zero_of_comm (diagEvenHeisenbergGrading F m n c)
      (diagEvenX₁_mem_zero F i0) (diagEvenX₂_mem_zero F i0) (diagEvenZ_mem_zero F)
      (diagEven_bracket_z_right F _) (diagEven_bracket_z_right F _)).1
    rwa [hz] at h
  · let j0 : Fin n := ⟨0, by omega⟩
    have hz : LieSuperalgebra.bracket (diagEvenHeisenbergGrading F m n c)
        (diagEvenY F j0) (diagEvenY F j0) = c j0 • diagEvenZ F := by
      rw [diagEven_bracket_y_y, ite_eq_left rfl]
    have h := (tmul_bracket_eq_zero_of_comm (diagEvenHeisenbergGrading F m n c)
      (diagEvenY_mem_one F j0) (diagEvenY_mem_one F j0) (diagEvenZ_mem_zero F)
      (diagEven_bracket_z_right F _) (diagEven_bracket_z_right F _)).1
    rw [hz, map_smul, LinearMap.smul_apply] at h
    simpa [smul_smul, inv_mul_cancel₀ (hc j0)] using congrArg ((c j0)⁻¹ • ·) h

/-- In `H_c(m, n) ⊗ H_c(m, n)`, `z ⊗ y_j = 2 • (y_j ⊗ z)` whenever `c j ≠ 0`. -/
theorem tmul_diagEvenZ_diagEvenY_eq_two_smul (j : Fin n) (hcj : c j ≠ 0) :
    tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
      (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenZ F) (diagEvenY F j) =
    (2 : F) • tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
      (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenY F j) (diagEvenZ F) := by
  set ad := adjointAction (diagEvenHeisenbergGrading F m n c)
  have hz : LieSuperalgebra.bracket (diagEvenHeisenbergGrading F m n c)
      (diagEvenY F j) (diagEvenY F j) = c j • diagEvenZ F := by
    rw [diagEven_bracket_y_y, ite_eq_left rfl]
  have hrel := tmul_bracket_left_of_mem ad ad (diagEvenY F j)
    (diagEvenY_mem_one F j) (diagEvenY_mem_one F j)
  rw [hz, map_smul, LinearMap.smul_apply, adjointAction_apply, hz,
    Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add, map_smul] at hrel
  have hrel' : c j • tmul ad ad (diagEvenZ F) (diagEvenY F j) =
      c j • ((2 : F) • tmul ad ad (diagEvenY F j) (diagEvenZ F)) := by rw [hrel, two_smul, smul_add]
  simpa [smul_smul, inv_mul_cancel₀ hcj, inv_mul_cancel_left₀ hcj] using
    congrArg ((c j)⁻¹ • ·) hrel'

/-- In `H_c(m, n) ⊗ H_c(m, n)`, `y_j ⊗ z = 2 • (z ⊗ y_j)` whenever `c j ≠ 0`. -/
theorem tmul_diagEvenY_diagEvenZ_eq_two_smul (j : Fin n) (hcj : c j ≠ 0) :
    tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
      (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenY F j) (diagEvenZ F) =
    (2 : F) • tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
      (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenZ F) (diagEvenY F j) := by
  set ad := adjointAction (diagEvenHeisenbergGrading F m n c)
  have hz : LieSuperalgebra.bracket (diagEvenHeisenbergGrading F m n c)
      (diagEvenY F j) (diagEvenY F j) = c j • diagEvenZ F := by
    rw [diagEven_bracket_y_y, ite_eq_left rfl]
  have hrel := tmul_bracket_right_of_mem ad ad
    (diagEvenY_mem_one F j) (diagEvenY_mem_one F j) (diagEvenY_mem_one F j)
  rw [hz, map_smul, adjointAction_apply, hz, one_add_one_zmod2, Superalgebra.koszulSign_zero_right,
    one_smul, Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add, map_smul,
    LinearMap.smul_apply] at hrel
  have hrel' : c j • tmul ad ad (diagEvenY F j) (diagEvenZ F) =
      c j • ((2 : F) • tmul ad ad (diagEvenZ F) (diagEvenY F j)) := by rw [hrel, two_smul, smul_add]
  simpa [smul_smul, inv_mul_cancel₀ hcj, inv_mul_cancel_left₀ hcj] using
    congrArg ((c j)⁻¹ • ·) hrel'

/-- When `(3 : F) ≠ 0` and `c j ≠ 0`, `y_j ⊗ z = 0` in `H_c(m, n) ⊗ H_c(m, n)`. -/
theorem tmul_diagEvenY_diagEvenZ_of_three_ne_zero (h3 : (3 : F) ≠ 0) (j : Fin n) (hcj : c j ≠ 0) :
    tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
      (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenY F j) (diagEvenZ F) = 0 := by
  have h1 := tmul_diagEvenZ_diagEvenY_eq_two_smul (F := F) (m := m) (c := c) j hcj
  have h2 := tmul_diagEvenY_diagEvenZ_eq_two_smul (F := F) (m := m) (c := c) j hcj
  set v := tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
    (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenY F j) (diagEvenZ F)
  have h4 : (4 : F) • v = v := by
    calc (4 : F) • v = (2 : F) • ((2 : F) • v) := by rw [smul_smul]; norm_num
      _ = v := by rw [← h1, ← h2]
  have h3v : (3 : F) • v = 0 := by
    simpa [show (4 : F) - 1 = 3 by ring] using
      (by rw [sub_smul, one_smul, h4, sub_self] : ((4 : F) - 1) • v = 0)
  simpa [smul_smul, inv_mul_cancel₀ h3] using congrArg ((3 : F)⁻¹ • ·) h3v

/-- When `(3 : F) ≠ 0` and `c j ≠ 0`, `z ⊗ y_j = 0` in `H_c(m, n) ⊗ H_c(m, n)`. -/
theorem tmul_diagEvenZ_diagEvenY_of_three_ne_zero (h3 : (3 : F) ≠ 0) (j : Fin n) (hcj : c j ≠ 0) :
    tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
      (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenZ F) (diagEvenY F j) = 0 := by
  rw [tmul_diagEvenZ_diagEvenY_eq_two_smul (F := F) (m := m) (c := c) j hcj,
    tmul_diagEvenY_diagEvenZ_of_three_ne_zero h3 j hcj, smul_zero]

private lemma tmul_diagEvenZ_both_of_two_le_gen (hmn : 2 ≤ m + n) (hc : ∀ j : Fin n, c j ≠ 0) :
    (∀ i : Fin m,
      (tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
        (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenZ F) (diagEvenX₁ F i) = 0 ∧
       tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
        (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenX₁ F i) (diagEvenZ F) = 0) ∧
      (tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
        (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenZ F) (diagEvenX₂ F i) = 0 ∧
       tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
        (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenX₂ F i) (diagEvenZ F) = 0)) ∧
    (∀ j : Fin n,
      tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
        (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenZ F) (diagEvenY F j) = 0 ∧
      tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
        (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenY F j) (diagEvenZ F) = 0) := by
  constructor
  · intro i; rcases le_or_gt 2 m with hm2 | hm2
    · obtain ⟨i', hi'⟩ := exists_ne_fin hm2 i
      have hz : LieSuperalgebra.bracket (diagEvenHeisenbergGrading F m n c)
          (diagEvenX₁ F i') (diagEvenX₂ F i') = diagEvenZ F := by
        rw [diagEven_bracket_x₁_x₂, ite_eq_left rfl]
      rw [← hz]
      exact ⟨tmul_bracket_eq_zero_of_comm (diagEvenHeisenbergGrading F m n c)
          (diagEvenX₁_mem_zero F i') (diagEvenX₂_mem_zero F i') (diagEvenX₁_mem_zero F i)
          (diagEven_bracket_x₁_x₁ F i' i) (by rw [diagEven_bracket_x₂_x₁]; simp [hi'.symm]),
        tmul_bracket_eq_zero_of_comm (diagEvenHeisenbergGrading F m n c)
          (diagEvenX₁_mem_zero F i') (diagEvenX₂_mem_zero F i') (diagEvenX₂_mem_zero F i)
          (by rw [diagEven_bracket_x₁_x₂]; simp [hi']) (diagEven_bracket_x₂_x₂ F i' i)⟩
    · let j0 : Fin n := ⟨0, by omega⟩
      have hz : LieSuperalgebra.bracket (diagEvenHeisenbergGrading F m n c)
          (diagEvenY F j0) (diagEvenY F j0) = c j0 • diagEvenZ F := by
        rw [diagEven_bracket_y_y, ite_eq_left rfl]
      have h1 := tmul_bracket_eq_zero_of_comm (diagEvenHeisenbergGrading F m n c)
        (diagEvenY_mem_one F j0) (diagEvenY_mem_one F j0) (diagEvenX₁_mem_zero F i)
        (diagEven_bracket_y_x₁ j0 i) (diagEven_bracket_y_x₁ j0 i)
      have h2 := tmul_bracket_eq_zero_of_comm (diagEvenHeisenbergGrading F m n c)
        (diagEvenY_mem_one F j0) (diagEvenY_mem_one F j0) (diagEvenX₂_mem_zero F i)
        (diagEven_bracket_y_x₂ j0 i) (diagEven_bracket_y_x₂ j0 i)
      rw [hz, map_smul, LinearMap.smul_apply, map_smul] at h1 h2
      exact ⟨⟨by simpa [smul_smul, inv_mul_cancel₀ (hc j0)] using congrArg ((c j0)⁻¹ • ·) h1.1,
              by simpa [smul_smul, inv_mul_cancel₀ (hc j0)] using congrArg ((c j0)⁻¹ • ·) h1.2⟩,
             ⟨by simpa [smul_smul, inv_mul_cancel₀ (hc j0)] using congrArg ((c j0)⁻¹ • ·) h2.1,
              by simpa [smul_smul, inv_mul_cancel₀ (hc j0)] using congrArg ((c j0)⁻¹ • ·) h2.2⟩⟩
  · intro j; rcases Nat.lt_or_ge 0 m with hm | hm
    · let i0 : Fin m := ⟨0, hm⟩
      have hz : LieSuperalgebra.bracket (diagEvenHeisenbergGrading F m n c)
          (diagEvenX₁ F i0) (diagEvenX₂ F i0) = diagEvenZ F := by
        rw [diagEven_bracket_x₁_x₂, ite_eq_left rfl]
      rw [← hz]
      exact tmul_bracket_eq_zero_of_comm (diagEvenHeisenbergGrading F m n c)
        (diagEvenX₁_mem_zero F i0) (diagEvenX₂_mem_zero F i0) (diagEvenY_mem_one F j)
        (diagEven_bracket_x₁_y F i0 j) (diagEven_bracket_x₂_y F i0 j)
    · obtain ⟨j', hj'⟩ := exists_ne_fin (by omega : 2 ≤ n) j
      have hz : LieSuperalgebra.bracket (diagEvenHeisenbergGrading F m n c)
          (diagEvenY F j') (diagEvenY F j') = c j' • diagEvenZ F := by
        rw [diagEven_bracket_y_y, ite_eq_left rfl]
      have hy := tmul_bracket_eq_zero_of_comm (diagEvenHeisenbergGrading F m n c)
        (diagEvenY_mem_one F j') (diagEvenY_mem_one F j') (diagEvenY_mem_one F j)
        (by rw [diagEven_bracket_y_y]; simp [hj']) (by rw [diagEven_bracket_y_y]; simp [hj'])
      rw [hz, map_smul, LinearMap.smul_apply, map_smul] at hy
      exact ⟨by simpa [smul_smul, inv_mul_cancel₀ (hc j')] using congrArg ((c j')⁻¹ • ·) hy.1,
             by simpa [smul_smul, inv_mul_cancel₀ (hc j')] using congrArg ((c j')⁻¹ • ·) hy.2⟩

/-- When `2 ≤ m + n` and `∀ j, c j ≠ 0`, `z ⊗ u = 0` for every `u : DiagEvenHeisenberg F m n c`. -/
theorem tmul_diagEvenZ_left_of_two_le (hmn : 2 ≤ m + n) (hc : ∀ j : Fin n, c j ≠ 0)
    (u : DiagEvenHeisenberg F m n c) :
    tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
      (adjointAction (diagEvenHeisenbergGrading F m n c)) (diagEvenZ F) u = 0 := by
  have hgen := tmul_diagEvenZ_both_of_two_le_gen (F := F) (m := m) (n := n) (c := c) hmn hc
  have hzz := tmul_diagEvenZ_diagEvenZ (F := F) (m := m) (n := n) (c := c) (by omega) hc
  rw [diagEven_decomp F u]
  simp only [map_add, map_sum, map_smul, hzz, fun i ↦ ((hgen.1 i).1).1, fun i ↦ ((hgen.1 i).2).1,
    fun j ↦ (hgen.2 j).1, smul_zero, Finset.sum_const_zero, add_zero]

/-- When `2 ≤ m + n` and `∀ j, c j ≠ 0`, `u ⊗ z = 0` for every `u : DiagEvenHeisenberg F m n c`. -/
theorem tmul_diagEvenZ_right_of_two_le (hmn : 2 ≤ m + n) (hc : ∀ j : Fin n, c j ≠ 0)
    (u : DiagEvenHeisenberg F m n c) :
    tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
      (adjointAction (diagEvenHeisenbergGrading F m n c)) u (diagEvenZ F) = 0 := by
  have hgen := tmul_diagEvenZ_both_of_two_le_gen (F := F) (m := m) (n := n) (c := c) hmn hc
  have hzz := tmul_diagEvenZ_diagEvenZ (F := F) (m := m) (n := n) (c := c) (by omega) hc
  rw [diagEven_decomp F u]
  simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, hzz, fun i ↦ ((hgen.1 i).1).2, fun i ↦ ((hgen.1 i).2).2,
    fun j ↦ (hgen.2 j).2, smul_zero, Finset.sum_const_zero, add_zero]

end DiagEvenVanishing

section DiagEvenEquivs

variable (F : Type*) [Field F] {m n : ℕ} {c : Fin n → F}

/-- For `2 ≤ m + n` and `∀ j, c j ≠ 0`, the canonical quotient homomorphism induces a Lie
superalgebra isomorphism
`H_c(m, n) ⊗ H_c(m, n) ≃ (H_c(m, n) / H_c(m, n)²) ⊗ (H_c(m, n) / H_c(m, n)²)`. -/
noncomputable def diagEvenTensorSquareEquivAbelianization (hmn : 2 ≤ m + n)
    (hc : ∀ j : Fin n, c j ≠ 0) :
    Equiv (nonabelianTensorGrading (adjointAction (diagEvenHeisenbergGrading F m n c))
        (adjointAction (diagEvenHeisenbergGrading F m n c)))
      (nonabelianTensorGrading
        (adjointAction (abelianizationGrading (diagEvenHeisenbergGrading F m n c)))
        (adjointAction (abelianizationGrading (diagEvenHeisenbergGrading F m n c)))) :=
  tensorSquareEquivAbelianizationOfKillDerived (diagEvenHeisenbergGrading F m n c)
    (fun w hw v ↦ by
      rw [derivedSubmodule_diagEvenHeisenberg (by omega) hc, Submodule.mem_span_singleton] at hw
      rcases hw with ⟨r, rfl⟩
      rw [map_smul, LinearMap.smul_apply, tmul_diagEvenZ_left_of_two_le hmn hc v, smul_zero])
    (fun u w hw ↦ by
      rw [derivedSubmodule_diagEvenHeisenberg (by omega) hc, Submodule.mem_span_singleton] at hw
      rcases hw with ⟨r, rfl⟩
      rw [map_smul, tmul_diagEvenZ_right_of_two_le hmn hc u, smul_zero])

@[simp, grind =]
theorem diagEvenTensorSquareEquivAbelianization_tmul (hmn : 2 ≤ m + n)
    (hc : ∀ j : Fin n, c j ≠ 0) (u v : DiagEvenHeisenberg F m n c) :
    diagEvenTensorSquareEquivAbelianization F hmn hc
      (tmul (adjointAction (diagEvenHeisenbergGrading F m n c))
        (adjointAction (diagEvenHeisenbergGrading F m n c)) u v) =
    tmul (adjointAction (abelianizationGrading (diagEvenHeisenbergGrading F m n c)))
      (adjointAction (abelianizationGrading (diagEvenHeisenbergGrading F m n c)))
      (mkAbelianization (diagEvenHeisenbergGrading F m n c) u)
      (mkAbelianization (diagEvenHeisenbergGrading F m n c) v) :=
  tensorSquareEquivAbelianizationOfKillDerived_tmul _ _ _ u v

/-- Explicit Lie superalgebra isomorphism
`H_c(m, n) ⊗ H_c(m, n) ≃ A(4 * m ^ 2 + n ^ 2 | 4 * m * n)` whenever `2 ≤ m + n` and
`∀ j, c j ≠ 0`. -/
noncomputable def diagEvenTensorSquareEquivAbelianModel (hmn : 2 ≤ m + n)
    (hc : ∀ j : Fin n, c j ≠ 0) :
    Equiv (nonabelianTensorGrading (adjointAction (diagEvenHeisenbergGrading F m n c))
        (adjointAction (diagEvenHeisenbergGrading F m n c)))
      (abelianModelGrading F (4 * m ^ 2 + n ^ 2) (4 * m * n)) :=
  let eAb := abelianizationDiagEvenEquiv F (by omega : 1 ≤ m + n) hc
  have hact : ∀ q₁ q₂,
      eAb (adjointAction (abelianizationGrading (diagEvenHeisenbergGrading F m n c)) q₁ q₂) =
        adjointAction (abelianModelGrading F (2 * m) n) (eAb q₁) (eAb q₂) := eAb.map_bracket
  ((diagEvenTensorSquareEquivAbelianization F hmn hc).trans
    (nonabelianTensorEquiv eAb eAb hact hact)).trans
    (abelianModelTensorSquareEquivOfEq F (by ring) (by ring))

/-- When `2 ≤ m + n` and `∀ j, c j ≠ 0`, `H_c(m, n) ⊗ H_c(m, n)` is abelian. -/
theorem isAbelian_diagEvenTensorSquare_of_two_le (hmn : 2 ≤ m + n) (hc : ∀ j : Fin n, c j ≠ 0) :
    IsAbelian (nonabelianTensorGrading (adjointAction (diagEvenHeisenbergGrading F m n c))
      (adjointAction (diagEvenHeisenbergGrading F m n c))) :=
  (diagEvenTensorSquareEquivAbelianModel F hmn hc).isAbelian_iff.mpr
    (isAbelian_abelianModel F (4 * m ^ 2 + n ^ 2) (4 * m * n))

/-- When `2 ≤ m + n` and `∀ j, c j ≠ 0`, `H_c(m, n) ⊗ H_c(m, n)` has superdimension
`(4 * m ^ 2 + n ^ 2 | 4 * m * n)`. -/
theorem hasSuperdim_diagEvenTensorSquare_of_two_le (hmn : 2 ≤ m + n) (hc : ∀ j : Fin n, c j ≠ 0) :
    HasSuperdim F (nonabelianTensorGrading (adjointAction (diagEvenHeisenbergGrading F m n c))
      (adjointAction (diagEvenHeisenbergGrading F m n c))) (4 * m ^ 2 + n ^ 2) (4 * m * n) :=
  hasSuperdim_of_equiv_local (diagEvenTensorSquareEquivAbelianModel F hmn hc)
    (hasSuperdim_abelianModel F (4 * m ^ 2 + n ^ 2) (4 * m * n))

/-- When `2 ≤ m + n` and `∀ j, c j ≠ 0`, `dim (H_c(m, n) ⊗ H_c(m, n)) = (2 * m + n) ^ 2`. -/
theorem finrank_diagEvenTensorSquare_of_two_le (hmn : 2 ≤ m + n) (hc : ∀ j : Fin n, c j ≠ 0) :
    Module.finrank F (NonabelianTensor (adjointAction (diagEvenHeisenbergGrading F m n c))
      (adjointAction (diagEvenHeisenbergGrading F m n c))) = (2 * m + n) ^ 2 := by
  rw [finrank_of_equiv_abelianModel (diagEvenTensorSquareEquivAbelianModel F hmn hc)]; ring

/-- For `2 ≤ m + n`, `H(m, n) ⊗ H(m, n) ≃ (H(m, n) / H(m, n)²) ⊗ (H(m, n) / H(m, n)²)`. -/
noncomputable def evenHeisenbergTensorSquareEquivAbelianization (hmn : 2 ≤ m + n) :
    Equiv (nonabelianTensorGrading (adjointAction (evenHeisenbergGrading F m n))
        (adjointAction (evenHeisenbergGrading F m n)))
      (nonabelianTensorGrading (adjointAction (abelianizationGrading (evenHeisenbergGrading F m n)))
        (adjointAction (abelianizationGrading (evenHeisenbergGrading F m n)))) :=
  diagEvenTensorSquareEquivAbelianization F hmn fun _ ↦ one_ne_zero

@[simp, grind =]
theorem evenHeisenbergTensorSquareEquivAbelianization_tmul (hmn : 2 ≤ m + n)
    (u v : EvenHeisenberg F m n) :
    evenHeisenbergTensorSquareEquivAbelianization F hmn
      (tmul (adjointAction (evenHeisenbergGrading F m n))
        (adjointAction (evenHeisenbergGrading F m n)) u v) =
    tmul (adjointAction (abelianizationGrading (evenHeisenbergGrading F m n)))
      (adjointAction (abelianizationGrading (evenHeisenbergGrading F m n)))
      (mkAbelianization (evenHeisenbergGrading F m n) u)
      (mkAbelianization (evenHeisenbergGrading F m n) v) :=
  diagEvenTensorSquareEquivAbelianization_tmul F hmn (fun _ ↦ one_ne_zero) u v

/-- For `2 ≤ m + n`, `H(m, n) ⊗ H(m, n) ≃ A(4 * m ^ 2 + n ^ 2 | 4 * m * n)`. -/
noncomputable def evenHeisenbergTensorSquareEquivAbelianModel (hmn : 2 ≤ m + n) :
    Equiv (nonabelianTensorGrading (adjointAction (evenHeisenbergGrading F m n))
      (adjointAction (evenHeisenbergGrading F m n)))
      (abelianModelGrading F (4 * m ^ 2 + n ^ 2) (4 * m * n)) :=
  diagEvenTensorSquareEquivAbelianModel F hmn fun _ ↦ one_ne_zero

/-- For `2 ≤ m + n`, `H(m, n) ⊗ H(m, n)` has superdimension `(4 * m ^ 2 + n ^ 2 | 4 * m * n)`. -/
theorem hasSuperdim_evenHeisenbergTensorSquare_of_two_le (hmn : 2 ≤ m + n) :
    HasSuperdim F (nonabelianTensorGrading (adjointAction (evenHeisenbergGrading F m n))
      (adjointAction (evenHeisenbergGrading F m n))) (4 * m ^ 2 + n ^ 2) (4 * m * n) :=
  hasSuperdim_diagEvenTensorSquare_of_two_le F hmn fun _ ↦ one_ne_zero

/-- For `2 ≤ m + n`, `dim (H(m, n) ⊗ H(m, n)) = (2 * m + n) ^ 2`. -/
theorem finrank_evenHeisenbergTensorSquare_of_two_le (hmn : 2 ≤ m + n) :
    Module.finrank F (NonabelianTensor (adjointAction (evenHeisenbergGrading F m n))
      (adjointAction (evenHeisenbergGrading F m n))) = (2 * m + n) ^ 2 :=
  finrank_diagEvenTensorSquare_of_two_le F hmn fun _ ↦ one_ne_zero

end DiagEvenEquivs

end DiagEvenTwoLe

/-! ### 2. Exceptional Even-Center Cases `H(1, 0)` and `H(0, 1)` (Proposition 4.4, Parts 2 & 3) -/

section EvenOneZero

private lemma diagEvenOneZero_mem_one_eq_zero {R : Type*} [CommRing R] {c : Fin 0 → R}
    {u : DiagEvenHeisenberg R 1 0 c} (hu : u ∈ diagEvenHeisenbergGrading R 1 0 c 1) : u = 0 := by
  have h := mem_diagEvenHeisenbergGrading_one.mp hu
  exact DiagEvenHeisenberg.ext h.1 h.2.1 h.2.2 (Subsingleton.elim _ _)

private lemma diagEvenOneZero_tmul_rels {R : Type*} [CommRing R] (c : Fin 0 → R) :
    let ad := adjointAction (diagEvenHeisenbergGrading R 1 0 c)
    tmul ad ad (diagEvenZ R) (diagEvenZ R) = 0 ∧
    tmul ad ad (diagEvenZ R) (diagEvenX₁ R 0) = -tmul ad ad (diagEvenX₁ R 0) (diagEvenZ R) ∧
    tmul ad ad (diagEvenZ R) (diagEvenX₂ R 0) = -tmul ad ad (diagEvenX₂ R 0) (diagEvenZ R) := by
  set ad := adjointAction (diagEvenHeisenbergGrading R 1 0 c)
  have hz : LieSuperalgebra.bracket (diagEvenHeisenbergGrading R 1 0 c)
      (diagEvenX₁ R (0 : Fin 1)) (diagEvenX₂ R (0 : Fin 1)) = diagEvenZ R := by
    rw [diagEven_bracket_x₁_x₂, ite_eq_left rfl]
  refine ⟨?_, ?_, ?_⟩
  · have h := tmul_bracket_left_of_mem ad ad (diagEvenZ R)
      (diagEvenX₁_mem_zero R (0 : Fin 1)) (diagEvenX₂_mem_zero R (0 : Fin 1))
    rw [hz] at h; rw [h]
    simp only [ad, adjointAction_apply, diagEven_bracket_z_right, map_zero, smul_zero, sub_self]
  · have h := tmul_bracket_left_of_mem ad ad (diagEvenX₁ R 0)
      (diagEvenX₁_mem_zero R (0 : Fin 1)) (diagEvenX₂_mem_zero R (0 : Fin 1))
    rw [hz] at h; rw [h]
    simp only [ad, adjointAction_apply, diagEven_bracket_x₂_x₁, diagEven_bracket_x₁_x₁, ↓reduceIte,
      map_neg, map_zero, smul_zero, sub_zero]
  · have h := tmul_bracket_left_of_mem ad ad (diagEvenX₂ R 0)
      (diagEvenX₁_mem_zero R (0 : Fin 1)) (diagEvenX₂_mem_zero R (0 : Fin 1))
    rw [hz] at h; rw [h]
    simp only [ad, adjointAction_apply, diagEven_bracket_x₂_x₂, diagEven_bracket_x₁_x₂, ↓reduceIte,
      Superalgebra.koszulSign_zero_left, one_smul, map_zero, zero_sub]

private noncomputable def diagEvenOneZeroPairing (R : Type*) [CommRing R] (c : Fin 0 → R) :
    DiagEvenHeisenberg R 1 0 c →ₗ[R] DiagEvenHeisenberg R 1 0 c →ₗ[R] AbelianModel R 6 0 :=
  LinearMap.mk₂ R
    (fun u v ↦ (![u.x₁ 0 * v.x₁ 0, u.x₁ 0 * v.x₂ 0, u.x₂ 0 * v.x₁ 0, u.x₂ 0 * v.x₂ 0,
                  u.x₁ 0 * v.z - u.z * v.x₁ 0, u.x₂ 0 * v.z - u.z * v.x₂ 0], 0))
    (fun _ _ _ ↦ Prod.ext (funext fun k ↦ by fin_cases k <;> simp <;> ring)
      (by funext k; exact Fin.elim0 k))
    (fun _ _ _ ↦ Prod.ext (funext fun k ↦ by fin_cases k <;> simp <;> ring)
      (by funext k; exact Fin.elim0 k))
    (fun _ _ _ ↦ Prod.ext (funext fun k ↦ by fin_cases k <;> simp <;> ring)
      (by funext k; exact Fin.elim0 k))
    (fun _ _ _ ↦ Prod.ext (funext fun k ↦ by fin_cases k <;> simp <;> ring)
      (by funext k; exact Fin.elim0 k))

private lemma isLieSuperpairing_diagEvenOneZero (R : Type*) [CommRing R] (c : Fin 0 → R) :
    IsLieSuperpairing (adjointAction (diagEvenHeisenbergGrading R 1 0 c))
      (adjointAction (diagEvenHeisenbergGrading R 1 0 c))
      (abelianModelGrading R 6 0) (diagEvenOneZeroPairing R c) := by
  refine ⟨?_, ?_, ?_, fun _ _ _ _ _ _ _ _ ↦ by
    rw [abelianModel_bracket_apply, smul_zero, neg_zero]
    exact Prod.ext (funext fun k ↦ by
        fin_cases k <;> simp [diagEvenOneZeroPairing, adjointAction_apply, diagEven_bracket_apply])
      (fin0_eq _ _)⟩
  · intro i j u v hu hv; rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
      · rw [zero_add]; exact (Superalgebra.mem_prodGrading_zero_iff R _ _).mpr rfl
      · rw [diagEvenOneZero_mem_one_eq_zero hv, map_zero]; exact zero_mem _
    · rw [diagEvenOneZero_mem_one_eq_zero hu, map_zero, LinearMap.zero_apply]; exact zero_mem _
  · intro i i' u u' v hu hu'
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl; swap
    · rw [diagEvenOneZero_mem_one_eq_zero hu]
      simp only [diagEvenOneZeroPairing, adjointAction_apply, sub_self, map_zero,
        LinearMap.zero_apply, smul_zero]
    rcases Superalgebra.eq_zero_or_eq_one i' with rfl | rfl; swap
    · rw [diagEvenOneZero_mem_one_eq_zero hu']
      simp [diagEvenOneZeroPairing, adjointAction_apply]
    rw [Superalgebra.koszulSign_zero_left, one_smul]
    exact Prod.ext (funext fun k ↦ by
        fin_cases k <;>
          simp [diagEvenOneZeroPairing, adjointAction_apply, diagEven_bracket_apply] <;> ring)
      (fin0_eq _ _)
  · intro i j j' u v v' hu hv hv'
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl; swap
    · rw [diagEvenOneZero_mem_one_eq_zero hu]
      simp [diagEvenOneZeroPairing, adjointAction_apply]
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl; swap
    · rw [diagEvenOneZero_mem_one_eq_zero hv]
      simp [diagEvenOneZeroPairing, adjointAction_apply]
    rcases Superalgebra.eq_zero_or_eq_one j' with rfl | rfl; swap
    · rw [diagEvenOneZero_mem_one_eq_zero hv']
      simp [diagEvenOneZeroPairing, adjointAction_apply]
    rw [zero_add, Superalgebra.koszulSign_zero_left, one_smul, one_smul]
    exact Prod.ext (funext fun k ↦ by
        fin_cases k <;>
          simp [diagEvenOneZeroPairing, adjointAction_apply, diagEven_bracket_apply] <;> ring)
      (fin0_eq _ _)

/-- Explicit Lie superalgebra isomorphism `H_c(1, 0) ⊗ H_c(1, 0) ≃ A(6 | 0)` over any commutative
ring `R`. -/
noncomputable def diagEvenOneZeroTensorEquiv (R : Type*) [CommRing R] (c : Fin 0 → R) :
    Equiv (nonabelianTensorGrading (adjointAction (diagEvenHeisenbergGrading R 1 0 c))
      (adjointAction (diagEvenHeisenbergGrading R 1 0 c))) (abelianModelGrading R 6 0) :=
  let ℒ := diagEvenHeisenbergGrading R 1 0 c
  let ad := adjointAction ℒ
  let fwd := nonabelianTensorLift (isLieSuperpairing_diagEvenOneZero R c)
  let X₁ : DiagEvenHeisenberg R 1 0 c := diagEvenX₁ R 0
  let X₂ : DiagEvenHeisenberg R 1 0 c := diagEvenX₂ R 0
  let Z : DiagEvenHeisenberg R 1 0 c := diagEvenZ R
  let bwd : AbelianModel R 6 0 →ₗ[R] NonabelianTensor ad ad :=
    { toFun := fun w ↦ w.1 0 • tmul ad ad X₁ X₁ + w.1 1 • tmul ad ad X₁ X₂ +
        w.1 2 • tmul ad ad X₂ X₁ + w.1 3 • tmul ad ad X₂ X₂ +
        w.1 4 • tmul ad ad X₁ Z + w.1 5 • tmul ad ad X₂ Z
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Pi.add_apply, add_smul]; abel
      map_smul' := fun _ _ ↦ by simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, smul_add] }
  ⟨LinearEquiv.ofLinearMap fwd.toLinearMap bwd
    (LinearMap.ext fun w ↦ by
      change fwd (bwd w) = w
      dsimp only [fwd, bwd, ad, ℒ, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [map_add, map_smul, nonabelianTensorLift_tmul]
      exact Prod.ext
        (funext fun k ↦ by
          fin_cases k <;>
            (dsimp only [diagEvenOneZeroPairing, LinearMap.mk₂_apply, X₁, X₂, Z]; simp))
        (fin0_eq _ _))
    (nonabelianTensor_linearMap_ext fun u v ↦ by
      have hdecomp : ∀ a : DiagEvenHeisenberg R 1 0 c, a = a.x₁ 0 • X₁ + a.x₂ 0 • X₂ + a.z • Z :=
        fun a ↦ by simpa [X₁, X₂, Z, Fin.sum_univ_one] using diagEven_decomp R a
      have hrels := diagEvenOneZero_tmul_rels c
      change bwd (fwd (tmul ad ad u v)) = tmul ad ad u v; dsimp only [fwd]
      rw [nonabelianTensorLift_tmul]
      change (u.x₁ 0 * v.x₁ 0) • tmul ad ad X₁ X₁ + (u.x₁ 0 * v.x₂ 0) • tmul ad ad X₁ X₂ +
        (u.x₂ 0 * v.x₁ 0) • tmul ad ad X₂ X₁ + (u.x₂ 0 * v.x₂ 0) • tmul ad ad X₂ X₂ +
        (u.x₁ 0 * v.z - u.z * v.x₁ 0) • tmul ad ad X₁ Z +
        (u.x₂ 0 * v.z - u.z * v.x₂ 0) • tmul ad ad X₂ Z = tmul ad ad u v
      conv_rhs => rw [hdecomp u, hdecomp v]; dsimp only [X₁, X₂, Z, ad, ℒ]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add,
        smul_smul, hrels.1, hrels.2.1, hrels.2.2, smul_neg, smul_zero, add_zero, sub_smul,
        mul_comm (v.x₁ 0), mul_comm (v.x₂ 0), mul_comm v.z]; abel),
   fwd.isHomogeneous_zero, fwd.map_bracket⟩

/-- Explicit Lie superalgebra isomorphism `H(1, 0) ⊗ H(1, 0) ≃ A(6 | 0)` over any commutative ring
`R`. -/
noncomputable def evenHeisenbergOneZeroTensorEquiv (R : Type*) [CommRing R] :
    Equiv (nonabelianTensorGrading (adjointAction (evenHeisenbergGrading R 1 0))
      (adjointAction (evenHeisenbergGrading R 1 0))) (abelianModelGrading R 6 0) :=
  diagEvenOneZeroTensorEquiv R fun _ ↦ 1

@[simp, grind =]
theorem evenHeisenbergOneZeroTensorEquiv_tmul (R : Type*) [CommRing R]
    (u v : EvenHeisenberg R 1 0) :
    evenHeisenbergOneZeroTensorEquiv R
      (tmul (adjointAction (evenHeisenbergGrading R 1 0))
        (adjointAction (evenHeisenbergGrading R 1 0)) u v) =
    (![u.x₁ 0 * v.x₁ 0, u.x₁ 0 * v.x₂ 0, u.x₂ 0 * v.x₁ 0, u.x₂ 0 * v.x₂ 0,
       u.x₁ 0 * v.z - u.z * v.x₁ 0, u.x₂ 0 * v.z - u.z * v.x₂ 0], 0) := by
  dsimp only [evenHeisenbergOneZeroTensorEquiv, diagEvenOneZeroTensorEquiv]
  exact nonabelianTensorLift_tmul (isLieSuperpairing_diagEvenOneZero R fun _ ↦ 1) u v

/-- Over any commutative ring `R`, `H(1, 0) ⊗ H(1, 0)` is abelian. -/
theorem isAbelian_evenHeisenbergOneZeroTensorSquare (R : Type*) [CommRing R] :
    IsAbelian (nonabelianTensorGrading (adjointAction (evenHeisenbergGrading R 1 0))
      (adjointAction (evenHeisenbergGrading R 1 0))) :=
  (evenHeisenbergOneZeroTensorEquiv R).isAbelian_iff.mpr (isAbelian_abelianModel R 6 0)

/-- Over any field `F`, `H_c(1, 0) ⊗ H_c(1, 0)` has superdimension `(6 | 0)`. -/
theorem hasSuperdim_diagEvenOneZeroTensorSquare (F : Type*) [Field F] (c : Fin 0 → F) :
    HasSuperdim F (nonabelianTensorGrading (adjointAction (diagEvenHeisenbergGrading F 1 0 c))
      (adjointAction (diagEvenHeisenbergGrading F 1 0 c))) 6 0 :=
  hasSuperdim_of_equiv_local (diagEvenOneZeroTensorEquiv F c) (hasSuperdim_abelianModel F 6 0)

/-- Over any field `F`, `H(1, 0) ⊗ H(1, 0)` has superdimension `(6 | 0)`. -/
theorem hasSuperdim_evenHeisenbergOneZeroTensorSquare (F : Type*) [Field F] :
    HasSuperdim F (nonabelianTensorGrading (adjointAction (evenHeisenbergGrading F 1 0))
      (adjointAction (evenHeisenbergGrading F 1 0))) 6 0 :=
  hasSuperdim_diagEvenOneZeroTensorSquare F fun _ ↦ 1

/-- Over any field `F`, `dim (H(1, 0) ⊗ H(1, 0)) = 6`. -/
theorem finrank_evenHeisenbergOneZeroTensorSquare (F : Type*) [Field F] :
    Module.finrank F (NonabelianTensor (adjointAction (evenHeisenbergGrading F 1 0))
      (adjointAction (evenHeisenbergGrading F 1 0))) = 6 :=
  finrank_of_equiv_abelianModel (evenHeisenbergOneZeroTensorEquiv F)

end EvenOneZero

section EvenZeroOne

private noncomputable def diagEvenZeroOnePairing (F : Type*) [Field F] (c : Fin 1 → F) :
    DiagEvenHeisenberg F 0 1 c →ₗ[F] DiagEvenHeisenberg F 0 1 c →ₗ[F] AbelianModel F 1 0 :=
  LinearMap.mk₂ F (fun u v ↦ (![u.y 0 * v.y 0], 0))
    (fun _ _ _ ↦ Prod.ext (funext fun k ↦ by fin_cases k; simp [add_mul])
      (by funext k; exact Fin.elim0 k))
    (fun _ _ _ ↦ Prod.ext (funext fun k ↦ by fin_cases k; simp [mul_assoc])
      (by funext k; exact Fin.elim0 k))
    (fun _ _ _ ↦ Prod.ext (funext fun k ↦ by fin_cases k; simp [mul_add])
      (by funext k; exact Fin.elim0 k))
    (fun _ _ _ ↦ Prod.ext (funext fun k ↦ by fin_cases k; simp [mul_left_comm])
      (by funext k; exact Fin.elim0 k))

private lemma isLieSuperpairing_diagEvenZeroOne {F : Type*} [Field F] (c : Fin 1 → F) :
    IsLieSuperpairing (adjointAction (diagEvenHeisenbergGrading F 0 1 c))
      (adjointAction (diagEvenHeisenbergGrading F 0 1 c))
      (abelianModelGrading F 1 0) (diagEvenZeroOnePairing F c) := by
  have hf_brL : ∀ a b w : DiagEvenHeisenberg F 0 1 c,
      diagEvenZeroOnePairing F c
        (LieSuperalgebra.bracket (diagEvenHeisenbergGrading F 0 1 c) a b) w = 0 := fun _ _ _ ↦
    Prod.ext (funext fun k ↦ by
      fin_cases k; simp [diagEvenZeroOnePairing, diagEven_bracket_apply]) (fin0_eq _ _)
  have hf_brR : ∀ w a b : DiagEvenHeisenberg F 0 1 c,
      diagEvenZeroOnePairing F c w
        (LieSuperalgebra.bracket (diagEvenHeisenbergGrading F 0 1 c) a b) = 0 := fun _ _ _ ↦
    Prod.ext (funext fun k ↦ by
      fin_cases k; simp [diagEvenZeroOnePairing, diagEven_bracket_apply]) (fin0_eq _ _)
  refine ⟨?_,
    fun _ _ _ _ _ _ _ ↦ by simp only [adjointAction_apply, hf_brL, hf_brR, smul_zero, sub_self],
    fun _ _ _ _ _ _ _ _ _ ↦ by simp only [adjointAction_apply, hf_brL, hf_brR, smul_zero, sub_self],
    fun _ _ _ _ _ _ _ _ ↦ by
      simp only [adjointAction_apply, hf_brL, abelianModel_bracket_apply, smul_zero, neg_zero]⟩
  intro i j u v hu hv
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
  · rw [zero_add]; exact (Superalgebra.mem_prodGrading_zero_iff F _ _).mpr rfl
  · rw [zero_add]; exact (Superalgebra.mem_prodGrading_one_iff F _ _).mpr
      (funext fun k ↦ by
        fin_cases k; simp [diagEvenZeroOnePairing, mem_diagEvenHeisenbergGrading_zero.mp hu])
  · rw [add_zero]; exact (Superalgebra.mem_prodGrading_one_iff F _ _).mpr
      (funext fun k ↦ by
        fin_cases k; simp [diagEvenZeroOnePairing, mem_diagEvenHeisenbergGrading_zero.mp hv])
  · rw [one_add_one_zmod2]; exact (Superalgebra.mem_prodGrading_zero_iff F _ _).mpr rfl

/-- When `(3 : F) ≠ 0` and `∀ j, c j ≠ 0`, `H_c(0, 1) ⊗ H_c(0, 1) ≃ A(1 | 0)`. -/
noncomputable def diagEvenZeroOneTensorEquiv {F : Type*} [Field F] {c : Fin 1 → F}
    (h3 : (3 : F) ≠ 0) (hc : ∀ j : Fin 1, c j ≠ 0) :
    Equiv (nonabelianTensorGrading (adjointAction (diagEvenHeisenbergGrading F 0 1 c))
      (adjointAction (diagEvenHeisenbergGrading F 0 1 c))) (abelianModelGrading F 1 0) :=
  let ℒ := diagEvenHeisenbergGrading F 0 1 c
  let ad := adjointAction ℒ
  let fwd := nonabelianTensorLift (isLieSuperpairing_diagEvenZeroOne c)
  let Z : DiagEvenHeisenberg F 0 1 c := diagEvenZ F
  let Y : DiagEvenHeisenberg F 0 1 c := diagEvenY F 0
  let bwd : AbelianModel F 1 0 →ₗ[F] NonabelianTensor ad ad :=
    { toFun := fun w ↦ w.1 0 • tmul ad ad Y Y
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Pi.add_apply, add_smul]
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply] }
  ⟨LinearEquiv.ofLinearMap fwd.toLinearMap bwd
    (LinearMap.ext fun w ↦ by
      change fwd (bwd w) = w
      dsimp only [fwd, bwd, ad, ℒ, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [map_smul, nonabelianTensorLift_tmul]
      exact Prod.ext
        (funext fun k ↦ by
          fin_cases k; dsimp only [diagEvenZeroOnePairing, LinearMap.mk₂_apply, Y]; simp)
        (fin0_eq _ _))
    (nonabelianTensor_linearMap_ext fun u v ↦ by
      have hdecomp : ∀ a : DiagEvenHeisenberg F 0 1 c, a = a.z • Z + a.y 0 • Y :=
        fun a ↦ by simpa [Z, Y, Fin.sum_univ_one] using diagEven_decomp F a
      change bwd (fwd (tmul ad ad u v)) = tmul ad ad u v
      dsimp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]; rw [nonabelianTensorLift_tmul]
      conv_rhs => rw [hdecomp u, hdecomp v]
      dsimp only [diagEvenZeroOnePairing, LinearMap.mk₂_apply, Z, Y, ad, ℒ]
      simp only [Matrix.cons_val_zero, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, smul_smul, tmul_diagEvenZ_diagEvenZ (by omega : 1 ≤ 0 + 1) hc,
        tmul_diagEvenZ_diagEvenY_of_three_ne_zero h3 0 (hc 0),
        tmul_diagEvenY_diagEvenZ_of_three_ne_zero h3 0 (hc 0), smul_zero, zero_add]
      rw [mul_comm]),
   fwd.isHomogeneous_zero, fwd.map_bracket⟩

/-- Explicit Lie superalgebra isomorphism `H(0, 1) ⊗ H(0, 1) ≃ A(1 | 0)` over any field `F` of
characteristic different from `3`. -/
noncomputable def evenHeisenbergZeroOneTensorEquiv {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) :
    Equiv (nonabelianTensorGrading (adjointAction (evenHeisenbergGrading F 0 1))
      (adjointAction (evenHeisenbergGrading F 0 1))) (abelianModelGrading F 1 0) :=
  diagEvenZeroOneTensorEquiv h3 fun _ ↦ one_ne_zero

@[simp, grind =]
theorem evenHeisenbergZeroOneTensorEquiv_tmul {F : Type*} [Field F] (h3 : (3 : F) ≠ 0)
    (u v : EvenHeisenberg F 0 1) :
    evenHeisenbergZeroOneTensorEquiv h3
      (tmul (adjointAction (evenHeisenbergGrading F 0 1))
        (adjointAction (evenHeisenbergGrading F 0 1)) u v) = (![u.y 0 * v.y 0], 0) := by
  dsimp only [evenHeisenbergZeroOneTensorEquiv, diagEvenZeroOneTensorEquiv]
  exact nonabelianTensorLift_tmul (isLieSuperpairing_diagEvenZeroOne (fun _ : Fin 1 ↦ (1 : F))) u v

/-- When `(3 : F) ≠ 0`, `H(0, 1) ⊗ H(0, 1)` is abelian. -/
theorem isAbelian_evenHeisenbergZeroOneTensorSquare {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) :
    IsAbelian (nonabelianTensorGrading (adjointAction (evenHeisenbergGrading F 0 1))
      (adjointAction (evenHeisenbergGrading F 0 1))) :=
  (evenHeisenbergZeroOneTensorEquiv h3).isAbelian_iff.mpr (isAbelian_abelianModel F 1 0)

/-- When `(3 : F) ≠ 0` and `∀ j, c j ≠ 0`, `H_c(0, 1) ⊗ H_c(0, 1)` has superdimension `(1 | 0)`. -/
theorem hasSuperdim_diagEvenZeroOneTensorSquare {F : Type*} [Field F] {c : Fin 1 → F}
    (h3 : (3 : F) ≠ 0) (hc : ∀ j : Fin 1, c j ≠ 0) :
    HasSuperdim F (nonabelianTensorGrading (adjointAction (diagEvenHeisenbergGrading F 0 1 c))
      (adjointAction (diagEvenHeisenbergGrading F 0 1 c))) 1 0 :=
  hasSuperdim_of_equiv_local (diagEvenZeroOneTensorEquiv h3 hc) (hasSuperdim_abelianModel F 1 0)

/-- When `(3 : F) ≠ 0`, `H(0, 1) ⊗ H(0, 1)` has superdimension `(1 | 0)`. -/
theorem hasSuperdim_evenHeisenbergZeroOneTensorSquare {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) :
    HasSuperdim F (nonabelianTensorGrading (adjointAction (evenHeisenbergGrading F 0 1))
      (adjointAction (evenHeisenbergGrading F 0 1))) 1 0 :=
  hasSuperdim_diagEvenZeroOneTensorSquare h3 fun _ ↦ one_ne_zero

/-- When `(3 : F) ≠ 0`, `dim (H(0, 1) ⊗ H(0, 1)) = 1`. -/
theorem finrank_evenHeisenbergZeroOneTensorSquare {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) :
    Module.finrank F (NonabelianTensor (adjointAction (evenHeisenbergGrading F 0 1))
      (adjointAction (evenHeisenbergGrading F 0 1))) = 1 :=
  finrank_of_equiv_abelianModel (evenHeisenbergZeroOneTensorEquiv h3)

/-- Characteristic-`3` sharpness witness: over `ZMod 3`, `H(0, 1) ⊗ H(0, 1) ≃ A(1 | 1)` (rather
than `A(1 | 0)`), because `z ⊗ y = -(y ⊗ z)` survives in characteristic `3`. -/
noncomputable def evenHeisenbergZeroOneTensorEquivZMod3 :
    Equiv (nonabelianTensorGrading (adjointAction (evenHeisenbergGrading (ZMod 3) 0 1))
      (adjointAction (evenHeisenbergGrading (ZMod 3) 0 1))) (abelianModelGrading (ZMod 3) 1 1) :=
  let ℒ := evenHeisenbergGrading (ZMod 3) 0 1
  let ad := adjointAction ℒ
  let f : EvenHeisenberg (ZMod 3) 0 1 →ₗ[ZMod 3] EvenHeisenberg (ZMod 3) 0 1 →ₗ[ZMod 3]
      AbelianModel (ZMod 3) 1 1 :=
    LinearMap.mk₂ (ZMod 3) (fun u v ↦ (![u.y 0 * v.y 0], ![u.y 0 * v.z - u.z * v.y 0]))
      (fun _ _ _ ↦ Prod.ext (funext fun k ↦ by fin_cases k; simp; ring)
        (funext fun k ↦ by fin_cases k; simp; ring))
      (fun _ _ _ ↦ Prod.ext (funext fun k ↦ by fin_cases k; simp; ring)
        (funext fun k ↦ by fin_cases k; simp; ring))
      (fun _ _ _ ↦ Prod.ext (funext fun k ↦ by fin_cases k; simp; ring)
        (funext fun k ↦ by fin_cases k; simp; ring))
      (fun _ _ _ ↦ Prod.ext (funext fun k ↦ by fin_cases k; simp; ring)
        (funext fun k ↦ by fin_cases k; simp; ring))
  have hf : IsLieSuperpairing ad ad (abelianModelGrading (ZMod 3) 1 1) f := by
    have hyz : ∀ k (w : EvenHeisenberg (ZMod 3) 0 1),
        w ∈ ℒ k → (k = 0 ∧ w.y = 0) ∨ (k = 1 ∧ w.z = 0) := fun k w hw ↦ by
      rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl
      · exact Or.inl ⟨rfl, mem_diagEvenHeisenbergGrading_zero.mp hw⟩
      · exact Or.inr ⟨rfl, (mem_diagEvenHeisenbergGrading_one.mp hw).2.2⟩
    refine ⟨?_, ?_, ?_, fun _ _ _ _ _ _ _ _ ↦ by
      rw [abelianModel_bracket_apply, smul_zero, neg_zero]
      exact Prod.ext (funext fun k ↦ by fin_cases k; simp [f, ad, ℒ, diagEven_bracket_apply])
        (funext fun k ↦ by fin_cases k; simp [f, ad, ℒ, diagEven_bracket_apply])⟩
    · intro i j u v hu hv
      rcases hyz i u hu with ⟨rfl, hu0⟩ | ⟨rfl, hu1⟩ <;>
        rcases hyz j v hv with ⟨rfl, hv0⟩ | ⟨rfl, hv1⟩
      · rw [zero_add]; exact (Superalgebra.mem_prodGrading_zero_iff (ZMod 3) _ _).mpr
          (funext fun k ↦ by fin_cases k; simp [f, hu0, hv0])
      · rw [zero_add]; exact (Superalgebra.mem_prodGrading_one_iff (ZMod 3) _ _).mpr
          (funext fun k ↦ by fin_cases k; simp [f, hu0])
      · rw [add_zero]; exact (Superalgebra.mem_prodGrading_one_iff (ZMod 3) _ _).mpr
          (funext fun k ↦ by fin_cases k; simp [f, hv0])
      · rw [one_add_one_zmod2]; exact (Superalgebra.mem_prodGrading_zero_iff (ZMod 3) _ _).mpr
          (funext fun k ↦ by fin_cases k; simp [f, hu1, hv1])
    · intro i i' u u' v hu hu'
      rcases hyz i u hu with ⟨rfl, hu0⟩ | ⟨rfl, hu1⟩
      · rw [Superalgebra.koszulSign_zero_left, one_smul]
        refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
          (fin_cases k; simp [f, ad, ℒ, diagEven_bracket_apply, hu0])
      · rcases hyz i' u' hu' with ⟨rfl, hu'0⟩ | ⟨rfl, hu'1⟩
        · rw [Superalgebra.koszulSign_zero_right, one_smul]
          refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
            (fin_cases k; simp [f, ad, ℒ, diagEven_bracket_apply, hu'0])
        · rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add]
          refine Prod.ext (funext fun k ↦ by fin_cases k; simp [f, ad, ℒ, diagEven_bracket_apply])
            (funext fun k ↦ ?_)
          fin_cases k
          suffices -(u.y 0 * u'.y 0 * v.y 0) = u.y 0 * (u'.y 0 * v.y 0) + u'.y 0 * (u.y 0 * v.y 0)
            by simpa [f, ad, ℒ, diagEven_bracket_apply, hu1, hu'1] using this
          calc -(u.y 0 * u'.y 0 * v.y 0) = u.y 0 * (u'.y 0 * v.y 0) + u'.y 0 * (u.y 0 * v.y 0) -
              (3 : ZMod 3) * (u.y 0 * u'.y 0 * v.y 0) := by ring
            _ = _ := by rw [three_zmod3, zero_mul, sub_zero]
    · intro i j j' u v v' hu hv hv'
      rcases hyz i u hu with ⟨rfl, hu0⟩ | ⟨rfl, hu1⟩
      · rw [zero_add, Superalgebra.koszulSign_zero_left, one_smul]
        refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
          (fin_cases k; simp [f, ad, ℒ, diagEven_bracket_apply, hu0])
      · rcases hyz j v hv with ⟨rfl, hv0⟩ | ⟨rfl, hv1⟩
        · rw [add_zero, Superalgebra.koszulSign_zero_right, one_smul, Units.smul_def]
          rcases hyz j' v' hv' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            (refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
              (fin_cases k; simp [f, ad, ℒ, diagEven_bracket_apply, hv0]))
        · rcases hyz j' v' hv' with ⟨rfl, hv'0⟩ | ⟨rfl, hv'1⟩
          · rw [one_add_one_zmod2, Superalgebra.koszulSign_zero_left,
              Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul]
            refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
              (fin_cases k; simp [f, ad, ℒ, diagEven_bracket_apply, hv'0])
          · rw [one_add_one_zmod2, Superalgebra.koszulSign_zero_right,
              Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add]
            refine Prod.ext (funext fun k ↦ by fin_cases k; simp [f, ad, ℒ, diagEven_bracket_apply])
              (funext fun k ↦ ?_)
            fin_cases k
            suffices u.y 0 * (v.y 0 * v'.y 0) =
                -(v'.y 0 * u.y 0 * v.y 0) + -(v.y 0 * u.y 0 * v'.y 0) by
              simpa [f, ad, ℒ, diagEven_bracket_apply, hu1, hv1, hv'1] using this
            calc u.y 0 * (v.y 0 * v'.y 0) =
                -(v'.y 0 * u.y 0 * v.y 0) + -(v.y 0 * u.y 0 * v'.y 0) +
                  (3 : ZMod 3) * (u.y 0 * v.y 0 * v'.y 0) := by ring
              _ = _ := by rw [three_zmod3, zero_mul, add_zero]
  let fwd := nonabelianTensorLift hf
  let Z : EvenHeisenberg (ZMod 3) 0 1 := evenZ (ZMod 3)
  let Y : EvenHeisenberg (ZMod 3) 0 1 := evenY (ZMod 3) 0
  let bwd : AbelianModel (ZMod 3) 1 1 →ₗ[ZMod 3] NonabelianTensor ad ad :=
    { toFun := fun w ↦ w.1 0 • tmul ad ad Y Y + w.2 0 • tmul ad ad Y Z
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul]; abel
      map_smul' := fun _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  ⟨LinearEquiv.ofLinearMap fwd.toLinearMap bwd
    (LinearMap.ext fun w ↦ by
      change fwd (bwd w) = w; dsimp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [map_add, map_smul, nonabelianTensorLift_tmul]
      exact Prod.ext (funext fun k ↦ by fin_cases k; simp [f, Y, Z])
        (funext fun k ↦ by fin_cases k; simp [f, Y, Z]))
    (nonabelianTensor_linearMap_ext fun u v ↦ by
      let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hdecomp : ∀ a : EvenHeisenberg (ZMod 3) 0 1, a = a.z • Z + a.y 0 • Y :=
        fun a ↦ by simpa [Z, Y, Fin.sum_univ_one] using diagEven_decomp (ZMod 3) a
      have hzy : tmul ad ad Z Y = -tmul ad ad Y Z := by
        have h2 := tmul_diagEvenZ_diagEvenY_eq_two_smul (F := ZMod 3) (m := 0)
          (c := fun _ : Fin 1 ↦ (1 : ZMod 3)) 0 one_ne_zero
        rw [two_zmod3, neg_one_smul] at h2; exact h2
      have hzz : tmul ad ad Z Z = 0 := tmul_diagEvenZ_diagEvenZ (F := ZMod 3) (m := 0) (n := 1)
        (c := fun _ ↦ 1) (by omega) fun _ ↦ one_ne_zero
      change bwd (fwd (tmul ad ad u v)) = tmul ad ad u v; dsimp only [fwd]
      rw [nonabelianTensorLift_tmul]
      change (u.y 0 * v.y 0) • tmul ad ad Y Y + (u.y 0 * v.z - u.z * v.y 0) • tmul ad ad Y Z =
        tmul ad ad u v
      conv_rhs => rw [hdecomp u, hdecomp v]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add,
        smul_smul, hzz, hzy, smul_neg, smul_zero, zero_add, sub_smul,
        mul_comm (v.y 0), mul_comm v.z]
      abel),
   fwd.isHomogeneous_zero, fwd.map_bracket⟩

/-- Sharpness of `(3 : F) ≠ 0` in `evenHeisenbergZeroOneTensorEquiv`: over `ZMod 3`,
`H(0, 1) ⊗ H(0, 1)` has total dimension `2` and is not isomorphic to `A(1 | 0)`. -/
theorem evenHeisenbergZeroOneTensorSquare_zmod3 :
    Module.finrank (ZMod 3) (NonabelianTensor (adjointAction (evenHeisenbergGrading (ZMod 3) 0 1))
      (adjointAction (evenHeisenbergGrading (ZMod 3) 0 1))) = 2 ∧
    ¬ Nonempty (Equiv (nonabelianTensorGrading (adjointAction (evenHeisenbergGrading (ZMod 3) 0 1))
      (adjointAction (evenHeisenbergGrading (ZMod 3) 0 1))) (abelianModelGrading (ZMod 3) 1 0)) :=
  by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hfin := finrank_of_equiv_abelianModel evenHeisenbergZeroOneTensorEquivZMod3
  exact ⟨hfin, fun ⟨e⟩ ↦ by have h1 := finrank_of_equiv_abelianModel e; omega⟩

end EvenZeroOne

end Papers.arxiv_2209_09514

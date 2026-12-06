module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Sam
Hopkins, "A note on Möbius functions of upho posets", arXiv:2202.12103,
https://arxiv.org/abs/2202.12103 (Electron. J. Combin., 2022, https://doi.org/10.37236/11084).
Original paper copyright (c) 2022 Sam Hopkins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2202_12103.Defs

import PaperLib.Combinatorics.Enumerative.CrossCut
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.Order.MobiusInversion.Inversion
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Subspace Lattice Grading, Möbius Function, and Characteristic Polynomial

This module formalizes the finite-field subspace lattice supporting Example 2 and Remark 5 of
Sam Hopkins, *A note on Möbius functions of upho posets* (`arXiv:2202.12103`), isolated inside
`namespace Papers.arxiv_2202_12103` under standard Lean axioms:

- Scoped `ℕ`-grading (`instGradeOrderSubmodule`, `instGradeMinOrderSubmodule`) on `Submodule F V`
  by `Module.finrank F`, together with scoped `Finite`, `Fintype`, and `LocallyFiniteOrder`
  instances over finite division rings `F`.
- Rank-level cardinality (`card_rankLevelFinset_submodule`) and rank generating function
  coefficients (`coeff_rankGenFun_submodule`) in terms of Gaussian $q$-binomial coefficients.
- Exact evaluation of the Möbius function `IncidenceAlgebra.mu R (⊥ : Submodule F V) ⊤` via Dual
  Weisner's theorem (`mu_bot_top_submodule`) and on arbitrary intervals `[⊥, W]`
  (`mu_bot_submodule`).
- Polynomial $q$-binomial expansion (`prod_one_sub_pow_smul_X_eq_sum_qBinom`), characteristic
  polynomial of `Submodule F V` (`charPoly_submodule`) and its specialization to
  `Submodule (ZMod p) (Fin n → ZMod p)` (`charPoly_submodule_zmod`), and the corresponding
  characteristic generating function identities (`charGenFun_submodule`,
  `charGenFun_submodule_zmod`).

## Main declarations

- `Papers.arxiv_2202_12103.instGradeOrderSubmodule`,
  `Papers.arxiv_2202_12103.instGradeMinOrderSubmodule`,
  `Papers.arxiv_2202_12103.grade_submodule`,
  `Papers.arxiv_2202_12103.instFiniteSubmodule`,
  `Papers.arxiv_2202_12103.instFintypeSubmodule`,
  `Papers.arxiv_2202_12103.instLocallyFiniteOrderSubmodule`.
- `Papers.arxiv_2202_12103.card_rankLevelFinset_submodule`,
  `Papers.arxiv_2202_12103.coeff_rankGenFun_submodule`.
- `Papers.arxiv_2202_12103.mu_bot_top_submodule`,
  `Papers.arxiv_2202_12103.mu_bot_submodule`.
- `Papers.arxiv_2202_12103.prod_one_sub_pow_smul_X_eq_sum_qBinom`,
  `Papers.arxiv_2202_12103.charPoly_submodule`,
  `Papers.arxiv_2202_12103.charPoly_submodule_zmod`,
  `Papers.arxiv_2202_12103.charGenFun_submodule`,
  `Papers.arxiv_2202_12103.charGenFun_submodule_zmod`.

## Source correspondence

- `upho_moebius.tex`:
  - Example (, ll. 88–89): `charPoly_submodule_zmod`,
    `charGenFun_submodule_zmod`.
  - Remark (l. 149): uniform graded structure of the subspace lattice of
    $(\mathbb{Z}/p\mathbb{Z})^n$ via `instGradeMinOrderSubmodule`,
    `card_rankLevelFinset_submodule`, and `mu_bot_submodule`.

## Formalization Notes

None.
-/

public section

open Finset PowerSeries

namespace Papers.arxiv_2202_12103

/-! ### 1. Scoped grading and finiteness on `Submodule F V` -/

section SubmoduleGrading

/-- Dimension grading `W ↦ Module.finrank F W` on the lattice of subspaces of a finite-dimensional
left vector space `V` over a division ring `F`. -/
noncomputable scoped instance instGradeOrderSubmodule {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] : GradeOrder ℕ (Submodule F V) where
  grade W := Module.finrank F W
  grade_strictMono _ _ h := Submodule.finrank_lt_finrank_of_lt h
  covBy_grade A B h := by
    rw [Nat.covBy_iff_add_one_eq]
    obtain ⟨v, hvB, hvA⟩ := IsConcreteLE.not_le_iff_exists.mp h.lt.not_ge
    have hcov : A ⋖ F ∙ v ⊔ A := Submodule.covBy_span_singleton_sup (K := F) hvA
    have hle : F ∙ v ⊔ A ≤ B :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvB)) h.lt.le
    have heq : F ∙ v ⊔ A = B := eq_of_le_of_not_lt hle fun hlt ↦ h.2 hcov.lt hlt
    rw [← heq, sup_comm, Submodule.finrank_sup_span_singleton hvA]

/-- `GradeMinOrder ℕ` on `Submodule F V`, extending `instGradeOrderSubmodule`. -/
noncomputable scoped instance instGradeMinOrderSubmodule {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] : GradeMinOrder ℕ (Submodule F V) :=
  { instGradeOrderSubmodule with
    isMin_grade := fun W hW ↦ by
      have hbot : W = ⊥ := hW.eq_bot
      change IsMin (Module.finrank F W)
      rw [hbot, finrank_bot]
      exact isMin_bot }

/-- The grade of a subspace `W : Submodule F V` equals its vector-space dimension
`Module.finrank F W`. -/
@[scoped simp, scoped grind =]
theorem grade_submodule {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (W : Submodule F V) :
    grade ℕ W = Module.finrank F W := rfl

/-- Over a finite division ring `F`, the lattice of subspaces of a finite-dimensional left vector
space `V` is finite. -/
scoped instance instFiniteSubmodule {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] : Finite (Submodule F V) := by
  have : Finite V := Module.finite_of_finite F
  exact inferInstance

/-- Noncomputable low-priority `Fintype` instance on `Submodule F V` over a finite division ring
`F` and finite-dimensional `V`, deferring to `SetLike` when `[Fintype V]` is available. -/
noncomputable scoped instance (priority := 50) instFintypeSubmodule {F V : Type*} [DivisionRing F]
    [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Fintype (Submodule F V) :=
  Fintype.ofFinite (Submodule F V)

/-- Noncomputable `LocallyFiniteOrder` instance on `Submodule F V` over a finite division ring
`F` and finite-dimensional `V`. -/
noncomputable scoped instance instLocallyFiniteOrderSubmodule {F V : Type*} [DivisionRing F]
    [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    LocallyFiniteOrder (Submodule F V) :=
  locallyFiniteOrderOfFiniteTypeGraded

end SubmoduleGrading

/-! ### 2. Rank-level cardinalities and rank generating function -/

section SubmoduleRankGenFun

/-- The number of `k`-dimensional subspaces in `rankLevelFinset (Submodule F V) k` is the
Gaussian $q$-binomial coefficient $\binom{\dim_F V}{k}_{|F|}$. -/
theorem card_rankLevelFinset_submodule {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (k : ℕ) :
    (rankLevelFinset (Submodule F V) k).card =
      qBinom (Fintype.card F) (Module.finrank F V) k := by
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hfin : (Finset.univ.filter fun W : Submodule F V ↦ Module.finrank F W = k) =
      rankLevelFinset (Submodule F V) k := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rankLevelFinset, grade_submodule]
  rw [← hfin, Submodule.card_finrank_eq]

/-- The `k`-th coefficient of the rank generating function `rankGenFun R (Submodule F V)` is
the Gaussian $q$-binomial coefficient $\binom{\dim_F V}{k}_{|F|}$ cast to `R`. -/
theorem coeff_rankGenFun_submodule {R F V : Type*} [Semiring R] [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k : ℕ) :
    PowerSeries.coeff k (rankGenFun R (Submodule F V)) =
      (qBinom (Fintype.card F) (Module.finrank F V) k : R) := by
  rw [coeff_rankGenFun, card_rankLevelFinset_submodule]
  exact RingHom.map_qBinom (Nat.castRingHom R) (Fintype.card F) (Module.finrank F V) k

end SubmoduleRankGenFun

/-! ### 3. Möbius function of `Submodule F V` via Dual Weisner's theorem -/

section SubmoduleMobius

private lemma add_mul_pred_div_two (d : ℕ) : d + d * (d - 1) / 2 = (d + 1) * d / 2 := by
  cases d with
  | zero => simp
  | succ m =>
    have hmul : (m + 1 + 1) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
    rw [Nat.succ_sub_one, hmul, Nat.mul_add_div (by decide : 0 < 2)]

private def iicOrderIsoSubmodule {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) : Submodule F W ≃o Set.Iic W where
  toFun U := ⟨U.map W.subtype, Set.mem_Iic.mpr (Submodule.map_subtype_le W U)⟩
  invFun A := A.1.comap W.subtype
  left_inv U := Submodule.comap_map_eq_of_injective W.injective_subtype U
  right_inv A := Subtype.ext (by
    change (A.1.comap W.subtype).map W.subtype = A.1
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr (Set.mem_Iic.mp A.2)])
  map_rel_iff' := fun {p q} ↦ Submodule.map_le_map_iff_of_injective W.injective_subtype p q

private lemma mu_bot_top_submodule_ind {R F : Type*} [Ring R] [DivisionRing F] [Fintype F]
    (m : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      [LocallyFiniteOrder (Submodule F V)] [DecidableEq (Submodule F V)],
      Module.finrank F V = m →
      IncidenceAlgebra.mu R (⊥ : Submodule F V) ⊤ =
        (-1 : R) ^ m * (Fintype.card F : R) ^ (m * (m - 1) / 2) := by
  induction m with
  | zero =>
    intro V _ _ _ _ _ hm
    have hbot : (⊥ : Submodule F V) = ⊤ :=
      Submodule.eq_top_iff_finrank_eq.mpr (by rw [finrank_bot, hm])
    rw [hbot, IncidenceAlgebra.mu_self]
    simp
  | succ m ih =>
    intro V _ _ _ _ _ hm
    have : Finite V := Module.finite_of_finite F
    let _ : Fintype V := Fintype.ofFinite V
    classical
    obtain ⟨H, -, hHdim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) (h := m)
      (by rw [finrank_top, hm]; exact Nat.le_succ m)
    have hHne : H ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top, hm] at hHdim
      omega
    have hweis := IncidenceAlgebra.sum_filter_inf_eq_bot_mu_top_eq_zero (𝕜 := R) hHne
    let S : Finset (Submodule F V) :=
      Finset.univ.filter fun x ↦ Module.finrank F x = 1 ∧ x ⊓ H = ⊥
    have hsplit : (Finset.Icc (⊥ : Submodule F V) ⊤).filter (fun x ↦ x ⊓ H = ⊥) =
        insert ⊥ S := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, bot_le, le_top, and_self, true_and,
        Finset.mem_insert, Finset.mem_univ, S]
      constructor
      · intro hx
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq x H
        rw [hx, finrank_bot, add_zero, hHdim] at hsup
        have hle : Module.finrank F ↥(x ⊔ H) ≤ Module.finrank F V := Submodule.finrank_le (x ⊔ H)
        have hxle : Module.finrank F x ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hxle with h0 | h1
        · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
        · exact Or.inr ⟨h1, hx⟩
      · rintro (rfl | ⟨_, hx⟩)
        · exact bot_inf_eq H
        · exact hx
    have hbotNotMem : (⊥ : Submodule F V) ∉ S := by
      simp [S, finrank_bot]
    rw [hsplit, Finset.sum_insert hbotNotMem] at hweis
    have hconst : ∀ x ∈ S, IncidenceAlgebra.mu R x ⊤ =
        (-1 : R) ^ m * (Fintype.card F : R) ^ (m * (m - 1) / 2) := by
      intro x hx
      obtain ⟨hx1, -⟩ := (Finset.mem_filter.mp hx).2
      let e : Submodule F (V ⧸ x) ≃o Set.Ici x := Submodule.comapMkQRelIso x
      have hebot : e ⊥ = ⟨x, Set.mem_Ici.mpr le_rfl⟩ := Subtype.ext (Submodule.ker_mkQ x)
      have hetop : e ⊤ = ⟨⊤, Set.mem_Ici.mpr le_top⟩ := Subtype.ext (Submodule.comap_top x.mkQ)
      have hquotDim : Module.finrank F (V ⧸ x) = m := by
        have hadd := Submodule.finrank_quotient_add_finrank x
        rw [hx1, hm] at hadd
        omega
      have hsub := IncidenceAlgebra.mu_subtype_Ici (𝕜 := R) (a := x)
        ⟨x, Set.mem_Ici.mpr le_rfl⟩ ⟨⊤, Set.mem_Ici.mpr le_top⟩
      have hiso := OrderIso.mu_map (𝕜 := R) e (⊥ : Submodule F (V ⧸ x)) ⊤
      rw [hebot, hetop, hsub] at hiso
      dsimp only at hiso
      rw [hiso]
      exact ih (V := V ⧸ x) hquotDim
    have hsumS : ∑ x ∈ S, IncidenceAlgebra.mu R x ⊤ =
        (S.card : R) * ((-1 : R) ^ m * (Fintype.card F : R) ^ (m * (m - 1) / 2)) := by
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hScard : S.card = Fintype.card F ^ m := by
      let A₁ : Finset (Submodule F V) := Finset.univ.filter fun x ↦ Module.finrank F x = 1
      let B₁ : Finset (Submodule F V) :=
        Finset.univ.filter fun x ↦ x ≤ H ∧ Module.finrank F x = 1
      have hsub : B₁ ⊆ A₁ := fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.2⟩
      have hSeq : S = A₁ \ B₁ := by
        ext x
        simp only [S, A₁, B₁, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          not_and]
        constructor
        · rintro ⟨hx1, hxinf⟩
          refine ⟨hx1, fun hxH _ ↦ ?_⟩
          have hbot : x = ⊥ := (inf_eq_left.mpr hxH).symm.trans hxinf
          rw [hbot, finrank_bot] at hx1
          omega
        · rintro ⟨hx1, hnotle⟩
          refine ⟨hx1, ?_⟩
          have hinfle : Module.finrank F ↥(x ⊓ H) ≤ Module.finrank F x :=
            Submodule.finrank_mono inf_le_left
          rw [hx1] at hinfle
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hinfle with h0 | h1
          · exact Submodule.finrank_eq_zero.mp h0
          · exfalso
            apply hnotle _ hx1
            have heq : x ⊓ H = x := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
            exact heq ▸ inf_le_right
      rw [hSeq, Finset.card_sdiff_of_subset hsub]
      have hA₁ : A₁.card = qBinom (Fintype.card F) (m + 1) 1 := by
        simpa [A₁, hm] using Submodule.card_finrank_eq (F := F) (V := V) 1
      have hB₁ : B₁.card = qBinom (Fintype.card F) m 1 := by
        simpa [B₁, hHdim] using Submodule.card_le_and_finrank_eq H 1
      rw [hA₁, hB₁, qBinom_one_right, qBinom_one_right, Finset.sum_range_succ,
        Nat.add_sub_cancel_left]
    rw [hsumS, hScard, Nat.cast_pow] at hweis
    have hmu : IncidenceAlgebra.mu R (⊥ : Submodule F V) ⊤ =
        -((Fintype.card F : R) ^ m *
          ((-1 : R) ^ m * (Fintype.card F : R) ^ (m * (m - 1) / 2))) :=
      eq_neg_of_add_eq_zero_left hweis
    have hcomm : Commute ((Fintype.card F : R) ^ m) ((-1 : R) ^ m) :=
      (Nat.cast_commute (Fintype.card F) ((-1 : R) ^ m)).pow_left m
    rw [hmu, ← mul_assoc, hcomm.eq, mul_assoc, ← pow_add, ← neg_mul, ← neg_one_mul,
      ← pow_succ', add_mul_pred_div_two, Nat.succ_sub_one]

/-- **Möbius function of the subspace lattice** on `[⊥, ⊤]`: for a finite-dimensional left vector
space `V` of dimension `m` over a finite division ring `F` of cardinality `q`,
`IncidenceAlgebra.mu R (⊥ : Submodule F V) ⊤ = (-1) ^ m * q ^ (m * (m - 1) / 2)`. -/
theorem mu_bot_top_submodule {R F V : Type*} [Ring R] [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [DecidableEq (Submodule F V)] :
    IncidenceAlgebra.mu R (⊥ : Submodule F V) ⊤ =
      (-1 : R) ^ Module.finrank F V *
        (Fintype.card F : R) ^ (Module.finrank F V * (Module.finrank F V - 1) / 2) :=
  mu_bot_top_submodule_ind (Module.finrank F V) rfl

/-- **Möbius function on `[⊥, W]`** in the subspace lattice `Submodule F V`: for any subspace
`W : Submodule F V` of dimension `d = Module.finrank F W`,
`IncidenceAlgebra.mu R (⊥ : Submodule F V) W = (-1) ^ d * |F| ^ (d * (d - 1) / 2)`. -/
theorem mu_bot_submodule {R F V : Type*} [Ring R] [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [DecidableEq (Submodule F V)]
    (W : Submodule F V) :
    IncidenceAlgebra.mu R (⊥ : Submodule F V) W =
      (-1 : R) ^ Module.finrank F W *
        (Fintype.card F : R) ^ (Module.finrank F W * (Module.finrank F W - 1) / 2) := by
  classical
  let e : Submodule F W ≃o Set.Iic W := iicOrderIsoSubmodule W
  have hebot : e ⊥ = ⟨⊥, Set.mem_Iic.mpr bot_le⟩ := Subtype.ext (by
    change Submodule.map W.subtype ⊥ = ⊥
    exact Submodule.map_bot W.subtype)
  have hetop : e ⊤ = ⟨W, Set.mem_Iic.mpr le_rfl⟩ := Subtype.ext (by
    change Submodule.map W.subtype ⊤ = W
    rw [Submodule.map_top, Submodule.range_subtype])
  have hiso := OrderIso.mu_map (𝕜 := R) e (⊥ : Submodule F W) ⊤
  rw [hebot, hetop, IncidenceAlgebra.mu_subtype_Iic] at hiso
  simpa only [← hiso] using mu_bot_top_submodule (R := R) (F := F) (V := W)

end SubmoduleMobius

/-! ### 4. Characteristic polynomial and characteristic generating function -/

section SubmoduleCharPoly

/-- Polynomial Gaussian $q$-binomial expansion: over any commutative ring `R`,
$\prod_{j=0}^{n-1} (1 - q^j X) = \sum_{d=0}^n (-1)^d q^{\binom{d}{2}} \binom{n}{d}_q X^d$. -/
theorem prod_one_sub_pow_smul_X_eq_sum_qBinom {R : Type*} [CommRing R] (q n : ℕ) :
    ∏ j ∈ Finset.range n, (1 - ((q ^ j : ℕ) : R) • Polynomial.X) =
      ∑ d ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : R) ^ d * (q : R) ^ (d * (d - 1) / 2) * (qBinom q n d : R)) *
          Polynomial.X ^ d := by
  have hcoeff (m k : ℕ) :
      (∑ d ∈ Finset.range (m + 1),
        Polynomial.C ((-1 : R) ^ d * (q : R) ^ (d * (d - 1) / 2) * (qBinom q m d : R)) *
          Polynomial.X ^ d).coeff k =
      (-1 : R) ^ k * (q : R) ^ (k * (k - 1) / 2) * (qBinom q m k : R) := by
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
      Nat.lt_succ_iff]
    split_ifs with hk
    · rfl
    · rw [qBinom_eq_zero_of_lt (q : R) (Nat.lt_of_not_ge hk), mul_zero]
  induction n with
  | zero =>
    ext k
    rw [Finset.prod_range_zero, hcoeff 0 k]
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    ext k
    rw [Polynomial.smul_eq_C_mul, mul_sub, mul_one, ← mul_assoc, Polynomial.coeff_sub]
    cases k with
    | zero =>
      simp only [Polynomial.coeff_mul_X_zero, sub_zero, hcoeff]
      simp
    | succ k =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hcoeff n (k + 1), hcoeff n k,
        hcoeff (n + 1) (k + 1)]
      rcases lt_or_ge n k with hnk | hkn
      · rw [qBinom_eq_zero_of_lt (q : R) (Nat.lt_succ_of_lt hnk),
          qBinom_eq_zero_of_lt (q : R) hnk,
          qBinom_eq_zero_of_lt (q : R) (Nat.succ_lt_succ hnk)]
        simp
      · have hmul : ((q ^ n : ℕ) : R) = (q : R) ^ k * (q : R) ^ (n - k) := by
          rw [Nat.cast_pow, ← pow_add, Nat.add_sub_of_le hkn]
        have hpow : (q : R) ^ (k * (k - 1) / 2) * (q : R) ^ k =
            (q : R) ^ ((k + 1) * k / 2) := by
          rw [← pow_add, add_comm, add_mul_pred_div_two]
        have hrec : (qBinom (q : R) n (k + 1) + (q : R) ^ (n - k) * qBinom (q : R) n k) =
            qBinom (q : R) (n + 1) (k + 1) := by
          rw [qBinom_succ_succ_dual (q : R) n k, add_comm]
        calc
          (-1 : R) ^ (k + 1) * (q : R) ^ ((k + 1) * k / 2) * qBinom (q : R) n (k + 1) -
              (-1 : R) ^ k * (q : R) ^ (k * (k - 1) / 2) * qBinom (q : R) n k *
                ((q ^ n : ℕ) : R)
            = (-1 : R) ^ (k + 1) * (q : R) ^ ((k + 1) * k / 2) * qBinom (q : R) n (k + 1) +
                ((-1 : R) * (-1 : R) ^ k) *
                  ((q : R) ^ (k * (k - 1) / 2) * (q : R) ^ k) *
                  ((q : R) ^ (n - k) * qBinom (q : R) n k) := by
                rw [hmul]
                ring
          _ = (-1 : R) ^ (k + 1) * (q : R) ^ ((k + 1) * k / 2) *
                (qBinom (q : R) n (k + 1) + (q : R) ^ (n - k) * qBinom (q : R) n k) := by
                rw [← pow_succ', hpow]
                ring
          _ = (-1 : R) ^ (k + 1) * (q : R) ^ ((k + 1) * k / 2) *
                qBinom (q : R) (n + 1) (k + 1) := by
                rw [hrec]

/-- **Characteristic polynomial of the subspace lattice** `Submodule F V`:
$\chi_{\mathrm{Sub}(V)}(x) = \prod_{j=0}^{\dim_F V - 1} (1 - |F|^j x)$. -/
theorem charPoly_submodule {R F V : Type*} [CommRing R] [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype (Submodule F V)] :
    charPoly R (Submodule F V) =
      ∏ j ∈ Finset.range (Module.finrank F V),
        (1 - ((Fintype.card F ^ j : ℕ) : R) • Polynomial.X) := by
  classical
  rw [prod_one_sub_pow_smul_X_eq_sum_qBinom]
  ext k
  rw [coeff_charPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  have hterm : ∀ W ∈ rankLevelFinset (Submodule F V) k,
      IncidenceAlgebra.mu R (⊥ : Submodule F V) W =
        (-1 : R) ^ k * (Fintype.card F : R) ^ (k * (k - 1) / 2) := by
    intro W hW
    have hdim : Module.finrank F W = k := by
      simpa using hW
    rw [mu_bot_submodule, hdim]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_rankLevelFinset_submodule]
  have hq : ((qBinom (Fintype.card F) (Module.finrank F V) k : ℕ) : R) =
      qBinom (Fintype.card F : R) (Module.finrank F V) k := by
    simpa only [eq_natCast] using
      RingHom.map_qBinom (Nat.castRingHom R) (Fintype.card F) (Module.finrank F V) k
  rw [hq]
  split_ifs with hk
  · exact mul_comm _ _
  · rw [qBinom_eq_zero_of_lt _ (Nat.lt_of_not_ge hk), zero_mul]

/-- **Characteristic polynomial of the subspace lattice of $(\mathbb{Z}/p\mathbb{Z})^n$**:
$\chi_{\mathrm{Sub}((\mathbb{Z}/p\mathbb{Z})^n)}(x) = \prod_{j=0}^{n-1} (1 - p^j x)$. -/
theorem charPoly_submodule_zmod (R : Type*) [CommRing R] (p n : ℕ) [Fact p.Prime] :
    charPoly R (Submodule (ZMod p) (Fin n → ZMod p)) =
      ∏ j ∈ Finset.range n, (1 - ((p ^ j : ℕ) : R) • Polynomial.X) := by
  rw [charPoly_submodule, ZMod.card, Module.finrank_fin_fun]

/-- Characteristic generating function of `Submodule F V` in `R⟦X⟧`. -/
theorem charGenFun_submodule {R F V : Type*} [CommRing R] [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    charGenFun R (Submodule F V) =
      ((∏ j ∈ Finset.range (Module.finrank F V),
        (1 - ((Fintype.card F ^ j : ℕ) : R) • Polynomial.X) : Polynomial R) : R⟦X⟧) := by
  let _ : Fintype (Submodule F V) := instFintypeSubmodule
  rw [← charPoly_submodule, toPowerSeries_charPoly_eq_charGenFun]

/-- Characteristic generating function of the subspace lattice of $(\mathbb{Z}/p\mathbb{Z})^n$
in `R⟦X⟧`. -/
theorem charGenFun_submodule_zmod (R : Type*) [CommRing R] (p n : ℕ) [Fact p.Prime] :
    charGenFun R (Submodule (ZMod p) (Fin n → ZMod p)) =
      ((∏ j ∈ Finset.range n,
        (1 - ((p ^ j : ℕ) : R) • Polynomial.X) : Polynomial R) : R⟦X⟧) := by
  rw [← charPoly_submodule_zmod, toPowerSeries_charPoly_eq_charGenFun]

end SubmoduleCharPoly

end Papers.arxiv_2202_12103

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Minzer, Kai Zheng, "Approaching the
   Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test", arXiv:2211.09341,
   https://arxiv.org/abs/2211.09341. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09341.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_09341.RelatedTests

/-!
# Counterexample to the Literal Multiplicative Lower Bound of `th: related tests`

Constructs an explicit counterexample (`related_tests_literal_counterexample`) showing that over
`ZMod 3` with `n = 6`, `k = 3`, `r = 0`, `r' = 2`, `d = 1` (satisfying `2 * k ≤ n`), averaging
over all affine-linear cube tables yields a table `T : SubspaceTable (ZMod 3) 6 3 1` with
`agreementTestProb T 2 < (1 / 5) * agreementTestProb T 0`, refuting any literal lower bound
`(1 - o(1)) * α_{k r k}(T) ≤ α_{k r' k}(T)` without an additive `Ω(d / q)` correction.

## Main results

- `Papers.arxiv_2211_09341.related_tests_literal_counterexample`
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

section RelatedTestsCounterexample

private abbrev LinearCfg :=
  AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 → (ZMod 3 × (Fin 6 → ZMod 3))

private def linearTableOf (φ : LinearCfg) : SubspaceTable (ZMod 3) 6 3 1 where
  fn C x := (φ C).1 + ∑ i : Fin 6, (φ C).2 i * x.1 i
  isDegLe C := by
    have hrm : (fun x : Fin 6 → ZMod 3 ↦ (φ C).1 + ∑ i : Fin 6, (φ C).2 i * x i) ∈
        Cslib.Code.reedMuller (ZMod 3) 6 1 := by
      rw [Cslib.Code.mem_reedMuller]
      refine ⟨MvPolynomial.C (φ C).1 + ∑ i : Fin 6, MvPolynomial.C ((φ C).2 i) * MvPolynomial.X i,
        ?_, by funext x; simp⟩
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
      · have hsum_deg : ∀ s : Finset (Fin 6),
            (∑ i ∈ s, MvPolynomial.C ((φ C).2 i) * MvPolynomial.X i).totalDegree ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => rw [Finset.sum_empty, MvPolynomial.totalDegree_zero]; exact Nat.zero_le 1
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
        exact hsum_deg Finset.univ
    exact IsDegLeOnAffSubspace.of_reedMuller hrm C.carrier

/-- Every cube table over `ZMod 3` satisfies `1 / 3 ≤ agreementTestProb T 0` by Cauchy–Schwarz. -/
private lemma agreementTestProb_zero_ge_third (T : SubspaceTable (ZMod 3) 6 3 1) :
    (1 / 3 : ℝ) ≤ agreementTestProb T 0 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [agreementTestProb_eq]
  set N0 := Fintype.card (AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 0)
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by
    dsimp only [N0]; rw [card_affSubspace, Module.finrank_fin_fun]
    have h1 := card_linSubspace_pos (F := ZMod 3) (V := Fin 6 → ZMod 3) (k := 0)
      (by rw [Module.finrank_fin_fun]; omega)
    exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < Fintype.card (ZMod 3)) _) h1
  rw [le_div_iff₀ hN0_pos]
  calc
    (1 / 3 : ℝ) * (N0 : ℝ) = ∑ _R : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 0, (1 / 3 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ R : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 0,
        (#(Finset.univ.filter fun p :
            {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // R.carrier ≤ W.carrier} ×
            {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // R.carrier ≤ W.carrier} ↦
              T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) /
          ((Fintype.card {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // R.carrier ≤ W.carrier} :
            ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun R _ ↦ ?_
      obtain ⟨x₀, hx₀⟩ := R.nonempty
      have hRx₀ : ∀ x : Fin 6 → ZMod 3, x ∈ R.carrier ↔ x = x₀ := fun x ↦ by
        rw [← AffineSubspace.mk'_eq hx₀, AffineSubspace.mem_mk', vsub_eq_sub]
        have hbot : R.carrier.direction = ⊥ :=
          Submodule.finrank_eq_zero.mp R.direction_finrank_eq
        rw [hbot, Submodule.mem_bot, sub_eq_zero]
      set Wtype := {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // R.carrier ≤ W.carrier}
      set M := Fintype.card Wtype
      have hM_pos : (0 : ℝ) < (M : ℝ) := by
        dsimp only [M, Wtype]
        rw [card_affAbove_eq (by omega) R]
        exact_mod_cast card_linSubspace_pos (F := ZMod 3) (V := Fin (6 - 0) → ZMod 3) (k := 3)
          (by rw [Module.finrank_fin_fun]; omega)
      let cnt : ZMod 3 → ℕ :=
        fun σ ↦ #(Finset.univ.filter fun W : Wtype ↦ T.fn W.1 ⟨x₀, W.2 hx₀⟩ = σ)
      have hsum_cnt : ∑ σ : ZMod 3, (cnt σ : ℝ) = (M : ℝ) := by
        have hnat : ∑ σ : ZMod 3, cnt σ = M := by
          rw [← Finset.card_biUnion]
          · rw [show (Finset.univ.biUnion fun σ : ZMod 3 ↦
                Finset.univ.filter fun W : Wtype ↦ T.fn W.1 ⟨x₀, W.2 hx₀⟩ = σ) = Finset.univ
              from by ext W; simp, Finset.card_univ]
          · intro σ₁ _ σ₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro W h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        exact_mod_cast hnat
      have hpair_eq : (#(Finset.univ.filter fun p : Wtype × Wtype ↦
            T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) =
          ∑ σ : ZMod 3, (cnt σ : ℝ) ^ 2 := by
        have hnat : #(Finset.univ.filter fun p : Wtype × Wtype ↦
              T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2) =
            ∑ σ : ZMod 3, (cnt σ) ^ 2 := by
          have hpart : (Finset.univ.filter fun p : Wtype × Wtype ↦
                T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2) =
              Finset.univ.biUnion fun σ : ZMod 3 ↦
                (Finset.univ.filter fun W : Wtype ↦ T.fn W.1 ⟨x₀, W.2 hx₀⟩ = σ) ×ˢ
                (Finset.univ.filter fun W : Wtype ↦ T.fn W.1 ⟨x₀, W.2 hx₀⟩ = σ) := by
            ext ⟨W₁, W₂⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_product, agreeOnSub_iff]
            constructor
            · intro hag
              exact ⟨T.fn W₁.1 ⟨x₀, W₁.2 hx₀⟩, rfl, (hag x₀ hx₀).symm⟩
            · rintro ⟨σ, h1, h2⟩ x hx
              rcases (hRx₀ x).mp hx with rfl
              exact h1.trans h2.symm
          rw [hpart, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun σ _ ↦ by rw [Finset.card_product, sq]
          · intro σ₁ _ σ₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro p h1 h2
            exact hne ((Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.symm.trans
              (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2)
        have hcast : ((#(Finset.univ.filter fun p : Wtype × Wtype ↦
              T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℕ) : ℝ) =
            ((∑ σ : ZMod 3, (cnt σ) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [Nat.cast_sum, Nat.cast_pow] using hcast
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod 3))
        (fun _ ↦ (1 : ℝ)) (fun σ ↦ (cnt σ : ℝ))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, hsum_cnt] at hcs
      rw [hpair_eq, div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hM_pos)]
      push_cast at hcs
      linarith

/-- For any affine 2-plane `P` in `Fin 6 → ZMod 3`, the number of affine-linear forms
`(c, a) : ZMod 3 × (Fin 6 → ZMod 3)` vanishing identically on `P` is `3 ^ 4`. -/
private lemma card_linear_vanishing_on_plane (P : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 2)
    [DecidablePred fun ca : ZMod 3 × (Fin 6 → ZMod 3) ↦
      ∀ x ∈ P.carrier, ca.1 + ∑ i : Fin 6, ca.2 i * x i = 0] :
    #(Finset.univ.filter fun ca : ZMod 3 × (Fin 6 → ZMod 3) ↦
      ∀ x ∈ P.carrier, ca.1 + ∑ i : Fin 6, ca.2 i * x i = 0) = 3 ^ 4 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x₀, hx₀⟩ := P.nonempty
  let φ : (Fin 6 → ZMod 3) →ₗ[ZMod 3] Module.Dual (ZMod 3) P.carrier.direction :=
    { toFun := fun a ↦
        { toFun := fun v ↦ ∑ i : Fin 6, a i * v.1 i
          map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring }
      map_add' := fun a b ↦ by ext v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by ext v; simp [Finset.mul_sum, mul_assoc] }
  have hsurj : Function.Surjective φ := by
    intro ψ
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P.carrier.direction
    let e := Submodule.prodEquivOfIsCompl P.carrier.direction Q hQ
    let ψExt : (Fin 6 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      (ψ.comp (LinearMap.fst (ZMod 3) P.carrier.direction Q)).comp e.symm.toLinearMap
    refine ⟨fun i ↦ ψExt (Pi.single i 1), ?_⟩
    ext v
    have hv_sum : v.1 = ∑ i : Fin 6, v.1 i • Pi.single i (1 : ZMod 3) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hψ_val : ψExt v.1 = ψ v := by
      change ψ (e.symm v.1).1 = ψ v
      have hev : e (v, 0) = v.1 := by simp [e]
      have hsym : e.symm v.1 = (v, 0) := by rw [← hev, e.symm_apply_apply]
      rw [hsym]
    calc
      φ (fun i ↦ ψExt (Pi.single i 1)) v
          = ∑ i : Fin 6, ψExt (Pi.single i 1) * v.1 i := rfl
      _ = ∑ i : Fin 6, v.1 i • ψExt (Pi.single i 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_comm]
      _ = ψExt (∑ i : Fin 6, v.1 i • Pi.single i 1) := by rw [map_sum]; simp [map_smul]
      _ = ψExt v.1 := by rw [← hv_sum]
      _ = ψ v := hψ_val
  have hdim_dual : Module.finrank (ZMod 3) (Module.Dual (ZMod 3) P.carrier.direction) = 2 := by
    let b := Module.finBasisOfFinrankEq (ZMod 3) P.carrier.direction P.direction_finrank_eq
    let eDual : Module.Dual (ZMod 3) P.carrier.direction ≃ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
      { toFun := fun f i ↦ f (b i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun v ↦ b.constr (ZMod 3) v
        left_inv := fun f ↦ b.ext fun i ↦ b.constr_basis (ZMod 3) (fun j ↦ f (b j)) i
        right_inv := fun v ↦ funext fun i ↦ b.constr_basis (ZMod 3) v i }
    rw [eDual.finrank_eq, Module.finrank_fin_fun]
  have hdim_ker : Module.finrank (ZMod 3) (LinearMap.ker φ) = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim_dual, Module.finrank_fin_fun] at hrn
    omega
  have hcard_ker : Fintype.card (LinearMap.ker φ) = 3 ^ 4 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker φ)
    simp only [Nat.card_eq_fintype_card, ZMod.card, hdim_ker] at h
    exact h
  let e : {ca : ZMod 3 × (Fin 6 → ZMod 3) //
        ∀ x ∈ P.carrier, ca.1 + ∑ i : Fin 6, ca.2 i * x i = 0} ≃ LinearMap.ker φ :=
    { toFun := fun ca ↦ ⟨ca.1.2, by
        rw [LinearMap.mem_ker]; ext v
        have h0 := ca.2 x₀ hx₀
        have h1 := ca.2 (v.1 + x₀) (AffineSubspace.vadd_mem_of_mem_direction v.2 hx₀)
        change ∑ i : Fin 6, ca.1.2 i * v.1 i = 0
        have hdiff : ∑ i : Fin 6, ca.1.2 i * (v.1 i + x₀ i) =
            (∑ i : Fin 6, ca.1.2 i * v.1 i) + ∑ i : Fin 6, ca.1.2 i * x₀ i := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        simp only [Pi.add_apply] at h1
        rw [hdiff] at h1
        linear_combination h1 - h0⟩
      invFun := fun a ↦ ⟨(- ∑ i : Fin 6, a.1 i * x₀ i, a.1), fun x hx ↦ by
        have hv : x - x₀ ∈ P.carrier.direction := AffineSubspace.vsub_mem_direction hx hx₀
        have ha : ∑ i : Fin 6, a.1 i * (x i - x₀ i) = 0 := by
          have := LinearMap.congr_fun ((LinearMap.mem_ker.mp a.2)) ⟨x - x₀, hv⟩
          exact this
        have hdiff : ∑ i : Fin 6, a.1 i * (x i - x₀ i) =
            (∑ i : Fin 6, a.1 i * x i) - ∑ i : Fin 6, a.1 i * x₀ i := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hdiff] at ha
        linear_combination ha⟩
      left_inv := fun ca ↦ Subtype.ext (Prod.ext (by
        have h0 := ca.2 x₀ hx₀
        linear_combination -h0) rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, hcard_ker]

/-- **Counterexample to the literal multiplicative lower bound of Theorem `th: related tests`
(`main4.tex:190`)**: over `ZMod 3` with `n = 6`, `k = 3`, `r = 0`, `r' = 2`, `d = 1` (satisfying
`2 * k ≤ n`), there exists a degree-`≤ 1` cube table `T` with
`agreementTestProb T 2 < (1 / 5) * agreementTestProb T 0`. -/
theorem related_tests_literal_counterexample :
    ∃ T : SubspaceTable (ZMod 3) 6 3 1,
      agreementTestProb T 2 < (1 / 5 : ℝ) * agreementTestProb T 0 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  set NΦ := Fintype.card LinearCfg
  have hNΦ_pos : (0 : ℝ) < (NΦ : ℝ) := by exact_mod_cast Fintype.card_pos (α := LinearCfg)
  set N2 := Fintype.card (AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 2)
  have hN2_pos : (0 : ℝ) < (N2 : ℝ) := by
    dsimp only [N2]; rw [card_affSubspace, Module.finrank_fin_fun]
    have h1 := card_linSubspace_pos (F := ZMod 3) (V := Fin 6 → ZMod 3) (k := 2)
      (by rw [Module.finrank_fin_fun]; omega)
    exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < Fintype.card (ZMod 3)) _) h1
  have hdegP : ∀ P : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 2,
      Fintype.card {C : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // P.carrier ≤ C.carrier} = 40 :=
        fun P ↦ by
    rw [card_affAbove_eq (by omega) P, show 6 - 2 = 4 by rfl, show 3 - 2 = 1 by rfl,
      card_linSubspace_one, Module.finrank_fin_fun, ZMod.card]
    simp [qNum_succ']
  have hpair_avg : ∀ (P : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 2)
      (C₁ C₂ : {C : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // P.carrier ≤ C.carrier}),
      C₁ ≠ C₂ →
      (#(Finset.univ.filter fun φ : LinearCfg ↦
          (linearTableOf φ).agreeOnSub P.carrier C₁.1 C₂.1 C₁.2 C₂.2) : ℝ) / (NΦ : ℝ) =
        (1 / 27 : ℝ) := by
    intro P C₁ C₂ hne
    have hCne : C₁.1 ≠ C₂.1 := fun h ↦ hne (Subtype.ext h)
    let V0 := ZMod 3 × (Fin 6 → ZMod 3)
    let Rest := {C : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // C ≠ C₁.1 ∧ C ≠ C₂.1} → V0
    let eSplit : LinearCfg ≃ (V0 × V0) × Rest :=
      { toFun := fun φ ↦ ((φ C₁.1, φ C₂.1), fun C ↦ φ C.1)
        invFun := fun p C ↦
          if h1 : C = C₁.1 then p.1.1 else if h2 : C = C₂.1 then p.1.2 else
            p.2 ⟨C, h1, h2⟩
        left_inv := fun φ ↦ by
          funext C; by_cases h1 : C = C₁.1
          · subst h1; simp
          · by_cases h2 : C = C₂.1
            · subst h2; simp [h1]
            · simp [h1, h2]
        right_inv := fun ⟨⟨v₁, v₂⟩, r⟩ ↦ by
          refine Prod.ext (Prod.ext (by simp) (by simp [hCne.symm])) ?_
          funext ⟨C, h1, h2⟩; simp [h1, h2] }
    have hcard_V0 : Fintype.card V0 = 3 ^ 7 := by
      dsimp only [V0]; rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        ZMod.card]; norm_num
    have hcard_good : #(Finset.univ.filter fun φ : LinearCfg ↦
          (linearTableOf φ).agreeOnSub P.carrier C₁.1 C₂.1 C₁.2 C₂.2) =
        Fintype.card V0 * 3 ^ 4 * Fintype.card Rest := by
      let GoodPair := {p : V0 × V0 // ∀ x ∈ P.carrier,
        (p.1.1 - p.2.1) + ∑ i : Fin 6, (p.1.2 i - p.2.2 i) * x i = 0}
      let eGood : {φ : LinearCfg // (linearTableOf φ).agreeOnSub P.carrier C₁.1 C₂.1 C₁.2 C₂.2} ≃
          GoodPair × Rest :=
        { toFun := fun φ ↦
            ⟨⟨(φ.1 C₁.1, φ.1 C₂.1), fun x hx ↦ by
              have h := (agreeOnSub_iff (linearTableOf φ.1) P.carrier _ _ _ _).mp φ.2 x hx
              dsimp only [linearTableOf] at h
              have hdiff : ∑ i : Fin 6, ((φ.1 C₁.1).2 i - (φ.1 C₂.1).2 i) * x i =
                  (∑ i : Fin 6, (φ.1 C₁.1).2 i * x i) - ∑ i : Fin 6, (φ.1 C₂.1).2 i * x i := by
                simp_rw [sub_mul, Finset.sum_sub_distrib]
              rw [hdiff]; linear_combination h⟩,
              fun C ↦ φ.1 C.1⟩
          invFun := fun ⟨p, r⟩ ↦
            ⟨eSplit.symm (p.1, r),
              (agreeOnSub_iff (linearTableOf _) P.carrier _ _ _ _).mpr fun x hx ↦ by
              have hp := p.2 x hx
              have hv1 : eSplit.symm (p.1, r) C₁.1 = p.1.1 := by simp [eSplit]
              have hv2 : eSplit.symm (p.1, r) C₂.1 = p.1.2 := by simp [eSplit, hCne.symm]
              dsimp only [linearTableOf]
              rw [hv1, hv2]
              have hdiff : ∑ i : Fin 6, (p.1.1.2 i - p.1.2.2 i) * x i =
                  (∑ i : Fin 6, p.1.1.2 i * x i) - ∑ i : Fin 6, p.1.2.2 i * x i := by
                simp_rw [sub_mul, Finset.sum_sub_distrib]
              rw [hdiff] at hp; linear_combination hp⟩
          left_inv := fun φ ↦ Subtype.ext (eSplit.symm_apply_apply φ.1)
          right_inv := fun ⟨p, r⟩ ↦ by
            have h := eSplit.apply_symm_apply (p.1, r)
            exact Prod.ext (Subtype.ext (congrArg (fun q : (V0 × V0) × Rest ↦ q.1) h))
              (congrArg (fun q : (V0 × V0) × Rest ↦ q.2) h) }
      let eShift : GoodPair ≃ V0 ×
          {ca : V0 // ∀ x ∈ P.carrier, ca.1 + ∑ i : Fin 6, ca.2 i * x i = 0} :=
        { toFun := fun p ↦ (p.1.2, ⟨(p.1.1.1 - p.1.2.1, p.1.1.2 - p.1.2.2), p.2⟩)
          invFun := fun ⟨v₂, ca⟩ ↦ ⟨((v₂.1 + ca.1.1, v₂.2 + ca.1.2), v₂), fun x hx ↦ by
            simpa using ca.2 x hx⟩
          left_inv := fun ⟨⟨⟨c₁, a₁⟩, ⟨c₂, a₂⟩⟩, _⟩ ↦ Subtype.ext <| Prod.ext
            (Prod.ext (add_sub_cancel c₂ c₁) (by ext i; simp)) rfl
          right_inv := fun ⟨⟨c₂, a₂⟩, ⟨⟨c, a⟩, _⟩⟩ ↦ Prod.ext rfl
            (Subtype.ext (Prod.ext (add_sub_cancel_left c₂ c) (by ext i; simp))) }
      rw [← Fintype.card_subtype, Fintype.card_congr eGood, Fintype.card_prod,
        Fintype.card_congr eShift, Fintype.card_prod, Fintype.card_subtype,
        card_linear_vanishing_on_plane P]
    have hcard_tot : NΦ = Fintype.card V0 * Fintype.card V0 * Fintype.card Rest := by
      dsimp only [NΦ]; rw [Fintype.card_congr eSplit, Fintype.card_prod, Fintype.card_prod]
    rw [hcard_good, hcard_tot]
    push_cast
    have hV0_ne : (Fintype.card V0 : ℝ) ≠ 0 := by rw [hcard_V0]; norm_num
    have hR_ne : (Fintype.card Rest : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    have hV0_val : (Fintype.card V0 : ℝ) = 3 ^ 7 := by rw [hcard_V0]; norm_num
    field_simp
    rw [hV0_val]
    norm_num
  have havg_eq : (∑ φ : LinearCfg, agreementTestProb (linearTableOf φ) 2) / (NΦ : ℝ) =
      (11 / 180 : ℝ) := by
    simp_rw [agreementTestProb_eq, ← Finset.sum_div]
    rw [div_div, mul_comm (N2 : ℝ), ← div_div, Finset.sum_comm]
    have hP_avg : ∀ P : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 2,
        (∑ φ : LinearCfg,
          (#(Finset.univ.filter fun p :
              {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // P.carrier ≤ W.carrier} ×
              {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // P.carrier ≤ W.carrier} ↦
                (linearTableOf φ).agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) /
            ((Fintype.card {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // P.carrier ≤ W.carrier} :
              ℝ) ^ 2)) / (NΦ : ℝ) = (11 / 180 : ℝ) := fun P ↦ by
      set Wtype := {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // P.carrier ≤ W.carrier}
      rw [hdegP P, Nat.cast_ofNat, ← Finset.sum_div, div_div, mul_comm ((40 : ℝ) ^ 2), ← div_div]
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm, Finset.sum_div]
      have hterm : ∀ p : Wtype × Wtype,
          (∑ φ : LinearCfg, if (linearTableOf φ).agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2
              then (1 : ℝ) else 0) / (NΦ : ℝ) =
          if p.1 = p.2 then 1 else (1 / 27 : ℝ) := fun p ↦ by
        rw [Finset.sum_boole]
        split_ifs with heq
        · have hall : (Finset.univ.filter fun φ : LinearCfg ↦
              (linearTableOf φ).agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2) = Finset.univ := by
            ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, heq]
            exact (agreeOnSub_iff (linearTableOf φ) P.carrier _ _ _ _).mpr fun _ _ ↦ rfl
          rw [hall, Finset.card_univ, div_self (ne_of_gt hNΦ_pos)]
        · exact hpair_avg P p.1 p.2 heq
      rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Fintype.sum_prod_type]
      have hcardW : Fintype.card Wtype = 40 := hdegP P
      have hrow : ∀ C₁ : Wtype,
          (∑ C₂ : Wtype, if C₁ = C₂ then (1 : ℝ) else (1 / 27 : ℝ)) = 1 + 39 * (1 / 27 : ℝ) :=
            fun C₁ ↦ by
        have hsplit : ∀ C₂ : Wtype,
            (if C₁ = C₂ then (1 : ℝ) else (1 / 27 : ℝ)) =
            (1 / 27 : ℝ) + if C₁ = C₂ then (26 / 27 : ℝ) else 0 := fun C₂ ↦ by
          split_ifs <;> norm_num
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcardW,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]
        norm_num
      rw [Finset.sum_congr rfl fun C₁ _ ↦ hrow C₁, Finset.sum_const, Finset.card_univ, hcardW,
        nsmul_eq_mul]
      norm_num
    rw [show (∑ P : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 2, ∑ φ : LinearCfg,
        (#(Finset.univ.filter fun p :
            {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // P.carrier ≤ W.carrier} ×
            {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // P.carrier ≤ W.carrier} ↦
              (linearTableOf φ).agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) /
          ((Fintype.card {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // P.carrier ≤ W.carrier} :
            ℝ) ^ 2)) / (NΦ : ℝ) =
      ∑ P : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 2, (∑ φ : LinearCfg,
        (#(Finset.univ.filter fun p :
            {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // P.carrier ≤ W.carrier} ×
            {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // P.carrier ≤ W.carrier} ↦
              (linearTableOf φ).agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) /
          ((Fintype.card {W : AffSubspace (ZMod 3) (Fin 6 → ZMod 3) 3 // P.carrier ≤ W.carrier} :
            ℝ) ^ 2)) / (NΦ : ℝ) from Finset.sum_div _ _ _]
    rw [Finset.sum_congr rfl fun P _ ↦ hP_avg P, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (ne_of_gt hN2_pos)]
  have hex : ∃ φ : LinearCfg, agreementTestProb (linearTableOf φ) 2 ≤ 11 / 180 := by
    by_contra hall
    push Not at hall
    have hgt : (11 / 180 : ℝ) < (∑ φ : LinearCfg,
      agreementTestProb (linearTableOf φ) 2) / (NΦ : ℝ) := by
      rw [lt_div_iff₀ hNΦ_pos]
      calc
        (11 / 180 : ℝ) * (NΦ : ℝ) = ∑ _φ : LinearCfg, (11 / 180 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ < ∑ φ : LinearCfg, agreementTestProb (linearTableOf φ) 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun φ _ ↦ hall φ
    linarith
  obtain ⟨φ, hφ⟩ := hex
  refine ⟨linearTableOf φ, ?_⟩
  have h0 := agreementTestProb_zero_ge_third (linearTableOf φ)
  linarith

end RelatedTestsCounterexample

end Papers.arxiv_2211_09341

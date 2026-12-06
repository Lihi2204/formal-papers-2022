module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Wenmeng
   Zhang, "Smooth linearization of nonautonomous dynamics under polynomial behaviour",
   arXiv:2210.04804, https://arxiv.org/abs/2210.04804. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2210_04804.Defs

/-!
# Lyapunov Norm Equivalences and Dyadic Reduction for Polynomial Dichotomies

Lyapunov norm equivalences for polynomial (`ℕ+`) and exponential (`J ∈ {ℤ, ℤ⁺, ℤ⁻}`) nonuniform
strong dichotomies, dyadic block reduction to `ℕ`, and dichotomy spectrum correspondence
(`arXiv:2210.04804v1`, Section 2.2–2.3, Propositions 1–3 and Corollary 1) over any real normed
space `X` under standard Lean axioms.

## Main declarations

* `polyLyapunovNormSeq`, `polyLyapunovNormSeq_apply`, `polyLyapunovNormSeq_spec`,
  `hasNonunifStrongPolyDichotomy_iff_exists_normSeq` (Proposition 1).
* `hasNonunifStrongExpDichotomyOn_iff_exists_normSeq` (Proposition 2).
* `dyadicIndex`, `hasStrongPolyDichotomy_iff_dyadic` (Proposition 3).
* `mem_polyDichotomySpectrum_iff_dyadic` (Corollary 1).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2210_04804
open Dynamics Set

/-! ### 1. Symmetric weighted-supremum Lyapunov norm engine -/

section RealHelpers
private lemma rpow_div_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (c : ℝ) : 0 ≤ (x / y) ^ c :=
  Real.rpow_nonneg (div_pos hx hy).le c
private lemma rpow_div_mul_cancel {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (c : ℝ) :
    (x / y) ^ (-c) * (x / y) ^ c = 1 := by
  rw [← Real.rpow_add (div_pos hx hy), neg_add_cancel, Real.rpow_zero]
private lemma rpow_div_swap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (c : ℝ) :
    (x / y) ^ (-c) = (y / x) ^ c := by
  rw [Real.rpow_neg (div_pos hx hy).le, ← Real.inv_rpow (div_pos hx hy).le, inv_div]
private lemma rpow_div_trans {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (c : ℝ) :
    (x / z) ^ c = (x / y) ^ c * (y / z) ^ c := by
  rw [← Real.mul_rpow (div_pos hx hy).le (div_pos hy hz).le, div_mul_div_cancel₀ hy.ne']
private lemma rpow_div_le_of_le {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    (x / y) ^ c₁ ≤ (x / y) ^ c₂ := Real.rpow_le_rpow_of_exponent_le ((one_le_div hy).mpr hyx) hc
private lemma mul_le_of_weight {a w₁ w₂ c B : ℝ} (ha : 0 ≤ a) (hw : w₁ ≤ c * w₂)
    (ht : a * w₂ ≤ B) (hc : 0 ≤ c) : a * w₁ ≤ c * B :=
  (mul_le_mul_of_nonneg_left hw ha).trans
    ((by ring : a * (c * w₂) = c * (a * w₂)).trans_le (mul_le_mul_of_nonneg_left ht hc))
end RealHelpers

section LyapunovEngine
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section WeightedSup
variable {κ : Type*}
private noncomputable def weightedSupFun (L : κ → (X →L[ℝ] X)) (w : κ → ℝ) (x : X) : ℝ :=
  sSup (insert (0 : ℝ) (range fun i : κ ↦ ‖L i x‖ * w i))
private lemma weightedSupSet_le (L : κ → (X →L[ℝ] X)) (w : κ → ℝ) (hw : ∀ i, 0 ≤ w i)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ‖L i‖ * w i ≤ M) (x : X) :
    ∀ r ∈ insert (0 : ℝ) (range fun i : κ ↦ ‖L i x‖ * w i), r ≤ M * ‖x‖ := by
  rintro r (rfl | ⟨i, rfl⟩); · exact mul_nonneg hM0 (norm_nonneg x)
  exact ((mul_le_mul_of_nonneg_right ((L i).le_opNorm x) (hw i)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg x))
section ImplicitLW
variable {L : κ → (X →L[ℝ] X)} {w : κ → ℝ}
private lemma bddAbove_weightedSupSet (hw : ∀ i, 0 ≤ w i) (hb : ∃ M ≥ 0, ∀ i, ‖L i‖ * w i ≤ M)
    (x : X) : BddAbove (insert (0 : ℝ) (range fun i : κ ↦ ‖L i x‖ * w i)) :=
  let ⟨M, hM0, hM⟩ := hb; ⟨M * ‖x‖, weightedSupSet_le L w hw hM0 hM x⟩
private lemma weightedSupFun_nonneg (hw : ∀ i, 0 ≤ w i) (hb : ∃ M ≥ 0, ∀ i, ‖L i‖ * w i ≤ M)
    (x : X) : 0 ≤ weightedSupFun L w x :=
  le_csSup (bddAbove_weightedSupSet hw hb x) (mem_insert 0 _)
private lemma le_weightedSupFun (hw : ∀ i, 0 ≤ w i) (hb : ∃ M ≥ 0, ∀ i, ‖L i‖ * w i ≤ M)
    (x : X) (i : κ) : ‖L i x‖ * w i ≤ weightedSupFun L w x :=
  le_csSup (bddAbove_weightedSupSet hw hb x) (mem_insert_of_mem 0 ⟨i, rfl⟩)
private lemma weightedSupFun_le {x : X} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i : κ, ‖L i x‖ * w i ≤ C) :
    weightedSupFun L w x ≤ C :=
  csSup_le (insert_nonempty 0 _) (by rintro r (rfl | ⟨i, rfl⟩); exacts [hC0, hC i])
private lemma weightedSupFun_le_mul_norm (hw : ∀ i, 0 ≤ w i) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, ‖L i‖ * w i ≤ M) (x : X) : weightedSupFun L w x ≤ M * ‖x‖ :=
  csSup_le (insert_nonempty 0 _) (weightedSupSet_le L w hw hM0 hM x)
private lemma weightedSupFun_eq_ciSup [Nonempty κ] (hw : ∀ i, 0 ≤ w i)
    (hb : ∃ M ≥ 0, ∀ i, ‖L i‖ * w i ≤ M) (x : X) :
    weightedSupFun L w x = ⨆ i : κ, ‖L i x‖ * w i := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›; let f : κ → ℝ := fun i ↦ ‖L i x‖ * w i
  have hbdd : BddAbove (range f) := (bddAbove_weightedSupSet hw hb x).mono (subset_insert 0 _)
  change sSup (insert (0 : ℝ) (range f)) = ⨆ i : κ, f i
  rw [csSup_insert hbdd (range_nonempty f),
    max_eq_right ((mul_nonneg (norm_nonneg _) (hw i₀)).trans (le_csSup hbdd ⟨i₀, rfl⟩)), iSup]
end ImplicitLW
private noncomputable def weightedSupSeminorm (L : κ → (X →L[ℝ] X)) (w : κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : ∃ M ≥ 0, ∀ i, ‖L i‖ * w i ≤ M) : Seminorm ℝ X where
  toFun := weightedSupFun L w
  map_zero' :=
    le_antisymm (weightedSupFun_le le_rfl fun _ ↦ by simp) (weightedSupFun_nonneg hw hb 0)
  add_le' x y := weightedSupFun_le
    (add_nonneg (weightedSupFun_nonneg hw hb x) (weightedSupFun_nonneg hw hb y)) fun i ↦ by
      rw [map_add]; exact ((mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw i)).trans_eq
        (add_mul _ _ _)).trans (add_le_add (le_weightedSupFun hw hb x i)
          (le_weightedSupFun hw hb y i))
  neg' x := by simp only [weightedSupFun, map_neg, norm_neg]
  smul' c x := by
    have hs (r : ℝ) (z : X) : weightedSupFun L w (r • z) ≤ ‖r‖ * weightedSupFun L w z :=
      weightedSupFun_le (mul_nonneg (norm_nonneg r) (weightedSupFun_nonneg hw hb z)) fun i ↦ by
        rw [map_smul, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_weightedSupFun hw hb z i) (norm_nonneg r)
    refine le_antisymm (hs c x) ?_; rcases eq_or_ne c 0 with rfl | hc
    · simp only [zero_smul, norm_zero, zero_mul]; exact weightedSupFun_nonneg hw hb 0
    · have hinv := hs c⁻¹ (c • x); rw [inv_smul_smul₀ hc, norm_inv] at hinv
      exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv
private lemma weightedSupFun_eq_zero [IsEmpty κ] (L : κ → (X →L[ℝ] X)) (w : κ → ℝ) (x : X) :
    weightedSupFun L w x = 0 := by
  change sSup (insert (0 : ℝ) (range fun i : κ ↦ ‖L i x‖ * w i)) = 0
  rw [range_eq_empty, insert_empty_eq, csSup_singleton]
end WeightedSup

private def addSeminorm (p q : Seminorm ℝ X) : Seminorm ℝ X where
  toFun x := p x + q x
  map_zero' := by simp only [map_zero, add_zero]
  add_le' x y := by linarith [map_add_le_add p x y, map_add_le_add q x y]
  neg' x := by simp only [map_neg_eq_map]
  smul' c x := by simp only [map_smul_eq_mul]; ring
private lemma opNorm_rpow_cancel₁ {T : X →L[ℝ] X} {x y K ψ c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hT : ‖T‖ ≤ K * (x / y) ^ (-c) * ψ) : ‖T‖ * (x / y) ^ c ≤ K * ψ := by
  calc ‖T‖ * (x / y) ^ c ≤ (K * (x / y) ^ (-c) * ψ) * (x / y) ^ c :=
        mul_le_mul_of_nonneg_right hT (rpow_div_nonneg hx hy c)
    _ = K * ψ * ((x / y) ^ (-c) * (x / y) ^ c) := by ring
    _ = K * ψ := by rw [rpow_div_mul_cancel hx hy, mul_one]
private lemma opNorm_rpow_cancel₂ {Φnn : X ≃L[ℝ] X} (hΦ : Φnn = ContinuousLinearEquiv.refl ℝ X)
    {U R : X →L[ℝ] X} {x y z K ψ c d : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hK : 0 < K) (hψ : 1 ≤ ψ) (hU : ‖U‖ ≤ K * (x / y) ^ c * ψ)
    (hR : ‖(Φnn : X →L[ℝ] X).comp R‖ ≤ K * (z / z) ^ d * ψ) :
    ‖U.comp R‖ * (x / y) ^ (-c) ≤ K ^ 2 * ψ ^ 2 := by
  have hc0 : (Φnn : X →L[ℝ] X).comp R = R := by rw [hΦ]; ext v; rfl
  rw [hc0, div_self hz.ne', Real.one_rpow, mul_one] at hR
  have hc := (ContinuousLinearMap.opNorm_comp_le U R).trans
    (mul_le_mul hU hR (norm_nonneg R) (by have := div_pos hx hy; positivity))
  exact ((mul_le_mul_of_nonneg_right hc (rpow_div_nonneg hx hy (-c))).trans_eq
    (show ((K * (x / y) ^ c * ψ) * (K * ψ)) * (x / y) ^ (-c) =
      K ^ 2 * ψ ^ 2 * ((x / y) ^ (-c) * (x / y) ^ c) by ring)).trans_eq
    (by rw [rpow_div_mul_cancel hx hy, mul_one])
private def compOp {ι : Type*} (Φ : ι → ι → (X ≃L[ℝ] X)) (R : ι → (X →L[ℝ] X)) (m n : ι) :
    X →L[ℝ] X := (Φ m n : X →L[ℝ] X).comp (R n)
@[simp] private lemma compOp_apply {ι : Type*} (Φ : ι → ι → (X ≃L[ℝ] X)) (R : ι → (X →L[ℝ] X))
    (m n : ι) (x : X) : compOp Φ R m n x = Φ m n (R n x) := rfl
private def BddGe {ι : Type*} [Preorder ι] (Φ : ι → ι → (X ≃L[ℝ] X)) (R : ι → (X →L[ℝ] X))
    (φ : ι → ℝ) (α M : ℝ) (n : ι) : Prop :=
  0 ≤ M ∧ ∀ m : {m : ι // n ≤ m}, ‖compOp Φ R m.1 n‖ * (φ m.1 / φ n) ^ α ≤ M
private def BddLt {ι : Type*} [Preorder ι] (Φ : ι → ι → (X ≃L[ℝ] X)) (R : ι → (X →L[ℝ] X))
    (φ : ι → ℝ) (β M : ℝ) (n : ι) : Prop :=
  0 ≤ M ∧ ∀ m : {m : ι // m < n}, ‖compOp Φ R m.1 n‖ * (φ n / φ m.1) ^ β ≤ M
private def lyapHyp {ι : Type*} [Preorder ι] (Φ : ι → ι → (X ≃L[ℝ] X)) (P : ι → (X →L[ℝ] X))
    (φ ψ : ι → ℝ) (K a lam : ℝ) : Prop :=
  (∀ m n, n ≤ m → ‖(Φ m n : X →L[ℝ] X).comp (P n)‖ ≤ K * (φ m / φ n) ^ (-lam) * ψ n ∧
    ‖(Φ n m : X →L[ℝ] X).comp (ContinuousLinearMap.id ℝ X - P m)‖ ≤
      K * (φ m / φ n) ^ (-lam) * ψ m) ∧
  (∀ m n, n ≤ m → ‖(Φ m n : X →L[ℝ] X)‖ ≤ K * (φ m / φ n) ^ a * ψ n ∧
    ‖(Φ n m : X →L[ℝ] X)‖ ≤ K * (φ m / φ n) ^ a * ψ m)

section SplitEngine
variable {ι : Type*} [LinearOrder ι]
private noncomputable def splitWeight (φ : ι → ℝ) (α β : ℝ) (n k : ι) : ℝ :=
  if n ≤ k then (φ k / φ n) ^ α else (φ n / φ k) ^ β
private noncomputable def splitSupFun (Φ : ι → ι → (X ≃L[ℝ] X)) (R : ι → (X →L[ℝ] X)) (φ : ι → ℝ)
    (α β : ℝ) (n : ι) (x : X) : ℝ :=
  weightedSupFun (fun m : {m : ι // n ≤ m} ↦ compOp Φ R m.1 n) (fun m ↦ (φ m.1 / φ n) ^ α) x +
    weightedSupFun (fun m : {m : ι // m < n} ↦ compOp Φ R m.1 n) (fun m ↦ (φ n / φ m.1) ^ β) x
private noncomputable def splitSupSeminorm (Φ : ι → ι → (X ≃L[ℝ] X)) (R : ι → (X →L[ℝ] X))
    (φ : ι → ℝ) (hφ : ∀ n, 0 < φ n) (α β : ℝ) {M₁ M₂ : ℝ} (n : ι)
    (hb₁ : BddGe Φ R φ α M₁ n) (hb₂ : BddLt Φ R φ β M₂ n) : Seminorm ℝ X :=
  addSeminorm
    (weightedSupSeminorm (fun m : {m : ι // n ≤ m} ↦ compOp Φ R m.1 n)
      (fun m ↦ (φ m.1 / φ n) ^ α) (fun m ↦ rpow_div_nonneg (hφ m.1) (hφ n) α) ⟨M₁, hb₁.1, hb₁.2⟩)
    (weightedSupSeminorm (fun m : {m : ι // m < n} ↦ compOp Φ R m.1 n)
      (fun m ↦ (φ n / φ m.1) ^ β) (fun m ↦ rpow_div_nonneg (hφ n) (hφ m.1) β) ⟨M₂, hb₂.1, hb₂.2⟩)
section SplitLemmas
variable {Φ : ι → ι → (X ≃L[ℝ] X)} {R : ι → (X →L[ℝ] X)} {φ : ι → ℝ}
private lemma splitSupFun_le_mul_norm (hφ : ∀ n, 0 < φ n) {α β M₁ M₂ : ℝ} {n : ι}
    (hb₁ : BddGe Φ R φ α M₁ n) (hb₂ : BddLt Φ R φ β M₂ n) (x : X) :
    splitSupFun Φ R φ α β n x ≤ (M₁ + M₂) * ‖x‖ := by
  have h1 := weightedSupFun_le_mul_norm (L := fun m : {m : ι // n ≤ m} ↦ compOp Φ R m.1 n)
    (fun m ↦ rpow_div_nonneg (hφ m.1) (hφ n) α) hb₁.1 hb₁.2 x
  have h2 := weightedSupFun_le_mul_norm (L := fun m : {m : ι // m < n} ↦ compOp Φ R m.1 n)
    (fun m ↦ rpow_div_nonneg (hφ n) (hφ m.1) β) hb₂.1 hb₂.2 x
  dsimp only [splitSupFun]; linarith
private lemma term_le_splitSupFun (hφ : ∀ n, 0 < φ n) {α β M₁ M₂ : ℝ} {n : ι}
    (hb₁ : BddGe Φ R φ α M₁ n) (hb₂ : BddLt Φ R φ β M₂ n) (x : X) (k : ι) :
    ‖Φ k n (R n x)‖ * splitWeight φ α β n k ≤ splitSupFun Φ R φ α β n x := by
  dsimp only [splitSupFun, splitWeight]; split_ifs with hnk
  · exact (le_weightedSupFun (L := fun m : {m : ι // n ≤ m} ↦ compOp Φ R m.1 n)
      (w := fun m ↦ (φ m.1 / φ n) ^ α) (fun m ↦ rpow_div_nonneg (hφ m.1) (hφ n) α)
      ⟨M₁, hb₁.1, hb₁.2⟩ x ⟨k, hnk⟩).trans (le_add_of_nonneg_right (weightedSupFun_nonneg
      (L := fun m : {m : ι // m < n} ↦ compOp Φ R m.1 n) (w := fun m ↦ (φ n / φ m.1) ^ β)
      (fun m ↦ rpow_div_nonneg (hφ n) (hφ m.1) β) ⟨M₂, hb₂.1, hb₂.2⟩ x))
  · exact (le_weightedSupFun (L := fun m : {m : ι // m < n} ↦ compOp Φ R m.1 n)
      (w := fun m ↦ (φ n / φ m.1) ^ β) (fun m ↦ rpow_div_nonneg (hφ n) (hφ m.1) β)
      ⟨M₂, hb₂.1, hb₂.2⟩ x ⟨k, lt_of_not_ge hnk⟩).trans (le_add_of_nonneg_left
      (weightedSupFun_nonneg (L := fun m : {m : ι // n ≤ m} ↦ compOp Φ R m.1 n)
      (w := fun m ↦ (φ m.1 / φ n) ^ α) (fun m ↦ rpow_div_nonneg (hφ m.1) (hφ n) α)
      ⟨M₁, hb₁.1, hb₁.2⟩ x))
private lemma norm_proj_le_splitSupFun (hΦ_self : ∀ n, Φ n n = ContinuousLinearEquiv.refl ℝ X)
    (hφ : ∀ n, 0 < φ n) {α β M₁ M₂ : ℝ} {n : ι} (hb₁ : BddGe Φ R φ α M₁ n)
    (hb₂ : BddLt Φ R φ β M₂ n) (x : X) : ‖R n x‖ ≤ splitSupFun Φ R φ α β n x := by
  simpa only [splitWeight, le_refl, ↓reduceIte, hΦ_self n, ContinuousLinearEquiv.refl_apply,
    div_self (hφ n).ne', Real.one_rpow, mul_one] using term_le_splitSupFun hφ hb₁ hb₂ x n
private lemma splitSupFun_eq_zero (hφ : ∀ n, 0 < φ n) {α β M₁ M₂ : ℝ} {n : ι}
    (hb₁ : BddGe Φ R φ α M₁ n) (hb₂ : BddLt Φ R φ β M₂ n) {y : X} (hy : R n y = 0) :
    splitSupFun Φ R φ α β n y = 0 :=
  le_antisymm (add_nonpos (weightedSupFun_le le_rfl fun _ ↦ by simp [hy])
    (weightedSupFun_le le_rfl fun _ ↦ by simp [hy]))
    (apply_nonneg (splitSupSeminorm Φ R φ hφ α β n hb₁ hb₂) y)
private lemma splitSupFun_le_of_ratio (hΦ_comp : ∀ k m n x, Φ k m (Φ m n x) = Φ k n x)
    (hR_idem : ∀ n x, R n (R n x) = R n x) (hR_comm : ∀ m n x, Φ m n (R n x) = R m (Φ m n x))
    (hφ : ∀ n, 0 < φ n) {α β M₁ M₂ c : ℝ} (hc0 : 0 ≤ c) {m n : ι}
    (hb₁n : BddGe Φ R φ α M₁ n) (hb₂n : BddLt Φ R φ β M₂ n)
    (hratio : ∀ k : ι, splitWeight φ α β m k ≤ c * splitWeight φ α β n k) (x : X) :
    splitSupFun Φ R φ α β m (Φ m n (R n x)) ≤ 2 * c * splitSupFun Φ R φ α β n x := by
  have h0 : 0 ≤ splitSupFun Φ R φ α β n x :=
    apply_nonneg (splitSupSeminorm Φ R φ hφ α β n hb₁n hb₂n) x
  have hproj (k : ι) : Φ k m (R m (Φ m n (R n x))) = Φ k n (R n x) := by
    rw [hR_comm m n x, hR_idem m, ← hR_comm m n x, hΦ_comp]
  have hp1 := weightedSupFun_le (L := fun k : {k : ι // m ≤ k} ↦ compOp Φ R k.1 m)
    (w := fun k ↦ (φ k.1 / φ m) ^ α) (x := Φ m n (R n x)) (mul_nonneg hc0 h0) fun k ↦ by
      rw [compOp_apply, hproj k.1]; exact mul_le_of_weight (norm_nonneg _)
        (by simpa only [splitWeight, k.2, ↓reduceIte] using hratio k.1)
        (term_le_splitSupFun hφ hb₁n hb₂n x k.1) hc0
  have hp2 := weightedSupFun_le (L := fun k : {k : ι // k < m} ↦ compOp Φ R k.1 m)
    (w := fun k ↦ (φ m / φ k.1) ^ β) (x := Φ m n (R n x)) (mul_nonneg hc0 h0) fun k ↦ by
      rw [compOp_apply, hproj k.1]; exact mul_le_of_weight (norm_nonneg _)
        (by simpa only [splitWeight, not_le.mpr k.2, ↓reduceIte] using hratio k.1)
        (term_le_splitSupFun hφ hb₁n hb₂n x k.1) hc0
  exact (add_le_add hp1 hp2).trans_eq (by ring)
end SplitLemmas
private lemma splitWeight_le_of_le {φ : ι → ℝ} (hφ : ∀ n, 0 < φ n) (hmono : Monotone φ) {α β : ℝ}
    (hαβ : α + β ≤ 0) {m n : ι} (hnm : n ≤ m) (k : ι) :
    splitWeight φ α β m k ≤ (φ m / φ n) ^ (-α) * splitWeight φ α β n k := by
  dsimp only [splitWeight]; split_ifs with hmk hnk hnk
  · rw [rpow_div_trans (hφ k) (hφ n) (hφ m), ← rpow_div_swap (hφ m) (hφ n), mul_comm]
  · exact absurd (hnm.trans hmk) hnk
  · exact (rpow_div_le_of_le (hφ k) (hmono (lt_of_not_ge hmk).le) (by linarith : β ≤ -α)).trans_eq
      (by rw [rpow_div_swap (hφ m) (hφ k), rpow_div_trans (hφ k) (hφ n) (hφ m),
        ← rpow_div_swap (hφ m) (hφ n), mul_comm])
  · rw [rpow_div_trans (hφ m) (hφ n) (hφ k)]; exact mul_le_mul_of_nonneg_right
      (rpow_div_le_of_le (hφ n) (hmono hnm) (by linarith)) (rpow_div_nonneg (hφ n) (hφ k) β)
private lemma splitWeight_le_of_ge {φ : ι → ℝ} (hφ : ∀ n, 0 < φ n) (hmono : Monotone φ) {α β : ℝ}
    (hαβ : α + β ≤ 0) {m n : ι} (hmn : m ≤ n) (k : ι) :
    splitWeight φ α β m k ≤ (φ n / φ m) ^ (-β) * splitWeight φ α β n k := by
  dsimp only [splitWeight]; split_ifs with hmk hnk hnk
  · rw [rpow_div_trans (hφ k) (hφ n) (hφ m), mul_comm]; exact mul_le_mul_of_nonneg_right
      (rpow_div_le_of_le (hφ m) (hmono hmn) (by linarith)) (rpow_div_nonneg (hφ k) (hφ n) α)
  · exact (rpow_div_le_of_le (hφ m) (hmono hmk) (by linarith : α ≤ -β)).trans_eq
      (by rw [rpow_div_swap (hφ k) (hφ m), rpow_div_trans (hφ m) (hφ n) (hφ k),
        ← rpow_div_swap (hφ n) (hφ m)])
  · exact absurd (hmn.trans hnk) hmk
  · rw [rpow_div_trans (hφ m) (hφ n) (hφ k), ← rpow_div_swap (hφ n) (hφ m)]
end SplitEngine

private lemma lyap_all_bdd {ι : Type*} [Preorder ι] {Φ : ι → ι → (X ≃L[ℝ] X)}
    (hΦ : ∀ n, Φ n n = ContinuousLinearEquiv.refl ℝ X) {P : ι → (X →L[ℝ] X)} {φ ψ : ι → ℝ}
    (hφ : ∀ n, 0 < φ n) (hψ : ∀ n, 1 ≤ ψ n) {K a lam : ℝ} (hK : 0 < K)
    (hh : lyapHyp Φ P φ ψ K a lam) (n : ι) :
    BddGe Φ P φ lam (K * ψ n) n ∧ BddLt Φ P φ (-a) (K ^ 2 * ψ n ^ 2) n ∧
      BddGe Φ (fun k ↦ ContinuousLinearMap.id ℝ X - P k) φ (-a) (K ^ 2 * ψ n ^ 2) n ∧
      BddLt Φ (fun k ↦ ContinuousLinearMap.id ℝ X - P k) φ lam (K * ψ n) n :=
  have h0 : 0 ≤ K * ψ n := mul_nonneg hK.le (zero_le_one.trans (hψ n))
  have h02 : 0 ≤ K ^ 2 * ψ n ^ 2 := by have := hψ n; positivity
  ⟨⟨h0, fun m ↦ opNorm_rpow_cancel₁ (hφ m.1) (hφ n) (hh.1 m.1 n m.2).1⟩,
   ⟨h02, fun m ↦ opNorm_rpow_cancel₂ (hΦ n) (hφ n) (hφ m.1) (hφ n) hK (hψ n)
     (hh.2 n m.1 m.2.le).2 (hh.1 n n le_rfl).1⟩,
   ⟨h02, fun m ↦ opNorm_rpow_cancel₂ (hΦ n) (hφ m.1) (hφ n) (hφ n) hK (hψ n)
     (hh.2 m.1 n m.2).1 (hh.1 n n le_rfl).2⟩,
   ⟨h0, fun m ↦ opNorm_rpow_cancel₁ (hφ n) (hφ m.1) (hh.1 n m.1 m.2.le).2⟩⟩
private noncomputable def buildLyapunovNorm {ι : Type*} [LinearOrder ι] {Φ : ι → ι → (X ≃L[ℝ] X)}
    (hΦ_self : ∀ n, Φ n n = ContinuousLinearEquiv.refl ℝ X) {P : ι → (X →L[ℝ] X)} {φ ψ : ι → ℝ}
    (hφ : ∀ n, 0 < φ n) (hψ : ∀ n, 1 ≤ ψ n) {K a lam : ℝ} (hK : 0 < K)
    (hh : lyapHyp Φ P φ ψ K a lam) (n : ι) : ModuleNorm ℝ X :=
  let hb := lyap_all_bdd hΦ_self hφ hψ hK hh n
  { toSeminorm := addSeminorm (splitSupSeminorm Φ P φ hφ lam (-a) n hb.1 hb.2.1)
      (splitSupSeminorm Φ (fun k ↦ ContinuousLinearMap.id ℝ X - P k) φ hφ (-a) lam n
        hb.2.2.1 hb.2.2.2)
    eq_zero_of_map_eq_zero' := fun x hx ↦ norm_le_zero_iff.mp
      (((congrArg norm (add_sub_cancel (P n x) x).symm).trans_le ((norm_add_le _ _).trans
        (add_le_add (norm_proj_le_splitSupFun hΦ_self hφ hb.1 hb.2.1 x)
          (norm_proj_le_splitSupFun (R := fun k ↦ ContinuousLinearMap.id ℝ X - P k)
            hΦ_self hφ hb.2.2.1 hb.2.2.2 x)))).trans_eq hx) }
private lemma buildLyapunovNorm_spec {ι : Type*} [LinearOrder ι] {Φ : ι → ι → (X ≃L[ℝ] X)}
    (hΦ_self : ∀ n, Φ n n = ContinuousLinearEquiv.refl ℝ X)
    (hΦ_comp : ∀ k m n x, Φ k m (Φ m n x) = Φ k n x) {P : ι → (X →L[ℝ] X)}
    (hP_idem : ∀ n, IsIdempotentElem (P n)) (hP_comm : ∀ m n x, Φ m n (P n x) = P m (Φ m n x))
    {φ ψ : ι → ℝ} (hφ : ∀ n, 0 < φ n) (hmono : Monotone φ) (hψ : ∀ n, 1 ≤ ψ n)
    {K a lam : ℝ} (hK : 0 < K) (hlam : 0 < lam) (hle : lam ≤ a) (hh : lyapHyp Φ P φ ψ K a lam) :
    let S := buildLyapunovNorm hΦ_self hφ hψ hK hh
    (∀ n x, ‖x‖ ≤ S n x ∧ S n x ≤ 2 * (K + K ^ 2) * ψ n ^ 2 * ‖x‖) ∧
      (∀ m n, n ≤ m → (∀ x, S m (Φ m n (P n x)) ≤ 4 * (φ m / φ n) ^ (-lam) * S n x) ∧
        (∀ x, S n (Φ n m ((ContinuousLinearMap.id ℝ X - P m) x)) ≤
          4 * (φ m / φ n) ^ (-lam) * S m x) ∧
        (∀ x, S m (Φ m n x) ≤ 4 * (φ m / φ n) ^ a * S n x) ∧
        (∀ x, S n (Φ n m x) ≤ 4 * (φ m / φ n) ^ a * S m x)) := by
  intro S; let Q : ι → (X →L[ℝ] X) := fun k ↦ ContinuousLinearMap.id ℝ X - P k
  have hS_eq (n : ι) (x : X) :
      S n x = splitSupFun Φ P φ lam (-a) n x + splitSupFun Φ Q φ (-a) lam n x := rfl
  have hb := lyap_all_bdd hΦ_self hφ hψ hK hh
  have hbQ (n : ι) : BddGe Φ Q φ (-a) (K ^ 2 * ψ n ^ 2) n ∧ BddLt Φ Q φ lam (K * ψ n) n :=
    (hb n).2.2
  have hsum_id (k : ι) (x : X) : x = P k x + Q k x := (add_sub_cancel (P k x) x).symm
  have hP_id (k : ι) (x : X) : P k (P k x) = P k x := DFunLike.congr_fun (hP_idem k) x
  have hQ_id (k : ι) (x : X) : Q k (Q k x) = Q k x := by simp [Q, hP_id]
  have hQ_comm (m n : ι) (x : X) : Φ m n (Q n x) = Q m (Φ m n x) := by simp [Q, hP_comm]
  have hQP (k : ι) (x : X) : Q k (P k x) = 0 := sub_eq_zero.mpr (hP_id k x).symm
  have hPQ (k : ι) (x : X) : P k (Q k x) = 0 := by simp [Q, hP_id]
  have hs_nn (n : ι) (x : X) : 0 ≤ splitSupFun Φ P φ lam (-a) n x :=
    apply_nonneg (splitSupSeminorm Φ P φ hφ lam (-a) n (hb n).1 (hb n).2.1) x
  have hu_nn (n : ι) (x : X) : 0 ≤ splitSupFun Φ Q φ (-a) lam n x :=
    apply_nonneg (splitSupSeminorm Φ Q φ hφ (-a) lam n (hbQ n).1 (hbQ n).2) x
  have hP_step {p q : ι} {c : ℝ} (hc : 0 ≤ c)
      (hr : ∀ k, splitWeight φ lam (-a) p k ≤ c * splitWeight φ lam (-a) q k) (x : X) :
      S p (Φ p q (P q x)) ≤ 2 * c * S q x := by
    rw [hS_eq, hS_eq, splitSupFun_eq_zero hφ (hbQ p).1 (hbQ p).2 (by rw [hP_comm, hQP])]
    nlinarith [splitSupFun_le_of_ratio hΦ_comp hP_id hP_comm hφ hc (hb q).1 (hb q).2.1 hr x,
      hu_nn q x]
  have hQ_step {p q : ι} {c : ℝ} (hc : 0 ≤ c)
      (hr : ∀ k, splitWeight φ (-a) lam p k ≤ c * splitWeight φ (-a) lam q k) (x : X) :
      S p (Φ p q (Q q x)) ≤ 2 * c * S q x := by
    rw [hS_eq, hS_eq, splitSupFun_eq_zero hφ (hb p).1 (hb p).2.1 (by rw [hQ_comm, hPQ])]
    nlinarith [splitSupFun_le_of_ratio hΦ_comp hQ_id hQ_comm hφ hc (hbQ q).1 (hbQ q).2 hr x,
      hs_nn q x]
  have htri (p q : ι) (x : X) : S p (Φ p q x) ≤ S p (Φ p q (P q x)) + S p (Φ p q (Q q x)) := by
    simpa only [← map_add, ← hsum_id q x] using (S p).apply_add_le (Φ p q (P q x)) (Φ p q (Q q x))
  refine ⟨fun n x ↦ ⟨?_, ?_⟩, fun m n hnm ↦ ?_⟩
  · rw [hS_eq]; exact (congrArg norm (hsum_id n x)).trans_le ((norm_add_le _ _).trans (add_le_add
      (norm_proj_le_splitSupFun hΦ_self hφ (hb n).1 (hb n).2.1 x)
      (norm_proj_le_splitSupFun hΦ_self hφ (hbQ n).1 (hbQ n).2 x)))
  · have hs := splitSupFun_le_mul_norm hφ (hb n).1 (hb n).2.1 x
    have hu := splitSupFun_le_mul_norm hφ (hbQ n).1 (hbQ n).2 x
    have hKψ : K * ψ n * ‖x‖ ≤ K * ψ n ^ 2 * ‖x‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith [hψ n]) hK.le) (norm_nonneg x)
    rw [hS_eq]; linarith
  · have hc_lam : 0 ≤ (φ m / φ n) ^ (-lam) := rpow_div_nonneg (hφ m) (hφ n) (-lam)
    have hc_a : 0 ≤ (φ m / φ n) ^ a := rpow_div_nonneg (hφ m) (hφ n) a
    have hrpow := rpow_div_le_of_le (hφ n) (hmono hnm) (by linarith : -lam ≤ a)
    have hx1 := hP_step hc_lam (splitWeight_le_of_le hφ hmono (by linarith) hnm)
    have hx4 := hQ_step hc_a fun k ↦ by
      simpa only [neg_neg] using
        splitWeight_le_of_le hφ hmono (α := -a) (β := lam) (by linarith) hnm k
    have hx2 := hP_step hc_a fun k ↦ by
      simpa only [neg_neg] using
        splitWeight_le_of_ge hφ hmono (α := lam) (β := -a) (by linarith) hnm k
    have hx3 := hQ_step hc_lam (splitWeight_le_of_ge hφ hmono (by linarith) hnm)
    exact ⟨fun x ↦ by linarith [hx1 x, mul_nonneg hc_lam ((S n).apply_nonneg x)],
      fun x ↦ by linarith [hx3 x, mul_nonneg hc_lam ((S m).apply_nonneg x)],
      fun x ↦ by nlinarith [htri m n x, hx1 x, hx4 x, (S n).apply_nonneg x],
      fun x ↦ by nlinarith [htri n m x, hx2 x, hx3 x, (S m).apply_nonneg x]⟩
private lemma opNorm_le_of_normSeq {T : X →L[ℝ] X} {ν_out ν_in : ModuleNorm ℝ X} {C K W ψ : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hW : 0 ≤ W) (hψ : 0 ≤ ψ) (hout : ∀ y, ‖y‖ ≤ ν_out y)
    (hin : ∀ x, ν_in x ≤ C * ψ * ‖x‖) (hT : ∀ x, ν_out (T x) ≤ K * W * ν_in x) :
    ‖T‖ ≤ C * K * W * ψ :=
  ContinuousLinearMap.opNorm_le_bound T (by positivity) fun x ↦ (hout (T x)).trans
    ((hT x).trans ((mul_le_mul_of_nonneg_left (hin x) (mul_nonneg hK hW)).trans_eq (by ring)))
end LyapunovEngine

/-! ### 2. Polynomial Lyapunov norm sequence and equivalence on `ℕ+` -/

section PolyNormEquivalence
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Explicit polynomial Lyapunov norm sequence associated with a nonuniform strong polynomial
dichotomy on `ℕ+`, combining weighted forward and backward suprema on stable/unstable subspaces. -/
noncomputable def polyLyapunovNormSeq {A : ℕ+ → (X ≃L[ℝ] X)} {P : ℕ+ → (X →L[ℝ] X)}
    {K a lam ε : ℝ} (h : HasNonunifStrongPolyDichotomyWith A P K a lam ε) :
    ℕ+ → ModuleNorm ℝ X :=
  let h' := hasNonunifStrongPolyDichotomyWith_iff.mp h
  buildLyapunovNorm (pnatCocycle_self A) (fun n ↦ Nat.cast_pos.mpr n.pos)
    (fun n ↦ Real.one_le_rpow (Nat.one_le_cast.mpr n.pos) h'.2.2.2.1) h'.1 h'.2.2.2.2.2.2

/-- Explicit weighted-supremum formula for `polyLyapunovNormSeq h n x`. -/
theorem polyLyapunovNormSeq_apply {A : ℕ+ → (X ≃L[ℝ] X)} {P : ℕ+ → (X →L[ℝ] X)}
    {K a lam ε : ℝ} (h : HasNonunifStrongPolyDichotomyWith A P K a lam ε) (n : ℕ+) (x : X) :
    polyLyapunovNormSeq h n x =
      ((⨆ m : {m : ℕ+ // n ≤ m}, ‖pnatCocycle A m.1 n (P n x)‖ * ((m.1 : ℝ) / (n : ℝ)) ^ lam) +
        if n = 1 then 0 else
          ⨆ m : {m : ℕ+ // m < n}, ‖pnatCocycle A m.1 n (P n x)‖ * ((n : ℝ) / (m.1 : ℝ)) ^ (-a)) +
      ((if n = 1 then 0 else ⨆ m : {m : ℕ+ // m < n},
          ‖pnatCocycle A m.1 n ((ContinuousLinearMap.id ℝ X - P n) x)‖ *
            ((n : ℝ) / (m.1 : ℝ)) ^ lam) +
        ⨆ m : {m : ℕ+ // n ≤ m}, ‖pnatCocycle A m.1 n ((ContinuousLinearMap.id ℝ X - P n) x)‖ *
          ((m.1 : ℝ) / (n : ℝ)) ^ (-a)) := by
  rcases hasNonunifStrongPolyDichotomyWith_iff.mp h with ⟨hK, _, _, hε, _, _, hd, hbg⟩
  let Q : ℕ+ → (X →L[ℝ] X) := fun k ↦ ContinuousLinearMap.id ℝ X - P k
  have hφ (k : ℕ+) : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hb := lyap_all_bdd (pnatCocycle_self A) hφ
    (fun k ↦ Real.one_le_rpow (Nat.one_le_cast.mpr k.pos) hε) hK ⟨hd, hbg⟩ n
  have hge : Nonempty {m : ℕ+ // n ≤ m} := ⟨⟨n, le_rfl⟩⟩
  change splitSupFun (pnatCocycle A) P (fun k ↦ (k : ℝ)) lam (-a) n x +
    splitSupFun (pnatCocycle A) Q (fun k ↦ (k : ℝ)) (-a) lam n x = _
  dsimp only [splitSupFun]
  rw [weightedSupFun_eq_ciSup (L := fun m : {m : ℕ+ // n ≤ m} ↦ compOp (pnatCocycle A) P m.1 n)
      (fun m ↦ rpow_div_nonneg (hφ m.1) (hφ n) lam) ⟨_, hb.1.1, hb.1.2⟩ x,
    weightedSupFun_eq_ciSup (L := fun m : {m : ℕ+ // n ≤ m} ↦ compOp (pnatCocycle A) Q m.1 n)
      (fun m ↦ rpow_div_nonneg (hφ m.1) (hφ n) (-a)) ⟨_, hb.2.2.1.1, hb.2.2.1.2⟩ x]
  rcases eq_or_ne n 1 with rfl | hn1
  · have hemp : IsEmpty {m : ℕ+ // m < (1 : ℕ+)} := ⟨fun ⟨m, hm⟩ ↦ Nat.not_lt.mpr m.pos hm⟩
    rw [weightedSupFun_eq_zero, weightedSupFun_eq_zero]; simp only [↓reduceIte, compOp_apply, Q]
    ring
  · have hlt : Nonempty {m : ℕ+ // m < n} :=
      ⟨⟨1, Nat.lt_of_le_of_ne n.pos fun h1 ↦ hn1 (Subtype.ext h1.symm)⟩⟩
    rw [weightedSupFun_eq_ciSup (L := fun m : {m : ℕ+ // m < n} ↦ compOp (pnatCocycle A) P m.1 n)
      (fun m ↦ rpow_div_nonneg (hφ n) (hφ m.1) (-a)) ⟨_, hb.2.1.1, hb.2.1.2⟩ x,
      weightedSupFun_eq_ciSup (L := fun m : {m : ℕ+ // m < n} ↦ compOp (pnatCocycle A) Q m.1 n)
      (fun m ↦ rpow_div_nonneg (hφ n) (hφ m.1) lam) ⟨_, hb.2.2.2.1, hb.2.2.2.2⟩ x]
    simp only [hn1, ↓reduceIte, compOp_apply, Q]; ring

/-- Pointwise norm comparison, ambient norm equivalence, and strong polynomial dichotomy with
constant `4` satisfied by `polyLyapunovNormSeq h`. -/
theorem polyLyapunovNormSeq_spec {A : ℕ+ → (X ≃L[ℝ] X)} {P : ℕ+ → (X →L[ℝ] X)}
    {K a lam ε : ℝ} (h : HasNonunifStrongPolyDichotomyWith A P K a lam ε) :
    (∀ (n : ℕ+) (x : X), ‖x‖ ≤ polyLyapunovNormSeq h n x ∧
      polyLyapunovNormSeq h n x ≤ 2 * (K + K ^ 2) * (n : ℝ) ^ (2 * ε) * ‖x‖) ∧
      (∀ n : ℕ+, (polyLyapunovNormSeq h n).IsEquivToNorm) ∧
      HasStrongPolyDichotomyWith (polyLyapunovNormSeq h) A P 4 a lam ∧
      HasStrongPolyDichotomy (polyLyapunovNormSeq h) A := by
  have h' := hasNonunifStrongPolyDichotomyWith_iff.mp h
  have hb := buildLyapunovNorm_spec (pnatCocycle_self A) (pnatCocycle_comp_apply A) h'.2.2.2.2.1
    (pnatCocycle_proj_apply h'.2.2.2.2.2.1) (fun n ↦ Nat.cast_pos.mpr n.pos)
    (fun _ _ hnm ↦ Nat.cast_le.mpr hnm)
    (fun n ↦ Real.one_le_rpow (Nat.one_le_cast.mpr n.pos) h'.2.2.2.1) h'.1 h'.2.1 h'.2.2.1
    h'.2.2.2.2.2.2
  rcases h' with ⟨hK, hlam, hle, _, hP_idem, hP_comm, _, _⟩
  have hbounds (n : ℕ+) (x : X) : ‖x‖ ≤ polyLyapunovNormSeq h n x ∧
      polyLyapunovNormSeq h n x ≤ 2 * (K + K ^ 2) * (n : ℝ) ^ (2 * ε) * ‖x‖ := by
    have hsq : ((n : ℝ) ^ ε) ^ 2 = (n : ℝ) ^ (2 * ε) := by
      rw [sq, ← Real.rpow_add (Nat.cast_pos.mpr n.pos), two_mul]
    exact ⟨(hb.1 n x).1, (hb.1 n x).2.trans_eq (by rw [hsq])⟩
  have hdichWith : HasStrongPolyDichotomyWith (polyLyapunovNormSeq h) A P 4 a lam :=
    hasStrongPolyDichotomyWith_iff.mpr ⟨by norm_num, hlam, hle, hP_idem, hP_comm,
      fun m n hnm ↦ ⟨(hb.2 m n hnm).1, (hb.2 m n hnm).2.1⟩,
      fun m n hnm ↦ ⟨(hb.2 m n hnm).2.2.1, (hb.2 m n hnm).2.2.2⟩⟩
  refine ⟨hbounds, fun n ↦ ModuleNorm.isEquivToNorm_iff.mpr ⟨1, zero_lt_one,
    2 * (K + K ^ 2) * (n : ℝ) ^ (2 * ε), ?_, fun x ↦ by rw [one_mul]; exact hbounds n x⟩,
    hdichWith, hasStrongPolyDichotomy_iff.mpr ⟨P, 4, a, lam, hdichWith⟩⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos; positivity

/-- A `ℕ+`-indexed invertible linear sequence `A` admits a nonuniform strong polynomial dichotomy
if and only if it admits a strong polynomial dichotomy with respect to a norm sequence bounded
between `‖·‖` and `C * n ^ δ * ‖·‖`. -/
theorem hasNonunifStrongPolyDichotomy_iff_exists_normSeq {A : ℕ+ → (X ≃L[ℝ] X)} :
    HasNonunifStrongPolyDichotomy A ↔
      ∃ (S : ℕ+ → ModuleNorm ℝ X) (C δ : ℝ), 0 < C ∧ 0 ≤ δ ∧
        (∀ (n : ℕ+) (x : X), ‖x‖ ≤ S n x ∧ S n x ≤ C * (n : ℝ) ^ δ * ‖x‖) ∧
        HasStrongPolyDichotomy S A := by
  constructor
  · intro h; rcases hasNonunifStrongPolyDichotomy_iff.mp h with ⟨P, K, a, lam, ε, h⟩
    have h' := hasNonunifStrongPolyDichotomyWith_iff.mp h; have hspec := polyLyapunovNormSeq_spec h
    exact ⟨polyLyapunovNormSeq h, 2 * (K + K ^ 2), 2 * ε, by have := h'.1; positivity,
      by have := h'.2.2.2.1; positivity, hspec.1, hspec.2.2.2⟩
  · rintro ⟨S, C, δ, hC, hδ, hS, hdich⟩
    rcases hasStrongPolyDichotomy_iff.mp hdich with ⟨P, K, a, lam, hdich⟩
    rcases hasStrongPolyDichotomyWith_iff.mp hdich with ⟨hK, hlam, hle, hP_idem, hP_comm, hd, hbg⟩
    have hp (k : ℕ+) : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
    have hop {T : X →L[ℝ] X} {p q m n : ℕ+} {c : ℝ}
        (hT : ∀ x, S p (T x) ≤ K * ((m : ℝ) / (n : ℝ)) ^ c * S q x) :
        ‖T‖ ≤ C * K * ((m : ℝ) / (n : ℝ)) ^ c * (q : ℝ) ^ δ :=
      opNorm_le_of_normSeq hC.le hK.le (rpow_div_nonneg (hp m) (hp n) c) (by positivity)
        (fun y ↦ (hS p y).1) (fun x ↦ (hS q x).2) hT
    exact hasNonunifStrongPolyDichotomy_iff.mpr ⟨P, C * K, a, lam, δ,
      hasNonunifStrongPolyDichotomyWith_iff.mpr ⟨mul_pos hC hK, hlam, hle, hδ, hP_idem, hP_comm,
        fun m n hnm ↦ ⟨hop (hd m n hnm).1, hop (hd m n hnm).2⟩,
        fun m n hnm ↦ ⟨hop (hbg m n hnm).1, hop (hbg m n hnm).2⟩⟩⟩
end PolyNormEquivalence

/-! ### 3. Exponential Lyapunov norm equivalence on `J ∈ {ℤ, ℤ⁺, ℤ⁻}` -/

section ExpNormEquivalence
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma mem_of_isDiscreteTimeAxis {J : Set ℤ} (hJ : IsDiscreteTimeAxis J) {a b k : ℤ}
    (ha : a ∈ J) (hb : b ∈ J) (hak : a ≤ k) (hkb : k ≤ b) : k ∈ J := by
  rcases isDiscreteTimeAxis_iff.mp hJ with rfl | rfl | rfl
  exacts [trivial, le_trans ha hak, le_trans hkb hb]
private lemma intCocycle_proj_apply_on {J : Set ℤ} (hJ : IsDiscreteTimeAxis J)
    {A : ℤ → (X ≃L[ℝ] X)} {P : ℤ → (X →L[ℝ] X)}
    (hP : ∀ n ∈ J, n + 1 ∈ J → (A n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (A n : X →L[ℝ] X))
    {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) (x : X) :
    intCocycle A m n (P n x) = P m (intCocycle A m n x) := by
  have hfwd (d : ℕ) : ∀ {k : ℤ}, k ∈ J → k + (d : ℤ) ∈ J → ∀ z : X,
      intCocycle A (k + d) k (P k z) = P (k + d) (intCocycle A (k + d) k z) := by
    induction d with
    | zero => intro k _ _ z; simp [intCocycle_self]
    | succ d ih =>
      intro k hk hkd1 z
      have hkd : k + (d : ℤ) ∈ J := mem_of_isDiscreteTimeAxis hJ hk hkd1 (by omega) (by omega)
      rw [show k + ((d + 1 : ℕ) : ℤ) = (k + (d : ℤ)) + 1 by omega, intCocycle_add_one_left,
        ih hk hkd z, intCocycle_add_one_left]
      exact DFunLike.congr_fun (hP (k + d) hkd (by convert hkd1 using 1; omega)) _
  rcases le_total n m with hnm | hmn
  · have hadd : n + ((m - n).toNat : ℤ) = m := by omega
    have h := hfwd (m - n).toNat hn (hadd.symm ▸ hm) x; rwa [hadd] at h
  · have hadd : m + ((n - m).toNat : ℤ) = n := by omega
    have h := hfwd (n - m).toNat hm (hadd.symm ▸ hn) (intCocycle A m n x)
    rw [hadd, intCocycle_comp_apply, intCocycle_self, ContinuousLinearEquiv.refl_apply] at h
    exact (congrArg (intCocycle A m n) h).symm.trans (by simp [intCocycle_comp_apply])
private lemma le_exp_rpow_of_le {v K c d : ℝ} {m n : ℤ}
    (h : v ≤ K * Real.exp (c * ((m : ℝ) - (n : ℝ)) + d)) :
    v ≤ K * (Real.exp (m : ℝ) / Real.exp (n : ℝ)) ^ c * Real.exp d := by
  rwa [← Real.exp_sub, ← Real.exp_mul, mul_comm ((m : ℝ) - (n : ℝ)) c, mul_assoc, ← Real.exp_add]

/-- On any discrete time domain `J ∈ {ℤ, ℤ⁺, ℤ⁻}`, `A` admits a nonuniform strong exponential
dichotomy on `J` if and only if `A` admits a strong exponential dichotomy on `J` with respect to a
norm sequence bounded between `‖·‖` and `C * exp (δ * |n|) * ‖·‖`. -/
theorem hasNonunifStrongExpDichotomyOn_iff_exists_normSeq {J : Set ℤ} (hJ : IsDiscreteTimeAxis J)
    {A : ℤ → (X ≃L[ℝ] X)} :
    HasNonunifStrongExpDichotomyOn J A ↔
      ∃ (S : ℤ → ModuleNorm ℝ X) (C δ : ℝ), 0 < C ∧ 0 ≤ δ ∧
        (∀ n ∈ J, ∀ x : X, ‖x‖ ≤ S n x ∧ S n x ≤ C * Real.exp (δ * |(n : ℝ)|) * ‖x‖) ∧
        HasStrongExpDichotomyOn J S A := by
  classical
  constructor
  · intro h; rcases hasNonunifStrongExpDichotomyOn_iff.mp h with ⟨P, K, a, lam, ε, h⟩
    rcases hasNonunifStrongExpDichotomyOnWith_iff.mp h with
      ⟨hK, hlam, hle, hε, hP_idem, hP_comm, hd, hbg⟩
    have hh : lyapHyp (ι := {n : ℤ // n ∈ J}) (fun m n ↦ intCocycle A m.1 n.1) (fun n ↦ P n.1)
        (fun n ↦ Real.exp (n.1 : ℝ)) (fun n ↦ Real.exp (ε * |(n.1 : ℝ)|)) K a lam :=
      ⟨fun m n h ↦ ⟨le_exp_rpow_of_le (hd _ m.2 _ n.2 h).1, le_exp_rpow_of_le (hd _ m.2 _ n.2 h).2⟩,
       fun m n h ↦ ⟨le_exp_rpow_of_le (hbg _ m.2 _ n.2 h).1,
         le_exp_rpow_of_le (hbg _ m.2 _ n.2 h).2⟩⟩
    let S₀ := buildLyapunovNorm (ι := {n : ℤ // n ∈ J}) (fun n ↦ intCocycle_self A n.1)
      (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.one_le_exp (mul_nonneg hε (abs_nonneg _))) hK hh
    have hb := buildLyapunovNorm_spec (ι := {n : ℤ // n ∈ J}) (fun n ↦ intCocycle_self A n.1)
      (fun k m n x ↦ intCocycle_comp_apply A k.1 m.1 n.1 x) (fun n ↦ hP_idem n.1 n.2)
      (fun m n x ↦ intCocycle_proj_apply_on hJ hP_comm m.2 n.2 x) (fun _ ↦ Real.exp_pos _)
      (fun _ _ hnm ↦ Real.exp_le_exp.mpr (Int.cast_le.mpr hnm))
      (fun _ ↦ Real.one_le_exp (mul_nonneg hε (abs_nonneg _))) hK hlam hle hh
    let S : ℤ → ModuleNorm ℝ X := fun n ↦ if hn : n ∈ J then S₀ ⟨n, hn⟩ else .ambient ℝ X
    have hSn {n : ℤ} (hn : n ∈ J) : S n = S₀ ⟨n, hn⟩ := by simp only [S, hn, ↓reduceDIte]
    have hbd {p q m n : ℤ} (hp : p ∈ J) (hq : q ∈ J) {c : ℝ} {T : X → X}
        (h0 : ∀ x, S₀ ⟨p, hp⟩ (T x) ≤ 4 * (Real.exp m / Real.exp n) ^ c * S₀ ⟨q, hq⟩ x) (x : X) :
        S p (T x) ≤ 4 * Real.exp (c * ((m : ℝ) - (n : ℝ))) * S q x := by
      rw [hSn hp, hSn hq, mul_comm c, Real.exp_mul, Real.exp_sub]; exact h0 x
    refine ⟨S, 2 * (K + K ^ 2), 2 * ε, by positivity, by positivity, fun n hn x ↦ ?_,
      hasStrongExpDichotomyOn_iff.mpr ⟨P, 4, a, lam, hasStrongExpDichotomyOnWith_iff.mpr
        ⟨by norm_num, hlam, hle, hP_idem, hP_comm,
          fun m hm n hn h ↦ ⟨hbd hm hn (hb.2 ⟨m, hm⟩ ⟨n, hn⟩ h).1,
            hbd hn hm (hb.2 ⟨m, hm⟩ ⟨n, hn⟩ h).2.1⟩,
          fun m hm n hn h ↦ ⟨hbd hm hn (hb.2 ⟨m, hm⟩ ⟨n, hn⟩ h).2.2.1,
            hbd hn hm (hb.2 ⟨m, hm⟩ ⟨n, hn⟩ h).2.2.2⟩⟩⟩⟩
    have hsq : (Real.exp (ε * |(n : ℝ)|)) ^ 2 = Real.exp ((2 * ε) * |(n : ℝ)|) := by
      rw [sq, ← Real.exp_add, two_mul, add_mul]
    rw [hSn hn]; exact ⟨(hb.1 ⟨n, hn⟩ x).1, (hb.1 ⟨n, hn⟩ x).2.trans_eq (by dsimp only; rw [hsq])⟩
  · rintro ⟨S, C, δ, hC, hδ, hS, hdich⟩
    rcases hasStrongExpDichotomyOn_iff.mp hdich with ⟨P, K, a, lam, hdich⟩
    rcases hasStrongExpDichotomyOnWith_iff.mp hdich with ⟨hK, hlam, hle, hP_idem, hP_comm, hd, hbg⟩
    have hop {T : X →L[ℝ] X} {p q : ℤ} (hp : p ∈ J) (hq : q ∈ J) {w : ℝ}
        (hT : ∀ x, S p (T x) ≤ K * Real.exp w * S q x) :
        ‖T‖ ≤ C * K * Real.exp (w + δ * |(q : ℝ)|) :=
      (opNorm_le_of_normSeq hC.le hK.le (Real.exp_nonneg _) (Real.exp_nonneg _)
        (fun y ↦ (hS p hp y).1) (fun x ↦ (hS q hq x).2) hT).trans_eq
        (by rw [mul_assoc (C * K), ← Real.exp_add])
    exact hasNonunifStrongExpDichotomyOn_iff.mpr ⟨P, C * K, a, lam, δ,
      hasNonunifStrongExpDichotomyOnWith_iff.mpr ⟨mul_pos hC hK, hlam, hle, hδ, hP_idem, hP_comm,
        fun m hm n hn hnm ↦ ⟨hop hm hn (hd m hm n hn hnm).1, hop hn hm (hd m hm n hn hnm).2⟩,
        fun m hm n hn hnm ↦ ⟨hop hm hn (hbg m hm n hn hnm).1, hop hn hm (hbg m hm n hn hnm).2⟩⟩⟩
end ExpNormEquivalence

/-! ### 4. Dyadic index, dyadic dichotomy equivalence, and rescaled dichotomy spectrum -/

section DyadicReduction
/-- Base-`2` integer logarithm `⌊log₂ k⌋ ∈ ℕ` of `k : ℕ+` (`2 ^ n ≤ k < 2 ^ (n + 1)`). -/
def dyadicIndex (k : ℕ+) : ℕ := Nat.log 2 (k : ℕ)
/-- Definitional unfolding of `dyadicIndex` as `Nat.log 2`. -/
lemma dyadicIndex_def (k : ℕ+) : dyadicIndex k = Nat.log 2 (k : ℕ) := by rfl
/-- Characterization of `dyadicIndex k = n` by `2 ^ n ≤ k < 2 ^ (n + 1)`. -/
lemma dyadicIndex_eq_iff {k : ℕ+} {n : ℕ} :
    dyadicIndex k = n ↔ 2 ^ n ≤ (k : ℕ) ∧ (k : ℕ) < 2 ^ (n + 1) :=
  Nat.log_eq_iff (Or.inr ⟨by norm_num, k.ne_zero⟩)
/-- Lower dyadic bound `2 ^ (dyadicIndex k) ≤ k` in `ℕ`. -/
lemma two_pow_dyadicIndex_le (k : ℕ+) : 2 ^ dyadicIndex k ≤ (k : ℕ) :=
  Nat.pow_log_le_self 2 k.ne_zero
/-- Lower dyadic bound `2 ^ (dyadicIndex k) ≤ k` in `ℕ+`. -/
lemma dyadicPNat_dyadicIndex_le (k : ℕ+) : dyadicPNat (dyadicIndex k) ≤ k := by
  rw [← PNat.coe_le_coe, coe_dyadicPNat]; exact two_pow_dyadicIndex_le k
/-- Strict upper dyadic bound `k < 2 ^ (dyadicIndex k + 1)` in `ℕ`. -/
lemma lt_dyadicPNat_dyadicIndex_succ (k : ℕ+) : (k : ℕ) < 2 ^ (dyadicIndex k + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) (k : ℕ)
/-- On exact dyadic powers `2 ^ n`, `dyadicIndex` recovers `n`. -/
@[simp] lemma dyadicIndex_dyadicPNat (n : ℕ) : dyadicIndex (dyadicPNat n) = n :=
  dyadicIndex_eq_iff.mpr ⟨by rw [coe_dyadicPNat],
    by rw [coe_dyadicPNat]; exact Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self n)⟩
/-- Monotonicity of `dyadicIndex` on `ℕ+`. -/
lemma dyadicIndex_mono : Monotone dyadicIndex := fun _ _ hlk ↦ Nat.log_mono_right hlk

section Operators
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private lemma dyadic_ratio_rpow (m n : ℕ) (c : ℝ) :
    ((dyadicPNat m : ℝ) / (dyadicPNat n : ℝ)) ^ c =
      Real.exp ((c * Real.log 2) * ((m : ℝ) - (n : ℝ))) := by
  have hpow (k : ℕ) : (dyadicPNat k : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [coe_real_dyadicPNat, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hpow m, hpow n, ← Real.exp_sub, ← Real.exp_mul]; congr 1; ring
private lemma dyadic_upper_ratio_rpow {a : ℝ} (ha : 0 ≤ a) (k : ℕ+) :
    ((k : ℝ) / (dyadicPNat (dyadicIndex k) : ℝ)) ^ a ≤ (2 : ℝ) ^ a := by
  have hk := lt_dyadicPNat_dyadicIndex_succ k; rw [pow_succ'] at hk
  have hlt : (k : ℝ) ≤ 2 * (dyadicPNat (dyadicIndex k) : ℝ) := by
    rw [coe_real_dyadicPNat]; exact_mod_cast hk.le
  exact Real.rpow_le_rpow (by positivity)
    ((div_le_iff₀ (Nat.cast_pos.mpr (dyadicPNat (dyadicIndex k)).pos)).mpr hlt) ha
private lemma exp_dyadicIndex_sub_le {lam : ℝ} (hlam : 0 < lam) {k l : ℕ+} :
    Real.exp (-lam * ((dyadicIndex k : ℝ) - (dyadicIndex l : ℝ))) ≤
      Real.exp lam * ((k : ℝ) / (l : ℝ)) ^ (-(lam / Real.log 2)) := by
  set m := dyadicIndex k; set n := dyadicIndex l
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr l.pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk := lt_dyadicPNat_dyadicIndex_succ k; rw [pow_succ'] at hk
  have hdiv : (k : ℝ) / (l : ℝ) ≤ (2 * (2 : ℝ) ^ m) / (2 : ℝ) ^ n :=
    div_le_div₀ (by positivity) (by exact_mod_cast hk.le) (by positivity)
      (by exact_mod_cast two_pow_dyadicIndex_le l)
  have hlog : Real.log ((k : ℝ) / (l : ℝ)) ≤ Real.log 2 * (1 + ((m : ℝ) - (n : ℝ))) :=
    (Real.log_le_log (div_pos hk_pos hl_pos) hdiv).trans_eq (by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]; ring)
  have hmul := mul_le_mul_of_nonneg_left hlog (div_pos hlam hlog2).le
  rw [← mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at hmul
  exact (Real.exp_le_exp.mpr (by linarith : -lam * ((m : ℝ) - (n : ℝ)) ≤
    lam + Real.log ((k : ℝ) / (l : ℝ)) * (-(lam / Real.log 2)))).trans_eq
    (by rw [Real.exp_add, Real.rpow_def_of_pos (div_pos hk_pos hl_pos)])

/-- Every strong polynomial dichotomy on `ℕ+` induces a strong exponential dichotomy of the dyadic
block sequence `dyadicBlockOp A` on `ℕ` with respect to `dyadicNormSeq S`. -/
theorem HasStrongPolyDichotomy.hasNatStrongExpDichotomy_dyadic {S : ℕ+ → ModuleNorm ℝ X}
    {A : ℕ+ → (X ≃L[ℝ] X)} (h : HasStrongPolyDichotomy S A) :
    HasNatStrongExpDichotomy (dyadicNormSeq S) (dyadicBlockOp A) := by
  rcases hasStrongPolyDichotomy_iff.mp h with ⟨P, K, a, lam, h⟩
  rcases hasStrongPolyDichotomyWith_iff.mp h with ⟨hK, hlam, hle, hP_idem, hP_comm, hd, hbg⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine hasNatStrongExpDichotomy_iff.mpr ⟨fun n ↦ P (dyadicPNat n), K, a * Real.log 2,
    lam * Real.log 2, hasNatStrongExpDichotomyWith_iff.mpr
      ⟨hK, mul_pos hlam hlog2, mul_le_mul_of_nonneg_right hle hlog2.le,
        fun n ↦ hP_idem (dyadicPNat n),
        fun n ↦ by rw [dyadicBlockOp_def]; exact pnatCocycle_comp_proj hP_comm _ _,
        fun m n hnm ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun m n hnm ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩
  · simpa only [dyadicNormSeq_apply, natCocycle_dyadicBlockOp, dyadic_ratio_rpow, neg_mul] using
      (hd _ _ (dyadicPNat_le_iff.mpr hnm)).1 x
  · simpa only [dyadicNormSeq_apply, natCocycle_dyadicBlockOp, dyadic_ratio_rpow, neg_mul] using
      (hd _ _ (dyadicPNat_le_iff.mpr hnm)).2 x
  · simpa only [dyadicNormSeq_apply, natCocycle_dyadicBlockOp, dyadic_ratio_rpow] using
      (hbg _ _ (dyadicPNat_le_iff.mpr hnm)).1 x
  · simpa only [dyadicNormSeq_apply, natCocycle_dyadicBlockOp, dyadic_ratio_rpow] using
      (hbg _ _ (dyadicPNat_le_iff.mpr hnm)).2 x

/-- Under bounded polynomial growth with respect to `S`, `A` admits a strong polynomial dichotomy
with respect to `S` on `ℕ+` if and only if `dyadicBlockOp A` admits a strong exponential dichotomy
with respect to `dyadicNormSeq S` on `ℕ`. -/
theorem hasStrongPolyDichotomy_iff_dyadic {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)}
    (hbg : HasPNatPolyGrowth S A) :
    HasStrongPolyDichotomy S A ↔ HasNatStrongExpDichotomy (dyadicNormSeq S) (dyadicBlockOp A) := by
  refine ⟨HasStrongPolyDichotomy.hasNatStrongExpDichotomy_dyadic, fun hdich ↦ ?_⟩
  rcases hasPNatPolyGrowth_iff.mp hbg with ⟨K, a, hbg⟩
  rcases hasPNatPolyGrowthWith_iff.mp hbg with ⟨hK, ha, h_poly_bg⟩
  rcases hasNatStrongExpDichotomy_iff.mp hdich with ⟨P_dyad, K', _, lam, hdich⟩
  rcases hasNatStrongExpDichotomyWith_iff.mp hdich with
    ⟨hK', hlam, _, hP_dyad_idem, hP_dyad_comm, h_exp_dich, _⟩
  let d (k : ℕ+) : ℕ+ := dyadicPNat (dyadicIndex k)
  let P (k : ℕ+) : X →L[ℝ] X := ((pnatCocycle A k (d k) : X →L[ℝ] X).comp
    (P_dyad (dyadicIndex k))).comp (pnatCocycle A (d k) k : X →L[ℝ] X)
  have hP_idem (k : ℕ+) : IsIdempotentElem (P k) := by
    change (P k).comp (P k) = P k; ext x
    have hid := DFunLike.congr_fun (hP_dyad_idem (dyadicIndex k)) (pnatCocycle A (d k) k x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, P,
      pnatCocycle_comp_apply, pnatCocycle_self, ContinuousLinearEquiv.refl_apply]
    exact congrArg _ hid
  have hP_comm (k : ℕ+) : (A k : X →L[ℝ] X).comp (P k) = (P (k + 1)).comp (A k : X →L[ℝ] X) := by
    have hcoe_succ : ((k + 1 : ℕ+) : ℕ) = (k : ℕ) + 1 := rfl
    rcases Nat.lt_or_eq_of_le (Nat.add_one_le_of_lt (lt_dyadicPNat_dyadicIndex_succ k)) with
      hlt | heq
    · have hidx : dyadicIndex (k + 1) = dyadicIndex k := dyadicIndex_eq_iff.mpr
        ⟨(two_pow_dyadicIndex_le k).trans (Nat.le_succ (k : ℕ)), hcoe_succ ▸ hlt⟩
      ext x; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, P, d, hidx,
        pnatCocycle_add_one_left, pnatCocycle_add_one_right, ContinuousLinearEquiv.symm_apply_apply]
    · have hidx : dyadicIndex (k + 1) = dyadicIndex k + 1 := dyadicIndex_eq_iff.mpr
        ⟨by rw [hcoe_succ, heq], by
          rw [hcoe_succ, heq]; exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)⟩
      ext x; have hcomm := DFunLike.congr_fun (hP_dyad_comm (dyadicIndex k))
        (pnatCocycle A (d k) k x)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        dyadicBlockOp_apply] at hcomm
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, P, d, hidx,
        pnatCocycle_add_one_left, pnatCocycle_add_one_right, ContinuousLinearEquiv.symm_apply_apply]
      rw [← pnatCocycle_comp_apply A (dyadicPNat (dyadicIndex k + 1)) (d k) k x, ← hcomm,
        pnatCocycle_comp_apply]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let lam_p : ℝ := lam / Real.log 2; let K₁ : ℝ := K ^ 2 * K' * (4 : ℝ) ^ a * Real.exp lam
  let K_p : ℝ := max K K₁
  have h4a : (2 : ℝ) ^ a * (2 : ℝ) ^ a = (4 : ℝ) ^ a := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h3step {p q k l : ℕ+} {U : X → X}
      (hU : ∀ z, dyadicNormSeq S (dyadicIndex p) (U z) ≤
        K' * Real.exp (-lam * ((dyadicIndex k : ℝ) - (dyadicIndex l : ℝ))) *
          dyadicNormSeq S (dyadicIndex q) z) (x : X) :
      S p (pnatCocycle A p (d p) (U (pnatCocycle A (d q) q x))) ≤
        K_p * ((k : ℝ) / (l : ℝ)) ^ (-lam_p) * S q x := by
    set z := pnatCocycle A (d q) q x
    have h1 := ((h_poly_bg p _ (dyadicPNat_dyadicIndex_le p)).1 (U z)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dyadic_upper_ratio_rpow ha.le p)
        hK.le) ((S _).apply_nonneg _))
    have h3 := ((h_poly_bg q _ (dyadicPNat_dyadicIndex_le q)).2 x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dyadic_upper_ratio_rpow ha.le q)
        hK.le) ((S q).apply_nonneg x))
    have h2 := hU z; rw [dyadicNormSeq_apply, dyadicNormSeq_apply] at h2
    have h123 : S p (pnatCocycle A p (d p) (U z)) ≤ K ^ 2 * (4 : ℝ) ^ a * K' *
        Real.exp (-lam * ((dyadicIndex k : ℝ) - (dyadicIndex l : ℝ))) * S q x :=
      (h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
        (by positivity))) (by positivity))).trans_eq (by rw [← h4a]; ring)
    exact (h123.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_dyadicIndex_sub_le hlam) (by positivity)) ((S q).apply_nonneg x)).trans_eq
      (by dsimp [K₁]; ring))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right K K₁) (rpow_div_nonneg (Nat.cast_pos.mpr k.pos) (Nat.cast_pos.mpr l.pos) _))
      ((S q).apply_nonneg x))
  refine hasStrongPolyDichotomy_iff.mpr ⟨P, K_p, max a lam_p, lam_p,
    hasStrongPolyDichotomyWith_iff.mpr ⟨lt_of_lt_of_le hK (le_max_left _ _), div_pos hlam hlog2,
      le_max_right _ _, hP_idem, hP_comm,
      fun k l hlk ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun k l hlk ↦ ?_⟩⟩
  · simpa only [P, d, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      natCocycle_dyadicBlockOp, pnatCocycle_comp_apply] using
      h3step (h_exp_dich _ _ (dyadicIndex_mono hlk)).1 x
  · simpa only [P, d, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, map_sub, natCocycle_dyadicBlockOp, pnatCocycle_comp_apply,
      pnatCocycle_self, ContinuousLinearEquiv.refl_apply] using
      h3step (h_exp_dich _ _ (dyadicIndex_mono hlk)).2 x
  · have hbg_le : K * ((k : ℝ) / (l : ℝ)) ^ a ≤ K_p * ((k : ℝ) / (l : ℝ)) ^ max a lam_p :=
      mul_le_mul (le_max_left K K₁) (rpow_div_le_of_le (Nat.cast_pos.mpr l.pos)
        (Nat.cast_le.mpr hlk) (le_max_left a lam_p)) (by positivity)
        (lt_of_lt_of_le hK (le_max_left _ _)).le
    exact ⟨fun x ↦ ((h_poly_bg k l hlk).1 x).trans
        (mul_le_mul_of_nonneg_right hbg_le ((S l).apply_nonneg x)),
      fun x ↦ ((h_poly_bg k l hlk).2 x).trans
        (mul_le_mul_of_nonneg_right hbg_le ((S k).apply_nonneg x))⟩

/-- Polynomial rescaling `polyRescaleSeq τ A` preserves bounded polynomial growth, increasing the
growth exponent `a` by `|τ|`. -/
theorem HasPNatPolyGrowthWith.polyRescaleSeq {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)}
    {K a : ℝ} (h : HasPNatPolyGrowthWith S A K a) (τ : ℝ) :
    HasPNatPolyGrowthWith S (Papers.arxiv_2210_04804.polyRescaleSeq τ A) K (a + |τ|) := by
  rw [hasPNatPolyGrowthWith_iff] at h ⊢; rcases h with ⟨hK, ha, hbg⟩
  refine ⟨hK, by positivity, fun m n hnm ↦ ?_⟩
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hadd (s : ℝ) : ((m : ℝ) / (n : ℝ)) ^ |τ| * (K * ((m : ℝ) / (n : ℝ)) ^ a * s) =
      K * ((m : ℝ) / (n : ℝ)) ^ (a + |τ|) * s := by rw [Real.rpow_add (div_pos hm hn)]; ring
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [pnatCocycle_polyRescaleSeq, (S m).apply_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (rpow_div_le_of_le hn (Nat.cast_le.mpr hnm) (neg_le_abs τ))
      ((hbg m n hnm).1 x) ((S m).apply_nonneg _) (by positivity)).trans_eq (hadd _)
  · rw [pnatCocycle_polyRescaleSeq, (S n).apply_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul ((rpow_div_swap hn hm τ).trans_le
      (rpow_div_le_of_le hn (Nat.cast_le.mpr hnm) (le_abs_self τ))) ((hbg m n hnm).2 x)
      ((S n).apply_nonneg _) (by positivity)).trans_eq (hadd _)

/-- Existential bounded polynomial growth is preserved under `polyRescaleSeq τ`. -/
theorem HasPNatPolyGrowth.polyRescaleSeq {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)}
    (h : HasPNatPolyGrowth S A) (τ : ℝ) :
    HasPNatPolyGrowth S (Papers.arxiv_2210_04804.polyRescaleSeq τ A) := by
  rw [hasPNatPolyGrowth_iff] at h ⊢; rcases h with ⟨K, a, h⟩; exact ⟨K, a + |τ|, h.polyRescaleSeq τ⟩

/-- Dyadic block operator of `polyRescaleSeq τ A` equals `(2 ^ τ)⁻¹`-rescaled `dyadicBlockOp A`. -/
theorem dyadicBlockOp_polyRescaleSeq (τ : ℝ) (A : ℕ+ → (X ≃L[ℝ] X)) (n : ℕ) :
    dyadicBlockOp (polyRescaleSeq τ A) n =
      scaleCLE (((2 : ℝ) ^ τ)⁻¹) (inv_ne_zero (Real.rpow_pos_of_pos (by norm_num) τ).ne')
        (dyadicBlockOp A n) := by
  ext x; rw [dyadicBlockOp_apply, pnatCocycle_polyRescaleSeq, scaleCLE_apply, dyadicBlockOp_apply]
  congr 1; rw [coe_real_dyadicPNat, coe_real_dyadicPNat, pow_succ,
    mul_div_cancel_left₀ _ (by positivity), Real.rpow_neg (by norm_num)]

/-- Under bounded polynomial growth with respect to `S`, `τ` belongs to `polyDichotomySpectrum S A`
if and only if `2 ^ τ` belongs to `natExpDichotomySpectrum (dyadicNormSeq S) (dyadicBlockOp A)`. -/
theorem mem_polyDichotomySpectrum_iff_dyadic {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)}
    (hbg : HasPNatPolyGrowth S A) (τ : ℝ) :
    τ ∈ polyDichotomySpectrum S A ↔
      (2 : ℝ) ^ τ ∈ natExpDichotomySpectrum (dyadicNormSeq S) (dyadicBlockOp A) := by
  have hpos : 0 < (2 : ℝ) ^ τ := Real.rpow_pos_of_pos (by norm_num) τ
  have hdyad : (fun n ↦ scaleCLE (((2 : ℝ) ^ τ)⁻¹) (inv_ne_zero hpos.ne') (dyadicBlockOp A n)) =
      dyadicBlockOp (polyRescaleSeq τ A) := funext fun n ↦ (dyadicBlockOp_polyRescaleSeq τ A n).symm
  rw [mem_polyDichotomySpectrum_iff, mem_natExpDichotomySpectrum_iff]
  refine ⟨fun hnot ↦ ⟨hpos, fun hd ↦ hnot ?_⟩, fun ⟨_, hnot⟩ hd ↦ hnot ?_⟩
  · rw [hdyad] at hd; exact (hasStrongPolyDichotomy_iff_dyadic (hbg.polyRescaleSeq τ)).mpr hd
  · rw [hdyad]; exact (hasStrongPolyDichotomy_iff_dyadic (hbg.polyRescaleSeq τ)).mp hd
end Operators
end DyadicReduction
end Papers.arxiv_2210_04804

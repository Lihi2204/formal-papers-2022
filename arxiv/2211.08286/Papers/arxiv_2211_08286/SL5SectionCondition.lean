module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Sun, "U-duality and Courant Algebroid
   in Exceptional Field Theory", arXiv:2211.08286 (v2), https://arxiv.org/abs/2211.08286.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Papers.arxiv_2211_08286.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Dimension.Finrank
/-! # `SL(5)` Bivectors, Extended Section Condition, and Courant Algebra (`arXiv:2211.08286v2`) -/
public section
noncomputable section
namespace Papers.arxiv_2211_08286
open Matrix BigOperators Finset
/-! ### 1. `SL(5)` bivector submodule and `10 = 4 + 6` decomposition -/
private lemma f4 : (4 : Fin 5) = Fin.last 4 := rfl
private lemma skew_swap {n : Type*} {M : Matrix n n ℝ} (hM : Mᵀ = -M) (i j : n) :
    M j i = -M i j := by
  simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hM i) j
private lemma skew_self {n : Type*} {M : Matrix n n ℝ} (hM : Mᵀ = -M) (i : n) : M i i = 0 := by
  linarith [skew_swap hM i i]
private lemma skew_lower4 {μ : Matrix (Fin 4) (Fin 4) ℝ} (hμ : μᵀ = -μ) : μ 0 0 = 0 ∧ μ 1 1 = 0 ∧
    μ 2 2 = 0 ∧ μ 3 3 = 0 ∧ μ 1 0 = -μ 0 1 ∧ μ 2 0 = -μ 0 2 ∧ μ 3 0 = -μ 0 3 ∧
    μ 2 1 = -μ 1 2 ∧ μ 3 1 = -μ 1 3 ∧ μ 3 2 = -μ 2 3 :=
  ⟨skew_self hμ 0, skew_self hμ 1, skew_self hμ 2, skew_self hμ 3, skew_swap hμ 0 1,
    skew_swap hμ 0 2, skew_swap hμ 0 3, skew_swap hμ 1 2, skew_swap hμ 1 3, skew_swap hμ 2 3⟩
/-- Submodule of skew-symmetric `d × d` real matrices `Mᵀ = -M`. -/
def SkewSymmMatrix (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := { M | Mᵀ = -M }; zero_mem' := by change (0 : Matrix (Fin d) (Fin d) ℝ)ᵀ = -0; simp
  add_mem' hM hN := by change (_ + _)ᵀ = -(_ + _); rw [Matrix.transpose_add, hM, hN, neg_add]
  smul_mem' c _ hM := by change (_ • _)ᵀ = -(_ • _); rw [Matrix.transpose_smul, hM, smul_neg]
/-- Membership in `SkewSymmMatrix d` is skew-symmetry `Mᵀ = -M`. -/
@[simp, grind =] theorem mem_skewSymmMatrix_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} :
    M ∈ SkewSymmMatrix d ↔ Mᵀ = -M := by rfl
/-- Space of `SL(5)` bivectors `X^{ab} = -X^{ba}`, realizing the `10`-dim representation. -/
abbrev SL5Bivector : Submodule ℝ (Matrix (Fin 5) (Fin 5) ℝ) := SkewSymmMatrix 5
/-- Space of alternating real `2`-forms `Λ²((ℝ⁴)*)` on `ℝ⁴`. -/
abbrev TwoForm4 : Type := (Fin 4 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ
/-- Linear isomorphism between skew-symmetric `d × d` matrices and `AntisymmPair d → ℝ`. -/
def skewSymmMatrixEquivAntisymmPair (d : ℕ) :
    SkewSymmMatrix d ≃ₗ[ℝ] (AntisymmPair d → ℝ) where
  toFun M p := M.1 p.1.1 p.1.2; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun v := ⟨Matrix.of fun i j ↦
      if h : i < j then v ⟨(i, j), h⟩ else if h' : j < i then -v ⟨(j, i), h'⟩ else 0, by
    rw [mem_skewSymmMatrix_iff]; ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h <;> simp [*, asymm]⟩
  left_inv M := by
    apply Subtype.ext; ext i j; simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, ↓reduceDIte]
    · simp only [lt_self_iff_false, ↓reduceDIte, (skew_self M.2 i).symm]
    · simp only [asymm h, h, ↓reduceDIte, (skew_swap M.2 j i).symm]
  right_inv v := by ext ⟨⟨i, j⟩, hij⟩; simp [hij]
/-- `SL5Bivector` has real dimension `10`. -/
@[simp] theorem finrank_sl5Bivector : Module.finrank ℝ SL5Bivector = 10 := by
  rw [(skewSymmMatrixEquivAntisymmPair 5).finrank_eq, Module.finrank_pi, card_antisymmPair]; decide
/-- Linear isomorphism between alternating `2`-forms on `ℝ⁴` and `4 × 4` skew matrices. -/
def twoForm4EquivSkewSymmMatrix4 : TwoForm4 ≃ₗ[ℝ] SkewSymmMatrix 4 where
  toFun ω := ⟨Matrix.of fun i j ↦ ω ![(Pi.single i 1 : Fin 4 → ℝ), Pi.single j 1], by
    rw [mem_skewSymmMatrix_iff]; ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    have h := ω.map_swap ![(Pi.single i 1 : Fin 4 → ℝ), Pi.single j 1] (by decide : (0 : Fin 2) ≠ 1)
    rwa [show (![(Pi.single i 1 : Fin 4 → ℝ), Pi.single j 1] ∘ Equiv.swap (0 : Fin 2) 1) =
      ![Pi.single j 1, Pi.single i 1] by ext k; fin_cases k <;> rfl] at h⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun μ := {
    toFun := fun v ↦ ∑ i : Fin 4, ∑ j : Fin 4, v 0 i * μ.1 i j * v 1 j
    map_update_add' := fun v k _ _ ↦ by fin_cases k <;> simp [add_mul, mul_add, sum_add_distrib]
    map_update_smul' := fun v k _ _ ↦ by fin_cases k <;> simp [mul_sum, mul_assoc, mul_left_comm]
    map_eq_zero_of_eq' := fun v k₁ k₂ h _ ↦ by
      have hv : v 0 = v 1 := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | contradiction | exact h | exact h.symm
      simp only [hv]; have hneg : (∑ i : Fin 4, ∑ j : Fin 4, v 1 i * μ.1 i j * v 1 j) =
          -(∑ i : Fin 4, ∑ j : Fin 4, v 1 i * μ.1 i j * v 1 j) := by
        conv_lhs => rw [sum_comm]
        rw [← sum_neg_distrib]; refine sum_congr rfl fun j _ ↦ ?_
        rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ ↦ ?_
        rw [skew_swap (mem_skewSymmMatrix_iff.mp μ.2) j i]; ring
      linarith }
  left_inv ω := by
    ext v; let e (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1
    have hb (u : Fin 4 → ℝ) : u = ∑ i : Fin 4, u i • e i := by ext j; simp [e, Pi.single_apply]
    have hr (i : Fin 4) : ω (Function.update v 0 (e i)) = ∑ j : Fin 4, v 1 j * ω ![e i, e j] := by
      conv_lhs => rw [show Function.update v 0 (e i) = Function.update (Function.update v 0 (e i)) 1
        (∑ j, v 1 j • e j) by ext r; fin_cases r <;> simp [← hb]]
      rw [ω.map_update_sum univ 1]; refine sum_congr rfl fun j _ ↦ ?_
      rw [ω.map_update_smul, smul_eq_mul, show Function.update (Function.update v 0 (e i)) 1 (e j) =
        ![e i, e j] by ext r; fin_cases r <;> rfl]
    conv_rhs => rw [show v = Function.update v 0 (∑ i, v 0 i • e i) by
      ext r; fin_cases r <;> simp [← hb]]
    rw [ω.map_update_sum univ 0]; simp_rw [ω.map_update_smul, smul_eq_mul, hr, mul_sum]
    change (∑ i, ∑ j, v 0 i * ω ![e i, e j] * v 1 j) = _
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  right_inv μ := by apply Subtype.ext; ext i j; simp [Matrix.of_apply, Pi.single_apply, sum_ite_eq']
/-- Four-dimensional Levi-Civita duality `(⋆μ)_{ij} = (1 / 2) ∑_{k, l} ε_{ijkl} μ_{kl}`. -/
def hodgeDual4 (μ : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (2⁻¹ : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4, leviCivita ![i, j, k, l] * μ k l
/-- Component formula for `hodgeDual4`. -/
@[simp, grind =] theorem hodgeDual4_apply (μ : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    hodgeDual4 μ i j =
      (2⁻¹ : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4, leviCivita ![i, j, k, l] * μ k l := by rfl
private lemma lc4_s01 (a b c d : Fin 4) : leviCivita ![b, a, c, d] = -leviCivita ![a, b, c, d] := by
  rw [show (![b, a, c, d] : Fin 4 → Fin 4) = ![a, b, c, d] ∘ Equiv.swap 0 1 by
    ext k; fin_cases k <;> rfl, leviCivita_swap _ (by decide)]
private lemma lc4_s12 (a b c d : Fin 4) : leviCivita ![a, c, b, d] = -leviCivita ![a, b, c, d] := by
  rw [show (![a, c, b, d] : Fin 4 → Fin 4) = ![a, b, c, d] ∘ Equiv.swap 1 2 by
    ext k; fin_cases k <;> rfl, leviCivita_swap _ (by decide)]
private lemma lc4_s23 (a b c d : Fin 4) : leviCivita ![a, b, d, c] = -leviCivita ![a, b, c, d] := by
  rw [show (![a, b, d, c] : Fin 4 → Fin 4) = ![a, b, c, d] ∘ Equiv.swap 2 3 by
    ext k; fin_cases k <;> rfl, leviCivita_swap _ (by decide)]
/-- `hodgeDual4` always produces a skew-symmetric `4 × 4` matrix. -/
theorem hodgeDual4_transpose (μ : Matrix (Fin 4) (Fin 4) ℝ) : (hodgeDual4 μ)ᵀ = -hodgeDual4 μ := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, hodgeDual4_apply, ← mul_neg]
  simp_rw [← sum_neg_distrib, lc4_s01 i j, neg_mul]
private lemma hodgeDual4_entry {μ : Matrix (Fin 4) (Fin 4) ℝ} (hμ : μᵀ = -μ) (i j : Fin 4) :
    hodgeDual4 μ i j =
      if i = 0 then (if j = 1 then μ 2 3 else if j = 2 then -μ 1 3 else if j = 3 then μ 1 2 else 0)
      else if i = 1 then
        (if j = 0 then -μ 2 3 else if j = 2 then μ 0 3 else if j = 3 then -μ 0 2 else 0)
      else if i = 2 then
        (if j = 0 then μ 1 3 else if j = 1 then -μ 0 3 else if j = 3 then μ 0 1 else 0)
      else (if j = 0 then -μ 1 2 else if j = 1 then μ 0 2 else if j = 2 then -μ 0 1 else 0) := by
  have hv (i j k l : Fin 4) (hne : k ≠ l := by decide) (hc : ∀ a b : Fin 4, (a = k ∧ b = l) ∨
      (a = l ∧ b = k) ∨ ∃ r q : Fin 4, r ≠ q ∧ ![i, j, a, b] r = ![i, j, a, b] q := by decide) :
      hodgeDual4 μ i j = leviCivita ![i, j, k, l] * μ k l := by
    have ht a b : leviCivita ![i, j, a, b] * μ a b =
        (if a = k then if b = l then leviCivita ![i, j, k, l] * μ k l else 0 else 0) +
        (if a = l then if b = k then leviCivita ![i, j, k, l] * μ k l else 0 else 0) := by
      by_cases h1 : a = k ∧ b = l; · rw [h1.1, h1.2]; simp [hne]
      by_cases h2 : a = l ∧ b = k
      · rw [h2.1, h2.2]; simp [hne.symm, lc4_s23 i j k l, skew_swap hμ k l]
      · obtain ⟨r, q, hrq, he⟩ := ((hc a b).resolve_left h1).resolve_left h2
        rw [leviCivita_eq_zero_of_eq hrq he, zero_mul]; split_ifs <;> simp_all
    have hp (c d : Fin 4) : (∑ a : Fin 4, ∑ b : Fin 4,
        if a = c then if b = d then leviCivita ![i, j, k, l] * μ k l else 0 else 0) =
        leviCivita ![i, j, k, l] * μ k l := by
      rw [sum_eq_single c (fun _ _ ha ↦ sum_eq_zero fun _ _ ↦ by simp [ha]) (by simp),
        sum_eq_single d (fun _ _ hb ↦ by simp [hb]) (by simp)]; simp
    rw [hodgeDual4_apply, sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ht a b]
    simp_rw [sum_add_distrib]; rw [hp k l, hp l k]; ring
  have he0 : leviCivita (![0, 1, 2, 3] : Fin 4 → Fin 4) = 1 := by
    rw [show (![0, 1, 2, 3] : Fin 4 → Fin 4) = id by ext k; fin_cases k <;> rfl, leviCivita_id]
  have h01 : hodgeDual4 μ 0 1 = μ 2 3 := by rw [hv 0 1 2 3, he0, one_mul]
  have h02 : hodgeDual4 μ 0 2 = -μ 1 3 := by rw [hv 0 2 1 3, lc4_s12, he0]; ring
  have h03 : hodgeDual4 μ 0 3 = μ 1 2 := by
    rw [hv 0 3 1 2, lc4_s23, lc4_s12, lc4_s23, lc4_s12, he0]; ring
  have h12 : hodgeDual4 μ 1 2 = μ 0 3 := by rw [hv 1 2 0 3, lc4_s12, lc4_s01, he0]; ring
  have h13 : hodgeDual4 μ 1 3 = -μ 0 2 := by rw [hv 1 3 0 2, lc4_s12, lc4_s01, lc4_s23, he0]; ring
  have h23 : hodgeDual4 μ 2 3 = μ 0 1 := by
    rw [hv 2 3 0 1, lc4_s12, lc4_s01, lc4_s23, lc4_s12, he0]; ring
  obtain ⟨d0, d1, d2, d3, s10, s20, s30, s21, s31, s32⟩ := skew_lower4 (hodgeDual4_transpose μ)
  fin_cases i <;> fin_cases j <;> simp [-hodgeDual4_apply, d0, d1, d2, d3, s10, s20, s30, s21, s31,
    s32, h01, h02, h03, h12, h13, h23]
/-- On skew-symmetric `4 × 4` matrices, `hodgeDual4` is an exact involution. -/
theorem hodgeDual4_hodgeDual4 {μ : Matrix (Fin 4) (Fin 4) ℝ} (hμ : μᵀ = -μ) :
    hodgeDual4 (hodgeDual4 μ) = μ := by
  obtain ⟨d0, d1, d2, d3, s10, s20, s30, s21, s31, s32⟩ := skew_lower4 hμ; ext i j
  rw [hodgeDual4_entry (hodgeDual4_transpose μ) i j]; simp only [hodgeDual4_entry hμ]
  fin_cases i <;> fin_cases j <;> simp [d0, d1, d2, d3, s10, s20, s30, s21, s31, s32]
/-- Matrix assembly of a `4`-vector `x` and a `4 × 4` `2`-form into an `SL(5)` bivector. -/
def sl5PackMatrix (x : Fin 4 → ℝ) (μ : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of (Fin.lastCases (Fin.lastCases 0 fun j ↦ -x j)
    fun i ↦ Fin.lastCases (x i) fun j ↦ hodgeDual4 μ i j)
/-- `(i, 4)` vector entry of `sl5PackMatrix`. -/
@[simp, grind =] theorem sl5PackMatrix_castSucc_last (x : Fin 4 → ℝ)
    (μ : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) : sl5PackMatrix x μ i.castSucc 4 = x i := by
  rw [sl5PackMatrix, Matrix.of_apply, f4, Fin.lastCases_castSucc, Fin.lastCases_last]
/-- `(4, i)` negated vector entry of `sl5PackMatrix`. -/
@[simp, grind =] theorem sl5PackMatrix_last_castSucc (x : Fin 4 → ℝ)
    (μ : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) : sl5PackMatrix x μ 4 i.castSucc = -x i := by
  rw [sl5PackMatrix, Matrix.of_apply, f4, Fin.lastCases_last, Fin.lastCases_castSucc]
/-- `(4, 4)` diagonal entry of `sl5PackMatrix`. -/
@[simp, grind =] theorem sl5PackMatrix_last_last (x : Fin 4 → ℝ) (μ : Matrix (Fin 4) (Fin 4) ℝ) :
    sl5PackMatrix x μ 4 4 = 0 := by
  rw [sl5PackMatrix, Matrix.of_apply, f4, Fin.lastCases_last, Fin.lastCases_last]
/-- `(i, j)` internal `4 × 4` block of `sl5PackMatrix`. -/
@[simp, grind =] theorem sl5PackMatrix_castSucc_castSucc (x : Fin 4 → ℝ)
    (μ : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    sl5PackMatrix x μ i.castSucc j.castSucc = hodgeDual4 μ i j := by simp [sl5PackMatrix]
/-- `sl5PackMatrix x μ` is always skew-symmetric. -/
theorem sl5PackMatrix_transpose (x : Fin 4 → ℝ) (μ : Matrix (Fin 4) (Fin 4) ℝ) :
    (sl5PackMatrix x μ)ᵀ = -sl5PackMatrix x μ := by
  ext a b; simp only [Matrix.transpose_apply, Matrix.neg_apply]
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
  · simp only [Fin.reduceLast, sl5PackMatrix_last_last, neg_zero]
  · simp only [Fin.reduceLast, sl5PackMatrix_last_castSucc, sl5PackMatrix_castSucc_last, neg_neg]
  · simp only [Fin.reduceLast, sl5PackMatrix_castSucc_last, sl5PackMatrix_last_castSucc]
  · simp only [sl5PackMatrix_castSucc_castSucc]
    exact skew_swap (hodgeDual4_transpose μ) i j
/-- Canonical `ℝ`-linear decomposition `SL5Bivector ≃ₗ[ℝ] (Fin 4 → ℝ) × SkewSymmMatrix 4`. -/
def sl5BivectorEquiv : SL5Bivector ≃ₗ[ℝ] (Fin 4 → ℝ) × SkewSymmMatrix 4 where
  toFun X := (fun i ↦ X.1 i.castSucc 4, ⟨hodgeDual4 (Matrix.of fun k l ↦ X.1 k.castSucc l.castSucc),
    mem_skewSymmMatrix_iff.mpr (hodgeDual4_transpose _)⟩)
  map_add' _ _ := Prod.ext rfl (Subtype.ext (by ext i j; simp [mul_add, sum_add_distrib, mul_sum]))
  map_smul' c _ := Prod.ext rfl (Subtype.ext (by
    ext i j; simp only [Prod.smul_snd, RingHom.id_apply, SetLike.val_smul, Matrix.smul_apply,
      smul_eq_mul, hodgeDual4_apply, Matrix.of_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring))
  invFun p :=
    ⟨sl5PackMatrix p.1 p.2.1, mem_skewSymmMatrix_iff.mpr (sl5PackMatrix_transpose p.1 p.2.1)⟩
  left_inv X := by
    apply Subtype.ext; ext a b; have hsub : (Matrix.of fun k l : Fin 4 ↦ X.1 k.castSucc l.castSucc)ᵀ
        = -(Matrix.of fun k l : Fin 4 ↦ X.1 k.castSucc l.castSucc) :=
      by ext k l; exact skew_swap X.2 k.castSucc l.castSucc
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · simp only [Fin.reduceLast, sl5PackMatrix_last_last, (skew_self X.2 4).symm]
    · simp only [Fin.reduceLast, sl5PackMatrix_last_castSucc]
      exact (skew_swap X.2 j.castSucc 4).symm
    · simp only [Fin.reduceLast, sl5PackMatrix_castSucc_last]
    · simp only [sl5PackMatrix_castSucc_castSucc]
      exact congr_fun (congr_fun (hodgeDual4_hodgeDual4 hsub) i) j
  right_inv p := Prod.ext (by ext i; simp) (Subtype.ext (by
    change hodgeDual4 (Matrix.of fun k l : Fin 4 ↦ sl5PackMatrix p.1 p.2.1 k.castSucc l.castSucc)
      = _; rw [show (Matrix.of fun k l : Fin 4 ↦ sl5PackMatrix p.1 p.2.1 k.castSucc l.castSucc) =
      hodgeDual4 p.2.1 by ext k l; simp, hodgeDual4_hodgeDual4 p.2.2]))
/-- Vector projection of `sl5BivectorEquiv`. -/
@[simp, grind =] theorem sl5BivectorEquiv_fst_apply (X : SL5Bivector) (i : Fin 4) :
    (sl5BivectorEquiv X).1 i = X.1 i.castSucc 4 := by rfl
/-- Internal `2`-form matrix projection of `sl5BivectorEquiv`. -/
@[simp, grind =] theorem sl5BivectorEquiv_snd_apply (X : SL5Bivector) (i j : Fin 4) :
    (sl5BivectorEquiv X).2.1 i j = (2⁻¹ : ℝ) *
      ∑ k : Fin 4, ∑ l : Fin 4, leviCivita ![i, j, k, l] * X.1 k.castSucc l.castSucc := by rfl
/-- Canonical `ℝ`-linear decomposition `SL5Bivector ≃ₗ[ℝ] (Fin 4 → ℝ) × TwoForm4`. -/
def sl5BivectorEquivTwoForm4 : SL5Bivector ≃ₗ[ℝ] (Fin 4 → ℝ) × TwoForm4 :=
  sl5BivectorEquiv.trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ (Fin 4 → ℝ)) twoForm4EquivSkewSymmMatrix4.symm)
/-! ### 2. Extended-space coordinate derivatives, generalized Lie derivative, and Courant bracket -/
/-- Ten-dimensional `SL(5)` extended coordinate space `ℝ^{10}` indexed by `AntisymmPair 5`. -/
abbrev SL5ExtSpace : Type := AntisymmPair 5 → ℝ
private def sl5Dir (a b : Fin 5) : SL5ExtSpace :=
  if h : a < b then Pi.single ⟨(a, b), h⟩ 1 else if h' : b < a then -Pi.single ⟨(b, a), h'⟩ 1 else 0
private lemma sl5Dir_swap (a b : Fin 5) : sl5Dir b a = -sl5Dir a b := by
  simp only [sl5Dir]; rcases lt_trichotomy a b with h | rfl | h <;> simp [*, asymm]
/-- Antisymmetric extended-space partial derivative `∂_{ab} f(x)` along coordinate `y_{ab}`. -/
def sl5Partial (a b : Fin 5) (f : SL5ExtSpace → ℝ) (x : SL5ExtSpace) : ℝ :=
  if h : a < b then fderiv ℝ f x (Pi.single ⟨(a, b), h⟩ 1)
  else if h' : b < a then -fderiv ℝ f x (Pi.single ⟨(b, a), h'⟩ 1) else 0
/-- Definitional formula for `sl5Partial`. -/
theorem sl5Partial_def (a b : Fin 5) (f : SL5ExtSpace → ℝ) (x : SL5ExtSpace) :
    sl5Partial a b f x = if h : a < b then fderiv ℝ f x (Pi.single ⟨(a, b), h⟩ 1)
      else if h' : b < a then -fderiv ℝ f x (Pi.single ⟨(b, a), h'⟩ 1) else 0 := by rfl
private lemma sl5Partial_dir (a b : Fin 5) (f : SL5ExtSpace → ℝ) (x : SL5ExtSpace) :
    sl5Partial a b f x = fderiv ℝ f x (sl5Dir a b) := by
  simp only [sl5Partial, sl5Dir]; rcases lt_trichotomy a b with h | rfl | h <;> simp [*, asymm]
/-- Diagonal vanishing `∂_{aa} f = 0` of `sl5Partial`. -/
@[simp, grind =] theorem sl5Partial_self (a : Fin 5) (f : SL5ExtSpace → ℝ) (x : SL5ExtSpace) :
    sl5Partial a a f x = 0 := by simp [sl5Partial]
/-- Antisymmetry `∂_{ba} f = -∂_{ab} f` of `sl5Partial`. -/
theorem sl5Partial_swap (a b : Fin 5) (f : SL5ExtSpace → ℝ) (x : SL5ExtSpace) :
    sl5Partial b a f x = -sl5Partial a b f x := by
  rw [sl5Partial_dir, sl5Partial_dir, sl5Dir_swap, map_neg]
private lemma sl5Partial_const (a b : Fin 5) (c : ℝ) (x : SL5ExtSpace) :
    sl5Partial a b (fun _ ↦ c) x = 0 := by simp [sl5Partial_dir]
/-- Additivity of `sl5Partial` on differentiable functions. -/
theorem sl5Partial_add (a b : Fin 5) {f g : SL5ExtSpace → ℝ} {x : SL5ExtSpace}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    sl5Partial a b (fun y ↦ f y + g y) x = sl5Partial a b f x + sl5Partial a b g x := by
  simp only [sl5Partial_dir]; change fderiv ℝ (f + g) x (sl5Dir a b) = _
  rw [fderiv_add hf hg, _root_.add_apply]
private lemma sl5Partial_sub (a b : Fin 5) {f g : SL5ExtSpace → ℝ} {x : SL5ExtSpace}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    sl5Partial a b (fun y ↦ f y - g y) x = sl5Partial a b f x - sl5Partial a b g x := by
  simp only [sl5Partial_dir]; change fderiv ℝ (f - g) x (sl5Dir a b) = _
  rw [fderiv_sub hf hg, _root_.sub_apply]
private lemma sl5Partial_neg (a b : Fin 5) (f : SL5ExtSpace → ℝ) (x : SL5ExtSpace) :
    sl5Partial a b (fun y ↦ -f y) x = -sl5Partial a b f x := by
  simp only [sl5Partial_dir]; change fderiv ℝ (-f) x (sl5Dir a b) = _
  rw [fderiv_neg, _root_.neg_apply]
/-- Scalar homogeneity of `sl5Partial` on differentiable functions. -/
theorem sl5Partial_smul (a b : Fin 5) (c : ℝ) {f : SL5ExtSpace → ℝ} {x : SL5ExtSpace}
    (hf : DifferentiableAt ℝ f x) :
    sl5Partial a b (fun y ↦ c * f y) x = c * sl5Partial a b f x := by
  simp only [sl5Partial_dir]; change fderiv ℝ (c • f) x (sl5Dir a b) = _
  rw [fderiv_const_smul hf, _root_.smul_apply, smul_eq_mul]
/-- Leibniz product rule for `sl5Partial`. -/
theorem sl5Partial_mul (a b : Fin 5) {f g : SL5ExtSpace → ℝ} {x : SL5ExtSpace}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) : sl5Partial a b (fun y ↦ f y * g y)
      x = sl5Partial a b f x * g x + f x * sl5Partial a b g x := by
  simp only [sl5Partial_dir]; change fderiv ℝ (f * g) x (sl5Dir a b) = _
  rw [fderiv_mul hf hg, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
    smul_eq_mul]; ring
private lemma sl5Partial_finset_sum {ι : Type*} (s : Finset ι) (a b : Fin 5)
    {f : ι → SL5ExtSpace → ℝ} {x : SL5ExtSpace} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    sl5Partial a b (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, sl5Partial a b (f i) x := by
  simp only [sl5Partial_dir]; rw [fderiv_fun_sum hf, sum_apply]
private lemma diff_sl5Partial (a b : Fin 5) {f : SL5ExtSpace → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (sl5Partial a b f) := by
  rw [show sl5Partial a b f = (ContinuousLinearMap.apply ℝ ℝ (sl5Dir a b)) ∘ fderiv ℝ f from
    funext (sl5Partial_dir a b f)]
  exact ((ContinuousLinearMap.apply ℝ ℝ (sl5Dir a b)).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
/-- Symmetry of second extended-space partial derivatives `∂_{ab} ∂_{cd} f = ∂_{cd} ∂_{ab} f`. -/
theorem sl5Partial_comm (a b c d : Fin 5) {f : SL5ExtSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (x : SL5ExtSpace) :
    sl5Partial a b (sl5Partial c d f) x = sl5Partial c d (sl5Partial a b f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have happ (u w : SL5ExtSpace) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y u) x w = fderiv ℝ (fderiv ℝ f) x w u := by
    let L := ContinuousLinearMap.apply ℝ ℝ u; change fderiv ℝ (L ∘ fderiv ℝ f) x w = _
    rw [fderiv_comp x L.differentiableAt hd, L.fderiv, ContinuousLinearMap.comp_apply]; rfl
  simp_rw [sl5Partial_dir, show ∀ p q, sl5Partial p q f = fun y ↦ fderiv ℝ f y (sl5Dir p q) from
    fun p q ↦ funext (sl5Partial_dir p q f), happ]
  exact ((hf.contDiffAt).isSymmSndFDerivAt (by simp)).eq (sl5Dir a b) (sl5Dir c d)
/-- `SL(5)` generalized Lie derivative `L̂_X V` on `5 × 5` bivector fields over `SL5ExtSpace`. -/
def sl5GenLieDeriv (X V : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ) (x : SL5ExtSpace) :
    Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun a b ↦
  (2⁻¹ : ℝ) * (∑ c : Fin 5, ∑ d : Fin 5, X x c d * sl5Partial c d (fun y ↦ V y a b) x) -
    (∑ c : Fin 5, ∑ d : Fin 5, V x c b * sl5Partial c d (fun y ↦ X y a d) x) -
    (∑ c : Fin 5, ∑ d : Fin 5, V x a c * sl5Partial c d (fun y ↦ X y b d) x) +
    (2⁻¹ : ℝ) * (∑ c : Fin 5, ∑ d : Fin 5, sl5Partial c d (fun y ↦ X y c d) x) * V x a b
/-- Component formula for `sl5GenLieDeriv`. -/
@[simp, grind =] theorem sl5GenLieDeriv_apply (X V : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ)
    (x : SL5ExtSpace) (a b : Fin 5) : sl5GenLieDeriv X V x a b =
      (2⁻¹ : ℝ) * (∑ c : Fin 5, ∑ d : Fin 5, X x c d * sl5Partial c d (fun y ↦ V y a b) x) -
        (∑ c : Fin 5, ∑ d : Fin 5, V x c b * sl5Partial c d (fun y ↦ X y a d) x) -
        (∑ c : Fin 5, ∑ d : Fin 5, V x a c * sl5Partial c d (fun y ↦ X y b d) x) +
        (2⁻¹ : ℝ) * (∑ c : Fin 5, ∑ d : Fin 5, sl5Partial c d (fun y ↦ X y c d) x) * V x a b :=
  by rfl
/-- `SL(5)` Courant bracket `[X, Y]_C = (1 / 2) (L̂_X Y - L̂_Y X)` on bivector fields. -/
def sl5CourantBracket (X Y : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ) (x : SL5ExtSpace) :
    Matrix (Fin 5) (Fin 5) ℝ := (2⁻¹ : ℝ) • (sl5GenLieDeriv X Y x - sl5GenLieDeriv Y X x)
/-- Component formula for `sl5CourantBracket`. -/
@[simp, grind =] theorem sl5CourantBracket_apply (X Y : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ)
    (x : SL5ExtSpace) (a b : Fin 5) : sl5CourantBracket X Y x a b =
      (2⁻¹ : ℝ) * (sl5GenLieDeriv X Y x a b - sl5GenLieDeriv Y X x a b) := by
  simp [sl5CourantBracket]
/-- Skew-symmetry `[Y, X]_C = -[X, Y]_C` of `sl5CourantBracket`. -/
theorem sl5CourantBracket_swap (X Y : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ) (x : SL5ExtSpace) :
    sl5CourantBracket Y X x = -sl5CourantBracket X Y x := by
  ext a b; simp only [sl5CourantBracket_apply, Matrix.neg_apply]; ring
/-- `sl5GenLieDeriv` preserves skew-symmetry of `5 × 5` bivector fields. -/
theorem sl5GenLieDeriv_transpose_eq_neg {V : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ}
    (X : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ) (hV : ∀ y, (V y)ᵀ = -V y) (x : SL5ExtSpace) :
    (sl5GenLieDeriv X V x)ᵀ = -sl5GenLieDeriv X V x := by
  ext a b; simp only [Matrix.transpose_apply, Matrix.neg_apply, sl5GenLieDeriv_apply]
  have hp c d : sl5Partial c d (fun y ↦ V y b a) x = -sl5Partial c d (fun y ↦ V y a b) x := by
    rw [show (fun y ↦ V y b a) = fun y ↦ -V y a b from funext fun y ↦ skew_swap (hV y) a b,
      sl5Partial_neg]
  simp_rw [hp, skew_swap (hV x) a b, skew_swap (hV x) _ a, skew_swap (hV x) _ b, mul_neg,
    neg_mul, sum_neg_distrib]; ring
/-- `sl5CourantBracket` preserves skew-symmetry of `5 × 5` bivector fields. -/
theorem sl5CourantBracket_transpose_eq_neg {X Y : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ}
    (hX : ∀ y, (X y)ᵀ = -X y) (hY : ∀ y, (Y y)ᵀ = -Y y) (x : SL5ExtSpace) :
    (sl5CourantBracket X Y x)ᵀ = -sl5CourantBracket X Y x := by
  ext a b; simp only [Matrix.transpose_apply, Matrix.neg_apply, sl5CourantBracket_apply,
    skew_swap (sl5GenLieDeriv_transpose_eq_neg X hY x) a b,
    skew_swap (sl5GenLieDeriv_transpose_eq_neg Y hX x) a b]; ring
/-! ### 3. Strong-section reduction to `TM ⊕ Λ² T*M` -/
/-- Projection from `SL5ExtSpace` onto the `4`-dimensional geometric coordinates `x^i = y_{i,4}`. -/
def geomProj4 (x : SL5ExtSpace) (i : Fin 4) : ℝ := x ⟨(i.castSucc, 4), Fin.castSucc_lt_last i⟩
/-- Geometric pullback lifting a field on `ℝ⁴` to `SL5ExtSpace` along `geomProj4`. -/
def geomLift4 {α : Type*} (f : (Fin 4 → ℝ) → α) (x : SL5ExtSpace) : α := f (geomProj4 x)
/-- Evaluation formula for `geomLift4`. -/
@[simp, grind =] theorem geomLift4_apply {α : Type*} (f : (Fin 4 → ℝ) → α) (x : SL5ExtSpace) :
    geomLift4 f x = f (geomProj4 x) := by rfl
/-- Standard coordinate partial derivative `∂_k f(u)` on `ℝ⁴`. -/
def coordPartial4 (k : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (u : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ f u (Pi.single k 1)
/-- Evaluation formula for `coordPartial4`. -/
@[simp, grind =] theorem coordPartial4_apply (k : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (u : Fin 4 → ℝ) :
    coordPartial4 k f u = fderiv ℝ f u (Pi.single k 1) := by rfl
private def geomProj4CLM : SL5ExtSpace →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj ⟨(i.castSucc, 4), Fin.castSucc_lt_last i⟩
private lemma sl5Partial_comp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : SL5ExtSpace →L[ℝ] E) (a b : Fin 5) {f : E → ℝ} {x : SL5ExtSpace}
    (hf : DifferentiableAt ℝ f (L x)) :
    sl5Partial a b (f ∘ L) x = fderiv ℝ f (L x) (L (sl5Dir a b)) := by
  rw [sl5Partial_dir, fderiv_comp x hf L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply]
private lemma sl5Partial_lift_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : SL5ExtSpace →L[ℝ] E) {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c d : Fin 5) :
    ∃ g : E → ℝ, Differentiable ℝ g ∧ sl5Partial c d (f ∘ L) = g ∘ L :=
  ⟨fun u ↦ fderiv ℝ f u (L (sl5Dir c d)),
    ((ContinuousLinearMap.apply ℝ ℝ (L (sl5Dir c d))).contDiff.comp
      (hf.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero,
    funext fun y ↦ sl5Partial_comp_clm L c d (hf.differentiable two_ne_zero _)⟩
private lemma geomProj4CLM_internal (i j : Fin 4) :
    geomProj4CLM (sl5Dir i.castSucc j.castSucc) = 0 := by
  ext k; simp only [geomProj4CLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    Pi.zero_apply, sl5Dir, Fin.castSucc_lt_castSucc_iff]
  have hne (u v : Fin 4) huv : (⟨(k.castSucc, 4), Fin.castSucc_lt_last k⟩ : AntisymmPair 5) ≠
      ⟨(u.castSucc, v.castSucc), huv⟩ :=
    fun h ↦ (Fin.castSucc_lt_last v).ne (congr_arg (fun p : AntisymmPair 5 ↦ p.1.2) h).symm
  rcases lt_trichotomy i j with hij | rfl | hji <;> simp [*, asymm]
/-- Strong section constraint `∂_{ij} (geomLift4 f) = 0` on lifted differentiable fields. -/
theorem sl5Partial_geomLift4_internal (i j : Fin 4) {f : (Fin 4 → ℝ) → ℝ} {x : SL5ExtSpace}
    (hf : DifferentiableAt ℝ f (geomProj4 x)) :
    sl5Partial i.castSucc j.castSucc (geomLift4 f) x = 0 := by
  change sl5Partial i.castSucc j.castSucc (f ∘ geomProj4CLM) x = 0
  rw [sl5Partial_comp_clm geomProj4CLM _ _ hf, geomProj4CLM_internal, map_zero]
/-- Geometric coordinate derivative `∂_{i, 4} (geomLift4 f) = ∂_i f` on lifted fields. -/
theorem sl5Partial_geomLift4_geom (i : Fin 4) {f : (Fin 4 → ℝ) → ℝ} {x : SL5ExtSpace}
    (hf : DifferentiableAt ℝ f (geomProj4 x)) :
    sl5Partial i.castSucc 4 (geomLift4 f) x = coordPartial4 i f (geomProj4 x) := by
  have hg : geomProj4CLM (sl5Dir i.castSucc 4) = Pi.single i 1 := by
    ext k; simp only [geomProj4CLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      sl5Dir]; split_ifs with h
    · simp [Pi.single_apply, Fin.castSucc_inj]
    · exact absurd (Fin.castSucc_lt_last i) h
    · exact absurd (Fin.castSucc_lt_last i) h
  change sl5Partial i.castSucc 4 (f ∘ geomProj4CLM) x = _
  rw [sl5Partial_comp_clm geomProj4CLM _ _ hf, hg]; rfl
/-- Coordinate Lie bracket `[x, v]^i = ∑_k (x^k ∂_k v^i - v^k ∂_k x^i)` of vector fields on `ℝ⁴`. -/
def lieBracketVec4 (x v : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (u : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  ∑ k : Fin 4,
    (x u k * coordPartial4 k (fun z ↦ v z i) u - v u k * coordPartial4 k (fun z ↦ x z i) u)
/-- Component formula for `lieBracketVec4`. -/
@[simp, grind =] theorem lieBracketVec4_apply (x v : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (u : Fin 4 → ℝ) (i : Fin 4) : lieBracketVec4 x v u i = ∑ k : Fin 4,
      (x u k * coordPartial4 k (fun z ↦ v z i) u - v u k * coordPartial4 k (fun z ↦ x z i) u) :=
  by rfl
/-- Coordinate Lie derivative `L_x μ` of a `2`-form matrix field on `ℝ⁴`. -/
def lieDerivTwoForm4 (x : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (μ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun m n ↦ ∑ k : Fin 4, (x u k * coordPartial4 k (fun z ↦ μ z m n) u +
    coordPartial4 m (fun z ↦ x z k) u * μ u k n + coordPartial4 n (fun z ↦ x z k) u * μ u m k)
/-- Component formula for `lieDerivTwoForm4`. -/
@[simp, grind =] theorem lieDerivTwoForm4_apply (x : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (μ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) (m n : Fin 4) :
    lieDerivTwoForm4 x μ u m n = ∑ k : Fin 4, (x u k * coordPartial4 k (fun z ↦ μ z m n) u +
      coordPartial4 m (fun z ↦ x z k) u * μ u k n + coordPartial4 n (fun z ↦ x z k) u * μ u m k) :=
  by rfl
/-- Interior product `ι_v dλ` of a vector field `v` with the exterior derivative of `λ` on `ℝ⁴`. -/
def interiorExtDerivTwoForm4 (v : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun m n ↦ ∑ k : Fin 4, v u k * (coordPartial4 k (fun z ↦ lam z m n) u +
    coordPartial4 m (fun z ↦ lam z n k) u + coordPartial4 n (fun z ↦ lam z k m) u)
/-- Component formula for `interiorExtDerivTwoForm4`. -/
@[simp, grind =] theorem interiorExtDerivTwoForm4_apply (v : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (lam : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) (m n : Fin 4) :
    interiorExtDerivTwoForm4 v lam u m n = ∑ k : Fin 4, v u k *
      (coordPartial4 k (fun z ↦ lam z m n) u + coordPartial4 m (fun z ↦ lam z n k) u +
        coordPartial4 n (fun z ↦ lam z k m) u) := by rfl
private lemma sl5Partial_geomLift4_pack {w : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hw : ∀ i, Differentiable ℝ (fun z ↦ w z i))
    (hA : ∀ p q, Differentiable ℝ (fun z ↦ A z p q)) (y : SL5ExtSpace) (a b : Fin 5) :
    (∀ i j : Fin 4, sl5Partial i.castSucc j.castSucc
        (fun z ↦ geomLift4 (fun s ↦ sl5PackMatrix (w s) (A s)) z a b) y = 0) ∧
      ∀ k : Fin 4, sl5Partial k.castSucc 4
        (fun z ↦ geomLift4 (fun s ↦ sl5PackMatrix (w s) (A s)) z a b) y =
        sl5PackMatrix (fun i ↦ coordPartial4 k (fun z ↦ w z i) (geomProj4 y))
          (Matrix.of fun p q ↦ coordPartial4 k (fun z ↦ A z p q) (geomProj4 y)) a b := by
  set u := geomProj4 y; let P z := geomLift4 (fun s ↦ sl5PackMatrix (w s) (A s)) z
  refine Fin.lastCases ?_ (fun r ↦ ?_) a <;> refine Fin.lastCases ?_ (fun s ↦ ?_) b
  · have hf : (fun z ↦ P z (Fin.last 4) (Fin.last 4)) = fun _ ↦ 0 := by ext z; simp [P, ← f4]
    exact ⟨fun _ _ ↦ by rw [hf, sl5Partial_const], fun _ ↦ by
      rw [hf, sl5Partial_const, ← f4, sl5PackMatrix_last_last]⟩
  · have hf : (fun z ↦ P z (Fin.last 4) s.castSucc) = fun z ↦ -geomLift4 (fun z ↦ w z s) z := by
      ext z; simp [P, ← f4]
    exact ⟨fun i j ↦ by
      rw [hf, sl5Partial_neg, sl5Partial_geomLift4_internal i j (hw s u), neg_zero],
      fun k ↦ by rw [hf, sl5Partial_neg, sl5Partial_geomLift4_geom k (hw s u), ← f4,
        sl5PackMatrix_last_castSucc]⟩
  · have hf : (fun z ↦ P z r.castSucc (Fin.last 4)) = geomLift4 (fun z ↦ w z r) := by
      ext z; simp [P, ← f4]
    exact ⟨fun i j ↦ by rw [hf, sl5Partial_geomLift4_internal i j (hw r u)], fun k ↦ by
      rw [hf, sl5Partial_geomLift4_geom k (hw r u), ← f4, sl5PackMatrix_castSucc_last]⟩
  · have hd2 p : DifferentiableAt ℝ (fun x ↦ ∑ q, leviCivita ![r, s, p, q] * A x p q) u :=
      DifferentiableAt.fun_sum fun q _ ↦ (hA p q u).const_mul _
    have hd : DifferentiableAt ℝ (fun z ↦ hodgeDual4 (A z) r s) u :=
      (DifferentiableAt.fun_sum fun p _ ↦ hd2 p).const_mul _
    have hp (k : Fin 4) : coordPartial4 k (fun z ↦ hodgeDual4 (A z) r s) u =
        hodgeDual4 (Matrix.of fun p q ↦ coordPartial4 k (fun z ↦ A z p q) u) r s := by
      simp only [coordPartial4_apply, hodgeDual4_apply, Matrix.of_apply]
      rw [fderiv_const_mul (DifferentiableAt.fun_sum fun p _ ↦ hd2 p), _root_.smul_apply,
        smul_eq_mul, fderiv_fun_sum fun p _ ↦ hd2 p, _root_.sum_apply]
      congr 1; refine sum_congr rfl fun p _ ↦ ?_
      rw [fderiv_fun_sum fun q _ ↦ (hA p q u).const_mul _, _root_.sum_apply]
      exact sum_congr rfl fun q _ ↦ by
        rw [fderiv_const_mul (hA p q u), _root_.smul_apply, smul_eq_mul]
    have hf : (fun z ↦ P z r.castSucc s.castSucc) = geomLift4 (fun z ↦ hodgeDual4 (A z) r s) := by
      ext z; simp [P]
    exact ⟨fun i j ↦ by rw [hf, sl5Partial_geomLift4_internal i j hd], fun k ↦ by
      rw [hf, sl5Partial_geomLift4_geom k hd, hp k, sl5PackMatrix_castSucc_castSucc]⟩
/-- Strong-section reduction of `sl5GenLieDeriv` to `([x, v], L_x mu - ι_v d lam)`. -/
theorem sl5GenLieDeriv_geomLift4_eq {x_vec v_vec : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {lam mu : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hx : ∀ i, Differentiable ℝ (fun u ↦ x_vec u i))
    (hv : ∀ i, Differentiable ℝ (fun u ↦ v_vec u i))
    (hlam_diff : ∀ i j, Differentiable ℝ (fun u ↦ lam u i j))
    (hmu_diff : ∀ i j, Differentiable ℝ (fun u ↦ mu u i j))
    (hlam_skew : ∀ u, (lam u)ᵀ = -lam u) (hmu_skew : ∀ u, (mu u)ᵀ = -mu u) (y : SL5ExtSpace) :
    let X := geomLift4 fun u ↦ sl5PackMatrix (x_vec u) (lam u)
    let V := geomLift4 fun u ↦ sl5PackMatrix (v_vec u) (mu u)
    have hV_skew : ∀ z, (V z)ᵀ = -V z := fun z ↦ by
      simpa [V] using sl5PackMatrix_transpose (v_vec (geomProj4 z)) (mu (geomProj4 z))
    (sl5BivectorEquiv ⟨sl5GenLieDeriv X V y,
        mem_skewSymmMatrix_iff.mpr (sl5GenLieDeriv_transpose_eq_neg X hV_skew y)⟩).1 =
        lieBracketVec4 x_vec v_vec (geomProj4 y) ∧
      (sl5BivectorEquiv ⟨sl5GenLieDeriv X V y,
          mem_skewSymmMatrix_iff.mpr (sl5GenLieDeriv_transpose_eq_neg X hV_skew y)⟩).2.1 =
        lieDerivTwoForm4 x_vec mu (geomProj4 y) -
          interiorExtDerivTwoForm4 v_vec lam (geomProj4 y) := by
  intro X V hV_skew; set u := geomProj4 y
  let dx k i := coordPartial4 k (fun z ↦ x_vec z i) u
  let dv k i := coordPartial4 k (fun z ↦ v_vec z i) u
  let dlam k := Matrix.of fun p q ↦ coordPartial4 k (fun z ↦ lam z p q) u
  let dmu k := Matrix.of fun p q ↦ coordPartial4 k (fun z ↦ mu z p q) u
  have hpX := sl5Partial_geomLift4_pack hx hlam_diff y
  have hpV := sl5Partial_geomLift4_pack hv hmu_diff y
  have hsum5 {f : Fin 5 → Fin 5 → ℝ} (hint : ∀ i j : Fin 4, f i.castSucc j.castSucc = 0)
      (hlast : f 4 4 = 0) : (∑ c : Fin 5, ∑ d : Fin 5, f c d) =
        ∑ k : Fin 4, (f k.castSucc 4 + f 4 k.castSucc) := by
    rw [Fin.sum_univ_castSucc, ← f4]; simp_rw [Fin.sum_univ_castSucc, ← f4, hint, sum_const_zero,
      zero_add, hlast, add_zero, sum_add_distrib]; ring
  have hdivX : (∑ c : Fin 5, ∑ d : Fin 5, sl5Partial c d (fun z ↦ X z c d) y) =
      2 * ∑ k : Fin 4, dx k k := by
    rw [hsum5 (fun i j ↦ (hpX i.castSucc j.castSucc).1 i j) (sl5Partial_self 4 _ y), mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hx4 : sl5Partial k.castSucc 4 (fun z ↦ X z 4 k.castSucc) y = -dx k k := by
      rw [show (fun z ↦ X z 4 k.castSucc) = fun z ↦ -X z k.castSucc 4 from funext fun z ↦ by
        simp [X], sl5Partial_neg, (hpX k.castSucc 4).2 k, sl5PackMatrix_castSucc_last]
    rw [sl5Partial_swap k.castSucc 4 _ y, (hpX k.castSucc 4).2 k, hx4,
      sl5PackMatrix_castSucc_last]; ring
  have hterm (a b : Fin 5) : sl5GenLieDeriv X V y a b =
      ∑ k : Fin 4, (x_vec u k * sl5PackMatrix (dv k) (dmu k) a b -
        (V y k.castSucc b * sl5PackMatrix (dx k) (dlam k) a 4 -
          V y 4 b * sl5PackMatrix (dx k) (dlam k) a k.castSucc) -
        (V y a k.castSucc * sl5PackMatrix (dx k) (dlam k) b 4 -
          V y a 4 * sl5PackMatrix (dx k) (dlam k) b k.castSucc) + dx k k * V y a b) := by
    rw [sl5GenLieDeriv_apply, hdivX, hsum5 (fun p q ↦ by rw [(hpV a b).1 p q, mul_zero]) (by simp),
      hsum5 (fun p q ↦ by rw [(hpX a _).1 p q, mul_zero]) (by simp),
      hsum5 (fun p q ↦ by rw [(hpX b _).1 p q, mul_zero]) (by simp)]
    have h1 : (2⁻¹ : ℝ) * ∑ k : Fin 4, (X y k.castSucc 4 * sl5Partial k.castSucc 4
          (fun z ↦ V z a b) y + X y 4 k.castSucc * sl5Partial 4 k.castSucc (fun z ↦ V z a b) y) =
        ∑ k : Fin 4, x_vec u k * sl5PackMatrix (dv k) (dmu k) a b := by
      rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
      rw [sl5Partial_swap k.castSucc 4 _ y, (hpV a b).2 k]
      simp only [X, geomLift4_apply, sl5PackMatrix_castSucc_last, sl5PackMatrix_last_castSucc]; ring
    have h23 (w4 : Fin 4 → ℝ) (wlast : ℝ) (s : Fin 5) :
        (∑ k : Fin 4, (w4 k * sl5Partial k.castSucc 4 (fun z ↦ X z s 4) y +
          wlast * sl5Partial 4 k.castSucc (fun z ↦ X z s k.castSucc) y)) =
        ∑ k : Fin 4, (w4 k * sl5PackMatrix (dx k) (dlam k) s 4 -
          wlast * sl5PackMatrix (dx k) (dlam k) s k.castSucc) := sum_congr rfl fun k _ ↦ by
      rw [(hpX s 4).2 k, sl5Partial_swap k.castSucc 4 _ y, (hpX s k.castSucc).2 k]; ring
    rw [h1, h23 (fun k ↦ V y k.castSucc b) (V y 4 b) a, h23 (fun k ↦ V y a k.castSucc) (V y a 4) b,
      ← mul_assoc, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_mul, sum_mul, ← sum_sub_distrib,
      ← sum_sub_distrib, ← sum_add_distrib]
  constructor
  · ext i; rw [sl5BivectorEquiv_fst_apply, Subtype.coe_mk, hterm i.castSucc 4, lieBracketVec4_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [V, u, dx, dv, geomLift4_apply, sl5PackMatrix_castSucc_last,
      sl5PackMatrix_last_castSucc, sl5PackMatrix_last_last]; ring
  · have hd_skew (A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (hA : ∀ z, (A z)ᵀ = -A z)
        (k : Fin 4) : (Matrix.of fun p q ↦ coordPartial4 k (fun z ↦ A z p q) u)ᵀ =
        -(Matrix.of fun p q ↦ coordPartial4 k (fun z ↦ A z p q) u) := by
      ext p q
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, coordPartial4_apply]
      rw [show (fun z ↦ A z q p) = -(fun z ↦ A z p q) from funext fun z ↦ skew_swap (hA z) p q,
        fderiv_neg, _root_.neg_apply]
    have hdmu_s (k : Fin 4) : (dmu k)ᵀ = -dmu k := hd_skew mu hmu_skew k
    have hdlam_s (k : Fin 4) : (dlam k)ᵀ = -dlam k := hd_skew lam hlam_skew k
    have hsub_s : (Matrix.of fun i j : Fin 4 ↦ sl5GenLieDeriv X V y i.castSucc j.castSucc)ᵀ =
        -(Matrix.of fun i j : Fin 4 ↦ sl5GenLieDeriv X V y i.castSucc j.castSucc) := by
      ext i j; exact skew_swap (sl5GenLieDeriv_transpose_eq_neg X hV_skew y) i.castSucc j.castSucc
    have hmu4 := skew_lower4 (hmu_skew u)
    have hdmu4 := fun k ↦ skew_lower4 (hdmu_s k); have hdlam4 := fun k ↦ skew_lower4 (hdlam_s k)
    simp only [dmu, dlam, Matrix.of_apply, coordPartial4_apply] at hdmu4 hdlam4
    ext m n
    change hodgeDual4 (Matrix.of fun i j ↦ sl5GenLieDeriv X V y i.castSucc j.castSucc) m n = _
    rw [hodgeDual4_entry hsub_s m n]
    simp only [Matrix.of_apply, Matrix.sub_apply, lieDerivTwoForm4_apply,
      interiorExtDerivTwoForm4_apply, hterm, V, geomLift4_apply, sl5PackMatrix_castSucc_castSucc,
      sl5PackMatrix_last_castSucc, sl5PackMatrix_castSucc_last, show geomProj4 y = u from rfl,
      Fin.sum_univ_four, hodgeDual4_entry (hmu_skew u), hodgeDual4_entry (hdmu_s _),
      hodgeDual4_entry (hdlam_s _)]
    fin_cases m <;> fin_cases n <;> simp [-hodgeDual4_apply, hmu4, hdmu4 0, hdmu4 1, hdmu4 2,
      hdmu4 3, hdlam4 0, hdlam4 1, hdlam4 2, hdlam4 3, dx, dmu, dlam] <;> ring
/-- **Strong-Section Reduction of the `SL(5)` Courant Bracket** to `TM ⊕ Λ² T*M`. -/
theorem sl5CourantBracket_geomLift4_eq {x_vec v_vec : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {lam mu : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hx : ∀ i, Differentiable ℝ (fun u ↦ x_vec u i))
    (hv : ∀ i, Differentiable ℝ (fun u ↦ v_vec u i))
    (hlam_diff : ∀ i j, Differentiable ℝ (fun u ↦ lam u i j))
    (hmu_diff : ∀ i j, Differentiable ℝ (fun u ↦ mu u i j))
    (hlam_skew : ∀ u, (lam u)ᵀ = -lam u) (hmu_skew : ∀ u, (mu u)ᵀ = -mu u) (y : SL5ExtSpace) :
    let X := geomLift4 fun u ↦ sl5PackMatrix (x_vec u) (lam u)
    let V := geomLift4 fun u ↦ sl5PackMatrix (v_vec u) (mu u)
    have hX_skew : ∀ z, (X z)ᵀ = -X z := fun z ↦ by
      simpa [X] using sl5PackMatrix_transpose (x_vec (geomProj4 z)) (lam (geomProj4 z))
    have hV_skew : ∀ z, (V z)ᵀ = -V z := fun z ↦ by
      simpa [V] using sl5PackMatrix_transpose (v_vec (geomProj4 z)) (mu (geomProj4 z))
    (sl5BivectorEquiv ⟨sl5CourantBracket X V y,
        mem_skewSymmMatrix_iff.mpr (sl5CourantBracket_transpose_eq_neg hX_skew hV_skew y)⟩).1 =
      lieBracketVec4 x_vec v_vec (geomProj4 y) ∧
    (sl5BivectorEquiv ⟨sl5CourantBracket X V y,
        mem_skewSymmMatrix_iff.mpr (sl5CourantBracket_transpose_eq_neg hX_skew hV_skew y)⟩).2.1 =
      (2⁻¹ : ℝ) • ((lieDerivTwoForm4 x_vec mu (geomProj4 y) -
          interiorExtDerivTwoForm4 v_vec lam (geomProj4 y)) -
        (lieDerivTwoForm4 v_vec lam (geomProj4 y) -
          interiorExtDerivTwoForm4 x_vec mu (geomProj4 y))) := by
  intro X V hX_skew hV_skew
  have hXV := sl5GenLieDeriv_geomLift4_eq hx hv hlam_diff hmu_diff hlam_skew hmu_skew y
  have hVX := sl5GenLieDeriv_geomLift4_eq hv hx hmu_diff hlam_diff hmu_skew hlam_skew y
  dsimp only [X, V]; constructor
  · ext i; have h1 := congr_fun hXV.1 i; have h2 := congr_fun hVX.1 i
    simp only [sl5BivectorEquiv_fst_apply, sl5CourantBracket_apply, lieBracketVec4_apply] at h1 h2 ⊢
    rw [h1, h2, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
  · ext m n; have h1 := congr_fun (congr_fun hXV.2 m) n; have h2 := congr_fun (congr_fun hVX.2 m) n
    simp only [sl5BivectorEquiv_snd_apply, sl5CourantBracket_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul] at h1 h2 ⊢
    rw [← h1, ← h2]; simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
/-! ### 4. Original `SL(5)` section condition, dual solutions, and Courant algebra closure -/
/-- Bilinear `SL(5)` section condition `∑_{a,b,c,d} ε^{abcde} (∂_{ab} f) (∂_{cd} g) = 0`. -/
def IsSL5SectionBilinear (f g : SL5ExtSpace → ℝ) : Prop :=
  ∀ x (e : Fin 5), ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
    leviCivita ![a, b, c, d, e] * sl5Partial a b f x * sl5Partial c d g x = 0
/-- Second-order `SL(5)` section condition `∑_{a,b,c,d} ε^{abcde} ∂_{ab} ∂_{cd} f = 0`. -/
def IsSL5SectionSecondOrder (f : SL5ExtSpace → ℝ) : Prop :=
  ∀ x (e : Fin 5), ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
    leviCivita ![a, b, c, d, e] * sl5Partial a b (sl5Partial c d f) x = 0
/-- Four-index Plücker antisymmetrization `∂_{[ab} f ∂_{cd]} g` (unnormalized `6`-term sum). -/
def sl5FourAntisymmBilinear (f g : SL5ExtSpace → ℝ) (x : SL5ExtSpace) (a b c d : Fin 5) : ℝ :=
  sl5Partial a b f x * sl5Partial c d g x - sl5Partial a c f x * sl5Partial b d g x +
    sl5Partial a d f x * sl5Partial b c g x + sl5Partial b c f x * sl5Partial a d g x -
    sl5Partial b d f x * sl5Partial a c g x + sl5Partial c d f x * sl5Partial a b g x
/-- Four-index Plücker antisymmetrization `∂_{[ab} ∂_{cd]} f` (unnormalized `6`-term sum). -/
def sl5FourAntisymmSecondOrder (f : SL5ExtSpace → ℝ) (x : SL5ExtSpace) (a b c d : Fin 5) : ℝ :=
  sl5Partial a b (sl5Partial c d f) x - sl5Partial a c (sl5Partial b d f) x +
    sl5Partial a d (sl5Partial b c f) x + sl5Partial b c (sl5Partial a d f) x -
    sl5Partial b d (sl5Partial a c f) x + sl5Partial c d (sl5Partial a b f) x
private def fourAntisymmGen {ι : Type*} (H : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ :=
  H a b c d - H a c b d + H a d b c + H b c a d - H b d a c + H c d a b
private lemma leviCivita_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (idx : Fin d → Fin d) :
    leviCivita (σ ∘ idx) = (Equiv.Perm.sign σ : ℤ) * leviCivita idx := by
  simp only [leviCivita_def]
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r c ↦ (Pi.single (idx r) (1 : ℝ) : Fin d → ℝ) c
  let M' : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun r c ↦ (Pi.single ((σ ∘ idx) r) (1 : ℝ) : Fin d → ℝ) c
  change Matrix.det M' = (Equiv.Perm.sign σ : ℤ) * Matrix.det M
  have hsub : M' = M.submatrix id σ.symm := by
    ext r c; simp only [M', M, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Function.comp_apply]
    by_cases h : c = σ (idx r)
    · rw [h, σ.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' ↦ h (σ.symm_apply_eq.mp h')]
  rw [hsub, Matrix.det_permute', Equiv.Perm.sign_symm]
private lemma leviCivita5_sum_eq_zero_iff {H : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hH₁ : ∀ a b c d, H b a c d = -H a b c d) (hH₂ : ∀ a b c d, H a b d c = -H a b c d) :
    (∀ e : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      leviCivita ![a, b, c, d, e] * H a b c d = 0) ↔
    (∀ a b c d : Fin 5, fourAntisymmGen H a b c d = 0) := by
  have det_of (n : ℕ) (f : Fin n → Fin n → ℝ) :
      Matrix.detRowAlternating f = Matrix.det (Matrix.of f) := rfl
  have lc_last (i j k l : Fin 4) : leviCivita ![i.castSucc, j.castSucc, k.castSucc, l.castSucc, 4] =
      leviCivita ![i, j, k, l] := by
    rw [leviCivita_def, det_of, leviCivita_def, det_of]
    let M5 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun r ↦
      (Pi.single (![i.castSucc, j.castSucc, k.castSucc, l.castSucc, 4] r) (1 : ℝ) : Fin 5 → ℝ)
    let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun r ↦ (Pi.single (![i, j, k, l] r) (1 : ℝ) : Fin 4 → ℝ)
    rw [Matrix.det_succ_row M5 (Fin.last 4), sum_eq_single (Fin.last 4)]
    · have hs : M4 = M5.submatrix (Fin.succAbove (Fin.last 4)) (Fin.succAbove (Fin.last 4)) := by
        ext r c; simp only [M4, M5, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last]
        rw [show (![i.castSucc, j.castSucc, k.castSucc, l.castSucc, 4] : Fin 5 → Fin 5) r.castSucc =
          (![i, j, k, l] r).castSucc by fin_cases r <;> rfl]
        simp [Pi.single_apply, Fin.castSucc_inj]
      rw [show M5 (Fin.last 4) (Fin.last 4) = 1 from by simp [M5, ← f4],
        show (-1 : ℝ) ^ ((Fin.last 4 : ℕ) + (Fin.last 4 : ℕ)) = 1 by norm_num, ← hs, mul_one,
        one_mul]
    · intro c _ hc; have h4c : (4 : Fin 5) ≠ c := fun h ↦ hc (by ext; simp [← h])
      simp [M5, ← f4, Pi.single_eq_of_ne h4c.symm]
    · intro h; exact absurd (mem_univ _) h
  have hlast_eval (G : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) (hG₁ : ∀ a b c d, G b a c d = -G a b c d)
      (hG₂ : ∀ a b c d, G a b d c = -G a b c d) : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
        ∑ d : Fin 5, leviCivita ![a, b, c, d, 4] * G a b c d) = 4 * fourAntisymmGen G 0 1 2 3 := by
    have hz : (∀ b c d, leviCivita ![Fin.last 4, b, c, d, 4] = 0) ∧
        (∀ i : Fin 4, ∀ c d, leviCivita ![i.castSucc, Fin.last 4, c, d, 4] = 0) ∧
        (∀ i j : Fin 4, ∀ d, leviCivita ![i.castSucc, j.castSucc, Fin.last 4, d, 4] = 0) ∧
        (∀ i j k : Fin 4, leviCivita ![i.castSucc, j.castSucc, k.castSucc, Fin.last 4, 4] = 0) :=
      ⟨fun _ _ _ ↦ leviCivita_eq_zero_of_eq (by decide : (0 : Fin 5) ≠ 4) rfl,
       fun _ _ _ ↦ leviCivita_eq_zero_of_eq (by decide : (1 : Fin 5) ≠ 4) rfl,
       fun _ _ _ ↦ leviCivita_eq_zero_of_eq (by decide : (2 : Fin 5) ≠ 4) rfl,
       fun _ _ _ ↦ leviCivita_eq_zero_of_eq (by decide : (3 : Fin 5) ≠ 4) rfl⟩
    have hred : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        leviCivita ![a, b, c, d, 4] * G a b c d) = ∑ i : Fin 4, ∑ j : Fin 4, 2 * hodgeDual4
          (Matrix.of fun k l : Fin 4 ↦ G i.castSucc j.castSucc k.castSucc l.castSucc) i j := by
      rw [Fin.sum_univ_castSucc]; simp only [hz.1, zero_mul, sum_const_zero, add_zero]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_castSucc]; simp only [hz.2.1, zero_mul, sum_const_zero, add_zero]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_castSucc]; simp only [hz.2.2.1, zero_mul, sum_const_zero, add_zero]
      rw [hodgeDual4_apply, ← mul_assoc, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_mul]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_castSucc, hz.2.2.2 i j k, zero_mul, add_zero]
      exact sum_congr rfl fun l _ ↦ by rw [lc_last, Matrix.of_apply]
    have hGs (i j : Fin 4) : (Matrix.of fun k l : Fin 4 ↦
        G i.castSucc j.castSucc k.castSucc l.castSucc)ᵀ =
        -(Matrix.of fun k l : Fin 4 ↦ G i.castSucc j.castSucc k.castSucc l.castSucc) := by
      ext k l; simp [hG₂ _ _ k.castSucc l.castSucc]
    rw [hred]; simp_rw [fun i j : Fin 4 ↦ hodgeDual4_entry (hGs i j) i j, Fin.sum_univ_four]
    simp [fourAntisymmGen, hG₁ 1 0 2 3, hG₁ 2 0 1 3, hG₁ 3 0 1 2, hG₁ 2 1 0 3, hG₁ 3 1 0 2,
      hG₁ 3 2 0 1]; ring
  have hperm_eval (σ : Equiv.Perm (Fin 5)) : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      leviCivita ![a, b, c, d, σ 4] * H a b c d) =
      (Equiv.Perm.sign σ : ℤ) * (4 * fourAntisymmGen H (σ 0) (σ 1) (σ 2) (σ 3)) := by
    conv_lhs =>
      rw [← Equiv.sum_comp σ]; arg 2; ext a; rw [← Equiv.sum_comp σ]; arg 2; ext b
      rw [← Equiv.sum_comp σ]; arg 2; ext c; rw [← Equiv.sum_comp σ]
    have hcomp a b c d : (![σ a, σ b, σ c, σ d, σ 4] : Fin 5 → Fin 5) = σ ∘ ![a, b, c, d, 4] := by
      ext r; fin_cases r <;> rfl
    simp_rw [hcomp, leviCivita_comp_perm σ, mul_assoc,
      ← mul_sum (univ : Finset (Fin 5)) _ (((Equiv.Perm.sign σ : ℤ) : ℝ))]
    rw [hlast_eval (fun a b c d ↦ H (σ a) (σ b) (σ c) (σ d))
      (fun _ _ _ _ ↦ hH₁ _ _ _ _) (fun _ _ _ _ ↦ hH₂ _ _ _ _)]; rfl
  constructor
  · intro hS a b c d
    have hs01 p q r s : fourAntisymmGen H q p r s = -fourAntisymmGen H p q r s := by
      simp only [fourAntisymmGen, hH₁ q p, hH₂ _ _ q p]; ring
    have hs12 p q r s : fourAntisymmGen H p r q s = -fourAntisymmGen H p q r s := by
      simp only [fourAntisymmGen, hH₁ r q, hH₂ _ _ r q]; ring
    have hs23 p q r s : fourAntisymmGen H p q s r = -fourAntisymmGen H p q r s := by
      simp only [fourAntisymmGen, hH₁ s r, hH₂ _ _ s r]; ring
    by_cases hab : a = b; · subst hab; linarith [hs01 a a c d]
    by_cases hac : a = c; · subst hac; linarith [hs12 a a b d, hs01 a a b d]
    by_cases had : a = d; · subst had; linarith [hs23 a b c a, hs12 a b a c, hs01 a a b c]
    by_cases hbc : b = c; · subst hbc; linarith [hs12 a b b d]
    by_cases hbd : b = d; · subst hbd; linarith [hs23 a b c b, hs12 a b b c]
    by_cases hcd : c = d; · subst hcd; linarith [hs23 a b c c]
    obtain ⟨e, he⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a, b, c, d} : Finset (Fin 5)).card < (univ : Finset (Fin 5)).card by
        have := card_insert_le a {b, c, d}; have := card_insert_le b {c, d}
        have := card_insert_le c {d}; simp only [card_singleton, card_univ, Fintype.card_fin] at *
        omega)
    simp only [mem_univ, mem_insert, mem_singleton, not_or, true_and] at he
    obtain ⟨hea, heb, hec, hed⟩ := he
    have hinj : Function.Injective (![a, b, c, d, e] : Fin 5 → Fin 5) := fun r s hrs ↦ by
      fin_cases r <;> fin_cases s <;> simp at hrs <;>
        first | rfl | exact absurd hrs.symm (by assumption) | contradiction
    let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![a, b, c, d, e]
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
    have hne : ((Equiv.Perm.sign σ : ℤ) : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have h4z := (mul_eq_zero.mp ((hperm_eval σ).symm.trans (hS (σ 4)))).resolve_left hne
    change 4 * fourAntisymmGen H a b c d = 0 at h4z; linarith
  · intro hΦ e; let σ : Equiv.Perm (Fin 5) := Equiv.swap e 4
    rw [← show σ 4 = e from Equiv.swap_apply_right e 4, hperm_eval σ, hΦ, mul_zero, mul_zero]
/-- Equivalence between `IsSL5SectionBilinear f g` and `∂_{[ab} f ∂_{cd]} g = 0`. -/
theorem isSL5SectionBilinear_iff_fourAntisymm (f g : SL5ExtSpace → ℝ) : IsSL5SectionBilinear f g ↔
    ∀ x (a b c d : Fin 5), sl5FourAntisymmBilinear f g x a b c d = 0 := by
  simp only [IsSL5SectionBilinear, sl5FourAntisymmBilinear, mul_assoc]
  exact forall_congr' fun x ↦ leviCivita5_sum_eq_zero_iff
    (fun a b _ _ ↦ by rw [sl5Partial_swap b a]; ring)
    (fun _ _ c d ↦ by rw [sl5Partial_swap d c]; ring)
/-- Equivalence between `IsSL5SectionSecondOrder f` and `∂_{[ab} ∂_{cd]} f = 0`. -/
theorem isSL5SectionSecondOrder_iff_fourAntisymm (f : SL5ExtSpace → ℝ) :
    IsSL5SectionSecondOrder f ↔
      ∀ x (a b c d : Fin 5), sl5FourAntisymmSecondOrder f x a b c d = 0 :=
  forall_congr' fun x ↦ leviCivita5_sum_eq_zero_iff
    (fun a b c d ↦ sl5Partial_swap a b (sl5Partial c d f) x) (fun a b c d ↦ by
      rw [show sl5Partial d c f = fun y ↦ -sl5Partial c d f y from
        funext fun y ↦ sl5Partial_swap c d f y, sl5Partial_neg])
private lemma isSL5SectionBilinear_symm {f g : SL5ExtSpace → ℝ} (h : IsSL5SectionBilinear f g) :
    IsSL5SectionBilinear g f := by
  rw [isSL5SectionBilinear_iff_fourAntisymm] at h ⊢
  intro x a b c d; have h0 := h x a b c d; simp only [sl5FourAntisymmBilinear] at h0 ⊢; linarith
private lemma isSL5SectionBilinear_of_vanish {S : Fin 5 → Fin 5 → Prop}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : SL5ExtSpace →L[ℝ] E)
    {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h0 : ∀ a b c d e, ¬S a b → ¬S c d → leviCivita ![a, b, c, d, e] = 0)
    (hL : ∀ a b, S a b → L (sl5Dir a b) = 0) : IsSL5SectionBilinear (f ∘ L) (g ∘ L) := fun x e ↦
  sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ sum_eq_zero fun c _ ↦ sum_eq_zero fun d _ ↦ by
    by_cases h1 : S a b
    · rw [sl5Partial_comp_clm L a b (hf _), hL a b h1, map_zero, mul_zero, zero_mul]
    by_cases h2 : S c d
    · rw [sl5Partial_comp_clm L c d (hg _), hL c d h2, map_zero, mul_zero]
    rw [h0 a b c d e h1 h2, zero_mul, zero_mul]
private lemma isSL5SectionSecondOrder_of_vanish {S : Fin 5 → Fin 5 → Prop}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : SL5ExtSpace →L[ℝ] E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (h0 : ∀ a b c d e, ¬S a b → ¬S c d → leviCivita ![a, b, c, d, e] = 0)
    (hL : ∀ a b, S a b → L (sl5Dir a b) = 0) : IsSL5SectionSecondOrder (f ∘ L) := by
  have hdf := hf.differentiable two_ne_zero; intro x e
  refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ sum_eq_zero fun c _ ↦ sum_eq_zero fun d _ ↦ ?_
  by_cases h2 : S c d
  · rw [show sl5Partial c d (f ∘ L) = fun _ ↦ 0 from funext fun y ↦ by
      rw [sl5Partial_comp_clm L c d (hdf (L y)), hL c d h2, map_zero], sl5Partial_const, mul_zero]
  by_cases h1 : S a b
  · obtain ⟨g, hg, hge⟩ := sl5Partial_lift_comp L hf c d
    rw [hge, sl5Partial_comp_clm L a b (hg (L x)), hL a b h1, map_zero, mul_zero]
  · rw [h0 a b c d e h1 h2, zero_mul]
private lemma geom_lc_zero (a b c d e : Fin 5) (h1 : ¬(a ≠ 4 ∧ b ≠ 4)) (h2 : ¬(c ≠ 4 ∧ d ≠ 4)) :
    leviCivita ![a, b, c, d, e] = 0 := by
  simp only [not_and, not_not] at h1 h2
  rcases eq_or_ne a 4 with rfl | ha <;> rcases eq_or_ne c 4 with rfl | hc
  · exact leviCivita_eq_zero_of_eq (by decide : (0 : Fin 5) ≠ 2) rfl
  · obtain rfl := h2 hc; exact leviCivita_eq_zero_of_eq (by decide : (0 : Fin 5) ≠ 3) rfl
  · obtain rfl := h1 ha; exact leviCivita_eq_zero_of_eq (by decide : (1 : Fin 5) ≠ 2) rfl
  · obtain rfl := h1 ha; obtain rfl := h2 hc
    exact leviCivita_eq_zero_of_eq (by decide : (1 : Fin 5) ≠ 3) rfl
private lemma geomProj4CLM_vanish (a b : Fin 5) (h : a ≠ 4 ∧ b ≠ 4) :
    geomProj4CLM (sl5Dir a b) = 0 := by
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr h.1
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr h.2; exact geomProj4CLM_internal i j
/-- Differentiable functions lifted via `geomLift4` satisfy `IsSL5SectionBilinear`. -/
theorem isSL5SectionBilinear_geomLift4 {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    IsSL5SectionBilinear (geomLift4 f) (geomLift4 g) :=
  isSL5SectionBilinear_of_vanish geomProj4CLM hf hg geom_lc_zero geomProj4CLM_vanish
/-- `C²` functions lifted via `geomLift4` satisfy `IsSL5SectionSecondOrder`. -/
theorem isSL5SectionSecondOrder_geomLift4 {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    IsSL5SectionSecondOrder (geomLift4 f) :=
  isSL5SectionSecondOrder_of_vanish geomProj4CLM hf geom_lc_zero geomProj4CLM_vanish
/-- Dual `3`-dimensional M2-membrane winding projection onto `(y_{01}, y_{02}, y_{12})`. -/
def windingProj3 (x : SL5ExtSpace) : Fin 3 → ℝ :=
  ![x ⟨(0, 1), by decide⟩, x ⟨(0, 2), by decide⟩, x ⟨(1, 2), by decide⟩]
/-- Pullback lifting a field on the `3`-dimensional M2-winding space `ℝ³` to `SL5ExtSpace`. -/
def windingLift3 {α : Type*} (f : (Fin 3 → ℝ) → α) (x : SL5ExtSpace) : α := f (windingProj3 x)
private def windingProj3CLM : SL5ExtSpace →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi
  ![ContinuousLinearMap.proj ⟨(0, 1), by decide⟩, ContinuousLinearMap.proj ⟨(0, 2), by decide⟩,
    ContinuousLinearMap.proj ⟨(1, 2), by decide⟩]
private lemma windingProj3CLM_eq (x : SL5ExtSpace) : windingProj3CLM x = windingProj3 x := by
  ext r; fin_cases r <;> rfl
private lemma windingProj3CLM_sl5Dir_zero (a b : Fin 5) (h : 3 ≤ a.1 ∨ 3 ≤ b.1) :
    windingProj3CLM (sl5Dir a b) = 0 := by
  have hpi {i j : Fin 5} (hij : i < j) (hi : i.1 < 3) (hj : j.1 < 3) :
      sl5Dir a b ⟨(i, j), hij⟩ = 0 := by
    have hne {u v : Fin 5} (huv : u < v) (huv3 : 3 ≤ u.1 ∨ 3 ≤ v.1) :
        (⟨(i, j), hij⟩ : AntisymmPair 5) ≠ ⟨(u, v), huv⟩ := fun heq ↦ by cases heq; omega
    simp only [sl5Dir]; rcases lt_trichotomy a b with hab | rfl | hba
    · simp [hab, Pi.single_eq_of_ne (hne hab h)]
    · simp
    · simp [hba, asymm hba, Pi.single_eq_of_ne (hne hba h.symm)]
  ext r; fin_cases r <;> simp [windingProj3CLM, hpi]
private lemma winding_lc_zero (a b c d e : Fin 5) (h1 : ¬(3 ≤ a.1 ∨ 3 ≤ b.1))
    (h2 : ¬(3 ≤ c.1 ∨ 3 ≤ d.1)) : leviCivita ![a, b, c, d, e] = 0 := by
  have hp : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
    by_contra! hne; rcases hne with ⟨h1', h2', h3', h4', h5', h6'⟩
    simp only [ne_eq, Fin.ext_iff] at h1' h2' h3' h4' h5' h6'; omega
  rcases hp with h | h | h | h | h | h
  · exact leviCivita_eq_zero_of_eq (by decide : (0 : Fin 5) ≠ 1) h
  · exact leviCivita_eq_zero_of_eq (by decide : (0 : Fin 5) ≠ 2) h
  · exact leviCivita_eq_zero_of_eq (by decide : (0 : Fin 5) ≠ 3) h
  · exact leviCivita_eq_zero_of_eq (by decide : (1 : Fin 5) ≠ 2) h
  · exact leviCivita_eq_zero_of_eq (by decide : (1 : Fin 5) ≠ 3) h
  · exact leviCivita_eq_zero_of_eq (by decide : (2 : Fin 5) ≠ 3) h
/-- Extended derivatives `∂_{ab} (windingLift3 f)` vanish whenever `a ≥ 3` or `b ≥ 3`. -/
theorem sl5Partial_windingLift3_eq_zero {a b : Fin 5} (h : 3 ≤ a.1 ∨ 3 ≤ b.1)
    {f : (Fin 3 → ℝ) → ℝ} {x : SL5ExtSpace} (hf : DifferentiableAt ℝ f (windingProj3 x)) :
    sl5Partial a b (windingLift3 f) x = 0 := by
  rw [show windingLift3 f = f ∘ windingProj3CLM from
    funext fun y ↦ congr_arg f (windingProj3CLM_eq y).symm,
    sl5Partial_comp_clm windingProj3CLM a b (by simpa only [windingProj3CLM_eq] using hf),
    windingProj3CLM_sl5Dir_zero a b h, map_zero]
/-- Differentiable functions on the `3D` M2-winding slice satisfy `IsSL5SectionBilinear`. -/
theorem isSL5SectionBilinear_windingLift3 {f g : (Fin 3 → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    IsSL5SectionBilinear (windingLift3 f) (windingLift3 g) := by
  rw [show windingLift3 f = f ∘ windingProj3CLM from
      funext fun y ↦ congr_arg f (windingProj3CLM_eq y).symm,
    show windingLift3 g = g ∘ windingProj3CLM from
      funext fun y ↦ congr_arg g (windingProj3CLM_eq y).symm]
  exact isSL5SectionBilinear_of_vanish windingProj3CLM hf hg winding_lc_zero
    windingProj3CLM_sl5Dir_zero
/-- `C²` functions on the `3`-dimensional M2-winding slice satisfy `IsSL5SectionSecondOrder`. -/
theorem isSL5SectionSecondOrder_windingLift3 {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    IsSL5SectionSecondOrder (windingLift3 f) := by
  rw [show windingLift3 f = f ∘ windingProj3CLM from
    funext fun y ↦ congr_arg f (windingProj3CLM_eq y).symm]
  exact isSL5SectionSecondOrder_of_vanish windingProj3CLM hf winding_lc_zero
    windingProj3CLM_sl5Dir_zero
/-- **Strict Weakness of the Original `SL(5)` Section Condition over the Strong Constraint**. -/
theorem exists_sl5SectionConstrained_not_strongConstraint : ∃ f : SL5ExtSpace → ℝ, ContDiff ℝ 2 f ∧
    IsSL5SectionSecondOrder f ∧ IsSL5SectionBilinear f f ∧ sl5Partial (0 : Fin 5) 1 f 0 = 1 := by
  let L0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0
  let f : SL5ExtSpace → ℝ := windingLift3 fun u ↦ u 0
  have hclm : f = L0.comp windingProj3CLM := rfl
  have hcd : ContDiff ℝ 2 (fun u : Fin 3 → ℝ ↦ u 0) := L0.contDiff
  refine ⟨f, by rw [hclm]; exact ContinuousLinearMap.contDiff _,
    isSL5SectionSecondOrder_windingLift3 hcd, isSL5SectionBilinear_windingLift3
      (hcd.differentiable two_ne_zero) (hcd.differentiable two_ne_zero), ?_⟩
  simp only [sl5Partial_def, show (0 : Fin 5) < 1 by decide, ↓reduceDIte, hclm,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  change (windingProj3CLM (Pi.single ⟨((0 : Fin 5), 1), by decide⟩ (1 : ℝ))) 0 = 1
  rw [windingProj3CLM_eq]; simp [windingProj3]
/-! ### 5. Courant algebra closure under the original `SL(5)` section condition -/
/-! ### 5. Courant algebra closure under the original `SL(5)` section condition -/
section
variable {ι : Type*} [Fintype ι]
private abbrev T2 (ι : Type*) := ι → ι → ℝ
private abbrev T4 (ι : Type*) := ι → ι → ι → ι → ℝ
private abbrev T6 (ι : Type*) := ι → ι → ι → ι → ι → ι → ℝ
private def s4 (F : T4 ι) : ℝ := ∑ c, ∑ d, ∑ e, ∑ f, F c d e f
private lemma s4c {F G : T4 ι} (h : ∀ c d e f, F c d e f = G c d e f) : s4 F = s4 G := by
  simp only [s4, h]
private lemma s4n {F G : T4 ι} (h : ∀ c d e f, F c d e f = -G c d e f) : s4 F = -s4 G := by
  simp only [s4, h, sum_neg_distrib]
private lemma s4m (k : ℝ) (F : T4 ι) : s4 (fun c d e f ↦ k * F c d e f) = k * s4 F := by
  simp only [s4, mul_sum]
private lemma s4a (F G : T4 ι) : s4 (fun c d e f ↦ F c d e f + G c d e f) = s4 F + s4 G := by
  simp only [s4, sum_add_distrib]
private lemma s4s (F G : T4 ι) : s4 (fun c d e f ↦ F c d e f - G c d e f) = s4 F - s4 G := by
  simp only [s4, sum_sub_distrib]
private lemma s412 (F : T4 ι) : s4 (fun c d e f ↦ F d c e f) = s4 F := sum_comm
private lemma s423 (F : T4 ι) : s4 (fun c d e f ↦ F c e d f) = s4 F :=
  sum_congr rfl fun _ _ ↦ sum_comm
private lemma s434 (F : T4 ι) : s4 (fun c d e f ↦ F c d f e) = s4 F :=
  sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
private lemma s4blk (F : T4 ι) : s4 (fun c d e f ↦ F e f c d) = s4 F := by
  rw [← s423, ← s412, ← s434, ← s423]
private lemma s413 (F : T4 ι) : s4 (fun c d e f ↦ F e d c f) = s4 F := by
  rw [← s412, ← s423, ← s412]
private lemma sum4_skew_contr (W : T2 ι) (R : T6 ι) (hW : ∀ c d, W d c = -W c d)
    (hR1 : ∀ u v w z g h, R v u w z g h = -R u v w z g h)
    (hR3 : ∀ u v w z g h, R u v w z h g = -R u v w z g h)
    (hsec : ∀ g h i j k l, fourAntisymmGen (fun u v w z ↦ R u v w z g h) i j k l = 0) :
    s4 (fun c d e f ↦ -(4⁻¹ : ℝ) * (W c d * R e f c d e f) + (2⁻¹ : ℝ) * (W e d * R c d e f c f)
      + (2⁻¹ : ℝ) * (W c e * R c d e f d f) - (4⁻¹ : ℝ) * (W c d * R c d e f e f)) = 0 := by
  have h0 : s4 (fun c d e f ↦ W c d * fourAntisymmGen (fun u v w z ↦ R u v w z e f) c d e f) =
      0 := by simp only [hsec, mul_zero, s4, sum_const_zero]
  simp only [fourAntisymmGen, mul_add, mul_sub, s4a, s4s] at h0
  let A := s4 fun c d e f ↦ W c d * R d e c f e f
  let B := s4 fun c d e f ↦ W e d * R c d e f c f
  have h1 : (s4 fun c d e f ↦ W c d * R c e d f e f) = -A :=
    (s412 _).symm.trans (s4n fun c d _ _ ↦ by rw [hW c d]; ring)
  have h2 : (s4 fun c d e f ↦ W c d * R c f d e e f) = A :=
    ((s412 _).symm.trans (s434 _).symm).trans (s4c fun c d e f ↦ by rw [hW c d, hR3]; ring)
  have h3 : (s4 fun c d e f ↦ W c d * R d f c e e f) = -A :=
    (s434 _).symm.trans (s4n fun _ _ _ _ ↦ by rw [hR3]; ring)
  have h4 : A = -B := (s413 _).symm.trans (s4n fun _ _ _ _ ↦ by rw [hR1]; ring)
  have h5 : (s4 fun c d e f ↦ W c e * R c d e f d f) = B :=
    (s412 _).symm.trans (s4c fun _ _ _ _ ↦ by rw [hW, hR1]; ring)
  simp only [s4a, s4s, s4m, h5]; linarith
private lemma sum4_vec_ddX (W : T2 ι) (ddX : T6 ι) (w : ι → ℝ) (m : ι)
    (hW : ∀ p q, W q p = -W p q) (hddX₁ : ∀ e f c d p q, ddX f e c d p q = -ddX e f c d p q)
    (hddX₃ : ∀ e f c d p q, ddX e f c d q p = -ddX e f c d p q)
    (hddX_comm : ∀ e f c d p q, ddX c d e f p q = ddX e f c d p q)
    (hsec : ∀ p q i j k l, fourAntisymmGen (fun u v w z ↦ ddX u v w z p q) i j k l = 0) :
    s4 (fun c d e f ↦ (2⁻¹ : ℝ) * (W c d * w e * ddX c d e f m f) - w c * W e d * ddX c d e f m f
      - w c * W m e * ddX c d e f d f + (2⁻¹ : ℝ) * (w c * W m d * ddX c d e f e f)) = 0 := by
  have h0a : s4 (fun c d e f ↦ w c * W e f * fourAntisymmGen (fun i j k l ↦ ddX i j k l m d)
      e f c d) = 0 := by simp only [hsec, mul_zero, s4, sum_const_zero]
  have h0b : s4 (fun c d e f ↦ w c * W m d * fourAntisymmGen (fun i j k l ↦ ddX i j k l e f)
      c d e f) = 0 := by simp only [hsec, mul_zero, s4, sum_const_zero]
  simp only [fourAntisymmGen, mul_add, mul_sub, s4a, s4s] at h0a h0b
  let A := s4 fun c d e f ↦ w c * W e f * ddX e c f d m d
  let B := s4 fun c d e f ↦ w c * W m d * ddX c e d f e f
  let C := s4 fun c d e f ↦ w c * W e f * ddX e f c d m d
  let D := s4 fun c d e f ↦ w c * W m d * ddX c d e f e f
  have ha1 : (s4 fun c d e f ↦ W c d * w e * ddX c d e f m f) = C :=
    (s4blk _).symm.trans (s4c fun _ _ _ _ ↦ by ring)
  have ha6 : (s4 fun c d e f ↦ w c * W e f * ddX c d e f m d) = C :=
    s4c fun _ _ _ _ ↦ by rw [hddX_comm]
  have hal : (s4 fun c d e f ↦ w c * W e d * ddX c d e f m f) = A := by
    let F : T4 ι := fun c d e f ↦ w c * W e f * ddX e c f d m d
    have hF1 : (s4 fun c d e f ↦ F c e d f) = A := s423 F
    have hF2 : (s4 fun c d e f ↦ F c f d e) = A := (s434 fun c d e f ↦ F c e d f).trans hF1
    exact (s4c fun c d e f ↦ by simp only [F, hW d e, hddX₁ c d e f m f]; ring).trans hF2
  have ha1' : (s4 fun c d e f ↦ w c * W e f * ddX f d e c m d) = A :=
    s4c fun _ _ _ _ ↦ by rw [hddX_comm]
  have ha2 : (s4 fun c d e f ↦ w c * W e f * ddX f c e d m d) = -A :=
    (s434 _).symm.trans (s4n fun _ _ _ _ ↦ by rw [hW, hddX_comm]; ring)
  have ha3 : (s4 fun c d e f ↦ w c * W e f * ddX e d f c m d) = -A :=
    (s434 _).symm.trans (s4n fun _ _ _ _ ↦ by rw [hW, hddX_comm]; ring)
  have hb6 : (s4 fun c d e f ↦ w c * W m d * ddX e f c d e f) = D :=
    s4c fun _ _ _ _ ↦ by rw [hddX_comm]
  have hbl : (s4 fun c d e f ↦ w c * W m e * ddX c d e f d f) = B := s423 _
  have hb1 : (s4 fun c d e f ↦ w c * W m d * ddX d f c e e f) = B :=
    s4c fun _ _ _ _ ↦ by rw [hddX_comm]
  have hb2 : (s4 fun c d e f ↦ w c * W m d * ddX c f d e e f) = -B :=
    (s434 _).symm.trans (s4n fun _ _ _ _ ↦ by rw [hddX₃]; ring)
  have hb3 : (s4 fun c d e f ↦ w c * W m d * ddX d e c f e f) = -B :=
    (s434 _).symm.trans (s4n fun _ _ _ _ ↦ by rw [hddX₃, hddX_comm]; ring)
  simp only [s4a, s4s, s4m]; linarith
private lemma sum4_vec_dXdY (dX dY : T4 ι) (w : ι → ℝ) (m : ι)
    (hdX₂ : ∀ c d p q, dX c d q p = -dX c d p q) (hdY₁ : ∀ c d p q, dY d c p q = -dY c d p q)
    (hsec : ∀ p q r s i j k l,
      fourAntisymmGen (fun u v w z ↦ dX u v p q * dY w z r s) i j k l = 0) :
    s4 (fun c d e f ↦ -(w e * dX e f c f * dY c d m d) + (2⁻¹ : ℝ) * (w c * (dX c d e f *
      dY e f m d)) - w c * dY c d m e * dX e f d f + (2⁻¹ : ℝ) * (w c * (dX e f e f *
      dY c d m d))) = 0 := by
  have h0 : s4 (fun c d e f ↦ w c * fourAntisymmGen (fun i j k l ↦ dX i j e f * dY k l m d)
      c d e f) = 0 := by simp only [hsec, mul_zero, s4, sum_const_zero]
  simp only [fourAntisymmGen, mul_add, mul_sub, s4a, s4s] at h0
  let A := s4 fun c d e f ↦ w e * dX e f c f * dY c d m d
  let B := s4 fun c d e f ↦ w c * dY c d m e * dX e f d f
  have hl1 : (s4 fun c d e f ↦ w c * (dX c e e f * dY d f m d)) = A := by
    let F : T4 ι := fun c d e f ↦ w e * dX e f c f * dY c d m d
    have hF1 : (s4 fun c d e f ↦ F e d c f) = A := s413 F
    have hF2 : (s4 fun c d e f ↦ F f d c e) = A := (s434 fun c d e f ↦ F e d c f).trans hF1
    exact (s4c fun c d e f ↦ by simp only [F, hdX₂ c e e f, hdY₁ d f m d]; ring).trans hF2
  have hl2 : (s4 fun c d e f ↦ w c * (dX d e e f * dY c f m d)) = -B := by
    let G : T4 ι := fun c d e f ↦ w c * dY c d m e * dX e f d f
    have hG1 : (s4 fun c d e f ↦ G c e d f) = B := s423 G
    have hG2 : (s4 fun c d e f ↦ G c f d e) = B := (s434 fun c d e f ↦ G c e d f).trans hG1
    exact (s4n fun c d e f ↦ by simp only [G, hdX₂ d e e f]; ring).trans (congrArg Neg.neg hG2)
  have hm1 : (s4 fun c d e f ↦ w c * (dX c f e f * dY d e m d)) = -A :=
    (s434 fun c d e f ↦ w c * (dX c e f e * dY d f m d)).trans
      ((s4n fun c d e f ↦ by rw [hdX₂ c e e f]; ring).trans (congrArg Neg.neg hl1))
  have hm2 : (s4 fun c d e f ↦ w c * (dX d f e f * dY c e m d)) = B :=
    (s434 fun c d e f ↦ w c * (dX d e f e * dY c f m d)).trans
      ((s4n fun c d e f ↦ by rw [hdX₂ d e e f]; ring).trans
        ((congrArg Neg.neg hl2).trans (neg_neg B)))
  simp only [s4a, s4s, s4m, s4n fun _ _ _ _ ↦ rfl]; linarith
private def glInt (A : T2 ι) (dA : T4 ι) (B : T2 ι) (dB : T4 ι) (m n c d : ι) : ℝ :=
  (2⁻¹ : ℝ) * (A c d * dB c d m n) - B c n * dA c d m d - B m c * dA c d n d +
    (2⁻¹ : ℝ) * (dA c d c d * B m n)
private def dglInt (A : T2 ι) (dA : T4 ι) (ddA : T6 ι) (B : T2 ι) (dB : T4 ι) (ddB : T6 ι)
    (e f m n c d : ι) : ℝ :=
  (2⁻¹ : ℝ) * (dA e f c d * dB c d m n + A c d * ddB e f c d m n) -
    (dB e f c n * dA c d m d + B c n * ddA e f c d m d) -
    (dB e f m c * dA c d n d + B m c * ddA e f c d n d) +
    (2⁻¹ : ℝ) * (ddA e f c d c d * B m n + dA c d c d * dB e f m n)
private abbrev glS (A : T2 ι) (dA : T4 ι) (B : T2 ι) (dB : T4 ι) (m n : ι) : ℝ :=
  ∑ c, ∑ d, glInt A dA B dB m n c d
private abbrev dglS (A : T2 ι) (dA : T4 ι) (ddA : T6 ι) (B : T2 ι) (dB : T4 ι) (ddB : T6 ι)
    (e f m n : ι) : ℝ := ∑ c, ∑ d, dglInt A dA ddA B dB ddB e f m n c d
private lemma glS_expand_right (A : T2 ι) (dA : T4 ι) (B' : ι → ι → ι → ι → ℝ)
    (dB' : ι → ι → ι → ι → ι → ι → ℝ) (a b : ι) :
    glS A dA (fun p q ↦ ∑ e, ∑ f, B' p q e f) (fun c d p q ↦ ∑ e, ∑ f, dB' c d p q e f) a b =
      s4 fun c d e f ↦ (2⁻¹ : ℝ) * (A c d * dB' c d a b e f) - B' c b e f * dA c d a d -
        B' a c e f * dA c d b d + (2⁻¹ : ℝ) * (dA c d c d * B' a b e f) := by
  simp only [glS, glInt, s4, mul_sum, sum_mul, sum_add_distrib, sum_sub_distrib]
private lemma glS_expand_left (A' : ι → ι → ι → ι → ℝ)
    (dA' : ι → ι → ι → ι → ι → ι → ℝ) (B : T2 ι) (dB : T4 ι) (a b : ι) :
    glS (fun p q ↦ ∑ e, ∑ f, A' p q e f) (fun c d p q ↦ ∑ e, ∑ f, dA' c d p q e f) B dB a b =
      s4 fun c d e f ↦ (2⁻¹ : ℝ) * (A' c d e f * dB c d a b) - B c b * dA' c d a d e f -
        B a c * dA' c d b d e f + (2⁻¹ : ℝ) * (dA' c d c d e f * B a b) := by
  simp only [glS, glInt, s4, mul_sum, sum_mul, sum_add_distrib, sum_sub_distrib]
private lemma lodayLeibniz_tensor_eq_zero (X₀ Y₀ V₀ : T2 ι) (dX dY dV : T4 ι) (ddX ddY ddV : T6 ι)
    (hY₀ : ∀ p q, Y₀ q p = -Y₀ p q) (hdX₂ : ∀ c d p q, dX c d q p = -dX c d p q)
    (hdY₁ : ∀ c d p q, dY d c p q = -dY c d p q) (hdV₁ : ∀ c d p q, dV d c p q = -dV c d p q)
    (hddX₁ : ∀ e f c d p q, ddX f e c d p q = -ddX e f c d p q)
    (hddX₃ : ∀ e f c d p q, ddX e f c d q p = -ddX e f c d p q)
    (hddX_comm : ∀ e f c d p q, ddX c d e f p q = ddX e f c d p q)
    (hddY_comm : ∀ e f c d p q, ddY c d e f p q = ddY e f c d p q)
    (hddV_comm : ∀ e f c d p q, ddV c d e f p q = ddV e f c d p q)
    (hsec_XV : ∀ p q r s i j k l,
      fourAntisymmGen (fun u v w z ↦ dV u v p q * dX w z r s) i j k l = 0)
    (hsec_XY : ∀ p q r s i j k l,
      fourAntisymmGen (fun u v w z ↦ dX u v p q * dY w z r s) i j k l = 0)
    (hsec_ddX : ∀ p q i j k l, fourAntisymmGen (fun u v w z ↦ ddX u v w z p q) i j k l = 0)
    (a b : ι) : glS X₀ dX (glS Y₀ dY V₀ dV) (dglS Y₀ dY ddY V₀ dV ddV) a b -
      glS Y₀ dY (glS X₀ dX V₀ dV) (dglS X₀ dX ddX V₀ dV ddV) a b -
      glS (glS X₀ dX Y₀ dY) (dglS X₀ dX ddX Y₀ dY ddY) V₀ dV a b = 0 := by
  have h1 : glS X₀ dX (glS Y₀ dY V₀ dV) (dglS Y₀ dY ddY V₀ dV ddV) a b = s4 fun c d e f ↦
      (2⁻¹ : ℝ) * (X₀ c d * dglInt Y₀ dY ddY V₀ dV ddV c d a b e f) - glInt Y₀ dY V₀ dV c b e f *
        dX c d a d - glInt Y₀ dY V₀ dV a c e f * dX c d b d +
      (2⁻¹ : ℝ) * (dX c d c d * glInt Y₀ dY V₀ dV a b e f) :=
    glS_expand_right X₀ dX (glInt Y₀ dY V₀ dV) (dglInt Y₀ dY ddY V₀ dV ddV) a b
  have h2 : glS Y₀ dY (glS X₀ dX V₀ dV) (dglS X₀ dX ddX V₀ dV ddV) a b = s4 fun c d e f ↦
      (2⁻¹ : ℝ) * (Y₀ c d * dglInt X₀ dX ddX V₀ dV ddV c d a b e f) - glInt X₀ dX V₀ dV c b e f *
        dY c d a d - glInt X₀ dX V₀ dV a c e f * dY c d b d +
      (2⁻¹ : ℝ) * (dY c d c d * glInt X₀ dX V₀ dV a b e f) :=
    glS_expand_right Y₀ dY (glInt X₀ dX V₀ dV) (dglInt X₀ dX ddX V₀ dV ddV) a b
  have h3 : glS (glS X₀ dX Y₀ dY) (dglS X₀ dX ddX Y₀ dY ddY) V₀ dV a b = s4 fun c d e f ↦
      (2⁻¹ : ℝ) * (glInt X₀ dX Y₀ dY c d e f * dV c d a b) - V₀ c b * dglInt X₀ dX ddX Y₀ dY ddY
        c d a d e f - V₀ a c * dglInt X₀ dX ddX Y₀ dY ddY c d b d e f +
      (2⁻¹ : ℝ) * (dglInt X₀ dX ddX Y₀ dY ddY c d c d e f * V₀ a b) :=
    glS_expand_left (glInt X₀ dX Y₀ dY) (dglInt X₀ dX ddX Y₀ dY ddY) V₀ dV a b
  rw [h1, h2, h3, ← s4s, ← s4s]
  have htr : s4 (fun c d e f ↦ -(4⁻¹ : ℝ) * (dX c d e f * dY e f c d) +
      (2⁻¹ : ℝ) * (dY c d e d * dX e f c f) + (2⁻¹ : ℝ) * (dY c d c e * dX e f d f) -
      (4⁻¹ : ℝ) * (dX e f e f * dY c d c d)) = 0 := by
    classical
    have h0 := sum_eq_zero fun m (_ : m ∈ univ) ↦
      sum4_vec_dXdY dX dY (fun k ↦ if k = m then (1 : ℝ) else 0) m hdX₂ hdY₁ hsec_XY
    have hs5 (g : ι → T4 ι) : (∑ m, s4 (g m)) = s4 (fun c d e f ↦ ∑ m, g m c d e f) := by
      simp only [s4]; rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_; rw [sum_comm]
      refine sum_congr rfl fun _ _ ↦ ?_; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
    rw [hs5] at h0
    have hev c d e f : (∑ m, (-((if e = m then (1 : ℝ) else 0) * dX e f c f * dY c d m d) +
        (2⁻¹ : ℝ) * ((if c = m then 1 else 0) * (dX c d e f * dY e f m d)) -
        (if c = m then 1 else 0) * dY c d m e * dX e f d f +
        (2⁻¹ : ℝ) * ((if c = m then 1 else 0) * (dX e f e f * dY c d m d)))) =
        -(dX e f c f * dY c d e d) + (2⁻¹ : ℝ) * (dX c d e f * dY e f c d) -
          dY c d c e * dX e f d f + (2⁻¹ : ℝ) * (dX e f e f * dY c d c d) := by
      simp only [sum_add_distrib, sum_sub_distrib, ite_mul, one_mul, zero_mul, neg_ite, neg_zero,
        mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
    simp_rw [hev] at h0
    have hneg : s4 (fun c d e f ↦ -(4⁻¹ : ℝ) * (dX c d e f * dY e f c d) +
        (2⁻¹ : ℝ) * (dY c d e d * dX e f c f) + (2⁻¹ : ℝ) * (dY c d c e * dX e f d f) -
        (4⁻¹ : ℝ) * (dX e f e f * dY c d c d)) = -(2⁻¹ : ℝ) * s4 (fun c d e f ↦
          -(dX e f c f * dY c d e d) + (2⁻¹ : ℝ) * (dX c d e f * dY e f c d) -
            dY c d c e * dX e f d f + (2⁻¹ : ℝ) * (dX e f e f * dY c d c d)) := by
      rw [← s4m]; exact s4c fun _ _ _ _ ↦ by ring
    rw [hneg, h0, mul_zero]
  let G c d e f : ℝ :=
    (-(4⁻¹ : ℝ) * (Y₀ c d * (dV e f a b * dX c d e f)) + (2⁻¹ : ℝ) * (Y₀ e d * (dV c d a b *
      dX e f c f)) + (2⁻¹ : ℝ) * (Y₀ c e * (dV c d a b * dX e f d f)) - (4⁻¹ : ℝ) * (Y₀ c d *
      (dV c d a b * dX e f e f))) + V₀ a b * (-(4⁻¹ : ℝ) * (Y₀ c d * ddX e f c d e f) +
      (2⁻¹ : ℝ) * (Y₀ e d * ddX c d e f c f) + (2⁻¹ : ℝ) * (Y₀ c e * ddX c d e f d f) -
      (4⁻¹ : ℝ) * (Y₀ c d * ddX c d e f e f)) + ((2⁻¹ : ℝ) * (Y₀ c d * V₀ e b * ddX c d e f a f) -
      V₀ c b * Y₀ e d * ddX c d e f a f - V₀ c b * Y₀ a e * ddX c d e f d f + (2⁻¹ : ℝ) *
      (V₀ c b * Y₀ a d * ddX c d e f e f)) + ((2⁻¹ : ℝ) * (Y₀ c d * V₀ a e * ddX c d e f b f) -
      V₀ a c * Y₀ e d * ddX c d e f b f - V₀ a c * Y₀ b e * ddX c d e f d f + (2⁻¹ : ℝ) *
      (V₀ a c * Y₀ b d * ddX c d e f e f)) + (-(V₀ e b * dX e f c f * dY c d a d) + (2⁻¹ : ℝ) *
      (V₀ c b * (dX c d e f * dY e f a d)) - V₀ c b * dY c d a e * dX e f d f + (2⁻¹ : ℝ) *
      (V₀ c b * (dX e f e f * dY c d a d))) + (-(V₀ a e * dX e f c f * dY c d b d) + (2⁻¹ : ℝ) *
      (V₀ a c * (dX c d e f * dY e f b d)) - V₀ a c * dY c d b e * dX e f d f + (2⁻¹ : ℝ) *
      (V₀ a c * (dX e f e f * dY c d b d))) + V₀ a b * (-(4⁻¹ : ℝ) * (dX c d e f * dY e f c d) +
      (2⁻¹ : ℝ) * (dY c d e d * dX e f c f) + (2⁻¹ : ℝ) * (dY c d c e * dX e f d f) -
      (4⁻¹ : ℝ) * (dX e f e f * dY c d c d))
  have hG1 := sum4_skew_contr Y₀ (fun u v w z g h ↦ dV u v a b * dX w z g h) hY₀
    (fun u v _ _ _ _ ↦ by rw [hdV₁ u v a b]; ring)
    (fun _ _ w z g h ↦ by rw [hdX₂ w z g h]; ring) (fun g h i j k l ↦ hsec_XV a b g h i j k l)
  have hG_tot : s4 G = 0 := by
    simp only [G, s4a, s4m, hG1, sum4_skew_contr Y₀ ddX hY₀ hddX₁ hddX₃ hsec_ddX, htr,
      sum4_vec_ddX Y₀ ddX (fun c ↦ V₀ c b) a hY₀ hddX₁ hddX₃ hddX_comm hsec_ddX,
      sum4_vec_ddX Y₀ ddX (fun c ↦ V₀ a c) b hY₀ hddX₁ hddX₃ hddX_comm hsec_ddX,
      sum4_vec_dXdY dX dY (fun c ↦ V₀ c b) a hdX₂ hdY₁ hsec_XY,
      sum4_vec_dXdY dX dY (fun c ↦ V₀ a c) b hdX₂ hdY₁ hsec_XY, mul_zero, add_zero]
  let D c d e f : ℝ :=
    ((2⁻¹ : ℝ) * (X₀ c d * dglInt Y₀ dY ddY V₀ dV ddV c d a b e f) - glInt Y₀ dY V₀ dV c b e f *
        dX c d a d - glInt Y₀ dY V₀ dV a c e f * dX c d b d +
      (2⁻¹ : ℝ) * (dX c d c d * glInt Y₀ dY V₀ dV a b e f)) -
    ((2⁻¹ : ℝ) * (Y₀ c d * dglInt X₀ dX ddX V₀ dV ddV c d a b e f) - glInt X₀ dX V₀ dV c b e f *
        dY c d a d - glInt X₀ dX V₀ dV a c e f * dY c d b d +
      (2⁻¹ : ℝ) * (dY c d c d * glInt X₀ dX V₀ dV a b e f)) -
    ((2⁻¹ : ℝ) * (glInt X₀ dX Y₀ dY c d e f * dV c d a b) - V₀ c b * dglInt X₀ dX ddX Y₀ dY ddY
        c d a d e f - V₀ a c * dglInt X₀ dX ddX Y₀ dY ddY c d b d e f +
      (2⁻¹ : ℝ) * (dglInt X₀ dX ddX Y₀ dY ddY c d c d e f * V₀ a b))
  have hR : s4 D - s4 G = -(s4 D - s4 G) :=
    (s4s D G).symm.trans ((s4blk (fun c d e f ↦ D c d e f - G c d e f)).symm.trans
      ((s4n fun c d e f ↦ by
        dsimp only [D, G, glInt, dglInt]
        simp_rw [hddX_comm c d e f, hddY_comm c d e f, hddV_comm c d e f]; ring).trans
      (congrArg Neg.neg (s4s D G))))
  change s4 D = 0; linarith
end
private lemma sl5GenLieDeriv_eq_gl {A B : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ}
    (x : SL5ExtSpace) (m n : Fin 5) : sl5GenLieDeriv A B x m n =
      glS (fun p q ↦ A x p q) (fun p q r s ↦ sl5Partial p q (fun y ↦ A y r s) x)
        (fun p q ↦ B x p q) (fun p q r s ↦ sl5Partial p q (fun y ↦ B y r s) x) m n := by
  simp only [sl5GenLieDeriv_apply, glS, glInt, ← sum_add_distrib, ← sum_sub_distrib, mul_sum,
    sum_mul, mul_assoc]
private lemma diff_glInt {A B : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ}
    (hA : ∀ p q, ContDiff ℝ 2 (fun y ↦ A y p q)) (hB : ∀ p q, ContDiff ℝ 2 (fun y ↦ B y p q))
    (m n c d : Fin 5) (x : SL5ExtSpace) : DifferentiableAt ℝ (fun y ↦ glInt (fun p q ↦ A y p q)
      (fun p q r s ↦ sl5Partial p q (fun z ↦ A z r s) y) (fun p q ↦ B y p q)
      (fun p q r s ↦ sl5Partial p q (fun z ↦ B z r s) y) m n c d) x :=
  have hdA p q := (hA p q).differentiable two_ne_zero x
  have hdB p q := (hB p q).differentiable two_ne_zero x
  have hpA p q r s := diff_sl5Partial p q (hA r s) x
  have hpB p q r s := diff_sl5Partial p q (hB r s) x
  (((((hdA c d).mul (hpB c d m n)).const_mul _).fun_sub ((hdB c n).mul (hpA c d m d))).fun_sub
    ((hdB m c).mul (hpA c d n d))).fun_add (((hpA c d c d).mul (hdB m n)).const_mul _)
private lemma sl5Partial_sl5GenLieDeriv {A B : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ}
    (hA : ∀ p q, ContDiff ℝ 2 (fun y ↦ A y p q)) (hB : ∀ p q, ContDiff ℝ 2 (fun y ↦ B y p q))
    (e f m n : Fin 5) (x : SL5ExtSpace) : sl5Partial e f (fun y ↦ sl5GenLieDeriv A B y m n) x =
      dglS (fun p q ↦ A x p q) (fun p q r s ↦ sl5Partial p q (fun y ↦ A y r s) x)
        (fun p q r s t u ↦ sl5Partial p q (sl5Partial r s (fun y ↦ A y t u)) x)
        (fun p q ↦ B x p q) (fun p q r s ↦ sl5Partial p q (fun y ↦ B y r s) x)
        (fun p q r s t u ↦ sl5Partial p q (sl5Partial r s (fun y ↦ B y t u)) x) e f m n := by
  have hdA p q := (hA p q).differentiable two_ne_zero x
  have hdB p q := (hB p q).differentiable two_ne_zero x
  have hpA p q r s := diff_sl5Partial p q (hA r s) x
  have hpB p q r s := diff_sl5Partial p q (hB r s) x
  rw [show (fun y ↦ sl5GenLieDeriv A B y m n) = fun y ↦ glS (fun p q ↦ A y p q)
      (fun p q r s ↦ sl5Partial p q (fun z ↦ A z r s) y) (fun p q ↦ B y p q)
      (fun p q r s ↦ sl5Partial p q (fun z ↦ B z r s) y) m n from
    funext fun y ↦ sl5GenLieDeriv_eq_gl y m n,
    sl5Partial_finset_sum univ e f fun c _ ↦ DifferentiableAt.fun_sum fun d _ ↦
      diff_glInt hA hB m n c d x]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [sl5Partial_finset_sum univ e f fun d _ ↦ diff_glInt hA hB m n c d x]
  refine sum_congr rfl fun d _ ↦ ?_; dsimp only [glInt, dglInt]
  rw [sl5Partial_add e f (((((hdA c d).fun_mul (hpB c d m n)).const_mul _).fun_sub
      ((hdB c n).fun_mul (hpA c d m d))).fun_sub ((hdB m c).fun_mul (hpA c d n d)))
      (((hpA c d c d).fun_mul (hdB m n)).const_mul _),
    sl5Partial_sub e f ((((hdA c d).fun_mul (hpB c d m n)).const_mul _).fun_sub
      ((hdB c n).fun_mul (hpA c d m d))) ((hdB m c).fun_mul (hpA c d n d)),
    sl5Partial_sub e f (((hdA c d).fun_mul (hpB c d m n)).const_mul _)
      ((hdB c n).fun_mul (hpA c d m d)),
    sl5Partial_smul e f _ ((hdA c d).fun_mul (hpB c d m n)),
    sl5Partial_smul e f _ ((hpA c d c d).fun_mul (hdB m n)),
    sl5Partial_mul e f (hdA c d) (hpB c d m n), sl5Partial_mul e f (hdB c n) (hpA c d m d),
    sl5Partial_mul e f (hdB m c) (hpA c d n d), sl5Partial_mul e f (hpA c d c d) (hdB m n)]
section
variable {X Y V : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ}
private lemma sl5Partial_skew_entry {M : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ}
    (hM : ∀ y, (M y)ᵀ = -M y) (c d p q : Fin 5) (x : SL5ExtSpace) :
    sl5Partial c d (fun y ↦ M y q p) x = -sl5Partial c d (fun y ↦ M y p q) x := by
  rw [show (fun y ↦ M y q p) = fun y ↦ -M y p q from funext fun y ↦ skew_swap (hM y) p q,
    sl5Partial_neg]
private lemma sl5GenLieDeriv_comm_eq_genLieDeriv
    (hX_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ X y a b)) (hY_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ Y y a b))
    (hV_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ V y a b)) (hX_skew : ∀ y, (X y)ᵀ = -X y)
    (hY_skew : ∀ y, (Y y)ᵀ = -Y y) (hX_sec2 : ∀ a b, IsSL5SectionSecondOrder (fun y ↦ X y a b))
    (hXY_sec1 : ∀ a b c d, IsSL5SectionBilinear (fun y ↦ X y a b) (fun y ↦ Y y c d))
    (hXV_sec1 : ∀ a b c d, IsSL5SectionBilinear (fun y ↦ X y a b) (fun y ↦ V y c d))
    (x : SL5ExtSpace) : sl5GenLieDeriv X (sl5GenLieDeriv Y V) x -
      sl5GenLieDeriv Y (sl5GenLieDeriv X V) x = sl5GenLieDeriv (sl5GenLieDeriv X Y) V x := by
  ext a b; rw [← sub_eq_zero, Matrix.sub_apply]
  rw [sl5GenLieDeriv_eq_gl x a b, sl5GenLieDeriv_eq_gl x a b, sl5GenLieDeriv_eq_gl x a b]
  simp_rw [sl5Partial_sl5GenLieDeriv hY_cd hV_cd _ _ _ _ x,
    sl5Partial_sl5GenLieDeriv hX_cd hV_cd _ _ _ _ x,
    sl5Partial_sl5GenLieDeriv hX_cd hY_cd _ _ _ _ x, sl5GenLieDeriv_eq_gl x _ _]
  exact lodayLeibniz_tensor_eq_zero (fun p q ↦ X x p q) (fun p q ↦ Y x p q) (fun p q ↦ V x p q)
    (fun c d p q ↦ sl5Partial c d (fun y ↦ X y p q) x)
    (fun c d p q ↦ sl5Partial c d (fun y ↦ Y y p q) x)
    (fun c d p q ↦ sl5Partial c d (fun y ↦ V y p q) x)
    (fun e f c d p q ↦ sl5Partial e f (sl5Partial c d (fun y ↦ X y p q)) x)
    (fun e f c d p q ↦ sl5Partial e f (sl5Partial c d (fun y ↦ Y y p q)) x)
    (fun e f c d p q ↦ sl5Partial e f (sl5Partial c d (fun y ↦ V y p q)) x)
    (skew_swap (hY_skew x)) (fun c d p q ↦ sl5Partial_skew_entry hX_skew c d p q x)
    (fun c d _ _ ↦ sl5Partial_swap c d _ x) (fun c d _ _ ↦ sl5Partial_swap c d _ x)
    (fun e f _ _ _ _ ↦ sl5Partial_swap e f _ x) (fun e f c d p q ↦ by
      rw [show sl5Partial c d (fun y ↦ X y q p) = fun z ↦ -sl5Partial c d (fun y ↦ X y p q) z from
        funext fun z ↦ sl5Partial_skew_entry hX_skew c d p q z, sl5Partial_neg])
    (fun e f c d p q ↦ sl5Partial_comm c d e f (hX_cd p q) x)
    (fun e f c d p q ↦ sl5Partial_comm c d e f (hY_cd p q) x)
    (fun e f c d p q ↦ sl5Partial_comm c d e f (hV_cd p q) x)
    (fun p q r s i j k l ↦ (isSL5SectionBilinear_iff_fourAntisymm _ _).mp
      (isSL5SectionBilinear_symm (hXV_sec1 r s p q)) x i j k l)
    (fun p q r s i j k l ↦
      (isSL5SectionBilinear_iff_fourAntisymm _ _).mp (hXY_sec1 p q r s) x i j k l)
    (fun p q i j k l ↦ (isSL5SectionSecondOrder_iff_fourAntisymm _).mp (hX_sec2 p q) x i j k l) a b
private lemma sl5GenLieDeriv_comb_eq (r₁ r₂ : ℝ)
    (hX_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ X y a b)) (hY_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ Y y a b))
    (hV_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ V y a b)) (hX_skew : ∀ y, (X y)ᵀ = -X y)
    (hY_skew : ∀ y, (Y y)ᵀ = -Y y) (hX_sec2 : ∀ a b, IsSL5SectionSecondOrder (fun y ↦ X y a b))
    (hY_sec2 : ∀ a b, IsSL5SectionSecondOrder (fun y ↦ Y y a b))
    (hXY_sec1 : ∀ a b c d, IsSL5SectionBilinear (fun y ↦ X y a b) (fun y ↦ Y y c d))
    (hXV_sec1 : ∀ a b c d, IsSL5SectionBilinear (fun y ↦ X y a b) (fun y ↦ V y c d))
    (hYV_sec1 : ∀ a b c d, IsSL5SectionBilinear (fun y ↦ Y y a b) (fun y ↦ V y c d))
    (x : SL5ExtSpace) : sl5GenLieDeriv (fun y ↦ r₁ • sl5GenLieDeriv X Y y +
      r₂ • sl5GenLieDeriv Y X y) V x = r₁ • (sl5GenLieDeriv X (sl5GenLieDeriv Y V) x -
      sl5GenLieDeriv Y (sl5GenLieDeriv X V) x) + r₂ • (sl5GenLieDeriv Y (sl5GenLieDeriv X V) x -
      sl5GenLieDeriv X (sl5GenLieDeriv Y V) x) := by
  have hlin {W₁ W₂ : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ}
      (hW₁ : ∀ p q, DifferentiableAt ℝ (fun y ↦ W₁ y p q) x)
      (hW₂ : ∀ p q, DifferentiableAt ℝ (fun y ↦ W₂ y p q) x) :
      sl5GenLieDeriv (fun y ↦ r₁ • W₁ y + r₂ • W₂ y) V x =
        r₁ • sl5GenLieDeriv W₁ V x + r₂ • sl5GenLieDeriv W₂ V x := by
    ext a b
    have hp c d p q : sl5Partial c d (fun y ↦ r₁ * W₁ y p q + r₂ * W₂ y p q) x =
        r₁ * sl5Partial c d (fun y ↦ W₁ y p q) x + r₂ * sl5Partial c d (fun y ↦ W₂ y p q) x := by
      rw [sl5Partial_add c d ((hW₁ p q).const_mul _) ((hW₂ p q).const_mul _),
        sl5Partial_smul c d _ (hW₁ p q), sl5Partial_smul c d _ (hW₂ p q)]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sl5GenLieDeriv_apply, hp,
      add_mul, mul_add, mul_left_comm, mul_assoc, sum_add_distrib, ← mul_sum]; ring
  have hd A B (hA : ∀ p q, ContDiff ℝ 2 (fun y ↦ A y p q))
      (hB : ∀ p q, ContDiff ℝ 2 (fun y ↦ B y p q)) p q :
      DifferentiableAt ℝ (fun y ↦ sl5GenLieDeriv A B y p q) x := by
    rw [show (fun y ↦ sl5GenLieDeriv A B y p q) = fun y ↦ glS (fun r s ↦ A y r s)
        (fun r s t u ↦ sl5Partial r s (fun z ↦ A z t u) y) (fun r s ↦ B y r s)
        (fun r s t u ↦ sl5Partial r s (fun z ↦ B z t u) y) p q from
      funext fun y ↦ sl5GenLieDeriv_eq_gl y p q]
    exact DifferentiableAt.fun_sum fun c _ ↦ DifferentiableAt.fun_sum fun d _ ↦
      diff_glInt hA hB p q c d x
  rw [hlin (hd X Y hX_cd hY_cd) (hd Y X hY_cd hX_cd),
    sl5GenLieDeriv_comm_eq_genLieDeriv hX_cd hY_cd hV_cd hX_skew hY_skew hX_sec2
      hXY_sec1 hXV_sec1 x,
    sl5GenLieDeriv_comm_eq_genLieDeriv hY_cd hX_cd hV_cd hY_skew hX_skew hY_sec2
      (fun p q r s ↦ isSL5SectionBilinear_symm (hXY_sec1 r s p q)) hYV_sec1 x]
end
/-- Symmetric-part triviality under the `SL(5)` section condition: `L̂_{L̂_X Y + L̂_Y X} V = 0`. -/
theorem sl5GenLieDeriv_symm_add_eq_zero {X Y V : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ}
    (hX_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ X y a b))
    (hY_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ Y y a b))
    (hV_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ V y a b))
    (hX_skew : ∀ y, (X y)ᵀ = -X y) (hY_skew : ∀ y, (Y y)ᵀ = -Y y)
    (hX_sec2 : ∀ a b, IsSL5SectionSecondOrder (fun y ↦ X y a b))
    (hY_sec2 : ∀ a b, IsSL5SectionSecondOrder (fun y ↦ Y y a b))
    (hXY_sec1 : ∀ a b c d, IsSL5SectionBilinear (fun y ↦ X y a b) (fun y ↦ Y y c d))
    (hXV_sec1 : ∀ a b c d, IsSL5SectionBilinear (fun y ↦ X y a b) (fun y ↦ V y c d))
    (hYV_sec1 : ∀ a b c d, IsSL5SectionBilinear (fun y ↦ Y y a b) (fun y ↦ V y c d)) :
    sl5GenLieDeriv (fun y ↦ sl5GenLieDeriv X Y y + sl5GenLieDeriv Y X y) V = 0 := by
  ext x a b
  have hc := congr_fun (congr_fun (sl5GenLieDeriv_comb_eq 1 1 hX_cd hY_cd hV_cd hX_skew hY_skew
    hX_sec2 hY_sec2 hXY_sec1 hXV_sec1 hYV_sec1 x) a) b
  simp only [one_smul] at hc; exact hc.trans (by simp)
/-- **`SL(5)` Courant Algebra Closure (`[L̂_X, L̂_Y] V = L̂_{[X, Y]_C} V`)**. -/
theorem sl5GenLieDeriv_comm_eq_courantBracket {X Y V : SL5ExtSpace → Matrix (Fin 5) (Fin 5) ℝ}
    (hX_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ X y a b))
    (hY_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ Y y a b))
    (hV_cd : ∀ a b, ContDiff ℝ 2 (fun y ↦ V y a b))
    (hX_skew : ∀ y, (X y)ᵀ = -X y) (hY_skew : ∀ y, (Y y)ᵀ = -Y y)
    (hX_sec2 : ∀ a b, IsSL5SectionSecondOrder (fun y ↦ X y a b))
    (hY_sec2 : ∀ a b, IsSL5SectionSecondOrder (fun y ↦ Y y a b))
    (hXY_sec1 : ∀ a b c d, IsSL5SectionBilinear (fun y ↦ X y a b) (fun y ↦ Y y c d))
    (hXV_sec1 : ∀ a b c d, IsSL5SectionBilinear (fun y ↦ X y a b) (fun y ↦ V y c d))
    (hYV_sec1 : ∀ a b c d, IsSL5SectionBilinear (fun y ↦ Y y a b) (fun y ↦ V y c d))
    (x : SL5ExtSpace) : sl5GenLieDeriv X (sl5GenLieDeriv Y V) x -
      sl5GenLieDeriv Y (sl5GenLieDeriv X V) x = sl5GenLieDeriv (sl5CourantBracket X Y) V x := by
  have hcb : sl5CourantBracket X Y =
      fun y ↦ (2⁻¹ : ℝ) • sl5GenLieDeriv X Y y + (-(2⁻¹ : ℝ)) • sl5GenLieDeriv Y X y := by
    ext y a b; simp [sl5CourantBracket_apply]; ring
  rw [hcb, sl5GenLieDeriv_comb_eq (2⁻¹ : ℝ) (-(2⁻¹ : ℝ)) hX_cd hY_cd hV_cd hX_skew hY_skew
    hX_sec2 hY_sec2 hXY_sec1 hXV_sec1 hYV_sec1 x]
  ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
end Papers.arxiv_2211_08286
end

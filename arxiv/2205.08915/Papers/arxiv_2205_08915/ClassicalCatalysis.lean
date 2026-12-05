module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Wilming, "Correlations in typicality
   and an affirmative solution to the exact catalytic entropy conjecture", arXiv:2205.08915
   (v1), https://arxiv.org/abs/2205.08915, DOI: https://doi.org/10.22331/q-2022-11-10-858.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Birkhoff
public import Papers.arxiv_2205_08915.ClassicalSubadditivity

/-!
# Classical Permutation Cancellation, Catalytic Shift, and Necessary Conditions

This module formalizes:

1. **Catalyst and tensor-power permutation cancellation**:
   `permEquivVec_of_sum_pow_eq`, `PermEquivVec.of_tensorVec_right`, and `PermEquivVec.of_piVec`.
2. **Classical catalytic shift construction**:
   `exists_catalyst_perm_of_piMarginal_majorizes`, converting multi-copy majorization
   `ClassicalMajorizes (piVec (n := n) p) P'` with uniform one-body marginals `piMarginal i P' = p'`
   into an exact finite-dimensional catalyst `(Fin m, q)` and permutation
   `σ : Equiv.Perm (α × Fin m)` (as well as its permutation-matrix form
   `σ.permMatrix ℝ *ᵥ tensorVec p q`).
3. **Classical catalytic mutual information identity and "only if" directions**:
   `classicalMutualInfo_catalyst_perm`,
   `shannonEntropyBase2_lt_and_vecRank_le_of_piMarginal_majorizes`, and
   `shannonEntropyBase2_lt_and_vecRank_le_of_catalyst_perm`.

## Main declarations

* `Papers.arxiv_2205_08915.permEquivVec_of_sum_pow_eq`,
  `Papers.arxiv_2205_08915.PermEquivVec.of_tensorVec_right`,
  `Papers.arxiv_2205_08915.PermEquivVec.of_piVec`
* `Papers.arxiv_2205_08915.exists_catalyst_perm_of_piMarginal_majorizes`
* `Papers.arxiv_2205_08915.classicalMutualInfo_catalyst_perm`,
  `Papers.arxiv_2205_08915.shannonEntropyBase2_lt_and_vecRank_le_of_piMarginal_majorizes`,
  `Papers.arxiv_2205_08915.shannonEntropyBase2_lt_and_vecRank_le_of_catalyst_perm`

## Source correspondence

Read against `exact_solution_cec.tex` (`arXiv:2205.08915v1`):

* Lines 201–210 (`\label{thm:classical}` classical catalytic shift construction and permutation
  matrix formulation): `exists_catalyst_perm_of_piMarginal_majorizes`,
  `shannonEntropyBase2_lt_and_vecRank_le_of_catalyst_perm`.
* Line 220 (exact mutual information between catalyst and final state):
  `classicalMutualInfo_catalyst_perm`.
* Lines 311–320 (`\label{eq:mutual_info}` classical "only if" proof):
  `PermEquivVec.of_piVec`, `shannonEntropyBase2_lt_and_vecRank_le_of_piMarginal_majorizes`.

## Formalization Notes

None.
-/

public section

open Finset Function InformationTheory Matrix ProbabilityTheory

namespace Papers.arxiv_2205_08915

/-! ### 1. Catalyst and tensor-power permutation cancellation -/

section PermutationCancellation

variable {α β : Type*}

private lemma eq_first_of_antitone_sum_pow_eq {m : ℕ} {u v : Fin (m + 1) → ℝ}
    (hu_anti : Antitone u) (hv_anti : Antitone v) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hpow : ∀ k : ℕ, ∑ i : Fin (m + 1), (u i) ^ (k + 1) = ∑ i : Fin (m + 1), (v i) ^ (k + 1)) :
    u 0 = v 0 := by
  have hle_of : ∀ {a b : Fin (m + 1) → ℝ}, Antitone a → (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      (∀ k : ℕ, ∑ i : Fin (m + 1), (a i) ^ (k + 1) = ∑ i : Fin (m + 1), (b i) ^ (k + 1)) →
      b 0 ≤ a 0 := by
    intro a b ha ha0 hb0 hsum
    by_contra hlt
    push Not at hlt
    have hb0_pos : 0 < b 0 := (ha0 0).trans_lt hlt
    have hr_nonneg : 0 ≤ a 0 / b 0 := div_nonneg (ha0 0) hb0_pos.le
    have hr_lt_one : a 0 / b 0 < 1 := (div_lt_one hb0_pos).mpr hlt
    have hM_pos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hM_pos) hr_lt_one
    have hk_succ : (a 0 / b 0) ^ (k + 1) < ((m + 1 : ℕ) : ℝ)⁻¹ := by
      calc (a 0 / b 0) ^ (k + 1)
          = (a 0 / b 0) ^ k * (a 0 / b 0) := pow_succ (a 0 / b 0) k
        _ ≤ (a 0 / b 0) ^ k * 1 :=
            mul_le_mul_of_nonneg_left hr_lt_one.le (pow_nonneg hr_nonneg k)
        _ < ((m + 1 : ℕ) : ℝ)⁻¹ := by linarith
    have h_ub : ∑ i : Fin (m + 1), (a i) ^ (k + 1) ≤ ((m + 1 : ℕ) : ℝ) * (a 0) ^ (k + 1) := by
      calc ∑ i : Fin (m + 1), (a i) ^ (k + 1)
          ≤ ∑ _i : Fin (m + 1), (a 0) ^ (k + 1) :=
            sum_le_sum fun i _ ↦ pow_le_pow_left₀ (ha0 i) (ha (Fin.zero_le i)) (k + 1)
        _ = ((m + 1 : ℕ) : ℝ) * (a 0) ^ (k + 1) := by simp [sum_const, nsmul_eq_mul]
    have h_lb : (b 0) ^ (k + 1) ≤ ∑ i : Fin (m + 1), (b i) ^ (k + 1) :=
      single_le_sum (fun i _ ↦ pow_nonneg (hb0 i) (k + 1)) (mem_univ 0)
    have h_ineq : (b 0) ^ (k + 1) ≤ ((m + 1 : ℕ) : ℝ) * (a 0) ^ (k + 1) := by linarith [hsum k]
    have h1 : (a 0) ^ (k + 1) / (b 0) ^ (k + 1) < 1 / ((m + 1 : ℕ) : ℝ) := by
      simpa [div_pow, one_div] using hk_succ
    rw [div_lt_div_iff₀ (pow_pos hb0_pos (k + 1)) hM_pos, one_mul, mul_comm] at h1
    linarith
  exact le_antisymm (hle_of hv_anti hv0 hu0 fun k ↦ (hpow k).symm)
    (hle_of hu_anti hu0 hv0 hpow)

private lemma eq_of_antitone_sum_pow_eq :
    ∀ {d : ℕ} {u v : Fin d → ℝ},
      Antitone u → Antitone v → (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
      (∀ k : ℕ, ∑ i : Fin d, (u i) ^ (k + 1) = ∑ i : Fin d, (v i) ^ (k + 1)) →
      u = v
  | 0, u, v, _, _, _, _, _ => Subsingleton.elim u v
  | m + 1, u, v, hu_anti, hv_anti, hu0, hv0, hpow => by
      have h0 : u 0 = v 0 := eq_first_of_antitone_sum_pow_eq hu_anti hv_anti hu0 hv0 hpow
      have hsucc_pow : ∀ k : ℕ,
          ∑ i : Fin m, (u i.succ) ^ (k + 1) = ∑ i : Fin m, (v i.succ) ^ (k + 1) := fun k ↦ by
        have hk := hpow k
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h0] at hk
        linarith
      have hsucc : u ∘ Fin.succ = v ∘ Fin.succ :=
        eq_of_antitone_sum_pow_eq
          (hu_anti.comp_monotone Fin.strictMono_succ.monotone)
          (hv_anti.comp_monotone Fin.strictMono_succ.monotone)
          (fun i ↦ hu0 i.succ) (fun i ↦ hv0 i.succ) hsucc_pow
      ext i
      exact Fin.cases h0 (fun j ↦ congr_fun hsucc j) i

/-- Two nonnegative tuples on a finite type `α` with equal positive-integer power sums are
permutation-equivalent. -/
theorem permEquivVec_of_sum_pow_eq [Fintype α] {p p' : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hp' : ∀ a, 0 ≤ p' a)
    (hpow : ∀ k : ℕ, ∑ a : α, (p a) ^ (k + 1) = ∑ a : α, (p' a) ^ (k + 1)) :
    PermEquivVec p p' := by
  let e := Fintype.equivFin α
  rw [← permEquivVec_comp_equiv_iff e.symm, permEquivVec_fin_iff_decSort_eq]
  let x := p ∘ e.symm
  let y := p' ∘ e.symm
  have hdec_nonneg : ∀ (z : Fin (Fintype.card α) → ℝ), (∀ i, 0 ≤ z i) →
      ∀ i, 0 ≤ TauCeti.decSort z i := fun z hz i ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc]
    exact hz _
  have hdec_sum : ∀ (z : Fin (Fintype.card α) → ℝ) (k : ℕ),
      ∑ i, (TauCeti.decSort z i) ^ (k + 1) = ∑ i, (z i) ^ (k + 1) := fun z k ↦ by
    have hcomp : (fun i ↦ (TauCeti.decSort z i) ^ (k + 1)) =
        (fun i ↦ (z i) ^ (k + 1)) ∘ Tuple.sortDesc z := by
      ext i
      simp [TauCeti.decSort_eq_comp_sortDesc]
    rw [hcomp]
    exact Equiv.sum_comp (Tuple.sortDesc z) (fun i ↦ (z i) ^ (k + 1))
  refine eq_of_antitone_sum_pow_eq (TauCeti.decSort_antitone x) (TauCeti.decSort_antitone y)
    (hdec_nonneg x fun i ↦ hp (e.symm i)) (hdec_nonneg y fun i ↦ hp' (e.symm i)) fun k ↦ ?_
  rw [hdec_sum, hdec_sum]
  dsimp only [x, y, Function.comp_apply]
  rw [Equiv.sum_comp e.symm (fun a ↦ (p a) ^ (k + 1)),
    Equiv.sum_comp e.symm (fun a ↦ (p' a) ^ (k + 1)), hpow k]

/-- Catalyst permutation cancellation (`p ⊗ q ~ p' ⊗ q → p ~ p'`):
if `p, p' : α → ℝ` are nonnegative and `q : β → ℝ` is a probability distribution, then
`PermEquivVec (tensorVec p q) (tensorVec p' q)` implies `PermEquivVec p p'`. -/
theorem PermEquivVec.of_tensorVec_right [Finite α] [Fintype β] {p p' : α → ℝ} {q : β → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hp' : ∀ a, 0 ≤ p' a) (hq : IsProbDist q)
    (hperm : PermEquivVec (tensorVec p q) (tensorVec p' q)) :
    PermEquivVec p p' := by
  cases nonempty_fintype α
  refine permEquivVec_of_sum_pow_eq hp hp' fun k ↦ ?_
  have hsum := hperm.sum_comp_eq (fun t : ℝ ↦ t ^ (k + 1))
  have hfact : ∀ r : α → ℝ,
      (∑ x : α × β, (tensorVec r q x) ^ (k + 1)) =
        (∑ a : α, (r a) ^ (k + 1)) * (∑ b : β, (q b) ^ (k + 1)) := fun r ↦ by
    rw [Fintype.sum_prod_type]
    simp only [tensorVec_apply, mul_pow, ← mul_sum, ← sum_mul]
  rw [hfact p, hfact p'] at hsum
  obtain ⟨b₀, hb₀⟩ := hq.exists_pos
  have hq_pos : 0 < ∑ b : β, (q b) ^ (k + 1) :=
    (pow_pos hb₀ (k + 1)).trans_le
      (single_le_sum (fun b _ ↦ pow_nonneg (hq.nonneg b) (k + 1)) (mem_univ b₀))
  exact mul_right_cancel₀ hq_pos.ne' hsum

/-- Tensor-power permutation cancellation (`p^{⊗ n} ~ p'^{⊗ n} → p ~ p'`):
for `0 < n` and nonnegative tuples `p, p' : α → ℝ`,
`PermEquivVec (piVec (n := n) p) (piVec (n := n) p')` implies `PermEquivVec p p'`. -/
theorem PermEquivVec.of_piVec [Finite α] {n : ℕ} {p p' : α → ℝ}
    (hn : 0 < n) (hp : ∀ a, 0 ≤ p a) (hp' : ∀ a, 0 ≤ p' a)
    (hperm : PermEquivVec (piVec (n := n) p) (piVec (n := n) p')) :
    PermEquivVec p p' := by
  cases nonempty_fintype α
  refine permEquivVec_of_sum_pow_eq hp hp' fun k ↦ ?_
  have hsum := hperm.sum_comp_eq (fun t : ℝ ↦ t ^ (k + 1))
  have hfact : ∀ r : α → ℝ,
      (∑ ω : Fin n → α, (piVec (n := n) r ω) ^ (k + 1)) =
        (∑ a : α, (r a) ^ (k + 1)) ^ n := fun r ↦ by
    have hprod : ∀ ω : Fin n → α,
        (piVec (n := n) r ω) ^ (k + 1) = ∏ i : Fin n, (r (ω i)) ^ (k + 1) := fun ω ↦ by
      rw [piVec_apply, ← prod_pow]
    simp_rw [hprod]
    rw [sum_prod_pi (fun _ a ↦ (r a) ^ (k + 1)), prod_const, card_fin]
  rw [hfact p, hfact p'] at hsum
  exact (pow_left_inj₀ (sum_nonneg fun a _ ↦ pow_nonneg (hp a) (k + 1))
    (sum_nonneg fun a _ ↦ pow_nonneg (hp' a) (k + 1)) hn.ne').mp hsum

end PermutationCancellation

/-! ### 2. Classical catalytic shift construction -/

section CatalyticShift

variable {α : Type*}

private abbrev ShiftCat (α : Type*) (n m_w : ℕ) : Type _ :=
  Fin m_w × Σ r : Fin n, ({i : Fin n // i ≠ r} → α)

private def tailAgree {n : ℕ} (r : Fin n) (y : {i : Fin n // i ≠ r} → α) (τ : Fin n → α) : Prop :=
  ∀ i : {i : Fin n // i ≠ r}, r < i.1 → τ i.1 = y i

private instance [DecidableEq α] {n : ℕ} (r : Fin n) (y : {i : Fin n // i ≠ r} → α)
    (τ : Fin n → α) : Decidable (tailAgree r y τ) := by
  unfold tailAgree
  infer_instance

private def shiftEquiv (α : Type*) (n m_w : ℕ) :
    α × ShiftCat α n m_w ≃ Fin n × Fin m_w × (Fin n → α) where
  toFun := fun ⟨a, ⟨k, ⟨r, y⟩⟩⟩ ↦ (r, k, fun i ↦ if h : i = r then a else y ⟨i, h⟩)
  invFun := fun ⟨r, k, ω⟩ ↦ (ω r, ⟨k, ⟨r, fun i ↦ ω i.1⟩⟩)
  left_inv := fun ⟨a, ⟨k, ⟨r, y⟩⟩⟩ ↦ by
    have h2 : (fun i : {i : Fin n // i ≠ r} ↦ if h : i.1 = r then a else y ⟨i.1, h⟩) = y := by
      ext ⟨i, hi⟩
      simp [hi]
    simp only [↓reduceDIte, h2]
  right_inv := fun ⟨r, k, ω⟩ ↦ by
    have h1 : (fun i : Fin n ↦ if h : i = r then ω r else ω i) = ω := by
      ext i
      by_cases h : i = r <;> simp [h]
    simp only [h1]

private def shiftStepPerm {n m_w : ℕ} (hn : 0 < n) (π : Fin m_w → Equiv.Perm (Fin n → α)) :
    Equiv.Perm (Fin n × Fin m_w × (Fin n → α)) where
  toFun := fun ⟨r, k, ω⟩ ↦
    if r.val = 0 then (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, k, π k ω)
    else (⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩, k, ω)
  invFun := fun ⟨s, k, ω⟩ ↦
    if hs : s.val + 1 < n then (⟨s.val + 1, hs⟩, k, ω) else (⟨0, hn⟩, k, (π k).symm ω)
  left_inv := fun ⟨r, k, ω⟩ ↦ by
    by_cases hr : r.val = 0
    · have hnot : ¬ (n - 1 + 1 < n) := by omega
      simp [hr, hnot, show (⟨0, hn⟩ : Fin n) = r from Fin.ext hr.symm]
    · have hlt : r.val - 1 + 1 < n := by omega
      simp [hr, hlt, show (⟨r.val - 1 + 1, hlt⟩ : Fin n) = r by ext; dsimp; omega]
  right_inv := fun ⟨s, k, ω⟩ ↦ by
    by_cases hs : s.val + 1 < n
    · simp [hs]
    · have hseq : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) = s := by
        ext
        dsimp
        have := s.isLt
        omega
      simp [hs, hseq]

private lemma mul_prod_subtype_ne_eq_prod_univ {n : ℕ} (s : Fin n) (f : Fin n → ℝ) :
    f s * (∏ i : {i : Fin n // i ≠ s}, f i.1) = ∏ j : Fin n, f j := by
  rw [(prod_subtype (univ.erase s) (fun j ↦ by simp) f).symm, mul_prod_erase univ f (mem_univ s)]

private lemma prod_subtype_ne_eq_prod_univ_of_eq_one {n : ℕ} (s : Fin n) (f : Fin n → ℝ)
    (hfs : f s = 1) : (∏ i : {i : Fin n // i ≠ s}, f i.1) = ∏ j : Fin n, f j := by
  rw [← mul_prod_subtype_ne_eq_prod_univ s f, hfs, one_mul]

private noncomputable def shiftCatProb [Fintype α] [DecidableEq α] {n m_w : ℕ}
    (p : α → ℝ) (w : Fin m_w → ℝ) (π : Fin m_w → Equiv.Perm (Fin n → α)) :
    ShiftCat α n m_w → ℝ := fun ⟨k, ⟨r, y⟩⟩ ↦
  (n : ℝ)⁻¹ * w k * (∏ i : {i : Fin n // i ≠ r}, if i.1 < r then p (y i) else 1) *
    (∑ τ : Fin n → α, if tailAgree r y τ then piVec p (π k τ) else 0)

private def shiftJointPerm {n m_w : ℕ} (hn : 0 < n) (π : Fin m_w → Equiv.Perm (Fin n → α)) :
    Equiv.Perm (α × ShiftCat α n m_w) :=
  (shiftEquiv α n m_w).trans ((shiftStepPerm hn π).trans (shiftEquiv α n m_w).symm)

private lemma tensorVec_comp_shiftJointPerm_apply [Fintype α] [DecidableEq α] {n m_w : ℕ}
    (hn : 0 < n) {p : α → ℝ} (hp : IsProbDist p) (w : Fin m_w → ℝ)
    (π : Fin m_w → Equiv.Perm (Fin n → α))
    (a : α) (k : Fin m_w) (r : Fin n) (y : {i : Fin n // i ≠ r} → α) :
    ((tensorVec p (shiftCatProb p w π)) ∘ shiftJointPerm hn π) (a, ⟨k, ⟨r, y⟩⟩) =
      (n : ℝ)⁻¹ * w k *
        (∏ i : {i : Fin n // i ≠ r}, if i.1 < r then p (y i) else 1) *
        (∑ τ : Fin n → α, if τ r = a ∧ tailAgree r y τ then piVec p (π k τ) else 0) := by
  set ω : Fin n → α := fun i ↦ if h : i = r then a else y ⟨i, h⟩
  have hω_r : ω r = a := by simp [ω]
  have hω_ne : ∀ i : {i : Fin n // i ≠ r}, ω i.1 = y i := fun ⟨i, hi⟩ ↦ by simp [ω, hi]
  have hrhs_prod : (∏ i : {i : Fin n // i ≠ r}, if i.1 < r then p (y i) else 1) =
      ∏ j : Fin n, if j < r then p (ω j) else 1 := by
    rw [← prod_subtype_ne_eq_prod_univ_of_eq_one r
      (fun j ↦ if j < r then p (ω j) else 1) (by simp)]
    exact prod_congr rfl fun i _ ↦ by rw [hω_ne i]
  have hrhs_cond : ∀ τ : Fin n → α,
      (τ r = a ∧ tailAgree r y τ) ↔ (∀ j : Fin n, r ≤ j → τ j = ω j) := fun τ ↦
    ⟨fun ⟨hτr, hτy⟩ j hrj ↦ by
      by_cases hjr : j = r
      · subst hjr; exact hτr.trans hω_r.symm
      · exact (hτy ⟨j, hjr⟩ (lt_of_le_of_ne hrj (Ne.symm hjr))).trans (hω_ne ⟨j, hjr⟩).symm,
     fun hτ ↦ ⟨(hτ r le_rfl).trans hω_r, fun i hri ↦ (hτ i.1 hri.le).trans (hω_ne i)⟩⟩
  simp_rw [hrhs_prod, hrhs_cond]
  change tensorVec p (shiftCatProb p w π)
    ((shiftEquiv α n m_w).symm (shiftStepPerm hn π (r, k, ω))) = _
  by_cases hr0 : r.val = 0
  · set r_last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    rw [show shiftStepPerm hn π (r, k, ω) = (r_last, k, π k ω) by
      simp [shiftStepPerm, hr0, r_last]]
    rw [tensorVec_apply]
    change p (π k ω r_last) *
      ((n : ℝ)⁻¹ * w k *
        (∏ i : {i : Fin n // i ≠ r_last}, if i.1 < r_last then p (π k ω i.1) else 1) *
        (∑ τ : Fin n → α,
          if tailAgree r_last (fun i ↦ π k ω i.1) τ then piVec p (π k τ) else 0)) = _
    have hlt_last : ∀ i : {i : Fin n // i ≠ r_last}, i.1 < r_last := by
      rintro ⟨i, hi⟩
      rw [Fin.lt_def]
      have hi_ne : i.val ≠ n - 1 := fun h ↦ hi (Fin.ext h)
      have := i.isLt
      dsimp [r_last]
      omega
    have hlhs_prod : p (π k ω r_last) *
        (∏ i : {i : Fin n // i ≠ r_last}, if i.1 < r_last then p (π k ω i.1) else 1) =
        piVec p (π k ω) := by
      have hcongr : (∏ i : {i : Fin n // i ≠ r_last},
          if i.1 < r_last then p (π k ω i.1) else 1) =
          ∏ i : {i : Fin n // i ≠ r_last}, p (π k ω i.1) :=
        prod_congr rfl fun i _ ↦ by simp [hlt_last i]
      rw [hcongr, mul_prod_subtype_ne_eq_prod_univ r_last (fun j ↦ p (π k ω j)), piVec_apply]
    have hlhs_sum : (∑ τ : Fin n → α,
        if tailAgree r_last (fun i ↦ π k ω i.1) τ then piVec p (π k τ) else 0) = 1 := by
      have htrue : ∀ τ : Fin n → α, tailAgree r_last (fun i ↦ π k ω i.1) τ :=
        fun _ i hi ↦ absurd hi (not_lt_of_gt (hlt_last i))
      simp_rw [htrue, ite_true]
      exact (isProbDist_comp_perm (isProbDist_piVec hp) (π k)).sum_eq_one
    have hr0_prod : (∏ j : Fin n, if j < r then p (ω j) else 1) = 1 :=
      prod_eq_one fun j _ ↦ by
        have hnot : ¬ (j < r) := by rw [Fin.lt_def, hr0]; exact Nat.not_lt_zero j.val
        simp [hnot]
    have hr0_sum : (∑ τ : Fin n → α,
        if ∀ j : Fin n, r ≤ j → τ j = ω j then piVec p (π k τ) else 0) =
        piVec p (π k ω) := by
      have hiff : ∀ τ : Fin n → α, (∀ j : Fin n, r ≤ j → τ j = ω j) ↔ τ = ω := fun τ ↦
        ⟨fun h ↦ funext fun j ↦ h j (Fin.le_def.mpr (by rw [hr0]; exact Nat.zero_le _)),
         fun h j _ ↦ by rw [h]⟩
      simp_rw [hiff]
      simp
    rw [hlhs_sum, mul_one, hr0_prod, mul_one, hr0_sum]
    calc p (π k ω r_last) * ((n : ℝ)⁻¹ * w k *
          ∏ i : {i : Fin n // i ≠ r_last}, if i.1 < r_last then p (π k ω i.1) else 1)
        = (n : ℝ)⁻¹ * w k * (p (π k ω r_last) *
            ∏ i : {i : Fin n // i ≠ r_last}, if i.1 < r_last then p (π k ω i.1) else 1) := by ring
      _ = (n : ℝ)⁻¹ * w k * piVec p (π k ω) := by rw [hlhs_prod]
  · set r_prev : Fin n := ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩
    rw [show shiftStepPerm hn π (r, k, ω) = (r_prev, k, ω) by simp [shiftStepPerm, hr0, r_prev]]
    rw [tensorVec_apply]
    change p (ω r_prev) *
      ((n : ℝ)⁻¹ * w k *
        (∏ i : {i : Fin n // i ≠ r_prev}, if i.1 < r_prev then p (ω i.1) else 1) *
        (∑ τ : Fin n → α,
          if tailAgree r_prev (fun i ↦ ω i.1) τ then piVec p (π k τ) else 0)) = _
    have hlhs_prod : p (ω r_prev) *
        (∏ i : {i : Fin n // i ≠ r_prev}, if i.1 < r_prev then p (ω i.1) else 1) =
        ∏ j : Fin n, if j < r then p (ω j) else 1 := by
      let f : Fin n → ℝ := fun j ↦ if j < r then p (ω j) else 1
      have hlt_prev : r_prev < r := Fin.lt_def.mpr (by dsimp [r_prev]; omega)
      have hf_prev : f r_prev = p (ω r_prev) := by simp [f, hlt_prev]
      have hf_ne : ∀ i : {i : Fin n // i ≠ r_prev},
          (if i.1 < r_prev then p (ω i.1) else 1) = f i.1 := by
        rintro ⟨i, hi⟩
        have hi_ne : i.val ≠ r.val - 1 := fun h ↦ hi (Fin.ext h)
        have hlt_iff : i < r_prev ↔ i < r := by simp only [Fin.lt_def, r_prev]; omega
        simp only [f, hlt_iff]
      rw [← hf_prev, prod_congr rfl fun i _ ↦ hf_ne i]
      exact mul_prod_subtype_ne_eq_prod_univ r_prev f
    have hlhs_cond : ∀ τ : Fin n → α,
        tailAgree r_prev (fun i ↦ ω i.1) τ ↔ (∀ j : Fin n, r ≤ j → τ j = ω j) := fun τ ↦
      ⟨fun h j hrj ↦ by
        have hgt : r_prev < j := Fin.lt_def.mpr (by
          have := Fin.le_def.mp hrj
          dsimp [r_prev]
          omega)
        exact h ⟨j, hgt.ne'⟩ hgt,
       fun h i hgt ↦ h i.1 (Fin.le_def.mpr (by
        have := Fin.lt_def.mp hgt
        dsimp [r_prev] at this
        omega))⟩
    simp_rw [hlhs_cond]
    calc p (ω r_prev) * ((n : ℝ)⁻¹ * w k *
          (∏ i : {i : Fin n // i ≠ r_prev}, if i.1 < r_prev then p (ω i.1) else 1) *
          (∑ τ : Fin n → α, if ∀ j : Fin n, r ≤ j → τ j = ω j then piVec p (π k τ) else 0))
        = (n : ℝ)⁻¹ * w k * (p (ω r_prev) *
            ∏ i : {i : Fin n // i ≠ r_prev}, if i.1 < r_prev then p (ω i.1) else 1) *
          (∑ τ : Fin n → α, if ∀ j : Fin n, r ≤ j → τ j = ω j then piVec p (π k τ) else 0) := by
          ring
      _ = _ := by rw [hlhs_prod]

private lemma marginalLeft_shiftJointPerm [Fintype α] [DecidableEq α] {n m_w : ℕ}
    (hn : 0 < n) {p : α → ℝ} (hp : IsProbDist p) (w : Fin m_w → ℝ)
    (π : Fin m_w → Equiv.Perm (Fin n → α)) :
    marginalLeft ((tensorVec p (shiftCatProb p w π)) ∘ shiftJointPerm hn π) =
      shiftCatProb p w π := by
  ext ⟨k, ⟨r, y⟩⟩
  simp only [marginalLeft_apply]
  simp_rw [tensorVec_comp_shiftJointPerm_apply hn hp w π _ k r y, ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun τ _ ↦ ?_
  by_cases hτ : tailAgree r y τ <;> simp [hτ]

private lemma sum_prod_ite_tail_eq_one [Fintype α] [DecidableEq α] {n : ℕ}
    {p : α → ℝ} (hp : IsProbDist p) (r : Fin n) (τ : Fin n → α) :
    (∑ y : {i : Fin n // i ≠ r} → α,
      (∏ i : {i : Fin n // i ≠ r}, if i.1 < r then p (y i) else 1) *
        (if tailAgree r y τ then (1 : ℝ) else 0)) = 1 := by
  let g : {i : Fin n // i ≠ r} → α → ℝ := fun i x ↦
    if i.1 < r then p x else (if τ i.1 = x then 1 else 0)
  have hterm : ∀ y : {i : Fin n // i ≠ r} → α,
      (∏ i : {i : Fin n // i ≠ r}, if i.1 < r then p (y i) else 1) *
        (if tailAgree r y τ then (1 : ℝ) else 0) =
      ∏ i : {i : Fin n // i ≠ r}, g i (y i) := fun y ↦ by
    by_cases hy : tailAgree r y τ
    · simp only [hy, ↓reduceIte, mul_one]
      refine prod_congr rfl fun i _ ↦ ?_
      by_cases hlt : i.1 < r
      · simp [g, hlt]
      · simp [g, hlt, hy i (lt_of_le_of_ne (not_lt.mp hlt) i.2.symm)]
    · simp only [hy, ↓reduceIte, mul_zero]
      unfold tailAgree at hy
      push Not at hy
      obtain ⟨i₀, hi₀_gt, hi₀_ne⟩ := hy
      exact (prod_eq_zero (mem_univ i₀) (by simp [g, not_lt_of_gt hi₀_gt, hi₀_ne])).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  refine prod_eq_one fun i _ ↦ ?_
  by_cases hlt : i.1 < r <;> simp [g, hlt, hp.sum_eq_one]

private lemma marginalRight_shiftJointPerm [Fintype α] [DecidableEq α] {n m_w : ℕ}
    (hn : 0 < n) {p p' : α → ℝ} {P' : (Fin n → α) → ℝ} (hp : IsProbDist p)
    (w : Fin m_w → ℝ) (π : Fin m_w → Equiv.Perm (Fin n → α))
    (hP' : P' = fun ω ↦ ∑ k : Fin m_w, w k * piVec p (π k ω))
    (hmarg : ∀ i : Fin n, piMarginal i P' = p') :
    marginalRight ((tensorVec p (shiftCatProb p w π)) ∘ shiftJointPerm hn π) = p' := by
  ext a
  simp only [marginalRight_apply]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ (k : Fin m_w) (r : Fin n),
      (∑ y : {i : Fin n // i ≠ r} → α,
        ((tensorVec p (shiftCatProb p w π)) ∘ shiftJointPerm hn π) (a, ⟨k, ⟨r, y⟩⟩)) =
      (n : ℝ)⁻¹ * w k * ∑ τ : Fin n → α, if τ r = a then piVec p (π k τ) else 0 := fun k r ↦ by
    have hstep1 : (∑ y : {i : Fin n // i ≠ r} → α,
          ((tensorVec p (shiftCatProb p w π)) ∘ shiftJointPerm hn π) (a, ⟨k, ⟨r, y⟩⟩)) =
        (n : ℝ)⁻¹ * w k * ∑ y : {i : Fin n // i ≠ r} → α,
          (∏ i : {i : Fin n // i ≠ r}, if i.1 < r then p (y i) else 1) *
            (∑ τ : Fin n → α, if τ r = a ∧ tailAgree r y τ then piVec p (π k τ) else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [tensorVec_comp_shiftJointPerm_apply hn hp w π a k r y, mul_assoc]
    rw [hstep1]
    congr 1
    have hsplit : ∀ (y : {i : Fin n // i ≠ r} → α),
        (∏ i : {i : Fin n // i ≠ r}, if i.1 < r then p (y i) else 1) *
          (∑ τ : Fin n → α, if τ r = a ∧ tailAgree r y τ then piVec p (π k τ) else 0) =
        ∑ τ : Fin n → α, (if τ r = a then piVec p (π k τ) else 0) *
          ((∏ i : {i : Fin n // i ≠ r}, if i.1 < r then p (y i) else 1) *
            (if tailAgree r y τ then 1 else 0)) := fun y ↦ by
      rw [mul_sum]
      refine sum_congr rfl fun τ _ ↦ ?_
      by_cases h1 : τ r = a <;> by_cases h2 : tailAgree r y τ
      · simp [h1, h2]; ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [sum_congr rfl fun y _ ↦ hsplit y, sum_comm]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [← mul_sum, sum_prod_ite_tail_eq_one hp r τ, mul_one]
  have hsigma : ∀ k : Fin m_w,
      (∑ s : Σ r : Fin n, ({i : Fin n // i ≠ r} → α),
        ((tensorVec p (shiftCatProb p w π)) ∘ shiftJointPerm hn π) (a, ⟨k, s⟩)) =
      ∑ r : Fin n, (n : ℝ)⁻¹ * w k *
        ∑ τ : Fin n → α, if τ r = a then piVec p (π k τ) else 0 := fun k ↦ by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun r _ ↦ hinner k r
  simp_rw [hsigma]
  rw [sum_comm]
  have h_each_r : ∀ r : Fin n,
      (∑ k : Fin m_w, (n : ℝ)⁻¹ * w k *
        ∑ τ : Fin n → α, if τ r = a then piVec p (π k τ) else 0) = (n : ℝ)⁻¹ * p' a := fun r ↦ by
    have h1 : (∑ k : Fin m_w, (n : ℝ)⁻¹ * w k *
        ∑ τ : Fin n → α, if τ r = a then piVec p (π k τ) else 0) =
        (n : ℝ)⁻¹ * piMarginal r P' a := by
      simp_rw [mul_assoc, ← mul_sum]
      congr 1
      simp only [piMarginal_apply, hP']
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun τ _ ↦ ?_
      by_cases h : τ r = a <;> simp [h]
    rw [h1, hmarg r]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [h_each_r]
  simp [sum_const, nsmul_eq_mul, hn_ne]

/-- Classical catalytic shift construction: if `0 < n`, `p, p' : α → ℝ` are probability
distributions, and `P' : (Fin n → α) → ℝ` satisfies `ClassicalMajorizes (piVec (n := n) p) P'` and
`∀ i : Fin n, piMarginal i P' = p'`, then there exist `m > 0`, a catalyst probability distribution
`q : Fin m → ℝ`, and a permutation `σ : Equiv.Perm (α × Fin m)` such that
`marginalLeft ((tensorVec p q) ∘ σ) = q` and `marginalRight ((tensorVec p q) ∘ σ) = p'`. -/
theorem exists_catalyst_perm_of_piMarginal_majorizes [Fintype α] [DecidableEq α] {n : ℕ}
    {p p' : α → ℝ} {P' : (Fin n → α) → ℝ} (hn : 0 < n)
    (hp : IsProbDist p) (hp' : IsProbDist p')
    (hmaj : ClassicalMajorizes (piVec (n := n) p) P')
    (hmarg : ∀ i : Fin n, piMarginal i P' = p') :
    ∃ (m : ℕ) (q : Fin m → ℝ) (σ : Equiv.Perm (α × Fin m)),
      0 < m ∧ IsProbDist q ∧
        marginalLeft ((tensorVec p q) ∘ σ) = q ∧
        marginalRight ((tensorVec p q) ∘ σ) = p' := by
  obtain ⟨m_w, w, π, _, hw, hP'⟩ := classicalMajorizes_iff_exists_perm_weights.mp hmaj
  set q₀ : ShiftCat α n m_w → ℝ := shiftCatProb p w π
  set σ₀ : Equiv.Perm (α × ShiftCat α n m_w) := shiftJointPerm hn π
  have hleft₀ : marginalLeft ((tensorVec p q₀) ∘ σ₀) = q₀ := marginalLeft_shiftJointPerm hn hp w π
  have hright₀ : marginalRight ((tensorVec p q₀) ∘ σ₀) = p' :=
    marginalRight_shiftJointPerm hn hp w π hP' hmarg
  have hq₀_nonneg : ∀ c : ShiftCat α n m_w, 0 ≤ q₀ c := fun ⟨k, ⟨r, y⟩⟩ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (hw.nonneg k))
      (prod_nonneg fun i _ ↦ by split_ifs <;> [exact hp.nonneg (y i); exact zero_le_one]))
      (sum_nonneg fun τ _ ↦ by
        split_ifs
        · exact (isProbDist_comp_perm (isProbDist_piVec hp) (π k)).nonneg τ
        · exact le_rfl)
  have hq₀_sum : ∑ c : ShiftCat α n m_w, q₀ c = 1 := by
    calc ∑ c : ShiftCat α n m_w, q₀ c
        = ∑ c : ShiftCat α n m_w, marginalLeft ((tensorVec p q₀) ∘ σ₀) c := by rw [hleft₀]
      _ = ∑ a : α, marginalRight ((tensorVec p q₀) ∘ σ₀) a := by
          simp only [marginalLeft_apply, marginalRight_apply]
          exact sum_comm
      _ = ∑ a : α, p' a := by rw [hright₀]
      _ = 1 := hp'.sum_eq_one
  have hq₀ : IsProbDist q₀ := ProbabilityTheory.isProbDist_iff.mpr ⟨hq₀_nonneg, hq₀_sum⟩
  let m := Fintype.card (ShiftCat α n m_w)
  let e : ShiftCat α n m_w ≃ Fin m := Fintype.equivFin (ShiftCat α n m_w)
  let eProd : α × ShiftCat α n m_w ≃ α × Fin m := (Equiv.refl α).prodCongr e
  set q : Fin m → ℝ := q₀ ∘ e.symm
  set σ : Equiv.Perm (α × Fin m) := eProd.symm.trans (σ₀.trans eProd)
  have hq : IsProbDist q := hq₀.comp_equiv e.symm
  have hm : 0 < m := let ⟨j, _⟩ := hq.exists_pos; Fin.pos j
  have htensor_comp : ∀ (a : α) (j : Fin m),
      ((tensorVec p q) ∘ σ) (a, j) = ((tensorVec p q₀) ∘ σ₀) (a, e.symm j) := fun a j ↦ by
    rcases σ₀ (a, e.symm j) with ⟨a', c'⟩
    change tensorVec p q (eProd (σ₀ (a, e.symm j))) = tensorVec p q₀ (σ₀ (a, e.symm j))
    simp [eProd, q, tensorVec_apply]
  refine ⟨m, q, σ, hm, hq, ?_, ?_⟩
  · ext j
    rw [marginalLeft_apply]
    simp only [htensor_comp]
    rw [← marginalLeft_apply, hleft₀]
    rfl
  · ext a
    rw [marginalRight_apply]
    simp only [htensor_comp]
    rw [Equiv.sum_comp e.symm fun c ↦ ((tensorVec p q₀) ∘ σ₀) (a, c), ← marginalRight_apply,
      hright₀]

end CatalyticShift

/-! ### 3. Classical mutual information identity and necessary conditions -/

section NecessaryConditions

variable {α β : Type*} [Fintype α] [Fintype β]

/-- For any exact classical catalytic permutation `r = (tensorVec p q) ∘ σ` with
`marginalLeft r = q` and `marginalRight r = p'`, the final bipartite mutual information equals
`shannonEntropyBase2 p' - shannonEntropyBase2 p`. -/
theorem classicalMutualInfo_catalyst_perm {p p' : α → ℝ} {q : β → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (σ : Equiv.Perm (α × β))
    (hleft : marginalLeft ((tensorVec p q) ∘ σ) = q)
    (hright : marginalRight ((tensorVec p q) ∘ σ) = p') :
    classicalMutualInfo ((tensorVec p q) ∘ σ) =
      shannonEntropyBase2 p' - shannonEntropyBase2 p := by
  rw [classicalMutualInfo_def, hright, hleft, shannonEntropyBase2_comp_equiv _ σ,
    shannonEntropyBase2_tensorVec hp hq]
  ring

/-- Necessary conditions for classical multi-copy marginal majorization: if `0 < n`, `p, p'` are
non-permutation-equivalent probability distributions on `α`, and `P'` is majorized by
`piVec (n := n) p` with all one-body marginals equal to `p'`, then
`shannonEntropyBase2 p < shannonEntropyBase2 p' ∧ vecRank p ≤ vecRank p'`. -/
theorem shannonEntropyBase2_lt_and_vecRank_le_of_piMarginal_majorizes [DecidableEq α] {n : ℕ}
    {p p' : α → ℝ} {P' : (Fin n → α) → ℝ} (hn : 0 < n)
    (hp : IsProbDist p) (hp' : IsProbDist p') (hnp : ¬ PermEquivVec p p')
    (hmaj : ClassicalMajorizes (piVec (n := n) p) P')
    (hmarg : ∀ i : Fin n, piMarginal i P' = p') :
    shannonEntropyBase2 p < shannonEntropyBase2 p' ∧ vecRank p ≤ vecRank p' := by
  have hpi_p : IsProbDist (piVec (n := n) p) := isProbDist_piVec hp
  have hP'_prob : IsProbDist P' := hmaj.isProbDist hpi_p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hent_le1 : (n : ℝ) * shannonEntropyBase2 p ≤ shannonEntropyBase2 P' := by
    rw [← shannonEntropyBase2_piVec hp]
    exact hmaj.shannonEntropyBase2_le hpi_p
  have hent_le2 : shannonEntropyBase2 P' ≤ (n : ℝ) * shannonEntropyBase2 p' :=
    shannonEntropyBase2_le_mul_of_piMarginal_eq hP'_prob hmarg
  have hent_le : shannonEntropyBase2 p ≤ shannonEntropyBase2 p' :=
    le_of_mul_le_mul_left (hent_le1.trans hent_le2) hn_pos
  have hent_lt : shannonEntropyBase2 p < shannonEntropyBase2 p' := by
    refine lt_of_le_of_ne hent_le fun heq ↦ hnp ?_
    have hP'_eq_mul : shannonEntropyBase2 P' = (n : ℝ) * shannonEntropyBase2 p' := by
      rw [heq] at hent_le1
      linarith
    have hP'_prod : P' = piVec (n := n) p' :=
      (shannonEntropyBase2_eq_mul_iff_eq_piVec_of_piMarginal_eq hP'_prob hmarg).mp hP'_eq_mul
    have hmaj_prod : ClassicalMajorizes (piVec (n := n) p) (piVec (n := n) p') :=
      hP'_prod ▸ hmaj
    have hent_prod_eq :
        shannonEntropyBase2 (piVec (n := n) p) = shannonEntropyBase2 (piVec (n := n) p') := by
      rw [shannonEntropyBase2_piVec hp, shannonEntropyBase2_piVec hp', heq]
    have hperm_pi : PermEquivVec (piVec (n := n) p) (piVec (n := n) p') :=
      (hmaj_prod.shannonEntropyBase2_eq_iff hpi_p).mp hent_prod_eq
    exact PermEquivVec.of_piVec hn hp.nonneg hp'.nonneg hperm_pi
  have hrank_pow : (vecRank p) ^ n ≤ (vecRank p') ^ n := by
    calc (vecRank p) ^ n
        = vecRank (piVec (n := n) p) := (vecRank_piVec p).symm
      _ ≤ vecRank P' := hmaj.vecRank_le hpi_p
      _ ≤ (vecRank p') ^ n := vecRank_le_pow_of_piMarginal_eq hP'_prob.nonneg hmarg
  have hrank_le : vecRank p ≤ vecRank p' := by
    by_contra hgt
    push Not at hgt
    exact absurd hrank_pow (not_le_of_gt (Nat.pow_lt_pow_left hgt hn.ne'))
  exact ⟨hent_lt, hrank_le⟩

/-- Necessary conditions for an exact classical catalytic permutation: if `p, p'` are
non-permutation-equivalent probability distributions on `α`, `q` is a probability distribution on
`β`, and `σ : Equiv.Perm (α × β)` satisfies `marginalLeft ((tensorVec p q) ∘ σ) = q` and
`marginalRight ((tensorVec p q) ∘ σ) = p'`, then
`shannonEntropyBase2 p < shannonEntropyBase2 p' ∧ vecRank p ≤ vecRank p'`. -/
theorem shannonEntropyBase2_lt_and_vecRank_le_of_catalyst_perm
    {p p' : α → ℝ} {q : β → ℝ} (hp : IsProbDist p) (hp' : IsProbDist p')
    (hnp : ¬ PermEquivVec p p') (hq : IsProbDist q) (σ : Equiv.Perm (α × β))
    (hleft : marginalLeft ((tensorVec p q) ∘ σ) = q)
    (hright : marginalRight ((tensorVec p q) ∘ σ) = p') :
    shannonEntropyBase2 p < shannonEntropyBase2 p' ∧ vecRank p ≤ vecRank p' := by
  set r := (tensorVec p q) ∘ σ
  have hr_prob : IsProbDist r := isProbDist_comp_perm (isProbDist_tensorVec hp hq) σ
  have hmi_nonneg : 0 ≤ classicalMutualInfo r := classicalMutualInfo_nonneg hr_prob
  rw [classicalMutualInfo_catalyst_perm hp hq σ hleft hright] at hmi_nonneg
  have hent_le : shannonEntropyBase2 p ≤ shannonEntropyBase2 p' := by linarith
  have hent_lt : shannonEntropyBase2 p < shannonEntropyBase2 p' := by
    refine lt_of_le_of_ne hent_le fun heq ↦ hnp ?_
    have hsub_eq : shannonEntropyBase2 r =
        shannonEntropyBase2 (marginalRight r) + shannonEntropyBase2 (marginalLeft r) := by
      dsimp only [r]
      rw [hright, hleft, shannonEntropyBase2_comp_equiv _ σ, shannonEntropyBase2_tensorVec hp hq,
        heq]
    have hr_prod : r = tensorVec p' q := by
      have hprod := (shannonEntropyBase2_eq_add_marginals_iff hr_prob).mp hsub_eq
      rwa [hright, hleft] at hprod
    have hperm_prod : PermEquivVec (tensorVec p q) (tensorVec p' q) :=
      permEquivVec_def.mpr ⟨σ, hr_prod.symm⟩
    exact PermEquivVec.of_tensorVec_right hp.nonneg hp'.nonneg hq hperm_prod
  have hrank_mul : vecRank p * vecRank q ≤ vecRank p' * vecRank q := by
    calc vecRank p * vecRank q
        = vecRank (tensorVec p q) := (vecRank_tensorVec p q).symm
      _ = vecRank r := (vecRank_comp_perm (tensorVec p q) σ).symm
      _ ≤ vecRank (marginalRight r) * vecRank (marginalLeft r) :=
          vecRank_le_mul_marginals hr_prob.nonneg
      _ = vecRank p' * vecRank q := by rw [hright, hleft]
  exact ⟨hent_lt, Nat.le_of_mul_le_mul_right hrank_mul (vecRank_pos_of_isProbDist hq)⟩

end NecessaryConditions

end Papers.arxiv_2205_08915

end

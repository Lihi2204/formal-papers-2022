module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "A simple sum
   for simplices", arXiv:2202.05156 (v1), https://arxiv.org/abs/2202.05156. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Papers.arxiv_2202_05156.CofactorExpansion

import PaperLib.LinearAlgebra.Alternating.Basis
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Multilinearity of the Simplex Vector Sum

Formalization of the multilinearity of $f(A_0, \dots, A_{n+1}) = \sum_{i=0}^{n+1} (-1)^{i(n+1)}
\Delta_i A_i$ from Section 3 ("Proof of the Theorem") of Christian Aebi and Grant Cairns,
"A simple sum for simplices" (`arXiv:2202.05156v1`).

## Main declarations

* `Papers.arxiv_2202_05156.simplexVectorSum_update_zero`: vanishing of $f$ when $A_m = 0$.
* `Papers.arxiv_2202_05156.simplexVectorSumMultilinear`: multilinearity of $f$.
* `Papers.arxiv_2202_05156.simplexVectorSumMultilinear_apply`: evaluation lemma for
  `simplexVectorSumMultilinear`.

## Source correspondence

* Section 3, multilinearity of $f$
  (`higherdims.tex:209-213`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05156

section Helpers

private lemma mod_lt_two_mul {a m : ℕ} (ha : a < 2 * m) :
    a % m = if a < m then a else a - m := by
  have hm : 0 < m := by omega
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show a = (a - m) + m by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma neg_one_pow_eq_of_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

private lemma det_submatrix_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    (M.submatrix id σ).det = Equiv.Perm.sign σ * M.det := by
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]

private theorem omitted_idx_injective {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    Function.Injective (fun c : Fin n ↦
      (⟨(i.val + 1 + (j.succAbove c).val) % (n + 2), Nat.mod_lt _ (by omega)⟩ : Fin (n + 2))) := by
  intro c₁ c₂ h
  have hmod : (i.val + 1 + (j.succAbove c₁).val) % (n + 2) =
      (i.val + 1 + (j.succAbove c₂).val) % (n + 2) := congrArg Fin.val h
  have hi := i.isLt
  have hc₁ := (j.succAbove c₁).isLt
  have hc₂ := (j.succAbove c₂).isLt
  rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)] at hmod
  exact j.succAbove_right_injective (Fin.ext (by split_ifs at hmod <;> omega))

end Helpers

section Multilinearity

private def cofactorSubSum (n : ℕ) (B : Fin (n + 1) → (Fin n → ℝ)) : Fin n → ℝ :=
  ∑ s : Fin (n + 1), (-1 : ℝ) ^ s.val •
    (Matrix.of fun r (c : Fin n) ↦ B (s.succAbove c) r).det • B s

private def cofactorSubSumAlternating (n : ℕ) :
    (Fin n → ℝ) [⋀^Fin (n + 1)]→ₗ[ℝ] (Fin n → ℝ) where
  toFun := cofactorSubSum n
  map_update_add' B s x y := by
    dsimp [cofactorSubSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hts : t = s
    · subst hts
      have hmat :
          (Matrix.of fun r (c : Fin n) ↦ Function.update B t (x + y) (Fin.succAbove t c) r) =
          (Matrix.of fun r (c : Fin n) ↦ B (Fin.succAbove t c) r) := by
        ext r c; simp [Fin.succAbove_ne]
      have hmatx :
          (Matrix.of fun r (c : Fin n) ↦ Function.update B t x (Fin.succAbove t c) r) =
          (Matrix.of fun r (c : Fin n) ↦ B (Fin.succAbove t c) r) := by
        ext r c; simp [Fin.succAbove_ne]
      have hmaty :
          (Matrix.of fun r (c : Fin n) ↦ Function.update B t y (Fin.succAbove t c) r) =
          (Matrix.of fun r (c : Fin n) ↦ B (Fin.succAbove t c) r) := by
        ext r c; simp [Fin.succAbove_ne]
      simp only [Function.update_self, hmat, hmatx, hmaty, smul_add]
    · obtain ⟨c₀, hs_eq⟩ := Fin.exists_succAbove_eq (Ne.symm hts)
      rw [← hs_eq]
      have hmat :
          (Matrix.of fun r (c : Fin n) ↦
            Function.update B (t.succAbove c₀) (x + y) (t.succAbove c) r) =
          (Matrix.of fun r (c : Fin n) ↦
            Function.update B (t.succAbove c₀) x (t.succAbove c) r).updateCol c₀ (x + y) := by
        ext r c
        simp only [Matrix.of_apply, Matrix.updateCol_apply, Function.update_apply]
        by_cases hcc₀ : c = c₀
        · subst hcc₀; simp
        · have hne : Fin.succAbove t c ≠ Fin.succAbove t c₀ :=
            fun h ↦ hcc₀ (Fin.succAbove_right_injective h)
          simp [hcc₀, hne]
      have hmatx :
          (Matrix.of fun r (c : Fin n) ↦
            Function.update B (t.succAbove c₀) x (t.succAbove c) r) =
          (Matrix.of fun r (c : Fin n) ↦
            Function.update B (t.succAbove c₀) x (t.succAbove c) r).updateCol c₀ x := by
        ext r c
        simp only [Matrix.of_apply, Matrix.updateCol_apply, Function.update_apply]
        by_cases hcc₀ : c = c₀
        · subst hcc₀; simp
        · simp [hcc₀]
      have hmaty :
          (Matrix.of fun r (c : Fin n) ↦
            Function.update B (t.succAbove c₀) y (t.succAbove c) r) =
          (Matrix.of fun r (c : Fin n) ↦
            Function.update B (t.succAbove c₀) x (t.succAbove c) r).updateCol c₀ y := by
        ext r c
        simp only [Matrix.of_apply, Matrix.updateCol_apply, Function.update_apply]
        by_cases hcc₀ : c = c₀
        · subst hcc₀; simp
        · have hne : Fin.succAbove t c ≠ Fin.succAbove t c₀ :=
            fun h ↦ hcc₀ (Fin.succAbove_right_injective h)
          simp [hcc₀, hne]
      have hneB : Function.update B (t.succAbove c₀) (x + y) t = B t :=
        Function.update_of_ne (Ne.symm (Fin.succAbove_ne t c₀)) _ _
      have hneBx : Function.update B (t.succAbove c₀) x t = B t :=
        Function.update_of_ne (Ne.symm (Fin.succAbove_ne t c₀)) _ _
      have hneBy : Function.update B (t.succAbove c₀) y t = B t :=
        Function.update_of_ne (Ne.symm (Fin.succAbove_ne t c₀)) _ _
      rw [hmat, Matrix.det_updateCol_add, ← hmatx, ← hmaty, hneB, hneBx, hneBy, add_smul, smul_add]
  map_update_smul' B s a x := by
    dsimp [cofactorSubSum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hts : t = s
    · subst hts
      have hmat :
          (Matrix.of fun r (c : Fin n) ↦ Function.update B t (a • x) (Fin.succAbove t c) r) =
          (Matrix.of fun r (c : Fin n) ↦ B (Fin.succAbove t c) r) := by
        ext r c; simp [Fin.succAbove_ne]
      have hmatx :
          (Matrix.of fun r (c : Fin n) ↦ Function.update B t x (Fin.succAbove t c) r) =
          (Matrix.of fun r (c : Fin n) ↦ B (Fin.succAbove t c) r) := by
        ext r c; simp [Fin.succAbove_ne]
      simp only [Function.update_self, hmat, hmatx]
      module
    · obtain ⟨c₀, hs_eq⟩ := Fin.exists_succAbove_eq (Ne.symm hts)
      rw [← hs_eq]
      have hmat :
          (Matrix.of fun r (c : Fin n) ↦
            Function.update B (t.succAbove c₀) (a • x) (t.succAbove c) r) =
          (Matrix.of fun r (c : Fin n) ↦
            Function.update B (t.succAbove c₀) x (t.succAbove c) r).updateCol c₀ (a • x) := by
        ext r c
        simp only [Matrix.of_apply, Matrix.updateCol_apply, Function.update_apply]
        by_cases hcc₀ : c = c₀
        · subst hcc₀; simp
        · have hne : Fin.succAbove t c ≠ Fin.succAbove t c₀ :=
            fun h ↦ hcc₀ (Fin.succAbove_right_injective h)
          simp [hcc₀, hne]
      have hmatx :
          (Matrix.of fun r (c : Fin n) ↦
            Function.update B (t.succAbove c₀) x (t.succAbove c) r) =
          (Matrix.of fun r (c : Fin n) ↦
            Function.update B (t.succAbove c₀) x (t.succAbove c) r).updateCol c₀ x := by
        ext r c
        simp only [Matrix.of_apply, Matrix.updateCol_apply, Function.update_apply]
        by_cases hcc₀ : c = c₀
        · subst hcc₀; simp
        · simp [hcc₀]
      have hneB : Function.update B (t.succAbove c₀) (a • x) t = B t :=
        Function.update_of_ne (Ne.symm (Fin.succAbove_ne t c₀)) _ _
      have hneBx : Function.update B (t.succAbove c₀) x t = B t :=
        Function.update_of_ne (Ne.symm (Fin.succAbove_ne t c₀)) _ _
      rw [hmat, Matrix.det_updateCol_smul, ← hmatx, hneB, hneBx]
      module
  map_eq_zero_of_eq' B a b hab hne := by
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    dsimp [cofactorSubSum]
    have hother : ∀ s : Fin (n + 1), s ≠ a → s ≠ b →
        (Matrix.of fun r (c : Fin n) ↦ B (s.succAbove c) r).det = 0 := by
      intro s hsa hsb
      obtain ⟨ca, hca⟩ := Fin.exists_succAbove_eq hsa.symm
      obtain ⟨cb, hcb⟩ := Fin.exists_succAbove_eq hsb.symm
      have hcacb : ca ≠ cb := fun h ↦ hne (by rw [← hca, ← hcb, h])
      apply Matrix.det_zero_of_column_eq hcacb
      intro r
      simp [hca, hcb, hab]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)]
    have hrest : ∑ s ∈ (Finset.univ.erase a).erase b,
        (-1 : ℝ) ^ s.val • (Matrix.of fun r (c : Fin n) ↦ B (s.succAbove c) r).det • B s = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      simp only [Finset.mem_erase] at hs
      rw [hother s hs.2.1 hs.1, zero_smul, smul_zero]
    rw [hrest, add_zero, hab]
    obtain ⟨a', ha'⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last b)))
    obtain ⟨b', hb'⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hlt))
    subst ha' hb'
    have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact a'.elim0)
    have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hnpos⟩
    have ha'b' : a' ≤ b' := by
      rw [Fin.le_iff_val_le_val]
      have := Fin.lt_def.mp hlt
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega
    have hsub : (Matrix.of fun r (c : Fin n) ↦ B (b'.succ.succAbove c) r).submatrix id
        (Fin.cycleIcc a' b') = Matrix.of fun r (c : Fin n) ↦ B (a'.castSucc.succAbove c) r := by
      ext r c
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      by_cases hlt1 : c < a'
      · congr 1
        rw [Fin.cycleIcc_of_lt hlt1, Fin.succAbove_of_castSucc_lt, Fin.succAbove_of_castSucc_lt]
        · rw [Fin.lt_def]; simp; have := Fin.lt_def.mp hlt1; omega
        · rw [Fin.lt_def]; simp
          have := Fin.lt_def.mp hlt1; have := Fin.le_iff_val_le_val.mp ha'b'; omega
      · have hle1 : a' ≤ c := le_of_not_gt hlt1
        by_cases hlt2 : c < b'
        · congr 1
          have hn2 : 2 ≤ n := by have := b'.isLt; omega
          rw [Fin.cycleIcc_of_ge_of_lt hle1 hlt2, Fin.succAbove_of_castSucc_lt,
            Fin.succAbove_of_le_castSucc]
          · ext
            simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_add, Fin.val_one',
              Nat.mod_eq_of_lt hn2]
            rw [Nat.mod_eq_of_lt (by have := Fin.lt_def.mp hlt2; omega : c.val + 1 < n)]
          · rw [Fin.le_iff_val_le_val]; simp; have := Fin.le_iff_val_le_val.mp hle1; omega
          · rw [Fin.lt_def]
            simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_add, Fin.val_one',
              Nat.mod_eq_of_lt hn2]
            rw [Nat.mod_eq_of_lt (by have := Fin.lt_def.mp hlt2; omega : c.val + 1 < n)]
            have := Fin.lt_def.mp hlt2; omega
        · by_cases heq : c = b'
          · rw [heq, Fin.cycleIcc_of_last ha'b',
              Fin.succAbove_of_castSucc_lt b'.succ a' (by
                rw [Fin.lt_def]; simp; have := Fin.le_iff_val_le_val.mp ha'b'; omega),
              Fin.succAbove_of_le_castSucc a'.castSucc b' (by
                rw [Fin.le_iff_val_le_val]; simp; have := Fin.le_iff_val_le_val.mp ha'b'; omega),
              hab]
          · congr 1
            have hgt : b' < c := lt_of_le_of_ne (le_of_not_gt hlt2) (Ne.symm heq)
            rw [Fin.cycleIcc_of_gt hgt, Fin.succAbove_of_le_castSucc,
              Fin.succAbove_of_le_castSucc]
            · rw [Fin.le_iff_val_le_val]; simp
              have := Fin.lt_def.mp hgt; have := Fin.le_iff_val_le_val.mp ha'b'; omega
            · rw [Fin.le_iff_val_le_val]; simp; have := Fin.lt_def.mp hgt; omega
    have hperm := det_submatrix_col
      (Matrix.of fun r (c : Fin n) ↦ B (b'.succ.succAbove c) r) (Fin.cycleIcc a' b')
    rw [hsub, Fin.sign_cycleIcc_of_le ha'b'] at hperm
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one] at hperm
    rw [hperm]
    have hexp : (-1 : ℝ) ^ a'.castSucc.val * (-1 : ℝ) ^ (b'.val - a'.val) +
        (-1 : ℝ) ^ b'.succ.val = 0 := by
      simp only [Fin.val_castSucc, Fin.val_succ]
      have hsum : a'.val + (b'.val - a'.val) = b'.val := by
        have := Fin.le_iff_val_le_val.mp ha'b'; omega
      rw [← pow_add, hsum, pow_succ]
      ring
    calc
      (-1 : ℝ) ^ a'.castSucc.val •
            ((-1 : ℝ) ^ (b'.val - a'.val) *
              (Matrix.of fun r (c : Fin n) ↦ B (b'.succ.succAbove c) r).det) • B b'.succ +
          (-1 : ℝ) ^ b'.succ.val •
            (Matrix.of fun r (c : Fin n) ↦ B (b'.succ.succAbove c) r).det • B b'.succ =
        ((-1 : ℝ) ^ a'.castSucc.val * (-1 : ℝ) ^ (b'.val - a'.val) +
          (-1 : ℝ) ^ b'.succ.val) •
          (Matrix.of fun r (c : Fin n) ↦ B (b'.succ.succAbove c) r).det • B b'.succ := by
        module
      _ = 0 := by rw [hexp, zero_smul]

private theorem cofactorSubSum_eq_zero {n : ℕ} (B : Fin (n + 1) → (Fin n → ℝ)) :
    cofactorSubSum n B = 0 := by
  have hfin : Module.finrank ℝ (Fin n → ℝ) < n + 1 := by
    rw [Module.finrank_fin_fun]
    omega
  have h0 : cofactorSubSumAlternating n = 0 :=
    AlternatingMap.eq_zero_of_finrank_lt hfin (cofactorSubSumAlternating n)
  exact DFunLike.congr_fun h0 B

private def shiftedEmbedding {n : ℕ} (m : Fin (n + 2)) : Fin (n + 1) ↪ Fin (n + 2) where
  toFun s := ⟨(m.val + 1 + s.val) % (n + 2), Nat.mod_lt _ (by omega)⟩
  inj' s₁ s₂ h := by
    have hmod : (m.val + 1 + s₁.val) % (n + 2) = (m.val + 1 + s₂.val) % (n + 2) :=
      congrArg Fin.val h
    have hs₁ := s₁.isLt; have hs₂ := s₂.isLt; have hm := m.isLt
    rw [mod_lt_two_mul (a := m.val + 1 + s₁.val) (m := n + 2) (by omega),
      mod_lt_two_mul (a := m.val + 1 + s₂.val) (m := n + 2) (by omega)] at hmod
    exact Fin.ext (by split_ifs at hmod <;> omega)

private theorem shiftedEmbedding_val {n : ℕ} (m : Fin (n + 2)) (s : Fin (n + 1)) :
    (shiftedEmbedding m s).val = (m.val + 1 + s.val) % (n + 2) :=
  rfl

private theorem shiftedEmbedding_ne {n : ℕ} (m : Fin (n + 2)) (s : Fin (n + 1)) :
    shiftedEmbedding m s ≠ m := by
  intro h
  have hmod : (m.val + 1 + s.val) % (n + 2) = m.val := congrArg Fin.val h
  have hs := s.isLt; have hm := m.isLt
  rw [mod_lt_two_mul (a := m.val + 1 + s.val) (m := n + 2) (by omega)] at hmod
  split_ifs at hmod <;> omega

private theorem finset_map_shiftedEmbedding {n : ℕ} (m : Fin (n + 2)) :
    Finset.univ.map (shiftedEmbedding m) = Finset.univ.erase m := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨shiftedEmbedding_ne m s, trivial⟩
  · rintro ⟨him, _⟩
    have himv : i.val ≠ m.val := fun h ↦ him (Fin.ext h)
    have hi := i.isLt; have hm := m.isLt
    let sval : ℕ := (i.val + (n + 2) - m.val - 1) % (n + 2)
    have hsval : sval < n + 1 := by
      dsimp [sval]
      rw [mod_lt_two_mul (a := i.val + (n + 2) - m.val - 1) (m := n + 2) (by omega)]
      split_ifs <;> omega
    refine ⟨⟨sval, hsval⟩, Fin.ext ?_⟩
    rw [shiftedEmbedding_val]
    dsimp [sval]
    rw [mod_lt_two_mul (a := i.val + (n + 2) - m.val - 1) (m := n + 2) (by omega)]
    split_ifs
    · rw [mod_lt_two_mul (a := m.val + 1 + (i.val + (n + 2) - m.val - 1)) (m := n + 2) (by omega)]
      split_ifs <;> omega
    · rw [mod_lt_two_mul (a := m.val + 1 + (i.val + (n + 2) - m.val - 1 - (n + 2)))
        (m := n + 2) (by omega)]
      split_ifs <;> omega

private def finRotatePowPerm (n k : ℕ) : Equiv.Perm (Fin n) where
  toFun c := ⟨(c.val + k) % n, by have hc := c.isLt; exact Nat.mod_lt _ (by omega)⟩
  invFun c := ⟨(c.val + (n - k % n)) % n, by have hc := c.isLt; exact Nat.mod_lt _ (by omega)⟩
  left_inv c := by
    ext
    dsimp
    have hc := c.isLt
    have hk : k % n < n := Nat.mod_lt _ (by omega)
    rw [Nat.add_mod c.val k, Nat.mod_add_mod, Nat.mod_eq_of_lt hc]
    have hsum : c.val + k % n + (n - k % n) = c.val + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  right_inv c := by
    ext
    dsimp
    have hc := c.isLt
    have hk : k % n < n := Nat.mod_lt _ (by omega)
    rw [Nat.mod_add_mod, Nat.add_mod (c.val + (n - k % n)) k, Nat.mod_add_mod]
    have hsum : c.val + (n - k % n) + k % n = c.val + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

private theorem finRotatePowPerm_eq {n k : ℕ} :
    finRotatePowPerm n k = finRotate n ^ k := by
  by_cases hn0 : n = 0
  · subst hn0; exact Subsingleton.elim _ _
  · ext c
    have hk2 : 2 ≤ n ∨ n = 1 := by omega
    rcases hk2 with hk2 | rfl
    · have hstep : ∀ d : ℕ, ((finRotate n ^ d) c).val = (c.val + d) % n := by
        intro d
        induction d with
        | zero => simp [Nat.mod_eq_of_lt c.isLt]
        | succ d ihd =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          have : NeZero n := ⟨hn0⟩
          rw [finRotate_apply]
          simp only [Fin.val_add, Fin.val_one', ihd, Nat.mod_eq_of_lt hk2,
            Nat.mod_add_mod, Nat.add_assoc]
      rw [hstep k]
      rfl
    · exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

/-- Evaluating `simplexVectorSum` when the $m$-th point $A_m$ is set to $0$ yields $0$,
because the resulting $(n+1)$-tuple of vectors in $\mathbb{R}^n$ forms an alternating
$(n+1)$-linear sum. -/
theorem simplexVectorSum_update_zero {n : ℕ} [DecidableEq (Fin (n + 2))]
    (A : Fin (n + 2) → (Fin n → ℝ)) (m : Fin (n + 2)) :
    simplexVectorSum n (Function.update A m 0) = 0 := by
  let B : Fin (n + 1) → (Fin n → ℝ) := fun s ↦ cyclicPoint A (m.val + 1 + s.val)
  have hreindex : simplexVectorSum n (Function.update A m 0) =
      (-1 : ℝ) ^ (m.val * (n + 1) + 1) • cofactorSubSum n B := by
    rw [simplexVectorSum_def, cofactorSubSum, Finset.smul_sum]
    have hsplit : ∑ i : Fin (n + 2),
        (-1 : ℝ) ^ (i.val * (n + 1)) •
          simplexDet (Function.update A m 0) i • Function.update A m 0 i =
        ∑ i ∈ Finset.univ.erase m,
          (-1 : ℝ) ^ (i.val * (n + 1)) •
            simplexDet (Function.update A m 0) i • Function.update A m 0 i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp
    have hmap : (Finset.univ.erase m : Finset (Fin (n + 2))) =
        Finset.univ.map (shiftedEmbedding m) := by
      convert (finset_map_shiftedEmbedding m).symm
    rw [hsplit, hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    let i : Fin (n + 2) := shiftedEmbedding m s
    have hAi : Function.update A m 0 i = B s := by
      rw [Function.update_of_ne (shiftedEmbedding_ne m s)]
      dsimp [B, i, shiftedEmbedding]
      rw [cyclicPoint_def]
      rfl
    let j₀ : Fin (n + 1) := ⟨n - s.val, by omega⟩
    have hdet : simplexDet (Function.update A m 0) i =
        (-1 : ℝ) ^ (n - s.val) * (simplexOmittedMatrix (Function.update A m 0) i j₀).det := by
      rw [simplexDet_eq_sum_omitted, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hzero : ∑ j ∈ Finset.univ.erase j₀,
          (-1 : ℝ) ^ j.val * (simplexOmittedMatrix (Function.update A m 0) i j).det = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjj₀ : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        obtain ⟨c₁, hc₁⟩ := Fin.exists_succAbove_eq (Ne.symm hjj₀)
        have hcol0 : ∀ r : Fin n, simplexOmittedMatrix (Function.update A m 0) i j r c₁ = 0 := by
          intro r
          simp only [simplexOmittedMatrix_apply, hc₁, cyclicPoint_def]
          have hidx : (⟨(i.val + 1 + j₀.val) % (n + 2), Nat.mod_lt _ (by omega)⟩ :
              Fin (n + 2)) = m := by
            ext
            dsimp [i, j₀]
            rw [shiftedEmbedding_val]
            have hs := s.isLt; have hm := m.isLt
            rw [mod_lt_two_mul (a := m.val + 1 + s.val) (m := n + 2) (by omega)]
            split_ifs
            · rw [mod_lt_two_mul (by omega)]
              split_ifs <;> omega
            · rw [mod_lt_two_mul (by omega)]
              split_ifs <;> omega
          rw [hidx, Function.update_self, Pi.zero_apply]
        rw [Matrix.det_eq_zero_of_column_eq_zero c₁ hcol0, mul_zero]
      rw [hzero, add_zero]
    let σ : Equiv.Perm (Fin n) := finRotatePowPerm n (n - s.val)
    have hmatB :
        (simplexOmittedMatrix (Function.update A m 0) i j₀).submatrix id σ =
          Matrix.of fun r (c : Fin n) ↦ B (s.succAbove c) r := by
      ext r c
      simp only [Matrix.submatrix_apply, id_eq, simplexOmittedMatrix_apply, Matrix.of_apply,
        cyclicPoint_def, B]
      have hidx_ne :
          (⟨(i.val + 1 + (j₀.succAbove (σ c)).val) % (n + 2), Nat.mod_lt _ (by omega)⟩ :
            Fin (n + 2)) ≠ m := by
        intro h
        have hmod := congrArg Fin.val h
        dsimp [i, j₀, σ, finRotatePowPerm] at hmod
        rw [shiftedEmbedding_val, Nat.add_assoc _ 1, Nat.mod_add_mod] at hmod
        have hc := c.isLt; have hs := s.isLt; have hm := m.isLt
        by_cases hcn : c.val + (n - s.val) < n
        · have hmodn : (c.val + (n - s.val)) % n = c.val + (n - s.val) := Nat.mod_eq_of_lt hcn
          have hsucc : (Fin.succAbove ⟨n - s.val, by omega⟩
              ⟨(c.val + (n - s.val)) % n, Nat.mod_lt _ (by omega)⟩).val =
              c.val + (n - s.val) + 1 := by
            rw [Fin.succAbove_of_le_castSucc]
            · simp [hmodn]
            · rw [Fin.le_iff_val_le_val]; simp [hmodn]
          have hsum_eq : m.val + 1 + s.val + (1 + (Fin.succAbove (⟨n - s.val, by omega⟩ :
              Fin (n + 1)) ⟨(c.val + (n - s.val)) % n, Nat.mod_lt _ (by omega)⟩).val) =
              (m.val + 1 + c.val) + (n + 2) := by
            rw [hsucc]; omega
          rw [hsum_eq, Nat.add_mod_right, mod_lt_two_mul (by omega)] at hmod
          split_ifs at hmod <;> omega
        · have hmodn : (c.val + (n - s.val)) % n = c.val + (n - s.val) - n := by
            have heq : c.val + (n - s.val) = (c.val + (n - s.val) - n) + n := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hsucc : (Fin.succAbove ⟨n - s.val, by omega⟩
              ⟨(c.val + (n - s.val)) % n, Nat.mod_lt _ (by omega)⟩).val =
              c.val + (n - s.val) - n := by
            rw [Fin.succAbove_of_castSucc_lt]
            · simp [hmodn]
            · rw [Fin.lt_def]; simp [hmodn]; omega
          have hsum_eq : m.val + 1 + s.val + (1 + (Fin.succAbove (⟨n - s.val, by omega⟩ :
              Fin (n + 1)) ⟨(c.val + (n - s.val)) % n, Nat.mod_lt _ (by omega)⟩).val) =
              m.val + 1 + (c.val + 1) := by
            rw [hsucc]; omega
          rw [hsum_eq, mod_lt_two_mul (by omega)] at hmod
          split_ifs at hmod <;> omega
      rw [Function.update_of_ne hidx_ne]
      congr 2
      dsimp [i, j₀, σ, finRotatePowPerm]
      rw [shiftedEmbedding_val]
      have hc := c.isLt; have hs := s.isLt; have hm := m.isLt
      by_cases hcs : c.val < s.val
      · have h1 : (c.val + (n - s.val)) % n = c.val + (n - s.val) := Nat.mod_eq_of_lt (by omega)
        have h3 : (j₀.succAbove ⟨(c.val + (n - s.val)) % n, Nat.mod_lt _ (by omega)⟩).val =
            c.val + (n - s.val) + 1 := by
          rw [Fin.succAbove_of_le_castSucc]
          · simp [h1]
          · rw [Fin.le_iff_val_le_val]; simp [j₀, h1]
        have h4 : (s.succAbove c).val = c.val := by
          rw [Fin.succAbove_of_castSucc_lt]
          · simp
          · rw [Fin.lt_def]; simp [hcs]
        rw [h3, h4]
        rw [mod_lt_two_mul (a := m.val + 1 + s.val) (m := n + 2) (by omega)]
        split_ifs
        · rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]
          split_ifs <;> omega
        · rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]
          split_ifs <;> omega
      · have h1 : (c.val + (n - s.val)) % n = c.val + (n - s.val) - n := by
          have heq : c.val + (n - s.val) = (c.val + (n - s.val) - n) + n := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (j₀.succAbove ⟨(c.val + (n - s.val)) % n, Nat.mod_lt _ (by omega)⟩).val =
            c.val + (n - s.val) - n := by
          rw [Fin.succAbove_of_castSucc_lt]
          · simp [h1]
          · rw [Fin.lt_def]; simp [j₀, h1]; omega
        have h3 : (s.succAbove c).val = c.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc]
          · simp
          · rw [Fin.le_iff_val_le_val]; simp; omega
        rw [h2, h3]
        rw [mod_lt_two_mul (a := m.val + 1 + s.val) (m := n + 2) (by omega)]
        split_ifs
        · rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]
          split_ifs <;> omega
        · rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]
          split_ifs <;> omega
    have hperm := det_submatrix_col (simplexOmittedMatrix (Function.update A m 0) i j₀) σ
    rw [hmatB, show σ = finRotate n ^ (n - s.val) from finRotatePowPerm_eq, map_pow,
      sign_finRotate] at hperm
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
      Int.cast_one, ← pow_mul] at hperm
    have hdet0 : (simplexOmittedMatrix (Function.update A m 0) i j₀).det =
        (-1 : ℝ) ^ ((n - 1) * (n - s.val)) *
          (Matrix.of fun r (c : Fin n) ↦ B (s.succAbove c) r).det := by
      calc
        (simplexOmittedMatrix (Function.update A m 0) i j₀).det =
            (-1 : ℝ) ^ ((n - 1) * (n - s.val)) *
              ((-1 : ℝ) ^ ((n - 1) * (n - s.val)) *
                (simplexOmittedMatrix (Function.update A m 0) i j₀).det) := by
          rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
          norm_num
        _ = (-1 : ℝ) ^ ((n - 1) * (n - s.val)) *
              (Matrix.of fun r (c : Fin n) ↦ B (s.succAbove c) r).det := by
          rw [← hperm]
    change (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet (Function.update A m 0) i •
        Function.update A m 0 i =
      (-1 : ℝ) ^ (m.val * (n + 1) + 1) • (-1 : ℝ) ^ s.val •
        (Matrix.of fun r (c : Fin n) ↦ B (s.succAbove c) r).det • B s
    rw [hAi, hdet, hdet0]
    have hexp_eq :
        (-1 : ℝ) ^ (i.val * (n + 1)) * ((-1 : ℝ) ^ (n - s.val) *
          (-1 : ℝ) ^ ((n - 1) * (n - s.val))) =
        (-1 : ℝ) ^ (m.val * (n + 1) + 1) * (-1 : ℝ) ^ s.val := by
      rw [← pow_add, ← pow_add, ← pow_add]
      apply neg_one_pow_eq_of_mod_two_eq
      dsimp [i]
      rw [shiftedEmbedding_val]
      have hs := s.isLt; have hm := m.isLt
      rw [mod_lt_two_mul (a := m.val + 1 + s.val) (m := n + 2) (by omega)]
      by_cases hn0 : n = 0
      · subst hn0; split_ifs <;> omega
      · have h1 : n - s.val + (n - 1) * (n - s.val) = n * (n - s.val) := by
          have : 1 + (n - 1) = n := by omega
          calc
            n - s.val + (n - 1) * (n - s.val) = (1 + (n - 1)) * (n - s.val) := by ring
            _ = n * (n - s.val) := by rw [this]
        have h2 : s.val * (n + 1) + n * (n - s.val) + (n + 1) =
            s.val + (n * (n + 1) + 1) := by
          have hns : n * (n - s.val) + n * s.val = n * n := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : s.val ≤ n)]
          linarith
        have hpar : (n * (n + 1)) % 2 = 0 :=
          Nat.even_iff.mp (Nat.even_mul_succ_self n)
        have hpar2 : ((n + 2) * (n + 1)) % 2 = 0 := by
          have : (n + 2) * (n + 1) = (n + 1) * (n + 2) := Nat.mul_comm _ _
          rw [this]
          exact Nat.even_iff.mp (Nat.even_mul_succ_self (n + 1))
        rw [h1]
        split_ifs with hlt
        · have hexpand : (m.val + 1 + s.val) * (n + 1) + n * (n - s.val) =
              m.val * (n + 1) + (s.val * (n + 1) + n * (n - s.val) + (n + 1)) := by ring
          rw [hexpand, h2]
          omega
        · have hsub_eq : (m.val + 1 + s.val - (n + 2)) * (n + 1) + (n + 2) * (n + 1) =
              (m.val + 1 + s.val) * (n + 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : n + 2 ≤ m.val + 1 + s.val)]
          have hexpand : (m.val + 1 + s.val) * (n + 1) + n * (n - s.val) =
              m.val * (n + 1) + (s.val * (n + 1) + n * (n - s.val) + (n + 1)) := by ring
          omega
    calc
      (-1 : ℝ) ^ (i.val * (n + 1)) •
          (((-1 : ℝ) ^ (n - s.val) *
              ((-1 : ℝ) ^ ((n - 1) * (n - s.val)) *
                (Matrix.of fun r (c : Fin n) ↦ B (s.succAbove c) r).det)) • B s) =
        ((-1 : ℝ) ^ (i.val * (n + 1)) * ((-1 : ℝ) ^ (n - s.val) *
          (-1 : ℝ) ^ ((n - 1) * (n - s.val)))) •
          (Matrix.of fun r (c : Fin n) ↦ B (s.succAbove c) r).det • B s := by
        module
      _ = ((-1 : ℝ) ^ (m.val * (n + 1) + 1) * (-1 : ℝ) ^ s.val) •
          (Matrix.of fun r (c : Fin n) ↦ B (s.succAbove c) r).det • B s := by
        rw [hexp_eq]
      _ = (-1 : ℝ) ^ (m.val * (n + 1) + 1) • (-1 : ℝ) ^ s.val •
          (Matrix.of fun r (c : Fin n) ↦ B (s.succAbove c) r).det • B s := by
        module
  rw [hreindex, cofactorSubSum_eq_zero, smul_zero]

private theorem det_omitted_affine_add {n : ℕ} [DecidableEq (Fin (n + 2))]
    (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2)) (j : Fin (n + 1))
    (m : Fin (n + 2)) (x y : Fin n → ℝ) :
    (simplexOmittedMatrix (Function.update A m (x + y)) i j).det +
        (simplexOmittedMatrix (Function.update A m 0) i j).det =
      (simplexOmittedMatrix (Function.update A m x) i j).det +
        (simplexOmittedMatrix (Function.update A m y) i j).det := by
  let idx : Fin n → Fin (n + 2) := fun c ↦
    ⟨(i.val + 1 + (j.succAbove c).val) % (n + 2), Nat.mod_lt _ (by omega)⟩
  by_cases hm : ∃ c₀ : Fin n, idx c₀ = m
  · rcases hm with ⟨c₀, rfl⟩
    have hup : ∀ z : Fin n → ℝ,
        simplexOmittedMatrix (Function.update A (idx c₀) z) i j =
          (simplexOmittedMatrix (Function.update A (idx c₀) 0) i j).updateCol c₀ z := by
      intro z
      ext r c
      simp only [simplexOmittedMatrix_apply, cyclicPoint_def, Matrix.updateCol_apply,
        Function.update_apply]
      by_cases hcc₀ : c = c₀
      · subst hcc₀; simp [idx]
      · have hne : idx c ≠ idx c₀ := fun h ↦ hcc₀ (omitted_idx_injective i j h)
        simp [idx, hcc₀, hne]
    have hdet0 : (simplexOmittedMatrix (Function.update A (idx c₀) 0) i j).det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero c₀
      intro r
      simp [simplexOmittedMatrix_apply, cyclicPoint_def, idx]
    rw [hup (x + y), hup x, hup y, Matrix.det_updateCol_add, hdet0, add_zero]
  · push Not at hm
    have hconst : ∀ z : Fin n → ℝ,
        simplexOmittedMatrix (Function.update A m z) i j = simplexOmittedMatrix A i j := by
      intro z
      ext r c
      simp only [simplexOmittedMatrix_apply, cyclicPoint_def, Function.update_apply]
      rw [ite_eq_right (fun h ↦ absurd h (hm c))]
    rw [hconst (x + y), hconst 0, hconst x, hconst y]

private theorem det_omitted_affine_smul {n : ℕ} [DecidableEq (Fin (n + 2))]
    (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2)) (j : Fin (n + 1))
    (m : Fin (n + 2)) (a : ℝ) (x : Fin n → ℝ) :
    (simplexOmittedMatrix (Function.update A m (a • x)) i j).det +
        a * (simplexOmittedMatrix (Function.update A m 0) i j).det =
      a * (simplexOmittedMatrix (Function.update A m x) i j).det +
        (simplexOmittedMatrix (Function.update A m 0) i j).det := by
  let idx : Fin n → Fin (n + 2) := fun c ↦
    ⟨(i.val + 1 + (j.succAbove c).val) % (n + 2), Nat.mod_lt _ (by omega)⟩
  by_cases hm : ∃ c₀ : Fin n, idx c₀ = m
  · rcases hm with ⟨c₀, rfl⟩
    have hup : ∀ z : Fin n → ℝ,
        simplexOmittedMatrix (Function.update A (idx c₀) z) i j =
          (simplexOmittedMatrix (Function.update A (idx c₀) 0) i j).updateCol c₀ z := by
      intro z
      ext r c
      simp only [simplexOmittedMatrix_apply, cyclicPoint_def, Matrix.updateCol_apply,
        Function.update_apply]
      by_cases hcc₀ : c = c₀
      · subst hcc₀; simp [idx]
      · have hne : idx c ≠ idx c₀ := fun h ↦ hcc₀ (omitted_idx_injective i j h)
        simp [idx, hcc₀, hne]
    have hdet0 : (simplexOmittedMatrix (Function.update A (idx c₀) 0) i j).det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero c₀
      intro r
      simp [simplexOmittedMatrix_apply, cyclicPoint_def, idx]
    rw [hup (a • x), hup x, Matrix.det_updateCol_smul, hdet0]
    ring
  · push Not at hm
    have hconst : ∀ z : Fin n → ℝ,
        simplexOmittedMatrix (Function.update A m z) i j = simplexOmittedMatrix A i j := by
      intro z
      ext r c
      simp only [simplexOmittedMatrix_apply, cyclicPoint_def, Function.update_apply]
      rw [ite_eq_right (fun h ↦ absurd h (hm c))]
    rw [hconst (a • x), hconst 0, hconst x]
    ring

private theorem simplexDet_affine_add {n : ℕ} [DecidableEq (Fin (n + 2))]
    (A : Fin (n + 2) → (Fin n → ℝ)) (i m : Fin (n + 2)) (x y : Fin n → ℝ) :
    simplexDet (Function.update A m (x + y)) i + simplexDet (Function.update A m 0) i =
      simplexDet (Function.update A m x) i + simplexDet (Function.update A m y) i := by
  simp only [simplexDet_eq_sum_omitted, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := det_omitted_affine_add A i j m x y
  calc
    (-1 : ℝ) ^ j.val * (simplexOmittedMatrix (Function.update A m (x + y)) i j).det +
        (-1 : ℝ) ^ j.val * (simplexOmittedMatrix (Function.update A m 0) i j).det =
      (-1 : ℝ) ^ j.val * ((simplexOmittedMatrix (Function.update A m (x + y)) i j).det +
        (simplexOmittedMatrix (Function.update A m 0) i j).det) := by ring
    _ = (-1 : ℝ) ^ j.val * ((simplexOmittedMatrix (Function.update A m x) i j).det +
        (simplexOmittedMatrix (Function.update A m y) i j).det) := by rw [h]
    _ = (-1 : ℝ) ^ j.val * (simplexOmittedMatrix (Function.update A m x) i j).det +
        (-1 : ℝ) ^ j.val * (simplexOmittedMatrix (Function.update A m y) i j).det := by ring

private theorem simplexDet_affine_smul {n : ℕ} [DecidableEq (Fin (n + 2))]
    (A : Fin (n + 2) → (Fin n → ℝ)) (i m : Fin (n + 2)) (a : ℝ) (x : Fin n → ℝ) :
    simplexDet (Function.update A m (a • x)) i + a * simplexDet (Function.update A m 0) i =
      a * simplexDet (Function.update A m x) i + simplexDet (Function.update A m 0) i := by
  simp only [simplexDet_eq_sum_omitted, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := det_omitted_affine_smul A i j m a x
  calc
    (-1 : ℝ) ^ j.val * (simplexOmittedMatrix (Function.update A m (a • x)) i j).det +
        a * ((-1 : ℝ) ^ j.val * (simplexOmittedMatrix (Function.update A m 0) i j).det) =
      (-1 : ℝ) ^ j.val * ((simplexOmittedMatrix (Function.update A m (a • x)) i j).det +
        a * (simplexOmittedMatrix (Function.update A m 0) i j).det) := by ring
    _ = (-1 : ℝ) ^ j.val * (a * (simplexOmittedMatrix (Function.update A m x) i j).det +
        (simplexOmittedMatrix (Function.update A m 0) i j).det) := by rw [h]
    _ = a * ((-1 : ℝ) ^ j.val * (simplexOmittedMatrix (Function.update A m x) i j).det) +
        (-1 : ℝ) ^ j.val * (simplexOmittedMatrix (Function.update A m 0) i j).det := by ring

/-- Section 3: the vector sum $f(A_0, \dots, A_{n+1})$ is multilinear in its $n + 2$ vector
arguments. -/
def simplexVectorSumMultilinear (n : ℕ) :
    (Fin (n + 2) → (Fin n → ℝ)) →ₘₗ[ℝ] (Fin n → ℝ) where
  toFun := simplexVectorSum n
  map_update_add' A m x y := by
    have h : simplexVectorSum n (Function.update A m (x + y)) +
        simplexVectorSum n (Function.update A m 0) =
        simplexVectorSum n (Function.update A m x) +
        simplexVectorSum n (Function.update A m y) := by
      simp only [simplexVectorSum_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases him : i = m
      · subst him
        simp only [Function.update_self, simplexDet_update_self, smul_zero, add_zero, smul_add]
      · simp only [Function.update_of_ne him]
        have hdet := simplexDet_affine_add A i m x y
        calc
          (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet (Function.update A m (x + y)) i • A i +
              (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet (Function.update A m 0) i • A i =
            (-1 : ℝ) ^ (i.val * (n + 1)) •
              (simplexDet (Function.update A m (x + y)) i +
                simplexDet (Function.update A m 0) i) • A i := by module
          _ = (-1 : ℝ) ^ (i.val * (n + 1)) •
              (simplexDet (Function.update A m x) i +
                simplexDet (Function.update A m y) i) • A i := by rw [hdet]
          _ = (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet (Function.update A m x) i • A i +
              (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet (Function.update A m y) i • A i := by
            module
    rwa [simplexVectorSum_update_zero A m, add_zero] at h
  map_update_smul' A m a x := by
    have h : simplexVectorSum n (Function.update A m (a • x)) +
        a • simplexVectorSum n (Function.update A m 0) =
        a • simplexVectorSum n (Function.update A m x) +
        simplexVectorSum n (Function.update A m 0) := by
      simp only [simplexVectorSum_def, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases him : i = m
      · subst him
        simp only [Function.update_self, simplexDet_update_self, smul_zero, add_zero]
        module
      · simp only [Function.update_of_ne him]
        have hdet := simplexDet_affine_smul A i m a x
        calc
          (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet (Function.update A m (a • x)) i • A i +
              a • (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet (Function.update A m 0) i • A i =
            (-1 : ℝ) ^ (i.val * (n + 1)) •
              (simplexDet (Function.update A m (a • x)) i +
                a * simplexDet (Function.update A m 0) i) • A i := by
            module
          _ = (-1 : ℝ) ^ (i.val * (n + 1)) •
              (a * simplexDet (Function.update A m x) i +
                simplexDet (Function.update A m 0) i) • A i := by
            rw [hdet]
          _ = a • (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet (Function.update A m x) i • A i +
              (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet (Function.update A m 0) i • A i := by
            module
    rwa [simplexVectorSum_update_zero A m, smul_zero, add_zero, add_zero] at h

@[simp]
theorem simplexVectorSumMultilinear_apply (n : ℕ) (A : Fin (n + 2) → (Fin n → ℝ)) :
    simplexVectorSumMultilinear n A = simplexVectorSum n A := by
  rfl

end Multilinearity

end Papers.arxiv_2202_05156

end

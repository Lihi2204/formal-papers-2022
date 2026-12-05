module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, "Optimal General Factor
   Problem and Jump System Intersection", arXiv:2209.00779, https://arxiv.org/abs/2209.00779.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00779.Boxes

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Symmetry, Potential Step Transitions, and Reachability from Good States

Symmetry (`rem:symmetry`), coordinate step transitions for `ϕ(z) = (dist_B(x, z), q(z))`, and
Claim 4.5 (`clm:02`, also the core inductive step of Lemma 3.3 `lem:reachable`) for Yusuke
Kobayashi, *Optimal General Factor Problem and Jump System Intersection* (`arXiv:2209.00779`).

## Main definitions

- `IsLocalImproveSol`: solution predicate for Lemma 3.1 (`prop:localimprove`, `main.tex:399-407`).
- `IsGoodPhi`: the good state set `{(0, 0), (0, 2), (1, 1), (2, 0)}` (`main.tex:448`, `757`).

## Main results

- `localImproveSol_compl`: **Remark 3.2 (`rem:symmetry`, `main.tex:413-426`)**.
- `localImproveSol_flip`: invariance under coordinate sign flips.
- `phi_add_charVec`, `phi_sub_charVec`: exact single-coordinate updates of `(dist_B, q)`.
- `claim_reachable_from_good`: **Claim 4.5 (`clm:02`, `main.tex:755-761`)**.
-/

public section

namespace Papers.arxiv_2209_00779

section SolutionAndSymmetry

variable {V : Type*} [Fintype V]

/-- Solution predicate for Lemma 3.1 (`prop:localimprove`, `main.tex:403-406`). -/
def IsLocalImproveSol (B : JumpBox V) (x : V → ℤ) {ℓ : ℕ} (p : Fin ℓ → (V → ℤ))
    (w : Fin ℓ → ℝ) (I : Finset (Fin ℓ)) : Prop :=
  B.mem (x + ∑ i ∈ I, p i) ∧
  B.dist x (x + ∑ i ∈ I, p i) = 2 ∧
  min 0 (∑ i : Fin ℓ, w i) ≤ ∑ i ∈ I, w i

theorem isLocalImproveSol_iff {B : JumpBox V} {x : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    {w : Fin ℓ → ℝ} {I : Finset (Fin ℓ)} :
    IsLocalImproveSol B x p w I ↔
      B.mem (x + ∑ i ∈ I, p i) ∧
      B.dist x (x + ∑ i ∈ I, p i) = 2 ∧
      min 0 (∑ i : Fin ℓ, w i) ≤ ∑ i ∈ I, w i := Iff.rfl

/-- **Remark 3.2 (`rem:symmetry`, `main.tex:413-426`)**: In Lemma 3.1, the roles of `x` and `y`
are symmetric under `I ↦ Iᶜ`, `p_i ↦ -p_i`, and `w_i ↦ -w_i`. -/
theorem localImproveSol_compl {B : JumpBox V} {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    {w : Fin ℓ → ℝ} (hdist : B.dist x y = 4) (hp : IsTwoStepDecomp x y p) (I : Finset (Fin ℓ)) :
    IsLocalImproveSol B x p w I ↔
      IsLocalImproveSol B y (fun i ↦ -p i) (fun i ↦ -w i) Iᶜ := by
  have hz : x + ∑ i ∈ I, p i = y + ∑ i ∈ Iᶜ, (-p i) := by
    ext v
    have hv := congrFun hp.sum_eq v
    have hsplit : ∑ i ∈ I, p i v + ∑ i ∈ Iᶜ, p i v = ∑ i : Fin ℓ, p i v :=
      Finset.sum_add_sum_compl I (fun i ↦ p i v)
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.neg_apply,
      Finset.sum_neg_distrib] at hv ⊢
    omega
  have hbetween : ∀ v, (x v ≤ (x + ∑ i ∈ I, p i) v ∧ (x + ∑ i ∈ I, p i) v ≤ y v) ∨
      (y v ≤ (x + ∑ i ∈ I, p i) v ∧ (x + ∑ i ∈ I, p i) v ≤ x v) := by
    intro v
    have hb := hp.partial_between I v
    rcases le_total (x v) (y v) with hle | hle
    · left; rwa [min_eq_left hle, max_eq_right hle] at hb
    · right; rwa [min_eq_right hle, max_eq_left hle] at hb
  have hdist_sum : B.dist x (x + ∑ i ∈ I, p i) + B.dist (x + ∑ i ∈ I, p i) y = 4 := by
    rw [B.dist_add_of_between hbetween, hdist]
  have hw_split : ∑ i ∈ I, w i + ∑ i ∈ Iᶜ, w i = ∑ i : Fin ℓ, w i :=
    Finset.sum_add_sum_compl I w
  rw [isLocalImproveSol_iff, isLocalImproveSol_iff, ← hz, B.dist_comm y (x + ∑ i ∈ I, p i)]
  simp only [Finset.sum_neg_distrib]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · omega
  · constructor <;> intro h
    · rcases le_total 0 (∑ i : Fin ℓ, w i) with h0 | h0
      · rw [min_eq_left h0] at h
        rw [min_eq_right (by linarith)]; linarith
      · rw [min_eq_right h0] at h
        rw [min_eq_left (by linarith)]; linarith
    · rcases le_total 0 (∑ i : Fin ℓ, w i) with h0 | h0
      · rw [min_eq_right (by linarith)] at h
        rw [min_eq_left h0]; linarith
      · rw [min_eq_left (by linarith)] at h
        rw [min_eq_right h0]; linarith

/-- Solutions of Lemma 3.1 are preserved under coordinate axis flips. -/
theorem localImproveSol_flip (B : JumpBox V) (s : V → Bool) (x : V → ℤ) {ℓ : ℕ}
    (p : Fin ℓ → (V → ℤ)) (w : Fin ℓ → ℝ) (I : Finset (Fin ℓ)) :
    IsLocalImproveSol (B.flip s) (JumpBox.flipVec s x) (fun i ↦ JumpBox.flipVec s (p i)) w I ↔
      IsLocalImproveSol B x p w I := by
  rw [isLocalImproveSol_iff, isLocalImproveSol_iff, ← JumpBox.flipVec_sum, ← JumpBox.flipVec_add,
    B.mem_flip_iff, B.dist_flip]

end SolutionAndSymmetry

section StepTransitionsAndClaim45

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding `+χ_a` when `x ≤ z` and `z + χ_a ≤ y` updates `(dist_B(x, z), q(z))` in three
exact ways depending on `(z a ∈ B(a), z a + 1 ∈ B(a))`. -/
theorem phi_add_charVec {B : JumpBox V} {x y z : V → ℤ} (hx : B.mem x) (hy : B.mem y)
    (hxz : ∀ v, x v ≤ z v) {a : V} (hza : z a + 1 ≤ y a) (hzy : ∀ v, z v ≤ y v) :
    B.dist x (z + charVec a) =
      B.dist x z + (if z a ∈ B.sets a ∧ z a + 1 ∈ B.sets a then 1 else 0) ∧
    (z a ∉ B.sets a →
      z a + 1 ∈ B.sets a ∧ B.defectCount (z + charVec a) + 1 = B.defectCount z) ∧
    (z a ∈ B.sets a → z a + 1 ∈ B.sets a →
      B.defectCount (z + charVec a) = B.defectCount z) ∧
    (z a ∈ B.sets a → z a + 1 ∉ B.sets a →
      B.defectCount (z + charVec a) = B.defectCount z + 1) := by
  have hz_ib : B.InBounds z := (B.inBounds_iff z).mpr fun v ↦
    ⟨((B.inBounds_iff x).mp (JumpBox.InBounds.of_mem hx) v).1.trans (hxz v),
     (hzy v).trans ((B.inBounds_iff y).mp (JumpBox.InBounds.of_mem hy) v).2⟩
  have hdist_eq : B.dist x (z + charVec a) =
      B.dist x z + if z a ∈ B.sets a ∧ z a + 1 ∈ B.sets a then 1 else 0 := by
    rw [B.dist_eq_sum, B.dist_eq_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase Finset.univ (fun v ↦ distCoord (B.sets v) (x v) (z v))
        (Finset.mem_univ a)]
    have hrest : ∑ v ∈ Finset.univ.erase a, distCoord (B.sets v) (x v) ((z + charVec a) v) =
        ∑ v ∈ Finset.univ.erase a, distCoord (B.sets v) (x v) (z v) :=
      Finset.sum_congr rfl fun v hv ↦ by simp [Finset.ne_of_mem_erase hv]
    have ha_dist : distCoord (B.sets a) (x a) ((z + charVec a) a) =
        distCoord (B.sets a) (x a) (z a) +
          if z a ∈ B.sets a ∧ z a + 1 ∈ B.sets a then 1 else 0 := by
      simp only [Pi.add_apply, charVec_self]
      rw [← distCoord_add_of_le (B.sets a) (hxz a) (by omega), distCoord_succ_right]
    rw [hrest, ha_dist]
    omega
  refine ⟨hdist_eq, ?_, ?_, ?_⟩
  · intro hna
    have hflank := hz_ib.flank_mem hna
    refine ⟨hflank.2, ?_⟩
    rw [B.defectCount_eq_card, B.defectCount_eq_card]
    have hfilt : (Finset.univ.filter fun v ↦ (z + charVec a) v ∉ B.sets v) =
        (Finset.univ.filter fun v ↦ z v ∉ B.sets v).erase a := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hva : v = a
      · subst hva; simp [hflank.2]
      · simp [hva]
    have ha_mem : a ∈ Finset.univ.filter fun v ↦ z v ∉ B.sets v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hna⟩
    rw [hfilt, Finset.card_erase_of_mem ha_mem]
    have hpos : 0 < (Finset.univ.filter fun v ↦ z v ∉ B.sets v).card :=
      Finset.card_pos.mpr ⟨a, ha_mem⟩
    omega
  · intro ha ha1
    rw [B.defectCount_eq_card, B.defectCount_eq_card]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hva : v = a
    · subst hva; simp [ha, ha1]
    · simp [hva]
  · intro ha hna1
    rw [B.defectCount_eq_card, B.defectCount_eq_card]
    have hfilt : (Finset.univ.filter fun v ↦ (z + charVec a) v ∉ B.sets v) =
        insert a (Finset.univ.filter fun v ↦ z v ∉ B.sets v) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hva : v = a
      · subst hva; simp [hna1]
      · simp [hva]
    have hnot : a ∉ Finset.univ.filter fun v ↦ z v ∉ B.sets v := by simp [ha]
    rw [hfilt, Finset.card_insert_of_notMem hnot]

/-- Subtracting `-χ_a` when `x ≤ z - χ_a` and `z ≤ y` updates `(dist_B(x, z), q(z))` in three
exact ways depending on `(z a ∈ B(a), z a - 1 ∈ B(a))`. -/
theorem phi_sub_charVec {B : JumpBox V} {x y z : V → ℤ} (hx : B.mem x) (hy : B.mem y)
    (hxz : ∀ v, x v ≤ z v) {a : V} (hxa : x a ≤ z a - 1) (hzy : ∀ v, z v ≤ y v) :
    B.dist x (z - charVec a) + (if z a - 1 ∈ B.sets a ∧ z a ∈ B.sets a then 1 else 0) =
      B.dist x z ∧
    (z a ∉ B.sets a →
      z a - 1 ∈ B.sets a ∧ B.defectCount (z - charVec a) + 1 = B.defectCount z) ∧
    (z a ∈ B.sets a → z a - 1 ∈ B.sets a →
      B.defectCount (z - charVec a) = B.defectCount z) ∧
    (z a ∈ B.sets a → z a - 1 ∉ B.sets a →
      B.defectCount (z - charVec a) = B.defectCount z + 1) := by
  have hz_ib : B.InBounds z := (B.inBounds_iff z).mpr fun v ↦
    ⟨((B.inBounds_iff x).mp (JumpBox.InBounds.of_mem hx) v).1.trans (hxz v),
     (hzy v).trans ((B.inBounds_iff y).mp (JumpBox.InBounds.of_mem hy) v).2⟩
  have hdist_eq : B.dist x (z - charVec a) +
      (if z a - 1 ∈ B.sets a ∧ z a ∈ B.sets a then 1 else 0) = B.dist x z := by
    rw [B.dist_eq_sum, B.dist_eq_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase Finset.univ (fun v ↦ distCoord (B.sets v) (x v) (z v))
        (Finset.mem_univ a)]
    have hrest : ∑ v ∈ Finset.univ.erase a, distCoord (B.sets v) (x v) ((z - charVec a) v) =
        ∑ v ∈ Finset.univ.erase a, distCoord (B.sets v) (x v) (z v) :=
      Finset.sum_congr rfl fun v hv ↦ by simp [Finset.ne_of_mem_erase hv]
    have ha_dist : distCoord (B.sets a) (x a) ((z - charVec a) a) +
        (if z a - 1 ∈ B.sets a ∧ z a ∈ B.sets a then 1 else 0) =
        distCoord (B.sets a) (x a) (z a) := by
      simp only [Pi.sub_apply, charVec_self]
      have hsucc := distCoord_succ_right (B.sets a) (z a - 1)
      have hadd := distCoord_add_of_le (B.sets a) hxa (show z a - 1 ≤ z a by omega)
      have heq : z a - 1 + 1 = z a := by omega
      rw [heq] at hsucc
      omega
    rw [hrest]
    omega
  refine ⟨hdist_eq, ?_, ?_, ?_⟩
  · intro hna
    have hflank := hz_ib.flank_mem hna
    refine ⟨hflank.1, ?_⟩
    rw [B.defectCount_eq_card, B.defectCount_eq_card]
    have hfilt : (Finset.univ.filter fun v ↦ (z - charVec a) v ∉ B.sets v) =
        (Finset.univ.filter fun v ↦ z v ∉ B.sets v).erase a := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hva : v = a
      · subst hva; simp [hflank.1]
      · simp [hva]
    have ha_mem : a ∈ Finset.univ.filter fun v ↦ z v ∉ B.sets v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hna⟩
    rw [hfilt, Finset.card_erase_of_mem ha_mem]
    have hpos : 0 < (Finset.univ.filter fun v ↦ z v ∉ B.sets v).card :=
      Finset.card_pos.mpr ⟨a, ha_mem⟩
    omega
  · intro ha ham1
    rw [B.defectCount_eq_card, B.defectCount_eq_card]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hva : v = a
    · subst hva; simp [ha, ham1]
    · simp [hva]
  · intro ha hnam1
    rw [B.defectCount_eq_card, B.defectCount_eq_card]
    have hfilt : (Finset.univ.filter fun v ↦ (z - charVec a) v ∉ B.sets v) =
        insert a (Finset.univ.filter fun v ↦ z v ∉ B.sets v) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hva : v = a
      · subst hva; simp [hnam1]
      · simp [hva]
    have hnot : a ∉ Finset.univ.filter fun v ↦ z v ∉ B.sets v := by simp [ha]
    rw [hfilt, Finset.card_insert_of_notMem hnot]

/-- Good states `{(0, 0), (0, 2), (1, 1), (2, 0)}` for `ϕ(z) = (dist_B(x, z), q(z))` in Lemma 3.3
and Claim 4.5 (`main.tex:448`, `757`). -/
def IsGoodPhi (d q : ℕ) : Prop :=
  (d = 0 ∧ q = 0) ∨ (d = 0 ∧ q = 2) ∨ (d = 1 ∧ q = 1) ∨ (d = 2 ∧ q = 0)

theorem isGoodPhi_iff {d q : ℕ} :
    IsGoodPhi d q ↔ (d = 0 ∧ q = 0) ∨ (d = 0 ∧ q = 2) ∨ (d = 1 ∧ q = 1) ∨ (d = 2 ∧ q = 0) :=
  Iff.rfl

/-- Helper: when `z = x + ∑_{j ∈ I} p_j` has `z a < y a`, there is `i ∈ Iᶜ` with
`p_i = χ_a + χ_c` for some `c ∈ V`. -/
theorem exists_compl_incident {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hxy : ∀ v, x v ≤ y v) (hp : IsTwoStepDecomp x y p) (I : Finset (Fin ℓ))
    {a : V} (hlt : (x + ∑ j ∈ I, p j) a < y a) :
    ∃ (i : Fin ℓ) (c : V), i ∉ I ∧ p i = charVec a + charVec c := by
  have hsum_compl : ∑ j ∈ Iᶜ, p j a = y a - (x + ∑ j ∈ I, p j) a := by
    have hv := congrFun hp.sum_eq a
    have hsplit : ∑ j ∈ I, p j a + ∑ j ∈ Iᶜ, p j a = ∑ j : Fin ℓ, p j a :=
      Finset.sum_add_sum_compl I (fun j ↦ p j a)
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hv ⊢
    omega
  have hex_i : ∃ i ∈ Iᶜ, 0 < p i a := by
    by_contra h
    push Not at h
    have hle : ∑ j ∈ Iᶜ, p j a ≤ 0 := Finset.sum_nonpos fun j hj ↦ h j hj
    omega
  obtain ⟨i, hi, hpia⟩ := hex_i
  obtain ⟨u, v, huv⟩ :=
    (l1Norm_eq_two_of_nonneg_iff fun w ↦ hp.coord_nonneg (hxy w) i).mp (hp.norm_eq i)
  have hv' := congrFun huv a
  simp only [Pi.add_apply, charVec_apply] at hv'
  by_cases hau : a = u
  · exact ⟨i, v, Finset.mem_compl.mp hi, by rw [huv, hau]⟩
  · by_cases hav : a = v
    · exact ⟨i, u, Finset.mem_compl.mp hi, by rw [huv, hav, add_comm]⟩
    · simp [hau, hav] at hv'; omega

/-- Helper: when `z = x + ∑_{j ∈ I} p_j` has `x a < z a`, there is `i ∈ I` with
`p_i = χ_a + χ_c` for some `c ∈ V`. -/
theorem exists_mem_incident {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hxy : ∀ v, x v ≤ y v) (hp : IsTwoStepDecomp x y p) (I : Finset (Fin ℓ))
    {a : V} (hlt : x a < (x + ∑ j ∈ I, p j) a) :
    ∃ (i : Fin ℓ) (c : V), i ∈ I ∧ p i = charVec a + charVec c := by
  have hpos : 0 < ∑ j ∈ I, p j a := by
    simp only [Pi.add_apply, Finset.sum_apply] at hlt; omega
  have hex_i : ∃ i ∈ I, 0 < p i a := by
    by_contra h
    push Not at h
    have hle : ∑ j ∈ I, p j a ≤ 0 := Finset.sum_nonpos fun j hj ↦ h j hj
    omega
  obtain ⟨i, hi, hpia⟩ := hex_i
  obtain ⟨u, v, huv⟩ :=
    (l1Norm_eq_two_of_nonneg_iff fun w ↦ hp.coord_nonneg (hxy w) i).mp (hp.norm_eq i)
  have hv' := congrFun huv a
  simp only [Pi.add_apply, charVec_apply] at hv'
  by_cases hau : a = u
  · exact ⟨i, v, hi, by rw [huv, hau]⟩
  · by_cases hav : a = v
    · exact ⟨i, u, hi, by rw [huv, hav, add_comm]⟩
    · simp [hau, hav] at hv'; omega

/-- Helper: two-step transition `(z ↦ z + χ_a + χ_b)` bounds from `z = x + ∑_{j ∈ I} p_j` when
`i ∉ I` and `p i = χ_a + χ_b`. -/
theorem step_two_bounds {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hxy : ∀ v, x v ≤ y v) (hp : IsTwoStepDecomp x y p) (I : Finset (Fin ℓ))
    {i : Fin ℓ} {a b : V} (hni : i ∉ I) (hab : p i = charVec a + charVec b) :
    let z := x + ∑ j ∈ I, p j
    (∀ v, x v ≤ z v) ∧ (∀ v, z v ≤ y v) ∧ z a + 1 ≤ y a ∧
    (∀ v, x v ≤ (z + charVec a) v) ∧ (∀ v, (z + charVec a) v ≤ y v) ∧
    (z + charVec a) b + 1 ≤ y b ∧ x + ∑ j ∈ insert i I, p j = z + charVec a + charVec b := by
  intro z
  have hxz : ∀ v, x v ≤ z v := fun v ↦ by
    have hb := (hp.partial_between I v).1; rwa [min_eq_left (hxy v)] at hb
  have hzy : ∀ v, z v ≤ y v := fun v ↦ by
    have hb := (hp.partial_between I v).2; rwa [max_eq_right (hxy v)] at hb
  have hz_next : x + ∑ j ∈ insert i I, p j = z + charVec a + charVec b := by
    rw [Finset.sum_insert hni, hab]
    ext v; simp only [z, Pi.add_apply]; omega
  have hzpi_le : ∀ v, (z + charVec a + charVec b) v ≤ y v := fun v ↦ by
    rw [← hz_next]
    have hb := (hp.partial_between (insert i I) v).2; rwa [max_eq_right (hxy v)] at hb
  refine ⟨hxz, hzy, ?_, ?_, ?_, ?_, hz_next⟩
  · have := hzpi_le a; have hba := charVec_nonneg b a
    simp only [Pi.add_apply, charVec_self] at this; omega
  · intro v; have := hxz v; have := charVec_nonneg a v; simp only [Pi.add_apply]; omega
  · intro v; have h1 := hzpi_le v; have h2 := charVec_nonneg b v
    simp only [Pi.add_apply] at h1 ⊢; omega
  · have := hzpi_le b; simp only [Pi.add_apply, charVec_self] at this ⊢; omega

end StepTransitionsAndClaim45

section Claim45

variable {V : Type*} [Fintype V]

/-- **Claim 4.5 (`clm:02`, `main.tex:755-761`)** (also the inductive core of Lemma 3.3,
`main.tex:447-482`): starting from `I₀ ⊆ [ℓ]` with `ϕ(z₀) ∈ {(0,0), (0,2), (1,1), (2,0)}` when
`x ≤ y` and `dist_B(x, y) ≥ 2`, there exists `I ⊇ I₀` with `z ∈ B` and `dist_B(x, z) = 2`. -/
theorem claim_reachable_from_good {B : JumpBox V} {x y : V → ℤ} {ℓ : ℕ}
    {p : Fin ℓ → (V → ℤ)}
    (hx : B.mem x) (hy : B.mem y) (hxy : ∀ v, x v ≤ y v) (hdist : 2 ≤ B.dist x y)
    (hp : IsTwoStepDecomp x y p) (I₀ : Finset (Fin ℓ))
    (hgood : IsGoodPhi (B.dist x (x + ∑ i ∈ I₀, p i)) (B.defectCount (x + ∑ i ∈ I₀, p i))) :
    ∃ I : Finset (Fin ℓ), I₀ ⊆ I ∧
      B.mem (x + ∑ i ∈ I, p i) ∧ B.dist x (x + ∑ i ∈ I, p i) = 2 := by
  classical
  suffices h : ∀ (rem : ℕ) (I : Finset (Fin ℓ)), Iᶜ.card ≤ rem →
      IsGoodPhi (B.dist x (x + ∑ i ∈ I, p i)) (B.defectCount (x + ∑ i ∈ I, p i)) →
      ∃ I' : Finset (Fin ℓ), I ⊆ I' ∧
        B.mem (x + ∑ i ∈ I', p i) ∧ B.dist x (x + ∑ i ∈ I', p i) = 2 by
    exact h I₀ᶜ.card I₀ le_rfl hgood
  intro rem
  induction rem with
  | zero =>
    intro I hrem hg
    have hIc : Iᶜ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
    have hIuniv : I = Finset.univ := by
      ext i; simp only [Finset.mem_univ, iff_true]; by_contra hni
      exact Finset.notMem_empty i (hIc ▸ Finset.mem_compl.mpr hni)
    have hzy : x + ∑ i ∈ I, p i = y := by
      rw [hIuniv, ← hp.sum_eq]; ext v; simp
    rw [hzy] at hg
    rcases hg with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩
    · omega
    · omega
    · omega
    · exact ⟨I, Finset.Subset.refl I, hzy ▸ hy, hzy ▸ hd⟩
  | succ rem ih =>
    intro I hrem hg
    set z := x + ∑ i ∈ I, p i
    rcases hg with ⟨hd, hq⟩ | ⟨hd, hq⟩ | ⟨hd, hq⟩ | ⟨hd, hq⟩
    · -- Case ϕ(z) = (0, 0)
      have hne_compl : Iᶜ.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hIuniv : I = Finset.univ := by
          ext i; simp only [Finset.mem_univ, iff_true]; by_contra hni
          exact Finset.notMem_empty i (hemp ▸ Finset.mem_compl.mpr hni)
        have hzy : z = y := by simp only [z, hIuniv, ← hp.sum_eq]; ext v; simp
        rw [hzy] at hd; omega
      obtain ⟨i, hi⟩ := hne_compl
      have hni : i ∉ I := Finset.mem_compl.mp hi
      obtain ⟨a, b, hab⟩ :=
        (l1Norm_eq_two_of_nonneg_iff fun v ↦ hp.coord_nonneg (hxy v) i).mp (hp.norm_eq i)
      obtain ⟨hxz, hzy, hza_le, hxz1, hzy1, hz1b_le, hz_next⟩ :=
        step_two_bounds hxy hp I hni hab
      have hz_mem : B.mem z := (B.defectCount_eq_zero_iff z).mp hq
      have h1 := phi_add_charVec hx hy hxz hza_le hzy
      have h2 := phi_add_charVec hx hy hxz1 hz1b_le hzy1
      have hgood_next : IsGoodPhi (B.dist x (x + ∑ j ∈ insert i I, p j))
          (B.defectCount (x + ∑ j ∈ insert i I, p j)) := by
        rw [hz_next]
        by_cases ha1 : z a + 1 ∈ B.sets a
        · have hd1 : B.dist x (z + charVec a) = 1 := by
            rw [h1.1, hd, ite_eq_left ⟨hz_mem.coord a, ha1⟩]
          have hq1 : B.defectCount (z + charVec a) = 0 := by
            rw [h1.2.2.1 (hz_mem.coord a) ha1, hq]
          have hz1_mem : B.mem (z + charVec a) := (B.defectCount_eq_zero_iff _).mp hq1
          by_cases hb1 : (z + charVec a) b + 1 ∈ B.sets b
          · right; right; right
            exact ⟨by rw [h2.1, hd1, ite_eq_left ⟨hz1_mem.coord b, hb1⟩],
              by rw [h2.2.2.1 (hz1_mem.coord b) hb1, hq1]⟩
          · right; right; left
            exact ⟨by rw [h2.1, hd1, ite_eq_right (fun h ↦ hb1 h.2)],
              by rw [h2.2.2.2 (hz1_mem.coord b) hb1, hq1]⟩
        · have hd1 : B.dist x (z + charVec a) = 0 := by
            rw [h1.1, hd, ite_eq_right (fun h ↦ ha1 h.2)]
          have hq1 : B.defectCount (z + charVec a) = 1 := by
            rw [h1.2.2.2 (hz_mem.coord a) ha1, hq]
          by_cases hzb : (z + charVec a) b ∈ B.sets b
          · by_cases hb1 : (z + charVec a) b + 1 ∈ B.sets b
            · right; right; left
              exact ⟨by rw [h2.1, hd1, ite_eq_left ⟨hzb, hb1⟩],
                by rw [h2.2.2.1 hzb hb1, hq1]⟩
            · right; left
              exact ⟨by rw [h2.1, hd1, ite_eq_right (fun h ↦ hb1 h.2)],
                by rw [h2.2.2.2 hzb hb1, hq1]⟩
          · left
            have hq2 : B.defectCount (z + charVec a + charVec b) + 1 =
                B.defectCount (z + charVec a) := (h2.2.1 hzb).2
            rw [hq1] at hq2
            exact ⟨by rw [h2.1, hd1, ite_eq_right (fun h ↦ hzb h.1)], Nat.succ_inj.mp hq2⟩
      have hcard_next : (insert i I)ᶜ.card ≤ rem := by
        have hcomp : (insert i I)ᶜ = Iᶜ.erase i := by ext j; simp
        rw [hcomp, Finset.card_erase_of_mem hi]
        have hpos : 0 < Iᶜ.card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      obtain ⟨I', hsub, hmem', hdist'⟩ := ih (insert i I) hcard_next hgood_next
      exact ⟨I', (Finset.subset_insert i I).trans hsub, hmem', hdist'⟩
    · -- Case ϕ(z) = (0, 2)
      have hqpos : 0 < (Finset.univ.filter fun v ↦ z v ∉ B.sets v).card := by
        rw [← B.defectCount_eq_card]; omega
      obtain ⟨a, ha_filt⟩ := Finset.card_pos.mp hqpos
      have hna : z a ∉ B.sets a := (Finset.mem_filter.mp ha_filt).2
      have hzy_a : z a ≤ y a := by
        have hb := (hp.partial_between I a).2; rwa [max_eq_right (hxy a)] at hb
      obtain ⟨i, c, hni, hac⟩ :=
        exists_compl_incident hxy hp I
          (lt_of_le_of_ne hzy_a fun heq ↦ hna (by rw [show z a = y a from heq]; exact hy.coord a))
      obtain ⟨hxz, hzy, hza_le, hxz1, hzy1, hz1c_le, hz_next⟩ :=
        step_two_bounds hxy hp I hni hac
      have h1 := phi_add_charVec hx hy hxz hza_le hzy
      have h2 := phi_add_charVec hx hy hxz1 hz1c_le hzy1
      have hd1 : B.dist x (z + charVec a) = 0 := by
        rw [h1.1, hd, ite_eq_right (fun h ↦ hna h.1)]
      have hq1 : B.defectCount (z + charVec a) = 1 := by
        have hq1' : B.defectCount (z + charVec a) + 1 = B.defectCount z := (h1.2.1 hna).2
        omega
      have hgood_next : IsGoodPhi (B.dist x (x + ∑ j ∈ insert i I, p j))
          (B.defectCount (x + ∑ j ∈ insert i I, p j)) := by
        rw [hz_next]
        by_cases hzc : (z + charVec a) c ∈ B.sets c
        · by_cases hc1 : (z + charVec a) c + 1 ∈ B.sets c
          · right; right; left
            exact ⟨by rw [h2.1, hd1, ite_eq_left ⟨hzc, hc1⟩], by rw [h2.2.2.1 hzc hc1, hq1]⟩
          · right; left
            exact ⟨by rw [h2.1, hd1, ite_eq_right (fun h ↦ hc1 h.2)],
              by rw [h2.2.2.2 hzc hc1, hq1]⟩
        · left
          have hq2 : B.defectCount (z + charVec a + charVec c) + 1 =
              B.defectCount (z + charVec a) := (h2.2.1 hzc).2
          rw [hq1] at hq2
          exact ⟨by rw [h2.1, hd1, ite_eq_right (fun h ↦ hzc h.1)], Nat.succ_inj.mp hq2⟩
      have hi : i ∈ Iᶜ := Finset.mem_compl.mpr hni
      have hcard_next : (insert i I)ᶜ.card ≤ rem := by
        have hcomp : (insert i I)ᶜ = Iᶜ.erase i := by ext j; simp
        rw [hcomp, Finset.card_erase_of_mem hi]
        have hpos : 0 < Iᶜ.card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      obtain ⟨I', hsub, hmem', hdist'⟩ := ih (insert i I) hcard_next hgood_next
      exact ⟨I', (Finset.subset_insert i I).trans hsub, hmem', hdist'⟩
    · -- Case ϕ(z) = (1, 1)
      have hqpos : 0 < (Finset.univ.filter fun v ↦ z v ∉ B.sets v).card := by
        rw [← B.defectCount_eq_card]; omega
      obtain ⟨a, ha_filt⟩ := Finset.card_pos.mp hqpos
      have hna : z a ∉ B.sets a := (Finset.mem_filter.mp ha_filt).2
      have hzy_a : z a ≤ y a := by
        have hb := (hp.partial_between I a).2; rwa [max_eq_right (hxy a)] at hb
      obtain ⟨i, c, hni, hac⟩ :=
        exists_compl_incident hxy hp I
          (lt_of_le_of_ne hzy_a fun heq ↦ hna (by rw [show z a = y a from heq]; exact hy.coord a))
      obtain ⟨hxz, hzy, hza_le, hxz1, hzy1, hz1c_le, hz_next⟩ :=
        step_two_bounds hxy hp I hni hac
      have h1 := phi_add_charVec hx hy hxz hza_le hzy
      have h2 := phi_add_charVec hx hy hxz1 hz1c_le hzy1
      have hd1 : B.dist x (z + charVec a) = 1 := by
        rw [h1.1, hd, ite_eq_right (fun h ↦ hna h.1)]
      have hq1 : B.defectCount (z + charVec a) = 0 := by
        have hq1' : B.defectCount (z + charVec a) + 1 = B.defectCount z := (h1.2.1 hna).2
        omega
      have hz1_mem : B.mem (z + charVec a) := (B.defectCount_eq_zero_iff _).mp hq1
      have hgood_next : IsGoodPhi (B.dist x (x + ∑ j ∈ insert i I, p j))
          (B.defectCount (x + ∑ j ∈ insert i I, p j)) := by
        rw [hz_next]
        by_cases hc1 : (z + charVec a) c + 1 ∈ B.sets c
        · right; right; right
          exact ⟨by rw [h2.1, hd1, ite_eq_left ⟨hz1_mem.coord c, hc1⟩],
            by rw [h2.2.2.1 (hz1_mem.coord c) hc1, hq1]⟩
        · right; right; left
          exact ⟨by rw [h2.1, hd1, ite_eq_right (fun h ↦ hc1 h.2)],
            by rw [h2.2.2.2 (hz1_mem.coord c) hc1, hq1]⟩
      have hi : i ∈ Iᶜ := Finset.mem_compl.mpr hni
      have hcard_next : (insert i I)ᶜ.card ≤ rem := by
        have hcomp : (insert i I)ᶜ = Iᶜ.erase i := by ext j; simp
        rw [hcomp, Finset.card_erase_of_mem hi]
        have hpos : 0 < Iᶜ.card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      obtain ⟨I', hsub, hmem', hdist'⟩ := ih (insert i I) hcard_next hgood_next
      exact ⟨I', (Finset.subset_insert i I).trans hsub, hmem', hdist'⟩
    · -- Case ϕ(z) = (2, 0)
      exact ⟨I, Finset.Subset.refl I, (B.defectCount_eq_zero_iff z).mp hq, hd⟩

end Claim45

end Papers.arxiv_2209_00779

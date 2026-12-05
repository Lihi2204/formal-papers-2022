module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Everett Sullivan,
   "Exactly-Solvable Self-Trapping Lattice Walks. Part I: Trapping in Ladder Graphs",
   arXiv:2207.00539, https://arxiv.org/abs/2207.00539v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00539.TriangularPrecursors
import Papers.arxiv_2207_00539.Transfer
import Papers.arxiv_2207_00539.GeneratingFunctions

/-!
# Unbiased Growing Self-Avoiding Walks on Triangular Ladders

Coupled renewal equations, closed-form OGFs `N(x)`, `W(x)`, `Δ(x)`, erratum counterexamples,
termination, expected lengths, variances, and initial trapping probabilities (`ℓ = 0, …, 7`) on
`Δ*_∞` (`oneSidedTriangularLadder`) and `Δ_∞` (`triangularLadder`) under standard Lean axioms.
Corresponds to Sections 2.3.3–2.3.4 (lines 1176–1352) and Section 3 (line 1791) of Klotz and
Sullivan (`arXiv:2207.00539v1`, `main.tex`); `triWide_ogf_printed_ne`
and `triDouble_ogf_printed_ne` disprove the two display errata at `x = 1`.
-/

public section
namespace Papers.arxiv_2207_00539
open Finset Polynomial
open scoped BigOperators

/-! ### 1. Ray-Cut Wrappers and Step Unrolling Helpers on `Δ_∞` -/

private lemma triOrigin_x : triOrigin.1.1 = 0 := by simp
private lemma triVertex_eq_iff {u v : TriVertex} : u = v ↔ u.1.1 = v.1.1 :=
  ⟨congrArg (fun w : TriVertex ↦ w.1.1), triVertex_ext_x⟩
private lemma cut_right_narrow (c : ℤ) (B : Finset TriVertex) (hB : ∀ b ∈ B, b.1.1 < c)
    (h1 : mkTri (c - 1) ∈ B) (h2 : mkTri (c - 2) ∈ B) (ℓ : ℕ) :
    trappedProb triangularLadder 1 B (mkTri c) ℓ = triNarrowProb ℓ := by
  simpa only [Nat.cast_zero, add_zero, mkOneTri_zero, ← triNarrowProb_def] using
    trappedProb_tri_right_cut c 0 B hB h1 h2 ℓ
private lemma cut_right_wide (c : ℤ) (B : Finset TriVertex) (hB : ∀ b ∈ B, b.1.1 < c)
    (h1 : mkTri (c - 1) ∈ B) (h2 : mkTri (c - 2) ∈ B) (ℓ : ℕ) :
    trappedProb triangularLadder 1 B (mkTri (c + 1)) ℓ = triWideProb ℓ := by
  simpa only [Nat.cast_one, mkOneTri_one, ← triWideProb_def] using
    trappedProb_tri_right_cut c 1 B hB h1 h2 ℓ
private lemma cut_left_narrow (c : ℤ) (B : Finset TriVertex) (hB : ∀ b ∈ B, c < b.1.1)
    (h1 : mkTri (c + 1) ∈ B) (h2 : mkTri (c + 2) ∈ B) (ℓ : ℕ) :
    trappedProb triangularLadder 1 B (mkTri c) ℓ = triNarrowProb ℓ := by
  simpa only [Nat.cast_zero, sub_zero, mkOneTri_zero, ← triNarrowProb_def] using
    trappedProb_tri_left_cut c 0 B hB h1 h2 ℓ
private lemma avail_mkTri_image {B : Finset TriVertex} {k : ℤ} {S : Finset ℤ}
    (hiff : ∀ m : ℤ, m ∈ S ↔ (m = k - 2 ∨ m = k - 1 ∨ m = k + 1 ∨ m = k + 2) ∧ mkTri m ∉ B) :
    availableNeighbors triangularLadder B (mkTri k) = S.image mkTri := by
  ext v; rw [mem_avail_tri, mem_image]
  have hv : v = mkTri v.1.1 := triVertex_ext_x (mkTri_x _).symm
  refine ⟨fun ⟨hadj, hvB⟩ ↦ ⟨v.1.1, (hiff v.1.1).mpr ⟨?_, hv ▸ hvB⟩, hv.symm⟩,
    fun ⟨m, hmS, hEq⟩ ↦ hEq ▸ ⟨?_, ((hiff m).mp hmS).2⟩⟩
  · rcases hadj with h | h | h | h <;> have := congrArg (fun u : TriVertex ↦ u.1.1) h <;>
      simp only [mkTri_x] at this <;> omega
  · rcases ((hiff m).mp hmS).1 with rfl | rfl | rfl | rfl <;> simp
private lemma avail_zero_of_m1_1 {B : Finset TriVertex} (hm1 : mkTri (-1) ∈ B) (h1 : mkTri 1 ∈ B) :
    availableNeighbors triangularLadder B (mkTri 0) =
      (({-2, 2} : Finset ℤ).filter (mkTri · ∉ B)).image mkTri :=
  avail_mkTri_image fun m ↦ by
    simp only [mem_filter, mem_insert, mem_singleton]
    refine ⟨fun ⟨_, hm⟩ ↦ ⟨by omega, hm⟩, fun ⟨_, hm⟩ ↦ ⟨?_, hm⟩⟩
    rcases show m = -2 ∨ m = -1 ∨ m = 1 ∨ m = 2 by omega with rfl | rfl | rfl | rfl <;>
      simp_all
private lemma trappedProb_succ_one {B : Finset TriVertex} {u w : TriVertex} (hu : u ∉ B)
    (hAvail : availableNeighbors triangularLadder B u = {w}) (ℓ : ℕ) :
    trappedProb triangularLadder 1 B u (ℓ + 1) = trappedProb triangularLadder 1 (insert u B) w ℓ :=
  by rw [trappedProb_succ_eq _ 1 hu ℓ, hAvail, sum_singleton, stepProb_unbiased, hAvail]; simp
private lemma trappedProb_succ_two {B : Finset TriVertex} {u w₁ w₂ : TriVertex} (hu : u ∉ B)
    (hne : w₁ ≠ w₂) (hAvail : availableNeighbors triangularLadder B u = {w₁, w₂}) (ℓ : ℕ) :
    trappedProb triangularLadder 1 B u (ℓ + 1) =
      (1 / 2 : ℝ) * trappedProb triangularLadder 1 (insert u B) w₁ ℓ +
        (1 / 2 : ℝ) * trappedProb triangularLadder 1 (insert u B) w₂ ℓ := by
  rw [trappedProb_succ_eq _ 1 hu ℓ, hAvail, sum_pair hne]; simp only [stepProb_unbiased, hAvail,
    mem_insert, mem_singleton, true_or, or_true, ↓reduceIte, card_pair hne, Nat.cast_ofNat]
private lemma trappedProb_succ_three {B : Finset TriVertex} {u w₁ w₂ w₃ : TriVertex} (hu : u ∉ B)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hAvail : availableNeighbors triangularLadder B u = {w₁, w₂, w₃}) (ℓ : ℕ) :
    trappedProb triangularLadder 1 B u (ℓ + 1) =
      (1 / 3 : ℝ) * trappedProb triangularLadder 1 (insert u B) w₁ ℓ +
        (1 / 3 : ℝ) * trappedProb triangularLadder 1 (insert u B) w₂ ℓ +
        (1 / 3 : ℝ) * trappedProb triangularLadder 1 (insert u B) w₃ ℓ := by
  have h1 : w₁ ∉ ({w₂, w₃} : Finset TriVertex) := by simp [h12, h13]
  have hc : ({w₁, w₂, w₃} : Finset TriVertex).card = 3 := by
    rw [card_insert_of_notMem h1, card_pair h23]
  rw [trappedProb_succ_eq _ 1 hu ℓ, hAvail, sum_insert h1, sum_pair h23]
  simp only [stepProb_unbiased, hAvail, mem_insert, mem_singleton, true_or, or_true, ↓reduceIte, hc,
    Nat.cast_ofNat]; ring

/-! ### 2. Unified Horizontal-Run Decomposition and Exact `Δ*_∞` Recurrences -/

private noncomputable def triNarrowShift : ℕ → ℝ | 0 => 0 | k + 1 => triNarrowProb k
private def wallL (w : Bool) : Finset TriVertex :=
  if w then {mkTri (-2), mkTri (-1)} else {mkTri (-1)}
private noncomputable def wallH (w : Bool) (m : ℕ) : ℝ :=
  if w then (if m = 0 then 1 else 0) else triNarrowShift m
private lemma sum_walk_conv (f g w : ℕ → ℝ) (d b N m : ℕ) (hd : 0 < d) (hN1 : N ≤ m + 3)
    (hN2 : ∀ n, d * n + b < m + 3 → n < N)
    (hf : ∀ i, f i = ∑ n ∈ range (i + 1), if d * n + b = i then w n else 0) :
    ∑ i ∈ range (m + 3), f i * g (m + 2 - i) =
      ∑ n ∈ range N, if d * n + b < m + 3 then w n * g (m + 2 - (d * n + b)) else 0 := by
  have hex : ∀ i ∈ range (m + 3), f i * g (m + 2 - i) =
      ∑ n ∈ range (m + 3), if d * n + b = i then w n * g (m + 2 - i) else 0 := fun i hi ↦ by
    rw [hf i, sum_mul]; have hi' := mem_range.mp hi
    refine (sum_subset (range_mono (by omega)) fun n _ hn ↦ ?_).trans
      (sum_congr rfl fun n _ ↦ by split_ifs <;> simp)
    have := Nat.le_mul_of_pos_left n hd; rw [mem_range] at hn; simp [show d * n + b ≠ i by omega]
  rw [sum_congr rfl hex, sum_comm]; simp_rw [sum_ite_eq, mem_range]
  exact (sum_subset (range_mono hN1) fun n _ hn ↦ by
    rw [mem_range] at hn; simp [show ¬ d * n + b < m + 3 from fun h ↦ hn (hN2 n h)]).symm
private lemma conv_len_add2 (f g : ℕ → ℝ) (m : ℕ)
    (hf : ∀ i, f i = ∑ n ∈ range (i + 1), if 1 * n + 2 = i then (1 : ℝ) / 3 ^ (n + 2) else 0) :
    ∑ i ∈ range (m + 3), f i * g (m + 2 - i) = (1 / 9 : ℝ) * g m +
      ∑ k ∈ range m, (1 / 3 : ℝ) ^ (k + 1) * ((1 / 9 : ℝ) * g (m - 1 - k)) := by
  rw [sum_walk_conv f g (fun n ↦ (1 : ℝ) / 3 ^ (n + 2)) 1 2 (m + 1) m one_pos (by omega)
      (fun _ _ ↦ by omega) hf, sum_range_succ', add_comm]; congr 1; · simp; norm_num
  · refine sum_congr rfl fun k hk ↦ ?_; have := mem_range.mp hk
    simp only [one_mul, show k + 1 + 2 < m + 3 by omega, ↓reduceIte,
      show m + 2 - (k + 1 + 2) = m - 1 - k by omega, pow_add, one_div, inv_pow]; ring
private lemma tri_run_unroll (P : ℕ → ℕ → ℝ) (h : ℕ → ℝ) (h0 : ∀ n, P n 0 = 0) (h1 : ∀ n, P n 1 = 0)
    (hz : ∀ m, P 0 (m + 2) = (1 / 3) * P 1 (m + 1) + (1 / 9) * triWideProb m +
      (4 / 9) * triNarrowProb m + (1 / 9) * h m)
    (hs : ∀ j m, P (j + 1) (m + 2) = (1 / 3) * P (j + 2) (m + 1) + (1 / 9) * triWideProb m +
      (5 / 18) * triNarrowProb m + (1 / 9) * (if j + 1 ≤ m then h (m - (j + 1)) else 0) +
      (1 / 6) * (if j ≤ m then h (m - j) else 0)) (ℓ : ℕ) :
    P 0 ℓ = (∑ i ∈ range (ℓ + 1), (triDownHookProb i + triUpHookProb i) * h (ℓ - i)) +
      (∑ i ∈ range (ℓ + 1), triUpTwistProb i * triWideProb (ℓ - i)) +
      (∑ i ∈ range (ℓ + 1), (triDownTwistProb i + triCrookedProb i +
        (if i = 2 then (1 : ℝ) / 3 else 0)) * triNarrowProb (ℓ - i)) := by
  let S : ℕ → ℕ → ℝ := fun j m ↦ (1 / 9) * triWideProb m + (1 / 9) * triNarrowProb m +
    (1 / 6) * triNarrowProb m + (1 / 9) * (if j + 1 ≤ m then h (m - (j + 1)) else 0) +
    (1 / 6) * (if j ≤ m then h (m - j) else 0)
  have hunroll : ∀ r j, P (j + 1) (r + 1) =
      ∑ k ∈ range r, (1 / 3 : ℝ) ^ k * S (j + k) (r - 1 - k) := fun r ↦ by
    induction r with
    | zero => intro j; simp [h1]
    | succ m ih =>
      intro j; rw [hs j m, sum_range_succ', pow_zero, one_mul, Nat.add_zero, Nat.add_sub_cancel,
        Nat.sub_zero, add_comm, ih (j + 1), mul_sum, sum_congr rfl fun k _ ↦ by
          rw [← mul_assoc, ← pow_succ', show j + 1 + k = j + (k + 1) by omega,
            show m - 1 - k = m - (k + 1) by omega]]; dsimp [S]; ring
  rcases ℓ with _ | _ | m
  · rw [h0]; simp [triDownHookProb_eq, triUpHookProb_eq, triUpTwistProb_eq, triDownTwistProb_eq,
      triCrookedProb_eq]
  · rw [h1]; simp [triDownHookProb_eq, triUpHookProb_eq, triUpTwistProb_eq, triDownTwistProb_eq,
      triCrookedProb_eq, sum_range_succ]
  · rw [hz m, hunroll m 0, mul_sum]; simp_rw [add_mul, sum_add_distrib]
    have hd2 : ∑ i ∈ range (m + 3), (if i = 2 then (1 : ℝ) / 3 else 0) *
        triNarrowProb (m + 2 - i) = (1 / 3 : ℝ) * triNarrowProb m := by
      rw [sum_eq_single 2] <;> [simp; (intro i _ hi; simp [hi]);
        (intro hnot; exact (hnot (mem_range.mpr (by omega))).elim)]
    rw [hd2, conv_len_add2 triUpTwistProb triWideProb m (fun i ↦ by simp only [triUpTwistProb_def,
        triUpTwistWalk_length, walkProb_triUpTwistWalk, one_mul]),
      conv_len_add2 triCrookedProb triNarrowProb m (fun i ↦ by simp only [triCrookedProb_def,
        triCrookedWalk_length, walkProb_triCrookedWalk, one_mul]),
      sum_walk_conv triDownTwistProb triNarrowProb (fun n ↦ (1 : ℝ) / (2 * 3 ^ (n + 2)))
        1 3 m m one_pos (by omega) (fun _ _ ↦ by omega) (fun i ↦ by simp only [triDownTwistProb_def,
          triDownTwistWalk_length, walkProb_triDownTwistWalk, one_mul]),
      sum_walk_conv triUpHookProb h (fun n ↦ (1 : ℝ) / 3 ^ (n + 2)) 2 2 (m + 1) m two_pos
        (by omega) (fun _ _ ↦ by omega) (fun i ↦ by simp only [triUpHookProb_def,
          triUpHookWalk_length, walkProb_triUpHookWalk]),
      sum_walk_conv triDownHookProb h (fun n ↦ (1 : ℝ) / (2 * 3 ^ (n + 2))) 2 3 m m two_pos
        (by omega) (fun _ _ ↦ by omega) (fun i ↦ by simp only [triDownHookProb_def,
          triDownHookWalk_length, walkProb_triDownHookWalk]), sum_range_succ' _ m]
    have hTd : ∑ k ∈ range m, (if 1 * k + 3 < m + 3 then (1 : ℝ) / (2 * 3 ^ (k + 2)) *
        triNarrowProb (m + 2 - (1 * k + 3)) else 0) =
        ∑ k ∈ range m, (1 / 3 : ℝ) ^ (k + 1) * ((1 / 6 : ℝ) * triNarrowProb (m - 1 - k)) := by
      refine sum_congr rfl fun k hk ↦ ?_; have := mem_range.mp hk
      simp only [one_mul, show k + 3 < m + 3 by omega, ↓reduceIte,
        show m + 2 - (k + 3) = m - 1 - k by omega, pow_add, one_div, mul_inv_rev, inv_pow]; ring
    have hUp : ∑ k ∈ range m, (if 2 * (k + 1) + 2 < m + 3 then (1 : ℝ) / 3 ^ (k + 1 + 2) *
        h (m + 2 - (2 * (k + 1) + 2)) else 0) = ∑ k ∈ range m, (1 / 3 : ℝ) ^ (k + 1) *
          ((1 / 9 : ℝ) * (if k + 1 ≤ m - 1 - k then h (m - 1 - k - (k + 1)) else 0)) :=
      sum_congr rfl fun k _ ↦ by
        by_cases hc : k + 1 ≤ m - 1 - k
        · simp only [hc, show 2 * (k + 1) + 2 < m + 3 by omega, ↓reduceIte,
            show m + 2 - (2 * (k + 1) + 2) = m - 1 - k - (k + 1) by omega, pow_add, one_div,
            inv_pow]; ring
        · simp [hc, show ¬ 2 * (k + 1) + 2 < m + 3 by omega]
    have hDn : ∑ k ∈ range m, (if 2 * k + 3 < m + 3 then (1 : ℝ) / (2 * 3 ^ (k + 2)) *
        h (m + 2 - (2 * k + 3)) else 0) = ∑ k ∈ range m, (1 / 3 : ℝ) ^ (k + 1) *
          ((1 / 6 : ℝ) * (if k ≤ m - 1 - k then h (m - 1 - k - k) else 0)) := by
      refine sum_congr rfl fun k hk ↦ ?_; have := mem_range.mp hk
      by_cases hc : k ≤ m - 1 - k
      · simp only [hc, show 2 * k + 3 < m + 3 by omega, ↓reduceIte, show m + 2 - (2 * k + 3) =
          m - 1 - k - k by omega, pow_add, one_div, mul_inv_rev, inv_pow]; ring
      · simp [hc, show ¬ 2 * k + 3 < m + 3 by omega]
    rw [hTd, hUp, hDn]
    simp only [mul_zero, zero_add, show 2 < m + 3 by omega, ↓reduceIte, Nat.add_sub_cancel]
    dsimp only [S]; simp only [mul_add, sum_add_distrib, pow_succ', mul_assoc]; ring

private def runB (L : Finset TriVertex) (n : ℕ) : Finset TriVertex :=
  L ∪ (range n).image (fun k : ℕ ↦ mkTri (2 * (k : ℤ) + 1))
private lemma mem_runB_iff {L : Finset TriVertex} {n : ℕ} {v : TriVertex} :
    v ∈ runB L n ↔ v ∈ L ∨ ∃ k < n, v = mkTri (2 * (k : ℤ) + 1) := by
  simp only [runB, mem_union, mem_image, mem_range, eq_comm]
private lemma insert_runB (L : Finset TriVertex) (n : ℕ) :
    insert (mkTri (2 * (n : ℤ) + 1)) (runB L n) = runB L (n + 1) := by
  ext v; simp only [mem_insert, mem_runB_iff]
  exact ⟨fun h ↦ h.elim (fun r ↦ Or.inr ⟨n, by omega, r⟩) fun h' ↦ h'.imp id
      fun ⟨k, hk, r⟩ ↦ ⟨k, by omega, r⟩, fun h ↦ h.elim (fun hL ↦ Or.inr (Or.inl hL))
      fun ⟨k, hk, r⟩ ↦ if hkn : k = n then Or.inl (hkn ▸ r) else Or.inr (Or.inr ⟨k, by omega, r⟩)⟩
private lemma mkTri_mem_runB_iff {L : Finset TriVertex} {n : ℕ} {m : ℤ} :
    mkTri m ∈ runB L n ↔ mkTri m ∈ L ∨ (m % 2 = 1 ∧ 1 ≤ m ∧ m < 2 * (n : ℤ) + 1) :=
  (mem_runB_iff).trans (or_congr_right ⟨fun ⟨k, hk, hEq⟩ ↦ by have := mkTri_inj hEq; omega,
    fun ⟨hodd, h1, h2⟩ ↦ ⟨((m - 1) / 2).toNat, by omega, congrArg mkTri (by omega)⟩⟩)
private lemma mkTri_mem_runB_nonneg {L : Finset TriVertex} (hL : ∀ b ∈ L, b.1.1 ≤ -1)
    {n : ℕ} {m : ℤ} (hm : 0 ≤ m) : mkTri m ∈ runB L n ↔ m % 2 = 1 ∧ m < 2 * (n : ℤ) + 1 := by
  rw [mkTri_mem_runB_iff]
  exact ⟨fun h ↦ h.elim (fun hb ↦ by linarith [hL _ hb, mkTri_x m]) fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, by omega, h2⟩⟩
private lemma notMem_runB_nonneg {L : Finset TriVertex} (hL : ∀ b ∈ L, b.1.1 ≤ -1)
    {n : ℕ} {m : ℤ} (hm : 0 ≤ m) (hnot : ¬ (m % 2 = 1 ∧ m < 2 * (n : ℤ) + 1)) :
    mkTri m ∉ runB L n := by rwa [mkTri_mem_runB_nonneg hL hm]
private lemma insert_runB_lt {L : Finset TriVertex} (hL : ∀ b ∈ L, b.1.1 ≤ -1) {m c : ℤ} {r : ℕ}
    (hm : m < c) (hr : 2 * (r : ℤ) ≤ c) : ∀ b ∈ insert (mkTri m) (runB L r), b.1.1 < c :=
  fun b hb ↦ (mem_insert.mp hb).elim (fun e ↦ by rw [e, mkTri_x]; omega) fun hb' ↦
    (mem_runB_iff.mp hb').elim (fun hLb ↦ by linarith [hL b hLb])
      fun ⟨_, _, e⟩ ↦ by rw [e, mkTri_x]; omega
private lemma avail_run {L : Finset TriVertex} (hL : ∀ b ∈ L, b.1.1 ≤ -1) (hm1 : mkTri (-1) ∈ L)
    (n : ℕ) : availableNeighbors triangularLadder (runB L n) (mkTri (2 * (n : ℤ) + 1)) =
      {mkTri (2 * (n : ℤ)), mkTri (2 * (n : ℤ) + 2), mkTri (2 * (n : ℤ) + 3)} := by
  simpa using avail_mkTri_image (S := {2 * (n : ℤ), 2 * (n : ℤ) + 2, 2 * (n : ℤ) + 3}) fun m ↦ by
    simp only [mem_insert, mem_singleton]; refine ⟨by rintro (rfl | rfl | rfl) <;>
      exact ⟨by omega, notMem_runB_nonneg hL (by omega) (by omega)⟩, fun ⟨hadj, hnot⟩ ↦ ?_⟩
    by_cases hm : m = 2 * (n : ℤ) - 1
    · subst hm; cases n with
      | zero => exact (hnot (mem_runB_iff.mpr (Or.inl (by simpa using hm1)))).elim
      | succ j => exact (hnot ((mkTri_mem_runB_nonneg hL (by omega)).mpr ⟨by omega, by omega⟩)).elim
    · omega
private lemma avail_run_su {L : Finset TriVertex} (hL : ∀ b ∈ L, b.1.1 ≤ -1) (n : ℕ) :
    availableNeighbors triangularLadder (runB L (n + 1)) (mkTri (2 * (n : ℤ) + 2)) =
      {mkTri (2 * (n : ℤ)), mkTri (2 * (n : ℤ) + 3), mkTri (2 * (n : ℤ) + 4)} := by
  simpa using avail_mkTri_image (S := {2 * (n : ℤ), 2 * (n : ℤ) + 3, 2 * (n : ℤ) + 4}) fun m ↦ by
    by_cases hm : 0 ≤ m <;> [simp only [mem_insert, mem_singleton, mkTri_mem_runB_nonneg hL hm];
      simp only [mem_insert, mem_singleton]] <;> omega
private lemma avail_run_sd {L : Finset TriVertex} (hL : ∀ b ∈ L, b.1.1 ≤ -1) (j : ℕ) :
    availableNeighbors triangularLadder (runB L (j + 2)) (mkTri (2 * (j : ℤ) + 2)) =
      {mkTri (2 * (j : ℤ)), mkTri (2 * (j : ℤ) + 4)} := by
  simpa using avail_mkTri_image (S := {2 * (j : ℤ), 2 * (j : ℤ) + 4}) fun m ↦ by
    by_cases hm : 0 ≤ m <;> [simp only [mem_insert, mem_singleton, mkTri_mem_runB_nonneg hL hm];
      simp only [mem_insert, mem_singleton]] <;> omega
private lemma trappedProb_run_forced_west (L : Finset TriVertex) (h : ℕ → ℝ)
    (hBase : ∀ B : Finset TriVertex, L ⊆ B → mkTri 1 ∈ B → mkTri 2 ∈ B →
      (∀ b ∈ B, b.1.1 < 0 → b ∈ L) → mkTri 0 ∉ B →
      ∀ m, trappedProb triangularLadder 1 B (mkTri 0) m = h m) (k : ℕ) (B : Finset TriVertex)
    (hLB : L ⊆ B) (hOdd : ∀ j ≤ k, mkTri (2 * (j : ℤ) + 1) ∈ B) (hR : mkTri (2 * (k : ℤ) + 2) ∈ B)
    (hNeg : ∀ b ∈ B, b.1.1 < 0 → b ∈ L) (hEv : ∀ j ≤ k, mkTri (2 * (j : ℤ)) ∉ B) (m : ℕ) :
    trappedProb triangularLadder 1 B (mkTri (2 * (k : ℤ))) m = if k ≤ m then h (m - k) else 0 := by
  induction k generalizing B m with
  | zero =>
    simpa using hBase B hLB (by simpa using hOdd 0 le_rfl) (by simpa using hR) hNeg (hEv 0 le_rfl) m
  | succ j ih =>
    have hAvail : availableNeighbors triangularLadder B (mkTri (2 * ((j + 1 : ℕ) : ℤ))) =
        {mkTri (2 * (j : ℤ))} := by
      simpa using avail_mkTri_image (k := 2 * ((j + 1 : ℕ) : ℤ)) (S := {2 * (j : ℤ)}) fun r ↦ by
        simp only [mem_singleton]; refine ⟨by rintro rfl; exact ⟨by omega, hEv j (by omega)⟩,
          fun ⟨hadj, hrB⟩ ↦ ?_⟩
        rcases show r = 2 * (j : ℤ) ∨ r = 2 * (j : ℤ) + 1 ∨ r = 2 * ((j + 1 : ℕ) : ℤ) + 1 ∨
            r = 2 * ((j + 1 : ℕ) : ℤ) + 2 by omega with rfl | rfl | rfl | rfl
        · rfl
        · exact (hrB (hOdd j (by omega))).elim
        · exact (hrB (hOdd (j + 1) le_rfl)).elim
        · exact (hrB hR).elim
    cases m with
    | zero => rw [trappedProb_zero_eq _ 1 (hEv (j + 1) le_rfl), hAvail]; simp
    | succ m' =>
      have heq : mkTri (2 * (j : ℤ) + 2) = mkTri (2 * ((j + 1 : ℕ) : ℤ)) :=
        congrArg mkTri (by omega)
      rw [trappedProb_succ_one (hEv (j + 1) le_rfl) hAvail m', ih _ (fun x hx ↦ mem_insert_of_mem
        (hLB hx)) (fun i hi ↦ mem_insert_of_mem (hOdd i (by omega))) (heq ▸ mem_insert_self _ _)
        (fun b hb hlt ↦ (mem_insert.mp hb).elim (fun r ↦ by rw [r, mkTri_x] at hlt; omega)
          (hNeg b · hlt)) (fun i hi hmem ↦ (mem_insert.mp hmem).elim
            (fun hEq ↦ by have := mkTri_inj hEq; omega) (hEv i (by omega))) m']
      by_cases hle : j ≤ m' <;> [simp [show j + 1 ≤ m' + 1 by omega, hle];
        simp [show ¬ j + 1 ≤ m' + 1 by omega, hle]]

private lemma trappedProb_tri_wall_run (w : Bool) (ℓ : ℕ) :
    trappedProb triangularLadder 1 (wallL w) (mkTri 1) ℓ =
      (∑ i ∈ range (ℓ + 1), (triDownHookProb i + triUpHookProb i) * wallH w (ℓ - i)) +
      (∑ i ∈ range (ℓ + 1), triUpTwistProb i * triWideProb (ℓ - i)) +
      (∑ i ∈ range (ℓ + 1), (triDownTwistProb i + triCrookedProb i +
        (if i = 2 then (1 : ℝ) / 3 else 0)) * triNarrowProb (ℓ - i)) := by
  have hL_neg : ∀ b ∈ wallL w, b.1.1 ≤ -1 := by
    cases w <;> intro b hb <;> simp only [wallL, Bool.false_eq_true, ↓reduceIte, mem_insert,
      mem_singleton] at hb
    · rw [hb, mkTri_x]
    · rcases hb with rfl | rfl <;> simp [mkTri_x]
  have hL_m1 : mkTri (-1) ∈ wallL w := by cases w <;> simp [wallL]
  have hu0 : mkTri 0 ∉ runB (wallL w) 1 := notMem_runB_nonneg hL_neg le_rfl (by omega)
  have h1_in : mkTri 1 ∈ runB (wallL w) 1 := mem_runB_iff.mpr (Or.inr ⟨0, by omega, by norm_num⟩)
  have h2_out : mkTri 2 ∉ runB (wallL w) 1 := notMem_runB_nonneg hL_neg (by omega) (by omega)
  have hBase (B : Finset TriVertex) (hLB : wallL w ⊆ B) (h1 : mkTri 1 ∈ B) (h2 : mkTri 2 ∈ B)
      (hNeg : ∀ b ∈ B, b.1.1 < 0 → b ∈ wallL w) (h0 : mkTri 0 ∉ B) (m : ℕ) :
      trappedProb triangularLadder 1 B (mkTri 0) m = wallH w m := by
    cases w
    · have hm2 : mkTri (-2) ∉ B := fun hm ↦
        mkTri_ne (by omega) (mem_singleton.mp (hNeg _ hm (by rw [mkTri_x]; omega)))
      have hAvail : availableNeighbors triangularLadder B (mkTri 0) = {mkTri (-2)} := by
        rw [avail_zero_of_m1_1 (hLB hL_m1) h1]; simp [filter_insert, filter_singleton, hm2, h2]
      cases m with
      | zero => rw [trappedProb_zero_eq _ 1 h0, hAvail]; simp [wallH, triNarrowShift]
      | succ m' =>
        rw [trappedProb_succ_one h0 hAvail m']; dsimp [wallH, triNarrowShift]
        exact cut_left_narrow (-2) _ (fun b hb ↦ (mem_insert.mp hb).elim
          (fun e ↦ by rw [e, mkTri_x]; omega) fun hb' ↦ by
            by_cases hlt : b.1.1 < 0
            · have he : b = mkTri (-1) := mem_singleton.mp (hNeg b hb' hlt); rw [he, mkTri_x]; omega
            · omega) (mem_insert_of_mem (by simpa using hLB hL_m1)) (by simp) m'
    · have hm2 : mkTri (-2) ∈ B := hLB (by simp [wallL])
      have hEmpty : availableNeighbors triangularLadder B (mkTri 0) = ∅ := by
        rw [avail_zero_of_m1_1 (hLB hL_m1) h1]; simp [filter_insert, filter_singleton, hm2, h2]
      cases m <;> [rw [trappedProb_zero_eq _ 1 h0, hEmpty];
        rw [trappedProb_succ_eq _ 1 h0, hEmpty]] <;> simp [wallH]
  have hSd0_zero : trappedProb triangularLadder 1 (runB (wallL w) 1) (mkTri 0) 0 = 0 := by
    rw [trappedProb_zero_eq _ 1 hu0, avail_zero_of_m1_1 (mem_runB_iff.mpr (Or.inl hL_m1)) h1_in]
    cases w <;> simp [wallL, mkTri_mem_runB_iff, triVertex_eq_iff, filter_insert, filter_singleton]
  have hSd0_succ : ∀ m, trappedProb triangularLadder 1 (runB (wallL w) 1) (mkTri 0) (m + 1) =
      triNarrowProb m := fun m ↦ by
    cases w
    · have hm2 : mkTri (-2) ∉ runB (wallL false) 1 := by
        simp [wallL, mkTri_mem_runB_iff, triVertex_eq_iff]
      have hAv : availableNeighbors triangularLadder (runB (wallL false) 1) (mkTri 0) =
          {mkTri (-2), mkTri 2} := by
        rw [avail_zero_of_m1_1 (mem_runB_iff.mpr (Or.inl hL_m1)) h1_in]
        simp [filter_insert, filter_singleton, hm2, h2_out]
      rw [trappedProb_succ_two hu0 (mkTri_ne (by omega)) hAv m]
      set B' := insert (mkTri 0) (runB (wallL false) 1)
      have hB' : ∀ b ∈ B', -2 < b.1.1 ∧ b.1.1 < 2 := fun b hb ↦
        (mem_insert.mp hb).elim (fun e ↦ by rw [e, mkTri_x]; omega) fun hb' ↦
          (mem_runB_iff.mp hb').elim (fun hLb ↦ by
              have he : b = mkTri (-1) := mem_singleton.mp hLb; rw [he, mkTri_x]; omega)
            fun ⟨_, hk, e⟩ ↦ by rw [e, mkTri_x]; omega
      rw [cut_left_narrow (-2) B' (fun b hb ↦ (hB' b hb).1)
          (mem_insert_of_mem (mem_runB_iff.mpr (Or.inl (by simpa using hL_m1)))) (by simp [B']) m,
        cut_right_narrow 2 B' (fun b hb ↦ (hB' b hb).2) (mem_insert_of_mem h1_in)
          (by simp [B']) m]; ring
    · have hm2 : mkTri (-2) ∈ runB (wallL true) 1 := mem_runB_iff.mpr (Or.inl (by simp [wallL]))
      have hAv : availableNeighbors triangularLadder (runB (wallL true) 1) (mkTri 0) = {mkTri 2} :=
        by rw [avail_zero_of_m1_1 (mem_runB_iff.mpr (Or.inl hL_m1)) h1_in]
           simp [filter_insert, filter_singleton, hm2, h2_out]
      rw [trappedProb_succ_one hu0 hAv m]
      exact cut_right_narrow 2 _ (insert_runB_lt hL_neg (by omega) (by omega))
        (mem_insert_of_mem h1_in) (by simp) m
  let P : ℕ → ℕ → ℝ := fun n m ↦
    trappedProb triangularLadder 1 (runB (wallL w) n) (mkTri (2 * (n : ℤ) + 1)) m
  have hNotOdd := fun n : ℕ ↦
    notMem_runB_nonneg hL_neg (n := n) (m := 2 * (n : ℤ) + 1) (by omega) (by omega)
  have hNotSu := fun n : ℕ ↦
    notMem_runB_nonneg hL_neg (n := n + 1) (m := 2 * (n : ℤ) + 2) (by omega) (by omega)
  have hNotSd := fun j : ℕ ↦
    notMem_runB_nonneg hL_neg (n := j + 2) (m := 2 * (j : ℤ) + 2) (by omega) (by omega)
  have hP0 : ∀ n, P n 0 = 0 := fun n ↦ by
    dsimp only [P]; rw [trappedProb_zero_eq _ 1 (hNotOdd n), avail_run hL_neg hL_m1 n]; simp
  have hStep : ∀ n m, P n (m + 1) =
      (1 / 3 : ℝ) * trappedProb triangularLadder 1 (runB (wallL w) (n + 1)) (mkTri (2 * (n : ℤ))) m
      + (1 / 3 : ℝ) * trappedProb triangularLadder 1 (runB (wallL w) (n + 1))
          (mkTri (2 * (n : ℤ) + 2)) m + (1 / 3 : ℝ) * P (n + 1) m := fun n m ↦ by
    dsimp only [P]; rw [trappedProb_succ_three (hNotOdd n) (mkTri_ne (by omega))
      (mkTri_ne (by omega)) (mkTri_ne (by omega)) (avail_run hL_neg hL_m1 n) m, insert_runB,
      show mkTri (2 * (n : ℤ) + 3) = mkTri (2 * ((n + 1 : ℕ) : ℤ) + 1) from
        congrArg mkTri (by omega)]
  have hP1 : ∀ n, P n 1 = 0 := fun n ↦ by
    rw [hStep n 0, hP0 (n + 1), trappedProb_zero_eq _ 1 (hNotSu n), avail_run_su hL_neg n]
    cases n with
    | zero => rw [show 2 * ((0 : ℕ) : ℤ) = 0 by omega, hSd0_zero]; simp
    | succ j => rw [show (2 * ((j + 1 : ℕ) : ℤ)) = 2 * (j : ℤ) + 2 by omega,
        trappedProb_zero_eq _ 1 (hNotSd j), avail_run_sd hL_neg j]; simp
  have hWestAux : ∀ (k r m : ℕ), k < r →
      trappedProb triangularLadder 1 (insert (mkTri (2 * (k : ℤ) + 2)) (runB (wallL w) r))
        (mkTri (2 * (k : ℤ))) m = if k ≤ m then wallH w (m - k) else 0 := fun k r m _ ↦
    trappedProb_run_forced_west (wallL w) (wallH w) hBase k _
      (fun x hx ↦ mem_insert_of_mem (mem_runB_iff.mpr (Or.inl hx)))
      (fun i hi ↦ mem_insert_of_mem (mem_runB_iff.mpr (Or.inr ⟨i, by omega, rfl⟩)))
      (mem_insert_self _ _) (fun b hb hlt ↦ (mem_insert.mp hb).elim
        (fun e ↦ by rw [e, mkTri_x] at hlt; omega) fun hb' ↦ (mem_runB_iff.mp hb').resolve_right
          fun ⟨_, _, e⟩ ↦ by rw [e, mkTri_x] at hlt; omega)
      (fun i _ hmem ↦ (mem_insert.mp hmem).elim (fun hEq ↦ by have := mkTri_inj hEq; omega)
        (notMem_runB_nonneg hL_neg (by omega) (by omega))) m
  have hSu_succ : ∀ n m, trappedProb triangularLadder 1 (runB (wallL w) (n + 1))
      (mkTri (2 * (n : ℤ) + 2)) (m + 1) = (1 / 3 : ℝ) * (if n ≤ m then wallH w (m - n) else 0) +
        (1 / 3 : ℝ) * triNarrowProb m + (1 / 3 : ℝ) * triWideProb m := fun n m ↦ by
    rw [trappedProb_succ_three (hNotSu n) (mkTri_ne (by omega)) (mkTri_ne (by omega))
      (mkTri_ne (by omega)) (avail_run_su hL_neg n) m]
    have hB' := insert_runB_lt hL_neg (m := 2 * (n : ℤ) + 2) (c := 2 * (n : ℤ) + 3) (r := n + 1)
      (by omega) (by omega)
    have hW1 : mkTri (2 * (n : ℤ) + 3 - 1) ∈
        insert (mkTri (2 * (n : ℤ) + 2)) (runB (wallL w) (n + 1)) := by
      rw [show (2 * (n : ℤ) + 3 - 1 : ℤ) = 2 * (n : ℤ) + 2 by omega]; exact mem_insert_self _ _
    have hW2 : mkTri (2 * (n : ℤ) + 3 - 2) ∈
        insert (mkTri (2 * (n : ℤ) + 2)) (runB (wallL w) (n + 1)) :=
      mem_insert_of_mem (mem_runB_iff.mpr (Or.inr ⟨n, by omega, congrArg mkTri (by omega)⟩))
    have hW := cut_right_wide (2 * (n : ℤ) + 3) _ hB' hW1 hW2 m
    rw [show 2 * (n : ℤ) + 3 + 1 = 2 * (n : ℤ) + 4 by omega] at hW
    rw [hWestAux n (n + 1) m (by omega), cut_right_narrow (2 * (n : ℤ) + 3) _ hB' hW1 hW2 m, hW]
  have hSd_succ : ∀ j m, trappedProb triangularLadder 1 (runB (wallL w) (j + 2))
      (mkTri (2 * (j : ℤ) + 2)) (m + 1) = (1 / 2 : ℝ) * (if j ≤ m then wallH w (m - j) else 0) +
        (1 / 2 : ℝ) * triNarrowProb m := fun j m ↦ by
    rw [trappedProb_succ_two (hNotSd j) (mkTri_ne (by omega)) (avail_run_sd hL_neg j) m]
    have hB'' := insert_runB_lt hL_neg (m := 2 * (j : ℤ) + 2) (c := 2 * (j : ℤ) + 4) (r := j + 2)
      (by omega) (by omega)
    have hW1 : mkTri (2 * (j : ℤ) + 4 - 1) ∈
        insert (mkTri (2 * (j : ℤ) + 2)) (runB (wallL w) (j + 2)) :=
      mem_insert_of_mem (mem_runB_iff.mpr (Or.inr ⟨j + 1, by omega, congrArg mkTri (by omega)⟩))
    have hW2 : mkTri (2 * (j : ℤ) + 4 - 2) ∈
        insert (mkTri (2 * (j : ℤ) + 2)) (runB (wallL w) (j + 2)) := by
      rw [show (2 * (j : ℤ) + 4 - 2 : ℤ) = 2 * (j : ℤ) + 2 by omega]; exact mem_insert_self _ _
    rw [hWestAux j (j + 2) m (by omega), cut_right_narrow (2 * (j : ℤ) + 4) _ hB'' hW1 hW2 m]
  have hrec := tri_run_unroll P (wallH w) hP0 hP1
    (fun m ↦ by
      have hSu := hSu_succ 0 m
      simp only [Nat.cast_zero, mul_zero, zero_add, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hSu
      rw [hStep 0 (m + 1), show 2 * ((0 : ℕ) : ℤ) = 0 by omega, hSd0_succ m,
        show (0 : ℤ) + 2 = 2 by omega, hSu]; ring)
    (fun j m ↦ by rw [hStep (j + 1) (m + 1), hSu_succ (j + 1) m,
      show mkTri (2 * ((j + 1 : ℕ) : ℤ)) = mkTri (2 * (j : ℤ) + 2) from congrArg mkTri (by omega),
      hSd_succ j m]; ring) ℓ
  simpa [P, show runB (wallL w) 0 = wallL w by simp [runB]] using hrec

private lemma wall2_lt : ∀ b ∈ ({mkTri (-2), mkTri (-1)} : Finset TriVertex), b.1.1 < 0 :=
  fun b hb ↦ by simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl <;>
    simp [mkTri_x]
private lemma avail_narrow_wall :
    availableNeighbors triangularLadder {mkTri (-2), mkTri (-1)} (mkTri 0) = {mkTri 1, mkTri 2} :=
  by simpa using avail_mkTri_image (k := 0) (S := {1, 2}) fun m ↦ by
       simp only [mem_insert, mem_singleton, triVertex_eq_iff, mkTri_x]; omega
theorem triNarrowProb_zero : triNarrowProb 0 = 0 := by
  rw [← cut_right_narrow 0 _ wall2_lt (by simp) (by simp) 0,
    trappedProb_zero_eq _ 1 (by simp [triVertex_eq_iff]), avail_narrow_wall]; simp
theorem triNarrowProb_succ (ℓ : ℕ) :
    triNarrowProb (ℓ + 1) = (1 / 2) * triNarrowProb ℓ + (1 / 2) * triWideProb ℓ := by
  have hu : mkTri 0 ∉ ({mkTri (-2), mkTri (-1)} : Finset TriVertex) := by simp [triVertex_eq_iff]
  rw [← cut_right_narrow 0 _ wall2_lt (by simp) (by simp) (ℓ + 1),
    trappedProb_succ_two hu (mkTri_ne (by omega)) avail_narrow_wall ℓ]
  set B := insert (mkTri 0) ({mkTri (-2), mkTri (-1)} : Finset TriVertex)
  have hB : ∀ b ∈ B, b.1.1 < 1 := fun b hb ↦ by
    simp only [B, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp [triOrigin_val]
  rw [cut_right_narrow 1 B hB (by simp [B]) (by simp [B]) ℓ,
    show mkTri 2 = mkTri (1 + 1) by rfl, cut_right_wide 1 B hB (by simp [B]) (by simp [B]) ℓ]
theorem triWideProb_rec (ℓ : ℕ) :
    triWideProb ℓ = triDownHookProb ℓ + triUpHookProb ℓ +
      (∑ i ∈ Finset.range (ℓ + 1), triUpTwistProb i * triWideProb (ℓ - i)) +
      (∑ i ∈ Finset.range (ℓ + 1), (triDownTwistProb i + triCrookedProb i +
        (if i = 2 then (1 : ℝ) / 3 else 0)) * triNarrowProb (ℓ - i)) := by
  have hWall : triWideProb ℓ = trappedProb triangularLadder 1 (wallL true) (mkTri 1) ℓ := by
    simpa [wallL] using (cut_right_wide 0 _ wall2_lt (by simp) (by simp) ℓ).symm
  have hrec := trappedProb_tri_wall_run true ℓ; simp only [wallH, ↓reduceIte] at hrec
  have hHook : ∑ i ∈ range (ℓ + 1),
      (triDownHookProb i + triUpHookProb i) * (if ℓ - i = 0 then (1 : ℝ) else 0) =
      triDownHookProb ℓ + triUpHookProb ℓ := by
    rw [sum_eq_single ℓ] <;> [simp; (intro i hi _; have := mem_range.mp hi; simp [show ℓ - i ≠ 0 by
      omega]); (intro hnot; exact (hnot (mem_range.mpr (by omega))).elim)]
  rw [hWall, hrec, hHook]

/-! ### 3. Generating Functions, Erratum Counterexample, and Moments on `Δ*_∞` -/

private lemma tri_quartic_pos_of_abs_le {x : ℝ} (hx : |x| ≤ 105 / 100) :
    0 < x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36 := by
  have hx' := abs_le.mp hx; set t : ℝ := 21 / 20 - x with ht
  have ht0 : 0 ≤ t := by linarith [hx'.2]
  have hlin : 0 ≤ 410145 / 10000 - (10285 / 1000) * t := by linarith [hx'.1]
  have hfact : x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36 =
      t ^ 4 + (9 / 5) * t ^ 3 + t * (410145 / 10000 - (10285 / 1000) * t) +
        97475625 / 100000000 := by simp only [ht]; ring
  rw [hfact]; positivity
private lemma abs_sq_lt_three {x : ℝ} (hx : |x| ≤ 105 / 100) : |x ^ 2| < 3 := by
  rw [abs_pow]; linarith [pow_le_pow_left₀ (abs_nonneg x) hx 2,
    show ((105 / 100 : ℝ) ^ 2) < 3 by norm_num]
private lemma hasSum_delta_pow (k : ℕ) (c x : ℝ) :
    HasSum (fun ℓ : ℕ ↦ (if ℓ = k then c else 0) * x ^ ℓ) (c * x ^ k) :=
  (hasSum_ite_eq k (c * x ^ k)).congr_fun fun ℓ ↦ by split_ifs with hℓ <;> simp [hℓ]
private lemma tri_coupled_system :
    Summable (fun ℓ ↦ triNarrowProb ℓ * (105 / 100 : ℝ) ^ ℓ) ∧
      Summable (fun ℓ ↦ triWideProb ℓ * (105 / 100 : ℝ) ^ ℓ) ∧ ∀ x : ℝ, |x| ≤ 105 / 100 →
        Summable (fun ℓ ↦ triNarrowProb ℓ * x ^ ℓ) ∧ Summable (fun ℓ ↦ triWideProb ℓ * x ^ ℓ) ∧
        (∑' ℓ, triNarrowProb ℓ * x ^ ℓ =
          (x / 2) * (∑' ℓ, triNarrowProb ℓ * x ^ ℓ) + (x / 2) * (∑' ℓ, triWideProb ℓ * x ^ ℓ)) ∧
        (∑' ℓ, triWideProb ℓ * x ^ ℓ =
          (∑' ℓ, triDownHookProb ℓ * x ^ ℓ) + (∑' ℓ, triUpHookProb ℓ * x ^ ℓ) +
            (∑' ℓ, triUpTwistProb ℓ * x ^ ℓ) * (∑' ℓ, triWideProb ℓ * x ^ ℓ) +
            (∑' ℓ, triDownTwistProb ℓ * x ^ ℓ) * (∑' ℓ, triNarrowProb ℓ * x ^ ℓ) +
            (∑' ℓ, triCrookedProb ℓ * x ^ ℓ) * (∑' ℓ, triNarrowProb ℓ * x ^ ℓ) +
            (x ^ 2 / 3) * (∑' ℓ, triNarrowProb ℓ * x ^ ℓ)) := by
  set r : ℝ := 105 / 100; have hr_abs : |r| < 3 := by norm_num [r]
  have hr2_abs : |r ^ 2| < 3 := by norm_num [r]
  let h₁ : ℕ → ℝ := fun _ ↦ 0; let h₂ : ℕ → ℝ := fun ℓ ↦ triDownHookProb ℓ + triUpHookProb ℓ
  let t₁ : ℕ → ℝ := fun ℓ ↦ if ℓ = 1 then (1 / 2 : ℝ) else 0
  let t₂₁ : ℕ → ℝ := fun ℓ ↦ triDownTwistProb ℓ + triCrookedProb ℓ + (if ℓ = 2 then 1 / 3 else 0)
  have hh₂_sum : ∀ {x : ℝ}, |x ^ 2| < 3 → HasSum (fun ℓ ↦ h₂ ℓ * x ^ ℓ)
      ((∑' ℓ, triDownHookProb ℓ * x ^ ℓ) + (∑' ℓ, triUpHookProb ℓ * x ^ ℓ)) := fun {_} hx ↦ by
    have h1 := hasSum_triDownHook hx; have h2 := hasSum_triUpHook hx
    rw [h1.tsum_eq, h2.tsum_eq]; exact (h1.add h2).congr_fun fun ℓ ↦ by dsimp [h₂]; ring
  have ht₂₁_sum : ∀ {x : ℝ}, |x| < 3 → HasSum (fun ℓ ↦ t₂₁ ℓ * x ^ ℓ)
      ((∑' ℓ, triDownTwistProb ℓ * x ^ ℓ) + (∑' ℓ, triCrookedProb ℓ * x ^ ℓ) +
        (1 / 3 : ℝ) * x ^ 2) := fun {x} hx ↦ by
    have h1 := hasSum_triDownTwist hx; have h2 := hasSum_triCrooked hx; rw [h1.tsum_eq, h2.tsum_eq]
    exact ((h1.add h2).add (hasSum_delta_pow 2 (1 / 3) x)).congr_fun fun ℓ ↦ by dsimp [t₂₁]; ring
  have hT₁ : ∀ x : ℝ, ∑' ℓ, t₁ ℓ * x ^ ℓ = x / 2 := fun x ↦ by
    rw [show (fun ℓ ↦ t₁ ℓ * x ^ ℓ) = _ from rfl, (hasSum_delta_pow 1 (1 / 2) x).tsum_eq]; ring
  have hMain := summable_of_coupled_renewal (h₁ := h₁) (h₂ := h₂) (t₁₁ := t₁) (t₁₂ := t₁)
    (t₂₁ := t₂₁) (t₂₂ := triUpTwistProb) (r := r) (by norm_num [r])
    triNarrowProb_nonneg triWideProb_nonneg (fun _ ↦ le_rfl)
    (fun ℓ ↦ add_nonneg (triDownHookProb_nonneg ℓ) (triUpHookProb_nonneg ℓ))
    (fun _ ↦ by dsimp [t₁]; split_ifs <;> norm_num) (fun _ ↦ by dsimp [t₁]; split_ifs <;> norm_num)
    (fun ℓ ↦ add_nonneg (add_nonneg (triDownTwistProb_nonneg ℓ) (triCrookedProb_nonneg ℓ))
      (by split_ifs <;> norm_num)) triUpTwistProb_nonneg
    (fun ℓ ↦ by
      cases ℓ with
      | zero => simp [triNarrowProb_zero, h₁, t₁]
      | succ m =>
        have hs1 : ∀ f : ℕ → ℝ, ∑ i ∈ range (m + 2), t₁ i * f (m + 1 - i) = (1 / 2 : ℝ) * f m :=
          fun f ↦ by rw [sum_eq_single 1] <;> [simp [t₁]; (intro i _ hi; simp [t₁, hi]);
            (intro hnot; exact (hnot (mem_range.mpr (by omega))).elim)]
        rw [triNarrowProb_succ m, hs1 triNarrowProb, hs1 triWideProb]; simp [h₁])
    (fun ℓ ↦ by rw [triWideProb_rec ℓ]; dsimp [h₂, t₂₁]; ring) (by simp [h₁])
    (hh₂_sum hr2_abs).summable (hasSum_delta_pow 1 (1 / 2) r).summable
    (hasSum_delta_pow 1 (1 / 2) r).summable (ht₂₁_sum hr_abs).summable
    (hasSum_triUpTwist hr_abs).summable (by rw [hT₁ r]; norm_num [r])
    (by rw [hT₁ r, (ht₂₁_sum hr_abs).tsum_eq, triDownTwist_ogf hr_abs, triCrooked_ogf hr_abs,
      triUpTwist_ogf hr_abs]; norm_num [r])
  refine ⟨hMain.1, hMain.2.1, fun x hx ↦ ?_⟩; obtain ⟨hsN, hsW, hEq1, hEq2⟩ := hMain.2.2 x hx
  refine ⟨hsN, hsW, ?_, ?_⟩
  · simp only [h₁, zero_mul, tsum_zero] at hEq1; rw [hT₁ x] at hEq1; linarith
  · rw [(hh₂_sum (abs_sq_lt_three hx)).tsum_eq,
      (ht₂₁_sum (lt_of_le_of_lt hx (by norm_num [r]))).tsum_eq] at hEq2; linarith

theorem triNarrow_summable : Summable (fun ℓ ↦ triNarrowProb ℓ * (105 / 100 : ℝ) ^ ℓ) :=
  tri_coupled_system.1
theorem triWide_summable : Summable (fun ℓ ↦ triWideProb ℓ * (105 / 100 : ℝ) ^ ℓ) :=
  tri_coupled_system.2.1
theorem triNarrow_ogf_eq {x : ℝ} (hx : |x| ≤ 105 / 100) : ∑' ℓ, triNarrowProb ℓ * x ^ ℓ =
    (x / 2) * (∑' ℓ, triNarrowProb ℓ * x ^ ℓ) + (x / 2) * (∑' ℓ, triWideProb ℓ * x ^ ℓ) :=
  (tri_coupled_system.2.2 x hx).2.2.1
theorem triWide_ogf_eq {x : ℝ} (hx : |x| ≤ 105 / 100) : ∑' ℓ, triWideProb ℓ * x ^ ℓ =
    (∑' ℓ, triDownHookProb ℓ * x ^ ℓ) + (∑' ℓ, triUpHookProb ℓ * x ^ ℓ) +
      (∑' ℓ, triUpTwistProb ℓ * x ^ ℓ) * (∑' ℓ, triWideProb ℓ * x ^ ℓ) +
      (∑' ℓ, triDownTwistProb ℓ * x ^ ℓ) * (∑' ℓ, triNarrowProb ℓ * x ^ ℓ) +
      (∑' ℓ, triCrookedProb ℓ * x ^ ℓ) * (∑' ℓ, triNarrowProb ℓ * x ^ ℓ) +
      (x ^ 2 / 3) * (∑' ℓ, triNarrowProb ℓ * x ^ ℓ) := (tri_coupled_system.2.2 x hx).2.2.2
theorem triWide_ogf {x : ℝ} (hx : |x| ≤ 105 / 100) :
    ∑' ℓ, triWideProb ℓ * x ^ ℓ = x ^ 2 * (x + 2) * (x - 3) * (x - 2) /
      ((3 - x ^ 2) * (x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36)) := by
  have hx' := abs_le.mp hx; have hx3 : |x| < 3 := lt_of_le_of_lt hx (by norm_num)
  have hx2 := abs_sq_lt_three hx; have hN_eq := triNarrow_ogf_eq hx; have hW_eq := triWide_ogf_eq hx
  rw [triDownHook_ogf hx2, triUpHook_ogf hx2, triUpTwist_ogf hx3, triDownTwist_ogf hx3,
    triCrooked_ogf hx3] at hW_eq
  set N := ∑' ℓ, triNarrowProb ℓ * x ^ ℓ; set W := ∑' ℓ, triWideProb ℓ * x ^ ℓ
  have ⟨h2x, h3x⟩ : (2 : ℝ) - x ≠ 0 ∧ (3 : ℝ) - x ≠ 0 := ⟨by linarith, by linarith⟩
  have h3x2 : (3 : ℝ) - x ^ 2 ≠ 0 := by nlinarith
  have hQ := (tri_quartic_pos_of_abs_le hx).ne'
  have hNW : N = x * W / (2 - x) := by rw [eq_div_iff h2x]; linarith
  rw [hNW, show (9 : ℝ) - 3 * x = 3 * (3 - x) by ring, show (18 : ℝ) - 6 * x = 6 * (3 - x) by ring,
    show (9 : ℝ) - 3 * x ^ 2 = 3 * (3 - x ^ 2) by ring,
    show (18 : ℝ) - 6 * x ^ 2 = 6 * (3 - x ^ 2) by ring] at hW_eq
  have hlin : W * ((x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36) / (6 * (2 - x) * (3 - x))) =
      x ^ 2 * (x + 2) / (6 * (3 - x ^ 2)) := by
    have hL : W - x ^ 2 / (3 * (3 - x)) * W - x ^ 3 / (6 * (3 - x)) * (x * W / (2 - x)) -
        x ^ 2 / (3 * (3 - x)) * (x * W / (2 - x)) - x ^ 2 / 3 * (x * W / (2 - x)) =
        W * ((x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36) / (6 * (2 - x) * (3 - x))) := by
      field_simp [h2x, h3x]; ring
    have hR : x ^ 3 / (6 * (3 - x ^ 2)) + x ^ 2 / (3 * (3 - x ^ 2)) =
        x ^ 2 * (x + 2) / (6 * (3 - x ^ 2)) := by field_simp [h3x2]; ring
    linarith
  have hcoeff : (x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36) / (6 * (2 - x) * (3 - x)) ≠ 0 :=
    div_ne_zero hQ (by positivity [show 0 < 2 - x by linarith, show 0 < 3 - x by linarith])
  rw [eq_div_of_mul_eq hcoeff hlin]; field_simp [h2x, h3x, h3x2, hQ]; ring
theorem triNarrow_ogf {x : ℝ} (hx : |x| ≤ 105 / 100) :
    ∑' ℓ, triNarrowProb ℓ * x ^ ℓ = x ^ 3 * (x + 2) * (x - 3) /
      ((x ^ 2 - 3) * (x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36)) := by
  have hx' := abs_le.mp hx; have hN_eq := triNarrow_ogf_eq hx
  have ⟨h2x, h3x2⟩ : (2 : ℝ) - x ≠ 0 ∧ (3 : ℝ) - x ^ 2 ≠ 0 :=
    ⟨by linarith, by nlinarith [abs_sq_lt_three hx]⟩
  have hx23 : x ^ 2 - 3 ≠ 0 := by nlinarith [abs_sq_lt_three hx]
  have hNW : ∑' ℓ, triNarrowProb ℓ * x ^ ℓ = x * (∑' ℓ, triWideProb ℓ * x ^ ℓ) / (2 - x) := by
    rw [eq_div_iff h2x]; linarith
  rw [hNW, triWide_ogf hx]; field_simp [h2x, h3x2, hx23, (tri_quartic_pos_of_abs_le hx).ne']; ring
theorem triWide_ogf_printed_ne : ∑' ℓ, triWideProb ℓ * (1 : ℝ) ^ ℓ ≠
    (∑' ℓ, triDownHookProb ℓ * (1 : ℝ) ^ ℓ) + (∑' ℓ, triUpHookProb ℓ * (1 : ℝ) ^ ℓ) +
      (∑' ℓ, triUpTwistProb ℓ * (1 : ℝ) ^ ℓ) * (∑' ℓ, triWideProb ℓ * (1 : ℝ) ^ ℓ) +
      (∑' ℓ, triDownTwistProb ℓ * (1 : ℝ) ^ ℓ) * (∑' ℓ, triNarrowProb ℓ * (1 : ℝ) ^ ℓ) +
      ((1 : ℝ) ^ 2 / 3) * (∑' ℓ, triNarrowProb ℓ * (1 : ℝ) ^ ℓ) := by
  intro hEq; have hx : |(1 : ℝ)| ≤ 105 / 100 := by norm_num
  have htrue := triWide_ogf_eq hx
  have hCN : (∑' ℓ, triCrookedProb ℓ * (1 : ℝ) ^ ℓ) *
      (∑' ℓ, triNarrowProb ℓ * (1 : ℝ) ^ ℓ) = 0 := by linarith
  rw [triCrooked_ogf (by norm_num), triNarrow_ogf hx] at hCN; norm_num at hCN

private lemma poly_moments_105 {p : ℕ → ℝ} (A B : ℝ[X]) (μ σ2 : ℝ) (hp : ∀ n, 0 ≤ p n)
    (hs : Summable fun n ↦ p n * (105 / 100 : ℝ) ^ n) (hB1 : B.eval 1 ≠ 0)
    (hAB : A.eval 1 = B.eval 1)
    (hogf : ∀ x, |x| ≤ 105 / 100 → ∑' n, p n * x ^ n = A.eval x / B.eval x)
    (hμ : (A.derivative.eval 1 - B.derivative.eval 1) / B.eval 1 = μ)
    (hσ2 : (A.derivative.derivative.eval 1 - B.derivative.derivative.eval 1 -
        2 * μ * B.derivative.eval 1) / B.eval 1 + μ - μ ^ 2 = σ2) :
    (∑' ℓ, p ℓ = 1) ∧ (∑' ℓ : ℕ, (ℓ : ℝ) * p ℓ = μ) ∧
      (∑' ℓ : ℕ, ((ℓ : ℝ) - μ) ^ 2 * p ℓ = σ2) := by
  have hM := moments_of_poly_ogf A B (r := 105 / 100) (ε := 5 / 100) (by norm_num) (by norm_num) hp
    hs hB1 hAB fun x hx ↦ hogf x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  dsimp only at hM; rw [hμ] at hM; rw [hσ2] at hM; exact hM
private lemma triWide_moments :
    (∑' ℓ, triWideProb ℓ = 1) ∧ (∑' ℓ : ℕ, (ℓ : ℝ) * triWideProb ℓ = 91 / 6) ∧
      (∑' ℓ : ℕ, ((ℓ : ℝ) - 91 / 6) ^ 2 * triWideProb ℓ = 793 / 4) :=
  poly_moments_105 (X ^ 5 - C 3 * X ^ 4 - C 4 * X ^ 3 + C 12 * X ^ 2)
    (-X ^ 6 + C 6 * X ^ 5 + X ^ 4 + C 12 * X ^ 3 - C 30 * X ^ 2 - C 90 * X + C 108)
    (91 / 6) (793 / 4) triWideProb_nonneg triWide_summable (by simp; norm_num) (by simp; norm_num)
    (fun x hx ↦ by rw [triWide_ogf hx]; simp; congr 1 <;> ring) (by simp; norm_num)
    (by simp; norm_num)
private lemma triNarrow_moments :
    (∑' ℓ, triNarrowProb ℓ = 1) ∧ (∑' ℓ : ℕ, (ℓ : ℝ) * triNarrowProb ℓ = 103 / 6) ∧
      (∑' ℓ : ℕ, ((ℓ : ℝ) - 103 / 6) ^ 2 * triNarrowProb ℓ = 801 / 4) :=
  poly_moments_105 (X ^ 5 - X ^ 4 - C 6 * X ^ 3)
    (X ^ 6 - C 6 * X ^ 5 - X ^ 4 - C 12 * X ^ 3 + C 30 * X ^ 2 + C 90 * X - C 108)
    (103 / 6) (801 / 4) triNarrowProb_nonneg triNarrow_summable (by simp; norm_num)
    (by simp; norm_num) (fun x hx ↦ by rw [triNarrow_ogf hx]; simp; congr 1 <;> ring)
    (by simp; norm_num) (by simp; norm_num)
theorem triWide_terminates_prob_one : ∑' ℓ, triWideProb ℓ = 1 := triWide_moments.1
theorem triNarrow_terminates_prob_one : ∑' ℓ, triNarrowProb ℓ = 1 := triNarrow_moments.1
theorem triWide_expected_length : ∑' ℓ : ℕ, (ℓ : ℝ) * triWideProb ℓ = 91 / 6 := triWide_moments.2.1
theorem triWide_variance_length :
    ∑' ℓ : ℕ, ((ℓ : ℝ) - 91 / 6) ^ 2 * triWideProb ℓ = 793 / 4 := triWide_moments.2.2
theorem triNarrow_expected_length : ∑' ℓ : ℕ, (ℓ : ℝ) * triNarrowProb ℓ = 103 / 6 :=
  triNarrow_moments.2.1
theorem triNarrow_variance_length :
    ∑' ℓ : ℕ, ((ℓ : ℝ) - 103 / 6) ^ 2 * triNarrowProb ℓ = 801 / 4 := triNarrow_moments.2.2

/-! ### 4. Double-Sided Triangular Ladder `Δ_∞` -/

private lemma map_singleton_iso (f : triangularLadder ≃g triangularLadder) (u : TriVertex) :
    ({u} : Finset TriVertex).map f.toEquiv.toEmbedding = {f u} := by
  ext v; simp only [mem_map, mem_singleton, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h2 ▸ congrArg f h1, fun hv ↦ ⟨u, rfl, hv.symm⟩⟩
private lemma avail_origin :
    availableNeighbors triangularLadder ∅ triOrigin = {mkTri (-2), mkTri (-1), mkTri 1, mkTri 2} :=
  by rw [← mkTri_zero]; ext v; rw [mem_avail_tri]; simp
private lemma triDoubleProb_zero : triDoubleProb 0 = 0 := by
  rw [triDoubleProb_def, trappedProb_zero_eq _ 1 (notMem_empty _), avail_origin]; simp
private lemma triDoubleProb_succ (ℓ : ℕ) :
    triDoubleProb (ℓ + 1) = (1 / 2 : ℝ) * trappedProb triangularLadder 1 {triOrigin} (mkTri 1) ℓ +
      (1 / 2 : ℝ) * trappedProb triangularLadder 1 {mkTri (-1)} (mkTri 1) ℓ := by
  have h1 : mkTri (-2) ∉ ({mkTri (-1), mkTri 1, mkTri 2} : Finset TriVertex) := by
    simp [triVertex_eq_iff]
  have h2 : mkTri (-1) ∉ ({mkTri 1, mkTri 2} : Finset TriVertex) := by simp [triVertex_eq_iff]
  have h3 : mkTri 1 ≠ mkTri 2 := mkTri_ne (by omega)
  have hc : ({mkTri (-2), mkTri (-1), mkTri 1, mkTri 2} : Finset TriVertex).card = 4 := by
    rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_pair h3]
  rw [triDoubleProb_def, trappedProb_succ_eq _ 1 (notMem_empty _) ℓ, avail_origin, sum_insert h1,
    sum_insert h2, sum_pair h3]
  simp only [stepProb_unbiased, avail_origin, mem_insert, mem_singleton, true_or, or_true,
    ↓reduceIte, hc, Nat.cast_ofNat, insert_empty_eq]
  have hR0 : triReflectIso triOrigin = triOrigin := triVertex_ext_x (by simp)
  have hRef1 := trappedProb_map_iso _ _ triReflectIso 1 {triOrigin} (mkTri 1) ℓ
  have hRef2 := trappedProb_map_iso _ _ triReflectIso 1 {triOrigin} (mkTri 2) ℓ
  have hShift := trappedProb_map_iso _ _ (triShiftIso (-1)) 1 {triOrigin} (mkTri 2) ℓ
  rw [map_singleton_iso, hR0, show triReflectIso (mkTri 1) = mkTri (-1) from
    triVertex_ext_x (by simp)] at hRef1
  rw [map_singleton_iso, hR0, show triReflectIso (mkTri 2) = mkTri (-2) from
    triVertex_ext_x (by simp)] at hRef2
  rw [map_singleton_iso, show triShiftIso (-1) triOrigin = mkTri (-1) from
    triVertex_ext_x (by simp), show triShiftIso (-1) (mkTri 2) = mkTri 1 from
    triVertex_ext_x (by simp)] at hShift; rw [hRef1, hRef2, ← hShift]; ring
private lemma avail_double_nu :
    availableNeighbors triangularLadder {triOrigin} (mkTri 1) = {mkTri (-1), mkTri 2, mkTri 3} := by
  simpa using avail_mkTri_image (B := {triOrigin}) (k := 1) (S := {-1, 2, 3}) fun m ↦ by
    simp only [mem_insert, mem_singleton, triVertex_eq_iff, mkTri_x, triOrigin_x]; omega
private lemma triDouble_nu_zero : trappedProb triangularLadder 1 {triOrigin} (mkTri 1) 0 = 0 := by
  rw [trappedProb_zero_eq _ 1 (by simp [triVertex_eq_iff]), avail_double_nu]; simp
private lemma triDouble_nu_succ (m : ℕ) :
    trappedProb triangularLadder 1 {triOrigin} (mkTri 1) (m + 1) =
      (2 / 3 : ℝ) * triNarrowProb m + (1 / 3 : ℝ) * triWideProb m := by
  rw [trappedProb_succ_three (by simp [triVertex_eq_iff]) (mkTri_ne (by omega))
    (mkTri_ne (by omega)) (mkTri_ne (by omega)) avail_double_nu m]
  have hB : ∀ b ∈ ({mkTri 1, triOrigin} : Finset TriVertex), -1 < b.1.1 ∧ b.1.1 < 2 := fun b hb ↦ by
    simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl <;> simp [triOrigin_val]
  rw [cut_left_narrow (-1) _ (fun b hb ↦ (hB b hb).1) (by simp) (by simp) m,
    cut_right_narrow 2 _ (fun b hb ↦ (hB b hb).2) (by simp) (by simp) m, show mkTri 3 =
      mkTri (2 + 1) by rfl, cut_right_wide 2 _ (fun b hb ↦ (hB b hb).2) (by simp) (by simp) m]; ring
private lemma triDouble_east_eq_wide_sub (ℓ : ℕ) :
    trappedProb triangularLadder 1 {mkTri (-1)} (mkTri 1) ℓ =
      triWideProb ℓ - (triDownHookProb ℓ + triUpHookProb ℓ) +
      ∑ i ∈ range (ℓ + 1), (triDownHookProb i + triUpHookProb i) * triNarrowShift (ℓ - i) := by
  have hrec := trappedProb_tri_wall_run false ℓ
  simp only [wallL, wallH, Bool.false_eq_true, ↓reduceIte] at hrec; rw [hrec, triWideProb_rec ℓ]
  ring
private lemma hasSum_shift_seq {f : ℕ → ℝ} {x s : ℝ} (hf : HasSum (fun n ↦ f n * x ^ n) s) :
    HasSum (fun n ↦ (match n with | 0 => (0 : ℝ) | k + 1 => f k) * x ^ n) (x * s) :=
  hasSum_step_seq 1 1 Nat.one_pos
    (fun n hn ↦ by cases n with | zero => simp | succ k => exact (hn k (by omega)).elim)
    ((hf.mul_left x).congr_fun fun k ↦ by simp only [one_mul, pow_succ]; ring)
private lemma hasSum_triDouble {x : ℝ} (hx : |x| ≤ 105 / 100) :
    HasSum (fun ℓ ↦ triDoubleProb ℓ * x ^ ℓ) (x ^ 4 * (2 + x) * (12 + 6 * x - x ^ 3 - x ^ 4) /
      (4 * (x ^ 2 - 3) ^ 2 * (x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36))) := by
  have hx' := abs_le.mp hx; have hx2 := abs_sq_lt_three hx
  have hsN := (tri_coupled_system.2.2 x hx).1.hasSum
  have hsW := (tri_coupled_system.2.2 x hx).2.1.hasSum
  have hH_sum : HasSum (fun ℓ ↦ (triDownHookProb ℓ + triUpHookProb ℓ) * x ^ ℓ)
      (x ^ 3 / (18 - 6 * x ^ 2) + x ^ 2 / (9 - 3 * x ^ 2)) :=
    ((hasSum_triDownHook hx2).add (hasSum_triUpHook hx2)).congr_fun fun ℓ ↦ by ring
  have hH_abs : Summable (fun ℓ ↦ |triDownHookProb ℓ + triUpHookProb ℓ| * |x| ^ ℓ) :=
    (((hasSum_triDownHook (x := |x|) (by rwa [sq_abs])).add
      (hasSum_triUpHook (x := |x|) (by rwa [sq_abs]))).summable).congr fun ℓ ↦ by
      rw [abs_of_nonneg (add_nonneg (triDownHookProb_nonneg ℓ) (triUpHookProb_nonneg ℓ))]; ring
  have hNS_x : HasSum (fun ℓ ↦ triNarrowShift ℓ * x ^ ℓ) (x * ∑' ℓ, triNarrowProb ℓ * x ^ ℓ) :=
    hasSum_shift_seq hsN
  have hNS_abs : Summable (fun ℓ ↦ |triNarrowShift ℓ| * |x| ^ ℓ) :=
    (hasSum_shift_seq (summable_of_abs_le_nonneg triNarrowProb_nonneg triNarrow_summable hx).hasSum
      ).summable.congr fun ℓ ↦ by cases ℓ <;> simp [triNarrowShift]
  have hCauchy := hasSum_cauchy_mul hH_abs hNS_abs; rw [hH_sum.tsum_eq, hNS_x.tsum_eq] at hCauchy
  have hEast := ((hsW.sub hH_sum).add hCauchy).congr_fun
    (g := fun ℓ ↦ trappedProb triangularLadder 1 {mkTri (-1)} (mkTri 1) ℓ * x ^ ℓ)
    fun ℓ ↦ by rw [triDouble_east_eq_wide_sub ℓ]; ring
  have hlin := ((hsN.mul_left (2 / 3)).add (hsW.mul_left (1 / 3))).congr_fun (g := fun m ↦
    ((2 / 3 : ℝ) * triNarrowProb m + (1 / 3 : ℝ) * triWideProb m) * x ^ m) fun _ ↦ by ring
  have hNu_seq := (hasSum_shift_seq hlin).congr_fun
    (g := fun ℓ ↦ trappedProb triangularLadder 1 {triOrigin} (mkTri 1) ℓ * x ^ ℓ)
    fun ℓ ↦ by cases ℓ with | zero => simp [triDouble_nu_zero] | succ m => rw [triDouble_nu_succ m]
  have hinner := ((hNu_seq.mul_left (1 / 2)).add (hEast.mul_left (1 / 2))).congr_fun (g := fun ℓ ↦
    ((1 / 2 : ℝ) * trappedProb triangularLadder 1 {triOrigin} (mkTri 1) ℓ +
      (1 / 2) * trappedProb triangularLadder 1 {mkTri (-1)} (mkTri 1) ℓ) * x ^ ℓ) fun _ ↦ by ring
  have hComb := (hasSum_shift_seq hinner).congr_fun (g := fun ℓ ↦ triDoubleProb ℓ * x ^ ℓ) fun ℓ ↦
    by cases ℓ with | zero => simp [triDoubleProb_zero] | succ m => rw [triDoubleProb_succ m]
  convert hComb using 1; rw [triNarrow_ogf hx, triWide_ogf hx]
  set D : ℝ := x ^ 2 - 3; set Q : ℝ := x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36
  have ⟨hD, hQ⟩ : D ≠ 0 ∧ Q ≠ 0 := ⟨by dsimp [D]; nlinarith, (tri_quartic_pos_of_abs_le hx).ne'⟩
  rw [show (3 : ℝ) - x ^ 2 = -D by dsimp [D]; ring, show (9 : ℝ) - 3 * x ^ 2 = -3 * D by
    dsimp [D]; ring, show (18 : ℝ) - 6 * x ^ 2 = -6 * D by dsimp [D]; ring]
  field_simp [hD, hQ]; dsimp [D, Q]; ring

theorem triDouble_summable : Summable (fun ℓ ↦ triDoubleProb ℓ * (105 / 100 : ℝ) ^ ℓ) :=
  (hasSum_triDouble (by norm_num)).summable
theorem triDouble_ogf {x : ℝ} (hx : |x| ≤ 105 / 100) :
    ∑' ℓ, triDoubleProb ℓ * x ^ ℓ = x ^ 4 * (2 + x) * (12 + 6 * x - x ^ 3 - x ^ 4) /
      (4 * (x ^ 2 - 3) ^ 2 * (x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36)) :=
  (hasSum_triDouble hx).tsum_eq
theorem triDouble_ogf_printed_ne :
    ∑' ℓ, triDoubleProb ℓ * (1 : ℝ) ^ ℓ ≠ (1 ^ 4 * (2 + 1) * (1 ^ 4 + 1 ^ 3 - 6 * 1 - 12)) /
      (4 * (1 ^ 2 - 3) ^ 2 * (1 ^ 4 - 6 * 1 ^ 3 + 2 * 1 ^ 2 - 30 * 1 + 36)) := by
  rw [triDouble_ogf (by norm_num)]; norm_num
private lemma triDouble_moments :
    (∑' ℓ, triDoubleProb ℓ = 1) ∧ (∑' ℓ : ℕ, (ℓ : ℝ) * triDoubleProb ℓ = 941 / 48) ∧
      (∑' ℓ : ℕ, ((ℓ : ℝ) - 941 / 48) ^ 2 * triDoubleProb ℓ = 51919 / 256) :=
  poly_moments_105 (-X ^ 9 - C 3 * X ^ 8 - C 2 * X ^ 7 + C 6 * X ^ 6 + C 24 * X ^ 5 + C 24 * X ^ 4)
    (C 4 * X ^ 8 - C 24 * X ^ 7 - C 16 * X ^ 6 + C 24 * X ^ 5 + C 132 * X ^ 4 + C 504 * X ^ 3 -
      C 792 * X ^ 2 - C 1080 * X + C 1296)
    (941 / 48) (51919 / 256) triDoubleProb_nonneg triDouble_summable (by simp; norm_num)
    (by simp; norm_num) (fun x hx ↦ by rw [triDouble_ogf hx]; simp; congr 1 <;> ring)
    (by simp; norm_num) (by simp; norm_num)
theorem triDouble_terminates_prob_one : ∑' ℓ, triDoubleProb ℓ = 1 := triDouble_moments.1
theorem triDouble_expected_length : ∑' ℓ : ℕ, (ℓ : ℝ) * triDoubleProb ℓ = 941 / 48 :=
  triDouble_moments.2.1
theorem triDouble_variance_length :
    ∑' ℓ : ℕ, ((ℓ : ℝ) - 941 / 48) ^ 2 * triDoubleProb ℓ = 51919 / 256 := triDouble_moments.2.2
theorem triDoubleProb_init :
    triDoubleProb 0 = 0 ∧ triDoubleProb 1 = 0 ∧ triDoubleProb 2 = 0 ∧ triDoubleProb 3 = 0 ∧
      triDoubleProb 4 = 1 / 54 ∧ triDoubleProb 5 = 11 / 324 ∧
      triDoubleProb 6 = 43 / 972 ∧ triDoubleProb 7 = 95 / 1944 := by
  have hw := fun ℓ ↦ by
    have h := triWideProb_rec ℓ; simp only [triDownHookProb_eq, triUpHookProb_eq, triUpTwistProb_eq,
      triDownTwistProb_eq, triCrookedProb_eq] at h; exact h
  have hN0 := triNarrowProb_zero; have hW0 : triWideProb 0 = 0 := by rw [hw 0]; simp
  have hN1 : triNarrowProb 1 = 0 := by rw [triNarrowProb_succ, hN0, hW0]; norm_num
  have hW1 : triWideProb 1 = 0 := by rw [hw 1]; simp [sum_range_succ]
  have hN2 : triNarrowProb 2 = 0 := by rw [triNarrowProb_succ, hN1, hW1]; norm_num
  have hW2 : triWideProb 2 = 1 / 9 := by
    rw [hw 2]; simp [sum_range_succ, Nat.odd_iff, hN0, hW0]; norm_num
  have hN3 : triNarrowProb 3 = 1 / 18 := by rw [triNarrowProb_succ, hN2, hW2]; norm_num
  have hW3 : triWideProb 3 = 1 / 18 := by
    rw [hw 3]; simp [sum_range_succ, Nat.even_iff, Nat.odd_iff, hN0, hN1, hW0, hW1]; norm_num
  have hN4 : triNarrowProb 4 = 1 / 18 := by rw [triNarrowProb_succ, hN3, hW3]; norm_num
  have hW4 : triWideProb 4 = 4 / 81 := by
    rw [hw 4]; simp [sum_range_succ, Nat.even_iff, Nat.odd_iff, hN0, hN1, hN2, hW0, hW1, hW2]
    norm_num
  have hN5 : triNarrowProb 5 = 17 / 324 := by rw [triNarrowProb_succ, hN4, hW4]; norm_num
  have hW5 : triWideProb 5 = 13 / 243 := by
    rw [hw 5]; simp [sum_range_succ, Nat.even_iff, Nat.odd_iff, hN0, hN1, hN2, hN3, hW0, hW1, hW2,
      hW3]; norm_num
  have hW6 : triWideProb 6 = 149 / 2916 := by
    rw [hw 6]; simp [sum_range_succ, Nat.even_iff, Nat.odd_iff, hN0, hN1, hN2, hN3, hN4, hW0, hW1,
      hW2, hW3, hW4]; norm_num
  refine ⟨triDoubleProb_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [triDoubleProb_succ, triDouble_nu_zero, triDouble_nu_succ, triDouble_east_eq_wide_sub,
      triDownHookProb_eq, triUpHookProb_eq, sum_range_succ, sum_range_zero, Nat.even_iff,
      Nat.odd_iff] <;>
    norm_num [triNarrowShift, hN0, hN1, hN2, hN3, hN4, hN5, hW0, hW1, hW2, hW3, hW4, hW5, hW6]

end Papers.arxiv_2207_00539

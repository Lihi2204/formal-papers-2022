module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Miller Hillberg, Erik Krohn, Alex
   Pahlow, "On the Complexity of Half-Guarding Monotone Polygons", arXiv:2204.13143,
   https://arxiv.org/abs/2204.13143. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13143.ReductionParams

/-!
# `XMonotoneChains` Realization of the 3-SAT Reduction Polygon (`arXiv:2204.13143`)

Realizes the rational reduction chains `(redFloorQ n ψ, redCeilQ n ψ)` as a valid
`XMonotoneChains` polygon `redChains n ψ hn hm` with exact vertex-list equality
`(redVertsQ n ψ).map qToR = (redChains n ψ hn hm).vertList`, global region `y`-bounds, and
polarity-unified pocket-forcing and blocker lemmas for Section 3 (Theorem 5).

## Main definitions

* `Papers.arxiv_2204_13143.redChains`: valid `XMonotoneChains` realization of the rational
  reduction polygon for `1 ≤ n` and `1 ≤ ψ.length`.

## Main results

* `Papers.arxiv_2204_13143.redChains_vertList`: exact vertex-list equality with `redVertsQ`.
* `Papers.arxiv_2204_13143.mem_redChains_y_bounds`: global vertical range `|g 1| ≤ H + 701 * n`.
* `Papers.arxiv_2204_13143.halfSees_main_pocket_imp`,
  `Papers.arxiv_2204_13143.halfSees_opp_pocket_imp`,
  `Papers.arxiv_2204_13143.halfSees_main_blocker`,
  `Papers.arxiv_2204_13143.halfSees_opp_blocker`: polarity-unified round visibility lemmas.
-/

public section

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL

/-! ### Global Chain Sorting and Membership Decomposition -/

theorem redFloor_sorted {n : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) :
    ((redFloorQ n ψ).map qToR).Pairwise (fun a b ↦ a.1 < b.1) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη1 := redEta_le hn
  have hstart_pw : (((List.range n).flatMap (startFloorQ n)).map qToR).Pairwise
      (fun a b ↦ a.1 < b.1) := by
    rw [List.map_flatMap]
    exact pairwise_flatMap_range (lo := fun k ↦ -(redXOf n k : ℝ))
      (hi := fun k ↦ -(redXOf n k : ℝ) + 100 + 2 * (redEta n : ℝ))
      (fun k hk ↦ (startFloor_pairwise_and_bounds hn hk).1)
      (fun k hk p hp ↦ by
        have h := (startFloor_pairwise_and_bounds hn hk).2 p hp; exact ⟨h.1, h.2.1⟩)
      (fun i j hij _ ↦ by
        rw [redXOf_cast, redXOf_cast]
        have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
        nlinarith)
  have hstart_bds : ∀ p ∈ ((List.range n).flatMap (startFloorQ n)).map qToR,
      -(redX0 n : ℝ) ≤ p.1 ∧ p.1 < 0 := by
    intro p hp
    rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
    rw [List.mem_flatMap] at hq; rcases hq with ⟨k, hk, hq⟩
    rw [List.mem_range] at hk
    have h := (startFloor_pairwise_and_bounds hn hk).2 (qToR q) (List.mem_map_of_mem hq)
    have ⟨hXlo, hXhi⟩ := redXOf_bounds hk
    rw [redX0_cast]; exact ⟨by linarith [h.1], by nlinarith [h.2.1]⟩
  have hrounds_pw : (((List.range ψ.length).flatMap (roundFloorQ n ψ)).map qToR).Pairwise
      (fun a b ↦ a.1 < b.1) := by
    rw [List.map_flatMap]
    exact pairwise_flatMap_range (lo := fun r ↦ (redPOf n r : ℝ)) (hi := fun r ↦ xC3R n r)
      (fun r _ ↦ (roundChain_pairwise_and_bounds hn).1)
      (fun r _ p hp ↦ (roundChain_pairwise_and_bounds hn).2.2.1 p hp)
      (fun i j hij _ ↦ by
        have h1' := redPOf_succ_sub_xC3R (r := i) hn
        have hij' : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        have hS : 0 < (redSPin n : ℝ) := by rw [redSPin_cast hn]; nlinarith
        have hP : (redPOf n (i + 1) : ℝ) ≤ (redPOf n j : ℝ) := by
          rw [redPOf_cast, redPOf_cast]; exact mul_le_mul_of_nonneg_right hij' hS.le
        nlinarith)
  have hrounds_bds : ∀ p ∈ ((List.range ψ.length).flatMap (roundFloorQ n ψ)).map qToR,
      0 ≤ p.1 ∧ p.1 ≤ xC3R n (ψ.length - 1) := by
    intro p hp
    rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
    rw [List.mem_flatMap] at hq; rcases hq with ⟨r, hr, hq⟩
    rw [List.mem_range] at hr
    have h := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2.2.1
      (qToR q) (List.mem_map_of_mem hq)
    have hS : 0 < (redSPin n : ℝ) := by rw [redSPin_cast hn]; nlinarith
    have hr0 : 0 ≤ (redPOf n r : ℝ) := by rw [redPOf_cast]; positivity
    have hrm : (redPOf n r : ℝ) ≤ (redPOf n (ψ.length - 1) : ℝ) := by
      rw [redPOf_cast, redPOf_cast]
      have : (r : ℝ) ≤ ((ψ.length - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ ψ.length - 1)
      exact mul_le_mul_of_nonneg_right this hS.le
    rw [xC3R_eq hn] at h ⊢
    exact ⟨hr0.trans h.1, by linarith [h.2]⟩
  have hleft_x : (qToR (redLeftPtQ n)).1 = -(redX0 n : ℝ) - 1000 := by simp [redLeftPtQ_eq, qToR_eq]
  have hright_x : (qToR (redRightPtQ n ψ.length)).1 = xC3R n (ψ.length - 1) + 1000 := by
    simp [redRightPtQ_eq, qToR_eq, xC3R_val]
  simp only [redFloorQ_eq]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [List.pairwise_append, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨⟨List.pairwise_singleton _ _, hstart_pw, fun a ha b hb ↦ ?_⟩, hrounds_pw,
      fun a ha b hb ↦ ?_⟩, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
  · simp only [List.mem_singleton] at ha; subst ha
    have hb' := (hstart_bds b hb).1; linarith [hleft_x]
  · simp only [List.mem_append, List.mem_singleton] at ha
    have hb' := (hrounds_bds b hb).1
    rcases ha with rfl | ha
    · rw [hleft_x, redX0_cast]; nlinarith
    · exact lt_of_lt_of_le (hstart_bds a ha).2 hb'
  · simp only [List.mem_singleton] at hb; subst hb
    simp only [List.mem_append, List.mem_singleton] at ha
    rw [hright_x]
    have hxC3_nn : 0 ≤ xC3R n (ψ.length - 1) := by
      rw [xC3R_eq hn, redPOf_cast, redSPin_cast hn]; positivity
    rcases ha with (rfl | ha) | ha
    · rw [hleft_x, redX0_cast]; nlinarith
    · linarith [(hstart_bds a ha).2]
    · linarith [(hrounds_bds a ha).2]

theorem redCeil_sorted {n : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) :
    ((redCeilQ n ψ).map qToR).Pairwise (fun a b ↦ a.1 < b.1) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη1 := redEta_le hn
  have hstart_pw : (((List.range n).flatMap (startCeilQ n)).map qToR).Pairwise
      (fun a b ↦ a.1 < b.1) := by
    rw [List.map_flatMap]
    exact pairwise_flatMap_range (lo := fun k ↦ -(redXOf n k : ℝ))
      (hi := fun k ↦ -(redXOf n k : ℝ) + 100 + 2 * (redEta n : ℝ))
      (fun k hk ↦ (startCeil_pairwise_and_bounds hn hk).1)
      (fun k hk p hp ↦ by
        have h := (startCeil_pairwise_and_bounds hn hk).2 p hp; exact ⟨h.1, h.2.1⟩)
      (fun i j hij _ ↦ by
        rw [redXOf_cast, redXOf_cast]
        have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
        nlinarith)
  have hstart_bds : ∀ p ∈ ((List.range n).flatMap (startCeilQ n)).map qToR,
      -(redX0 n : ℝ) ≤ p.1 ∧ p.1 < 0 := by
    intro p hp
    rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
    rw [List.mem_flatMap] at hq; rcases hq with ⟨k, hk, hq⟩
    rw [List.mem_range] at hk
    have h := (startCeil_pairwise_and_bounds hn hk).2 (qToR q) (List.mem_map_of_mem hq)
    have ⟨hXlo, hXhi⟩ := redXOf_bounds hk
    rw [redX0_cast]; exact ⟨by linarith [h.1], by nlinarith [h.2.1]⟩
  have hrounds_pw : (((List.range ψ.length).flatMap (roundCeilQ n ψ)).map qToR).Pairwise
      (fun a b ↦ a.1 < b.1) := by
    rw [List.map_flatMap]
    exact pairwise_flatMap_range (lo := fun r ↦ (redPOf n r : ℝ)) (hi := fun r ↦ xC3R n r)
      (fun r _ ↦ (roundChain_pairwise_and_bounds hn).2.1)
      (fun r _ p hp ↦ (roundChain_pairwise_and_bounds hn).2.2.2 p hp)
      (fun i j hij _ ↦ by
        have h1' := redPOf_succ_sub_xC3R (r := i) hn
        have hij' : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        have hS : 0 < (redSPin n : ℝ) := by rw [redSPin_cast hn]; nlinarith
        have hP : (redPOf n (i + 1) : ℝ) ≤ (redPOf n j : ℝ) := by
          rw [redPOf_cast, redPOf_cast]; exact mul_le_mul_of_nonneg_right hij' hS.le
        nlinarith)
  have hrounds_bds : ∀ p ∈ ((List.range ψ.length).flatMap (roundCeilQ n ψ)).map qToR,
      0 ≤ p.1 ∧ p.1 ≤ xC3R n (ψ.length - 1) := by
    intro p hp
    rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
    rw [List.mem_flatMap] at hq; rcases hq with ⟨r, hr, hq⟩
    rw [List.mem_range] at hr
    have h := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2.2.2
      (qToR q) (List.mem_map_of_mem hq)
    have hS : 0 < (redSPin n : ℝ) := by rw [redSPin_cast hn]; nlinarith
    have hr0 : 0 ≤ (redPOf n r : ℝ) := by rw [redPOf_cast]; positivity
    have hrm : (redPOf n r : ℝ) ≤ (redPOf n (ψ.length - 1) : ℝ) := by
      rw [redPOf_cast, redPOf_cast]
      have : (r : ℝ) ≤ ((ψ.length - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ ψ.length - 1)
      exact mul_le_mul_of_nonneg_right this hS.le
    rw [xC3R_eq hn] at h ⊢
    exact ⟨hr0.trans h.1, by linarith [h.2]⟩
  have hleft_x : (qToR (redLeftPtQ n)).1 = -(redX0 n : ℝ) - 1000 := by simp [redLeftPtQ_eq, qToR_eq]
  have hright_x : (qToR (redRightPtQ n ψ.length)).1 = xC3R n (ψ.length - 1) + 1000 := by
    simp [redRightPtQ_eq, qToR_eq, xC3R_val]
  simp only [redCeilQ_eq]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [List.pairwise_append, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨⟨List.pairwise_singleton _ _, hstart_pw, fun a ha b hb ↦ ?_⟩, hrounds_pw,
      fun a ha b hb ↦ ?_⟩, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
  · simp only [List.mem_singleton] at ha; subst ha
    have hb' := (hstart_bds b hb).1; linarith [hleft_x]
  · simp only [List.mem_append, List.mem_singleton] at ha
    have hb' := (hrounds_bds b hb).1
    rcases ha with rfl | ha
    · rw [hleft_x, redX0_cast]; nlinarith
    · exact lt_of_lt_of_le (hstart_bds a ha).2 hb'
  · simp only [List.mem_singleton] at hb; subst hb
    simp only [List.mem_append, List.mem_singleton] at ha
    rw [hright_x]
    have hxC3_nn : 0 ≤ xC3R n (ψ.length - 1) := by
      rw [xC3R_eq hn, redPOf_cast, redSPin_cast hn]; positivity
    rcases ha with (rfl | ha) | ha
    · rw [hleft_x, redX0_cast]; nlinarith
    · linarith [(hstart_bds a ha).2]
    · linarith [(hrounds_bds a ha).2]

theorem exists_round_of_nonneg {n m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 ≤ x) :
    ∃ r < m, (redPOf n r : ℝ) ≤ x ∧ (r + 1 < m → x < (redPOf n (r + 1) : ℝ)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨0, by omega, by simpa [redPOf_eq] using hx0, fun h ↦ by omega⟩
    · by_cases hx : (redPOf n m : ℝ) ≤ x
      · exact ⟨m, by omega, hx, fun h ↦ by omega⟩
      · obtain ⟨r, hr, h1, h2⟩ := ih (by omega)
        refine ⟨r, by omega, h1, fun hr1 ↦ ?_⟩
        by_cases hrm : r + 1 < m
        · exact h2 hrm
        · have : r + 1 = m := by omega
          rw [this]; exact lt_of_not_ge hx

theorem mem_redFloor_of_round {n r : ℕ} {ψ : CNF ℕ} (hr : r < ψ.length)
    {q : ℚ × ℚ} (hq : q ∈ roundFloorQ n ψ r) :
    qToR q ∈ (redFloorQ n ψ).map qToR := by
  apply List.mem_map_of_mem; simp only [redFloorQ_eq]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  left; right; exact ⟨r, hr, hq⟩

theorem mem_redCeil_of_round {n r : ℕ} {ψ : CNF ℕ} (hr : r < ψ.length)
    {q : ℚ × ℚ} (hq : q ∈ roundCeilQ n ψ r) :
    qToR q ∈ (redCeilQ n ψ).map qToR := by
  apply List.mem_map_of_mem; simp only [redCeilQ_eq]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  left; right; exact ⟨r, hr, hq⟩

theorem mem_redFloor_cases {n : ℕ} {ψ : CNF ℕ} {p : ℝ × ℝ}
    (hp : p ∈ (redFloorQ n ψ).map qToR) :
    p = qToR (redLeftPtQ n) ∨
    (∃ k < n, p ∈ (startFloorQ n k).map qToR) ∨
    (∃ r < ψ.length, p ∈ (roundFloorQ n ψ r).map qToR) ∨
    p = qToR (redRightPtQ n ψ.length) := by
  rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
  simp only [redFloorQ_eq] at hq
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range] at hq
  rcases hq with ((rfl | ⟨k, hk, hq⟩) | ⟨r, hr, hq⟩) | rfl
  · left; rfl
  · right; left; exact ⟨k, hk, List.mem_map_of_mem hq⟩
  · right; right; left; exact ⟨r, hr, List.mem_map_of_mem hq⟩
  · right; right; right; rfl

theorem mem_redCeil_cases {n : ℕ} {ψ : CNF ℕ} {p : ℝ × ℝ}
    (hp : p ∈ (redCeilQ n ψ).map qToR) :
    p = qToR (redLeftPtQ n) ∨
    (∃ k < n, p ∈ (startCeilQ n k).map qToR) ∨
    (∃ r < ψ.length, p ∈ (roundCeilQ n ψ r).map qToR) ∨
    p = qToR (redRightPtQ n ψ.length) := by
  rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
  simp only [redCeilQ_eq] at hq
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range] at hq
  rcases hq with ((rfl | ⟨k, hk, hq⟩) | ⟨r, hr, hq⟩) | rfl
  · left; rfl
  · right; left; exact ⟨k, hk, List.mem_map_of_mem hq⟩
  · right; right; left; exact ⟨r, hr, List.mem_map_of_mem hq⟩
  · right; right; right; rfl

/-! ### Gap-Exclusion Helpers and Strict `floor < ceil` Proof -/

private theorem redPOf_mono {n a b : ℕ} (hn : 1 ≤ n) (hab : a ≤ b) :
    (redPOf n a : ℝ) ≤ (redPOf n b : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS : 0 < (redSPin n : ℝ) := by rw [redSPin_cast hn]; nlinarith
  rw [redPOf_cast, redPOf_cast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hS.le

private theorem redGeom_gap_pack {n r m : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) ∧ (redX0 n : ℝ) = 20000 * (n : ℝ) ^ 2 ∧
    (redEta n : ℝ) ≤ 1 / 10000000000 ∧ 0 ≤ (redPOf n r : ℝ) ∧
    (qToR (redLeftPtQ n)).1 = -(redX0 n : ℝ) - 1000 ∧
    (qToR (redRightPtQ n m)).1 = xC3R n (m - 1) + 1000 :=
  ⟨by exact_mod_cast hn, redX0_cast n, redEta_le hn,
    by rw [redPOf_cast, redSPin_cast hn]; positivity,
    by simp [redLeftPtQ_eq, qToR_eq], by simp [redRightPtQ_eq, qToR_eq, xC3R_val]⟩

private theorem no_vertex_in_gap_nextP {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hr1 : r + 1 < ψ.length)
    {v : ℝ × ℝ} (hv : v ∈ (redFloorQ n ψ).map qToR ∨ v ∈ (redCeilQ n ψ).map qToR) :
    ¬ (xC3R n r < v.1 ∧ v.1 < (redPOf n (r + 1) : ℝ)) := by
  intro ⟨h1', h2'⟩
  obtain ⟨h1, hX0, hη1, hPr0, hleft_x, hright_x⟩ := redGeom_gap_pack (r := r) (m := ψ.length) hn
  rcases hv with hv | hv
  · rcases mem_redFloor_cases hv with rfl | ⟨k, hk, hv⟩ | ⟨r', _, hv⟩ | rfl
    · rw [hleft_x, xC3R_eq hn] at h1'; nlinarith
    · have hb := (startFloor_pairwise_and_bounds hn hk).2 v hv
      have ⟨hXlo, _⟩ := redXOf_bounds hk
      rw [xC3R_eq hn] at h1'; nlinarith [hb.2.1]
    · have hrb := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r') hn).2.2.1 v hv
      by_cases hle : r' ≤ r
      · have := redPOf_mono hn hle; rw [xC3R_eq hn] at h1' hrb; linarith
      · have := redPOf_mono hn (by omega : r + 1 ≤ r'); linarith
    · rw [hright_x] at h2'
      have hP := redPOf_mono hn (by omega : r + 1 ≤ ψ.length - 1)
      rw [xC3R_eq hn] at h2'; nlinarith
  · rcases mem_redCeil_cases hv with rfl | ⟨k, hk, hv⟩ | ⟨r', _, hv⟩ | rfl
    · rw [hleft_x, xC3R_eq hn] at h1'; nlinarith
    · have hb := (startCeil_pairwise_and_bounds hn hk).2 v hv
      have ⟨hXlo, _⟩ := redXOf_bounds hk
      rw [xC3R_eq hn] at h1'; nlinarith [hb.2.1]
    · have hrb := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r') hn).2.2.2 v hv
      by_cases hle : r' ≤ r
      · have := redPOf_mono hn hle; rw [xC3R_eq hn] at h1' hrb; linarith
      · have := redPOf_mono hn (by omega : r + 1 ≤ r'); linarith
    · rw [hright_x] at h2'
      have hP := redPOf_mono hn (by omega : r + 1 ≤ ψ.length - 1)
      rw [xC3R_eq hn] at h2'; nlinarith

private theorem no_vertex_in_gap_xR {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hrlast : r = ψ.length - 1)
    {v : ℝ × ℝ} (hv : v ∈ (redFloorQ n ψ).map qToR ∨ v ∈ (redCeilQ n ψ).map qToR) :
    ¬ (xC3R n r < v.1 ∧ v.1 < xC3R n r + 1000) := by
  intro ⟨h1', h2'⟩
  obtain ⟨h1, hX0, hη1, hPr0, hleft_x, hright_x⟩ := redGeom_gap_pack (r := r) (m := ψ.length) hn
  rw [← hrlast] at hright_x
  rcases hv with hv | hv
  · rcases mem_redFloor_cases hv with rfl | ⟨k, hk, hv⟩ | ⟨r', hr', hv⟩ | rfl
    · rw [hleft_x, xC3R_eq hn] at h1'; nlinarith
    · have hb := (startFloor_pairwise_and_bounds hn hk).2 v hv
      have ⟨hXlo, _⟩ := redXOf_bounds hk
      rw [xC3R_eq hn] at h1'; nlinarith [hb.2.1]
    · have hrb := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r') hn).2.2.1 v hv
      have := redPOf_mono hn (by omega : r' ≤ r)
      rw [xC3R_eq hn] at h1' hrb; linarith
    · rw [hright_x] at h2'; linarith
  · rcases mem_redCeil_cases hv with rfl | ⟨k, hk, hv⟩ | ⟨r', hr', hv⟩ | rfl
    · rw [hleft_x, xC3R_eq hn] at h1'; nlinarith
    · have hb := (startCeil_pairwise_and_bounds hn hk).2 v hv
      have ⟨hXlo, _⟩ := redXOf_bounds hk
      rw [xC3R_eq hn] at h1'; nlinarith [hb.2.1]
    · have hrb := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r') hn).2.2.2 v hv
      have := redPOf_mono hn (by omega : r' ≤ r)
      rw [xC3R_eq hn] at h1' hrb; linarith
    · rw [hright_x] at h2'; linarith

private theorem mem_round_main_of_range {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hr : r < ψ.length)
    {v : ℝ × ℝ}
    (hv : v ∈ (if r % 2 = 0 then (redFloorQ n ψ).map qToR else (redCeilQ n ψ).map qToR))
    (hv1 : (redPOf n r : ℝ) ≤ v.1) (hv2 : v.1 ≤ xC3R n r) :
    v ∈ (roundMainQ n ψ r).map qToR := by
  obtain ⟨h1, hX0, hη1, hPr0, hleft_x, hright_x⟩ := redGeom_gap_pack (r := r) (m := ψ.length) hn
  have huniq : ∀ r' < ψ.length, (redPOf n r' : ℝ) ≤ v.1 → v.1 ≤ xC3R n r' → r' = r := by
    intro r' _ h1' h2'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgap := redPOf_succ_sub_xC3R (r := r') hn
      have hP := redPOf_mono hn (by omega : r' + 1 ≤ r)
      nlinarith
    · have hgap := redPOf_succ_sub_xC3R (r := r) hn
      have hP := redPOf_mono hn (by omega : r + 1 ≤ r')
      nlinarith
  by_cases hpar : r % 2 = 0
  · simp only [hpar, ↓reduceIte] at hv
    rcases mem_redFloor_cases hv with rfl | ⟨k, hk, hv⟩ | ⟨r', hr', hv⟩ | rfl
    · rw [hleft_x] at hv1; nlinarith
    · have hb := (startFloor_pairwise_and_bounds hn hk).2 v hv
      have ⟨hXlo, _⟩ := redXOf_bounds hk; nlinarith [hb.2.1]
    · have hrb := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r') hn).2.2.1 v hv
      have hreq := huniq r' hr' hrb.1 hrb.2
      subst r'; simpa [roundFloorQ_eq, hpar] using hv
    · rw [hright_x] at hv2
      have hPm := redPOf_mono hn (by omega : r ≤ ψ.length - 1)
      rw [xC3R_eq hn, xC3R_eq hn] at hv2; linarith
  · simp only [hpar, ↓reduceIte] at hv
    rcases mem_redCeil_cases hv with rfl | ⟨k, hk, hv⟩ | ⟨r', hr', hv⟩ | rfl
    · rw [hleft_x] at hv1; nlinarith
    · have hb := (startCeil_pairwise_and_bounds hn hk).2 v hv
      have ⟨hXlo, _⟩ := redXOf_bounds hk; nlinarith [hb.2.1]
    · have hrb := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r') hn).2.2.2 v hv
      have hreq := huniq r' hr' hrb.1 hrb.2
      subst r'; simpa [roundCeilQ_eq, hpar] using hv
    · rw [hright_x] at hv2
      have hPm := redPOf_mono hn (by omega : r ≤ ψ.length - 1)
      rw [xC3R_eq hn, xC3R_eq hn] at hv2; linarith

private theorem mem_round_opp_of_range {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hr : r < ψ.length)
    {u : ℝ × ℝ}
    (hu : u ∈ (if r % 2 = 0 then (redCeilQ n ψ).map qToR else (redFloorQ n ψ).map qToR))
    (hu1 : (redPOf n r : ℝ) ≤ u.1) (hu2 : u.1 ≤ xC3R n r) :
    u ∈ (roundOppQ n ψ r).map qToR := by
  obtain ⟨h1, hX0, hη1, hPr0, hleft_x, hright_x⟩ := redGeom_gap_pack (r := r) (m := ψ.length) hn
  have huniq : ∀ r' < ψ.length, (redPOf n r' : ℝ) ≤ u.1 → u.1 ≤ xC3R n r' → r' = r := by
    intro r' _ h1' h2'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgap := redPOf_succ_sub_xC3R (r := r') hn
      have hP := redPOf_mono hn (by omega : r' + 1 ≤ r)
      nlinarith
    · have hgap := redPOf_succ_sub_xC3R (r := r) hn
      have hP := redPOf_mono hn (by omega : r + 1 ≤ r')
      nlinarith
  by_cases hpar : r % 2 = 0
  · simp only [hpar, ↓reduceIte] at hu
    rcases mem_redCeil_cases hu with rfl | ⟨k, hk, hu⟩ | ⟨r', hr', hu⟩ | rfl
    · rw [hleft_x] at hu1; nlinarith
    · have hb := (startCeil_pairwise_and_bounds hn hk).2 u hu
      have ⟨hXlo, _⟩ := redXOf_bounds hk; nlinarith [hb.2.1]
    · have hrb := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r') hn).2.2.2 u hu
      have hreq := huniq r' hr' hrb.1 hrb.2
      subst r'; simpa [roundCeilQ_eq, hpar] using hu
    · rw [hright_x] at hu2
      have hPm := redPOf_mono hn (by omega : r ≤ ψ.length - 1)
      rw [xC3R_eq hn, xC3R_eq hn] at hu2; linarith
  · simp only [hpar, ↓reduceIte] at hu
    rcases mem_redFloor_cases hu with rfl | ⟨k, hk, hu⟩ | ⟨r', hr', hu⟩ | rfl
    · rw [hleft_x] at hu1; nlinarith
    · have hb := (startFloor_pairwise_and_bounds hn hk).2 u hu
      have ⟨hXlo, _⟩ := redXOf_bounds hk; nlinarith [hb.2.1]
    · have hrb := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r') hn).2.2.1 u hu
      have hreq := huniq r' hr' hrb.1 hrb.2
      subst r'; simpa [roundFloorQ_eq, hpar] using hu
    · rw [hright_x] at hu2
      have hPm := redPOf_mono hn (by omega : r ≤ ψ.length - 1)
      rw [xC3R_eq hn, xC3R_eq hn] at hu2; linarith

private theorem red_floor_lt_ceil_left {n : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    {x : ℝ} (hxL : (qToR (redLeftPtQ n)).1 < x) (hx_left : x < -(redX0 n : ℝ)) :
    evalPL ((redFloorQ n ψ).map qToR) x < evalPL ((redCeilQ n ψ).map qToR) x := by
  set fl := (redFloorQ n ψ).map qToR
  set cl := (redCeilQ n ψ).map qToR
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hX0 := redX0_cast n
  have hη0 := redEta_pos hn
  have hfl_s : fl.Pairwise (fun a b ↦ a.1 < b.1) := redFloor_sorted hn hm
  have hcl_s : cl.Pairwise (fun a b ↦ a.1 < b.1) := redCeil_sorted hn hm
  have hleft_fl : qToR (redLeftPtQ n) ∈ fl := by apply List.mem_map_of_mem; simp [redFloorQ_eq]
  have hleft_cl : qToR (redLeftPtQ n) ∈ cl := by apply List.mem_map_of_mem; simp [redCeilQ_eq]
  have hleft_eq : qToR (redLeftPtQ n) = (-(redX0 n : ℝ) - 1000, -(redH n : ℝ)) := by
    simp [redLeftPtQ_eq, qToR_eq]
  have hright_x : (qToR (redRightPtQ n ψ.length)).1 = xC3R n (ψ.length - 1) + 1000 := by
    simp [redRightPtQ_eq, qToR_eq, xC3R_val]
  set sf0 : ℝ × ℝ := (-(redX0 n : ℝ) + 100, -(redH n : ℝ))
  have hsf0_mem : sf0 ∈ fl := by
    have h0 : (-(redXOf n 0) + 100, -redH n) ∈ startFloorQ n 0 := by simp [startFloorQ_eq]
    have hq : qToR (-(redXOf n 0) + 100, -redH n) ∈ fl := by
      apply List.mem_map_of_mem; simp only [redFloorQ_eq]
      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; right; exact ⟨0, by omega, h0⟩
    convert hq using 1; simp [sf0, qToR_eq, redXOf_eq]
  have hno_fl : ∀ v ∈ fl, ¬ ((qToR (redLeftPtQ n)).1 < v.1 ∧ v.1 < sf0.1) := by
    intro v hv ⟨h1', h2'⟩
    rcases mem_redFloor_cases hv with rfl | ⟨k, hk, hv⟩ | ⟨r, _, hv⟩ | rfl
    · linarith
    · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hge : -(redXOf n k : ℝ) + 100 ≤ v.1 := by
        simp only [startFloorQ_eq] at hv
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
          qToR_eq, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat] at hv
        rcases hv with rfl | rfl | rfl <;> linarith
      rw [redXOf_cast] at hge; dsimp only [sf0] at h2'; nlinarith
    · have h := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2.2.1 v hv
      have : 0 ≤ (redPOf n r : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
      dsimp only [sf0] at h2'; nlinarith
    · rw [hright_x] at h2'; dsimp only [sf0] at h2'
      have : 0 ≤ xC3R n (ψ.length - 1) := by
        rw [xC3R_eq hn, redPOf_cast, redSPin_cast hn]; positivity
      nlinarith
  have hfl_val : evalPL fl x = -(redH n : ℝ) := by
    rw [evalPL_eq_line_of_no_vertex_between hfl_s hleft_fl hsf0_mem
      (by rw [hleft_eq]; dsimp only [sf0]; linarith) hno_fl hxL.le
      (by dsimp only [sf0]; linarith)]
    rw [hleft_eq]; dsimp only [sf0]; ring
  set hF0 : ℝ := (redH n : ℝ) * (redXOf n 0 : ℝ) / ((redXOf n 0 : ℝ) - 600 * (n : ℝ))
  set sc0 : ℝ × ℝ := (-(redX0 n : ℝ), hF0)
  have hsc0_mem : sc0 ∈ cl := by
    have h0 : (-redXOf n 0, redH n * redXOf n 0 / (redXOf n 0 - 600 * (n : ℚ))) ∈
        startCeilQ n 0 := by simp [startCeilQ_eq]
    have hq : qToR (-redXOf n 0, redH n * redXOf n 0 / (redXOf n 0 - 600 * (n : ℚ))) ∈ cl := by
      apply List.mem_map_of_mem; simp only [redCeilQ_eq]
      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; right; exact ⟨0, by omega, h0⟩
    convert hq using 1; simp [sc0, hF0, qToR_eq, redXOf_eq]
  have hno_cl : ∀ u ∈ cl, ¬ ((qToR (redLeftPtQ n)).1 < u.1 ∧ u.1 < sc0.1) := by
    intro u hu ⟨h1', h2'⟩
    rcases mem_redCeil_cases hu with rfl | ⟨k, hk, hu⟩ | ⟨r, _, hu⟩ | rfl
    · linarith
    · have h := (startCeil_pairwise_and_bounds hn hk).2 u hu
      have ⟨_, hXhi⟩ := redXOf_bounds hk
      dsimp only [sc0] at h2'; linarith
    · have h := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2.2.2 u hu
      have : 0 ≤ (redPOf n r : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
      dsimp only [sc0] at h2'; nlinarith
    · rw [hright_x] at h2'; dsimp only [sc0] at h2'
      have : 0 ≤ xC3R n (ψ.length - 1) := by
        rw [xC3R_eq hn, redPOf_cast, redSPin_cast hn]; positivity
      nlinarith
  have hcl_val : evalPL cl x =
      -(redH n : ℝ) + (hF0 - -(redH n : ℝ)) * ((x - (-(redX0 n : ℝ) - 1000)) / 1000) := by
    rw [evalPL_eq_line_of_no_vertex_between hcl_s hleft_cl hsc0_mem
      (by rw [hleft_eq]; dsimp only [sc0]; linarith) hno_cl hxL.le hx_left.le]
    rw [hleft_eq]; dsimp only [sc0]; ring
  have hhF0 : (redH n : ℝ) ≤ hF0 := by
    have := (startHF_bounds (k := 0) hn (by omega)).1; linarith
  rw [hfl_val, hcl_val]
  have hpos1 : 0 < hF0 - -(redH n : ℝ) := by nlinarith
  have hpos2 : 0 < (x - (-(redX0 n : ℝ) - 1000)) / 1000 := by
    rw [hleft_eq] at hxL; exact div_pos (by linarith) (by norm_num)
  nlinarith

private theorem red_floor_lt_ceil_start {n : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    {x : ℝ} (hxL : (qToR (redLeftPtQ n)).1 < x) (hx_left : -(redX0 n : ℝ) ≤ x) (hx_zero : x ≤ 0) :
    evalPL ((redFloorQ n ψ).map qToR) x < evalPL ((redCeilQ n ψ).map qToR) x := by
  set fl := (redFloorQ n ψ).map qToR
  set cl := (redCeilQ n ψ).map qToR
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hX0 := redX0_cast n
  have hη0 := redEta_pos hn
  have hfl_s : fl.Pairwise (fun a b ↦ a.1 < b.1) := redFloor_sorted hn hm
  have hcl_s : cl.Pairwise (fun a b ↦ a.1 < b.1) := redCeil_sorted hn hm
  have hleft_fl : qToR (redLeftPtQ n) ∈ fl := by apply List.mem_map_of_mem; simp [redFloorQ_eq]
  have hleft_eq : qToR (redLeftPtQ n) = (-(redX0 n : ℝ) - 1000, -(redH n : ℝ)) := by
    simp [redLeftPtQ_eq, qToR_eq]
  have hright_x : (qToR (redRightPtQ n ψ.length)).1 = xC3R n (ψ.length - 1) + 1000 := by
    simp [redRightPtQ_eq, qToR_eq, xC3R_val]
  have hS_pos : 0 < (redSPin n : ℝ) := by rw [redSPin_cast hn]; nlinarith
  have hanc0_fl : (0, yAncR n) ∈ fl := by
    have h0 : redPtQ 0 (redPOf n 0) (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ)) ∈
        roundFloorQ n ψ 0 := by simp [roundFloorQ_eq, roundMainQ_eq, anchorMainQ_eq]
    have hq := mem_redFloor_of_round (r := 0) hm h0
    convert hq using 1
    simp only [qToR_redPtQ, redPOf_eq, Nat.cast_zero, zero_mul, Rat.cast_zero, yLoc_eq,
      Nat.zero_mod, ↓reduceIte, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast, yAncR_val]
    congr 1; ring
  have hanc0_cl : (0, 30 * (n : ℝ)) ∈ cl := by
    have h0 : redPtQ 0 (redPOf n 0) (30 * (n : ℚ)) ∈ roundCeilQ n ψ 0 := by
      simp [roundCeilQ_eq, roundOppQ_eq, anchorOppQ_eq]
    have hq := mem_redCeil_of_round (r := 0) hm h0
    convert hq using 1; simp [qToR_redPtQ, redPOf_eq, yLoc_eq]
  have hfl_le : evalPL fl x ≤ yAncR n := by
    refine evalPL_le_of_interval hfl_s hleft_fl hanc0_fl hxL.le hx_zero fun v hv _ hv2 ↦ ?_
    have hyA := yAncR_eq hn
    rcases mem_redFloor_cases hv with rfl | ⟨k, hk, hv⟩ | ⟨r, _, hv⟩ | rfl
    · rw [hleft_eq]; linarith
    · have h := (startFloor_pairwise_and_bounds hn hk).2 v hv; linarith
    · have hrb := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2.2.1 v hv
      have hr0 : r = 0 := by
        by_contra hne
        have hP1 : (redSPin n : ℝ) ≤ (redPOf n r : ℝ) := by
          have := redPOf_mono hn (by omega : 1 ≤ r); simpa [redPOf_eq] using this
        linarith [hrb.1]
      subst hr0
      have hM := (roundMain_pairwise_and_bounds (ψ := ψ) (r := 0) hn).2 v
        (by simpa [roundFloorQ_eq] using hv)
      simpa [yLoc_eq] using hM.2.2.2
    · rw [hright_x] at hv2
      have : 0 ≤ xC3R n (ψ.length - 1) := by
        rw [xC3R_eq hn, redPOf_cast, redSPin_cast hn]; positivity
      linarith
  set hF0 : ℝ := (redH n : ℝ) * (redXOf n 0 : ℝ) / ((redXOf n 0 : ℝ) - 600 * (n : ℝ))
  set sc0 : ℝ × ℝ := (-(redX0 n : ℝ), hF0)
  have hsc0_mem : sc0 ∈ cl := by
    have h0 : (-redXOf n 0, redH n * redXOf n 0 / (redXOf n 0 - 600 * (n : ℚ))) ∈
        startCeilQ n 0 := by simp [startCeilQ_eq]
    have hq : qToR (-redXOf n 0, redH n * redXOf n 0 / (redXOf n 0 - 600 * (n : ℚ))) ∈ cl := by
      apply List.mem_map_of_mem; simp only [redCeilQ_eq]
      simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; right; exact ⟨0, by omega, h0⟩
    convert hq using 1; simp [sc0, hF0, qToR_eq, redXOf_eq]
  have hcl_ge : 30 * (n : ℝ) ≤ evalPL cl x := by
    refine evalPL_ge_of_interval hcl_s hsc0_mem hanc0_cl hx_left hx_zero fun u hu hu1 hu2 ↦ ?_
    rcases mem_redCeil_cases hu with rfl | ⟨k, hk, hu⟩ | ⟨r, _, hu⟩ | rfl
    · rw [hleft_eq] at hu1; dsimp only [sc0] at hu1; linarith
    · have h := (startCeil_pairwise_and_bounds hn hk).2 u hu; nlinarith
    · have hrb := (roundChain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2.2.2 u hu
      have hr0 : r = 0 := by
        by_contra hne
        have hP1 : (redSPin n : ℝ) ≤ (redPOf n r : ℝ) := by
          have := redPOf_mono hn (by omega : 1 ≤ r); simpa [redPOf_eq] using this
        linarith [hrb.1]
      subst hr0
      have hO : u ∈ (roundOppQ n ψ 0).map qToR := by simpa [roundCeilQ_eq] using hu
      simp only [roundOppQ_eq] at hO
      rw [List.map_append, List.mem_append] at hO
      rcases hO with hO | hO
      · simp only [anchorOppQ_eq] at hO
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
          qToR_redPtQ, redPOf_eq, Nat.cast_zero, zero_mul, Rat.cast_zero, yLoc_eq, Nat.zero_mod,
          ↓reduceIte, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] at hO
        rcases hO with rfl | rfl | rfl | rfl <;> linarith
      · rw [List.mem_map] at hO; rcases hO with ⟨q, hq, rfl⟩
        rw [List.mem_flatMap] at hq; rcases hq with ⟨k, hk, hq⟩
        rw [List.mem_range] at hk
        have hb := (gadgetOpp_pairwise_and_bounds (ψ := ψ) (r := 0) hn hk).2
          (qToR q) (List.mem_map_of_mem hq)
        rw [gadBx_eq hk] at hb
        have : (redPOf n 0 : ℝ) = 0 := by simp [redPOf_eq]
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [hb.1]
    · rw [hright_x] at hu2
      have : 0 ≤ xC3R n (ψ.length - 1) := by
        rw [xC3R_eq hn, redPOf_cast, redSPin_cast hn]; positivity
      linarith
  have hyA := yAncR_eq hn
  nlinarith

private theorem red_floor_lt_ceil_round {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {x : ℝ} (hPr_le : (redPOf n r : ℝ) ≤ x)
    (hPr_next : r + 1 < ψ.length → x < (redPOf n (r + 1) : ℝ))
    (hxR : x < (qToR (redRightPtQ n ψ.length)).1) :
    evalPL ((redFloorQ n ψ).map qToR) x < evalPL ((redCeilQ n ψ).map qToR) x := by
  set fl := (redFloorQ n ψ).map qToR
  set cl := (redCeilQ n ψ).map qToR
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hα0 := redAlpha_pos hn
  have hyA := yAncR_eq hn
  have hfl_s : fl.Pairwise (fun a b ↦ a.1 < b.1) := redFloor_sorted hn hm
  have hcl_s : cl.Pairwise (fun a b ↦ a.1 < b.1) := redCeil_sorted hn hm
  have hright_fl : qToR (redRightPtQ n ψ.length) ∈ fl := by
    apply List.mem_map_of_mem; simp [redFloorQ_eq]
  have hright_cl : qToR (redRightPtQ n ψ.length) ∈ cl := by
    apply List.mem_map_of_mem; simp [redCeilQ_eq]
  have hright_eq : qToR (redRightPtQ n ψ.length) =
      (xC3R n (ψ.length - 1) + 1000, yLoc (ψ.length - 1) (-(redH n : ℝ))) := by
    simp only [redRightPtQ_eq, qToR_eq, xC3R_val, yLoc_eq]; split_ifs <;> simp
  suffices hloc :
      yLoc r (evalPL (if r % 2 = 0 then fl else cl) x) <
      yLoc r (evalPL (if r % 2 = 0 then cl else fl) x) by
    by_cases hpar : r % 2 = 0
    · simpa [hpar, yLoc_eq] using hloc
    · simp only [hpar, ↓reduceIte, yLoc_eq] at hloc; linarith
  set mainCh := if r % 2 = 0 then fl else cl
  set oppCh := if r % 2 = 0 then cl else fl
  have hmain_s : mainCh.Pairwise (fun a b ↦ a.1 < b.1) := by
    dsimp only [mainCh]; split_ifs <;> assumption
  have hopp_s : oppCh.Pairwise (fun a b ↦ a.1 < b.1) := by
    dsimp only [oppCh]; split_ifs <;> assumption
  have hmain_of_round : ∀ p ∈ (roundMainQ n ψ r).map qToR, p ∈ mainCh := by
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
    dsimp only [mainCh]; split_ifs with hpar
    · exact mem_redFloor_of_round hr (by simpa [roundFloorQ_eq, hpar] using hq)
    · exact mem_redCeil_of_round hr (by simpa [roundCeilQ_eq, hpar] using hq)
  have hopp_of_round : ∀ p ∈ (roundOppQ n ψ r).map qToR, p ∈ oppCh := by
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
    dsimp only [oppCh]; split_ifs with hpar
    · exact mem_redCeil_of_round hr (by simpa [roundCeilQ_eq, hpar] using hq)
    · exact mem_redFloor_of_round hr (by simpa [roundFloorQ_eq, hpar] using hq)
  set pMain0 : ℝ × ℝ := ((redPOf n r : ℝ), yLoc r (yAncR n))
  set pMainEnd : ℝ × ℝ := (xC3R n r, yLoc r (-(redH n : ℝ)))
  set pOpp0 : ℝ × ℝ := ((redPOf n r : ℝ), yLoc r (30 * (n : ℝ)))
  set xv7L : ℝ := gadBx n r (n - 1) + 900 * (n : ℝ) + 2 * (redEta n : ℝ)
  set yv7L : ℝ := -(redH n : ℝ) + (redAlpha n : ℝ) + 3400 * (n : ℝ) * (n : ℝ)
  set pOppEnd : ℝ × ℝ := (xv7L, yLoc r yv7L)
  have hpMain0_in : pMain0 ∈ (roundMainQ n ψ r).map qToR := by
    have h0 : redPtQ r (redPOf n r) (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ)) ∈
        roundMainQ n ψ r := by simp [roundMainQ_eq, anchorMainQ_eq]
    convert List.mem_map_of_mem h0 using 1
    simp only [pMain0, qToR_redPtQ, yAncR_val, Rat.cast_add, Rat.cast_neg, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast]; congr 2; ring
  have hpMainEnd_in : pMainEnd ∈ (roundMainQ n ψ r).map qToR := by
    have h0 : clauseMainQ n r ∈ roundMainQ n ψ r := by simp [roundMainQ_eq]
    convert List.mem_map_of_mem h0 using 1; simp [pMainEnd, clauseMainQ_eq, qToR_redPtQ, xC3R_val]
  have hpOpp0_in : pOpp0 ∈ (roundOppQ n ψ r).map qToR := by
    have h0 : redPtQ r (redPOf n r) (30 * (n : ℚ)) ∈ roundOppQ n ψ r := by
      simp [roundOppQ_eq, anchorOppQ_eq]
    convert List.mem_map_of_mem h0 using 1; simp [pOpp0, qToR_redPtQ]
  have hpOppEnd_in : pOppEnd ∈ (roundOppQ n ψ r).map qToR := by
    have hlast : n - 1 ∈ List.range n := List.mem_range.mpr (by omega)
    have hq_in : redPtQ r
        (redPOf n r + redXOf n (n - 1 - (n - 1)) - 600 * (n : ℚ) + 900 * (n : ℚ) + 2 * redEta n)
        (-redH n + redAlpha n * ((n - (n - 1) : ℕ) : ℚ) * ((n - (n - 1) : ℕ) : ℚ) +
          3400 * (n : ℚ) * (n : ℚ)) ∈ roundOppQ n ψ r := by
      simp only [roundOppQ_eq]; rw [List.mem_append]; right
      rw [List.mem_flatMap]; refine ⟨n - 1, hlast, by simp [gadgetOppQ_eq]⟩
    convert List.mem_map_of_mem hq_in using 1
    have hsub1 : n - (n - 1) = 1 := by omega
    simp only [pOppEnd, xv7L, yv7L, gadBx_val, qToR_redPtQ, hsub1, Nat.cast_one, mul_one,
      Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  have hmain_le_yAnc : x ≤ xC3R n r → yLoc r (evalPL mainCh x) ≤ yAncR n := by
    intro hxC3
    have hM := roundMain_pairwise_and_bounds (ψ := ψ) (r := r) hn
    dsimp only at hM
    by_cases hpar : r % 2 = 0
    · simp only [yLoc_eq, hpar, ↓reduceIte]
      refine evalPL_le_of_interval hmain_s (hmain_of_round _ hpMain0_in)
        (hmain_of_round _ hpMainEnd_in) hPr_le hxC3 fun v hv hv1 hv2 ↦ ?_
      have hvr := mem_round_main_of_range hn hr hv hv1 hv2
      simpa [yLoc_eq, hpar] using (hM.2 v hvr).2.2.2
    · simp only [yLoc_eq, hpar, ↓reduceIte]; rw [neg_le]
      refine evalPL_ge_of_interval hmain_s (hmain_of_round _ hpMain0_in)
        (hmain_of_round _ hpMainEnd_in) hPr_le hxC3 fun v hv hv1 hv2 ↦ ?_
      have hvr := mem_round_main_of_range hn hr hv hv1 hv2
      have := (hM.2 v hvr).2.2.2; simp only [yLoc_eq, hpar, ↓reduceIte] at this; linarith
  by_cases hxv7 : x ≤ xv7L
  · have hO := roundOpp_pairwise_and_bounds (ψ := ψ) (r := r) hn; dsimp only at hO
    have hxC3 : x ≤ xC3R n r := by rw [xC3R_eq_gadBx_last hn]; dsimp only [xv7L] at hxv7; linarith
    have h1' := hmain_le_yAnc hxC3
    have h2' : -17000 * (n : ℝ) ^ 2 ≤ yLoc r (evalPL oppCh x) := by
      by_cases hpar : r % 2 = 0
      · simp only [yLoc_eq, hpar, ↓reduceIte]
        refine evalPL_ge_of_interval hopp_s (hopp_of_round _ hpOpp0_in)
          (hopp_of_round _ hpOppEnd_in) hPr_le hxv7 fun u hu hu1 hu2 ↦ ?_
        have hur := mem_round_opp_of_range hn hr hu hu1
          (hu2.trans (by rw [xC3R_eq_gadBx_last hn]; linarith))
        simpa [yLoc_eq, hpar] using (hO.2 u hur).2.2.1
      · simp only [yLoc_eq, hpar, ↓reduceIte]; rw [le_neg]
        refine evalPL_le_of_interval hopp_s (hopp_of_round _ hpOpp0_in)
          (hopp_of_round _ hpOppEnd_in) hPr_le hxv7 fun u hu hu1 hu2 ↦ ?_
        have hur := mem_round_opp_of_range hn hr hu hu1
          (hu2.trans (by rw [xC3R_eq_gadBx_last hn]; linarith))
        have := (hO.2 u hur).2.2.1; simp only [yLoc_eq, hpar, ↓reduceIte] at this; linarith
    nlinarith
  push Not at hxv7
  have hopp_mem_or : ∀ u ∈ oppCh, u ∈ fl ∨ u ∈ cl := by
    intro u hu; dsimp only [oppCh] at hu; split_ifs at hu
    · exact Or.inr hu
    · exact Or.inl hu
  have hmain_mem_or : ∀ v ∈ mainCh, v ∈ fl ∨ v ∈ cl := by
    intro v hv; dsimp only [mainCh] at hv; split_ifs at hv
    · exact Or.inl hv
    · exact Or.inr hv
  by_cases hr_next : r + 1 < ψ.length
  · have hxP1 : x < (redPOf n (r + 1) : ℝ) := hPr_next hr_next
    set pOppNext : ℝ × ℝ := ((redPOf n (r + 1) : ℝ), yLoc r (-yAncR n))
    have hpOppNext_in : pOppNext ∈ oppCh := by
      have h0 : redPtQ (r + 1) (redPOf n (r + 1))
          (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ)) ∈ roundMainQ n ψ (r + 1) := by
        simp [roundMainQ_eq, anchorMainQ_eq]
      have hq : qToR (redPtQ (r + 1) (redPOf n (r + 1))
          (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ))) ∈ oppCh := by
        dsimp only [oppCh]; split_ifs with hpar
        · have hodd : (r + 1) % 2 ≠ 0 := by omega
          exact mem_redCeil_of_round hr_next (by simp [roundCeilQ_eq, hodd, h0])
        · have heven : (r + 1) % 2 = 0 := by omega
          exact mem_redFloor_of_round hr_next (by simp [roundFloorQ_eq, heven, h0])
      convert hq using 1
      simp only [pOppNext, qToR_redPtQ, yLoc_succ, yLoc_neg, yAncR_val, Rat.cast_add, Rat.cast_neg,
        Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      exact Prod.ext rfl (congrArg (fun t ↦ -yLoc r t) (by ring))
    have hno_opp : ∀ u ∈ oppCh, ¬ (pOppEnd.1 < u.1 ∧ u.1 < pOppNext.1) := by
      intro u hu ⟨hu1, hu2⟩
      by_cases huC : u.1 ≤ xC3R n r
      · have hur := mem_round_opp_of_range hn hr hu (by
            have hbx := gadBx_eq (n := n) (r := r) (k := n - 1) (by omega)
            have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            dsimp only [pOppEnd, xv7L] at hu1; nlinarith) huC
        have hO := (roundOpp_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 u hur
        dsimp only [pOppEnd, xv7L] at hu1; linarith [hO.2.1]
      · push Not at huC
        exact no_vertex_in_gap_nextP hn hr_next (hopp_mem_or u hu) ⟨huC, hu2⟩
    have hxv7_lt_P1 : xv7L < (redPOf n (r + 1) : ℝ) := by
      have h1'' := redPOf_succ_sub_xC3R (r := r) hn
      have h2'' := xC3R_eq_gadBx_last (r := r) hn
      dsimp only [xv7L]; nlinarith
    have hopp_line : yLoc r (evalPL oppCh x) =
        yv7L + (-yAncR n - yv7L) * ((x - xv7L) / ((redPOf n (r + 1) : ℝ) - xv7L)) := by
      rw [evalPL_eq_line_of_no_vertex_between hopp_s (hopp_of_round _ hpOppEnd_in) hpOppNext_in
        hxv7_lt_P1 hno_opp hxv7.le hxP1.le]
      dsimp only [pOppEnd, pOppNext]
      rw [yLoc_add, yLoc_yLoc, mul_comm, yLoc_mul, yLoc_sub, yLoc_yLoc, yLoc_yLoc]; ring
    have hyv7L_ge : -16600 * (n : ℝ) ^ 2 ≤ yv7L := by dsimp only [yv7L]; nlinarith
    have hnyA_ge : yv7L ≤ -yAncR n := by
      dsimp only [yv7L]
      have hα1 : (redAlpha n : ℝ) ≤ 1 / 100 := by
        rw [redAlpha_cast, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      nlinarith
    by_cases hxC3 : x ≤ xC3R n r
    · have h1' := hmain_le_yAnc hxC3
      have ht0 : 0 ≤ (x - xv7L) / ((redPOf n (r + 1) : ℝ) - xv7L) :=
        div_nonneg (by linarith) (by linarith)
      rw [hopp_line]; nlinarith
    · push Not at hxC3
      set pMainNext : ℝ × ℝ := ((redPOf n (r + 1) : ℝ), yLoc r (-30 * (n : ℝ)))
      have hpMainNext_in : pMainNext ∈ mainCh := by
        have h0 : redPtQ (r + 1) (redPOf n (r + 1)) (30 * (n : ℚ)) ∈ roundOppQ n ψ (r + 1) := by
          simp [roundOppQ_eq, anchorOppQ_eq]
        have hq : qToR (redPtQ (r + 1) (redPOf n (r + 1)) (30 * (n : ℚ))) ∈ mainCh := by
          dsimp only [mainCh]; split_ifs with hpar
          · have hodd : (r + 1) % 2 ≠ 0 := by omega
            exact mem_redFloor_of_round hr_next (by simp [roundFloorQ_eq, hodd, h0])
          · have heven : (r + 1) % 2 = 0 := by omega
            exact mem_redCeil_of_round hr_next (by simp [roundCeilQ_eq, heven, h0])
        convert hq using 1
        simp only [pMainNext, qToR_redPtQ, yLoc_succ, Rat.cast_mul, Rat.cast_ofNat,
          Rat.cast_natCast]
        congr 1; simp only [yLoc_eq]; split_ifs <;> ring
      have hno_main : ∀ v ∈ mainCh, ¬ (pMainEnd.1 < v.1 ∧ v.1 < pMainNext.1) :=
        fun v hv h ↦ no_vertex_in_gap_nextP hn hr_next (hmain_mem_or v hv) h
      have hxC3_lt_P1 : xC3R n r < (redPOf n (r + 1) : ℝ) := by
        have := redPOf_succ_sub_xC3R (r := r) hn; nlinarith
      have hmain_line : yLoc r (evalPL mainCh x) =
          -(redH n : ℝ) + (-30 * (n : ℝ) - -(redH n : ℝ)) *
            ((x - xC3R n r) / ((redPOf n (r + 1) : ℝ) - xC3R n r)) := by
        rw [evalPL_eq_line_of_no_vertex_between hmain_s (hmain_of_round _ hpMainEnd_in)
          hpMainNext_in hxC3_lt_P1 hno_main hxC3.le hxP1.le]
        dsimp only [pMainEnd, pMainNext]
        rw [yLoc_add, yLoc_yLoc, mul_comm, yLoc_mul, yLoc_sub, yLoc_yLoc, yLoc_yLoc]; ring
      set s := (x - xC3R n r) / ((redPOf n (r + 1) : ℝ) - xC3R n r)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
      have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hopp_convex :
          yLoc r (evalPL oppCh x) =
            (1 - s) * (yv7L + (-yAncR n - yv7L) *
              ((xC3R n r - xv7L) / ((redPOf n (r + 1) : ℝ) - xv7L))) + s * (-yAncR n) := by
        rw [hopp_line]; dsimp only [s]
        have hd1 : ((redPOf n (r + 1) : ℝ) - xC3R n r) ≠ 0 := by linarith
        have hd2 : ((redPOf n (r + 1) : ℝ) - xv7L) ≠ 0 := by linarith
        field_simp [hd1, hd2]; ring
      have hmain_convex :
          yLoc r (evalPL mainCh x) = (1 - s) * (-(redH n : ℝ)) + s * (-30 * (n : ℝ)) := by
        rw [hmain_line]; dsimp only [s]; ring
      have hC3_pos : 0 ≤ (xC3R n r - xv7L) / ((redPOf n (r + 1) : ℝ) - xv7L) := by
        apply div_nonneg
        · rw [xC3R_eq_gadBx_last hn]; dsimp only [xv7L]; linarith
        · linarith
      have hleft_lt : -(redH n : ℝ) < yv7L + (-yAncR n - yv7L) *
          ((xC3R n r - xv7L) / ((redPOf n (r + 1) : ℝ) - xv7L)) := by nlinarith
      have hright_lt : -30 * (n : ℝ) < -yAncR n := by nlinarith
      rw [hmain_convex, hopp_convex]
      rcases eq_or_lt_of_le hs0 with hsz | hs_pos
      · rw [← hsz]; linarith only [hleft_lt]
      · have h1'' := mul_le_mul_of_nonneg_left hleft_lt.le (sub_nonneg.mpr hs1)
        have h2'' := mul_lt_mul_of_pos_left hright_lt hs_pos
        linarith only [h1'', h2'']
  · have hrlast : r = ψ.length - 1 := by omega
    have hright_opp : qToR (redRightPtQ n ψ.length) ∈ oppCh := by
      dsimp only [oppCh]; split_ifs <;> assumption
    have hright_main : qToR (redRightPtQ n ψ.length) ∈ mainCh := by
      dsimp only [mainCh]; split_ifs <;> assumption
    have hxR_eq : (qToR (redRightPtQ n ψ.length)).1 = xC3R n r + 1000 := by
      rw [hright_eq, ← hrlast]
    have hno_opp_last : ∀ u ∈ oppCh,
        ¬ (pOppEnd.1 < u.1 ∧ u.1 < (qToR (redRightPtQ n ψ.length)).1) := by
      intro u hu ⟨hu1, hu2⟩
      by_cases huC : u.1 ≤ xC3R n r
      · have hur := mem_round_opp_of_range hn hr hu (by
            have hbx := gadBx_eq (n := n) (r := r) (k := n - 1) (by omega)
            have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            dsimp only [pOppEnd, xv7L] at hu1; nlinarith) huC
        have hO := (roundOpp_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 u hur
        dsimp only [pOppEnd, xv7L] at hu1; linarith [hO.2.1]
      · push Not at huC; rw [hxR_eq] at hu2
        exact no_vertex_in_gap_xR hn hrlast (hopp_mem_or u hu) ⟨huC, hu2⟩
    have hxv7_lt_R : xv7L < (qToR (redRightPtQ n ψ.length)).1 := by
      rw [hxR_eq, xC3R_eq_gadBx_last hn]; dsimp only [xv7L]; linarith
    have hopp_line : yLoc r (evalPL oppCh x) =
        -(redH n : ℝ) + (yv7L - -(redH n : ℝ)) *
          ((xC3R n r + 1000 - x) / (xC3R n r + 1000 - xv7L)) := by
      rw [evalPL_eq_line_of_no_vertex_between hopp_s (hopp_of_round _ hpOppEnd_in) hright_opp
        hxv7_lt_R hno_opp_last hxv7.le hxR.le]
      rw [hright_eq, ← hrlast]; dsimp only [pOppEnd]
      rw [yLoc_add, yLoc_yLoc, mul_comm, yLoc_mul, yLoc_sub, yLoc_yLoc, yLoc_yLoc]
      have hd : xC3R n r + 1000 - xv7L ≠ 0 := by rw [← hxR_eq]; linarith
      field_simp [hd]; ring
    have hgap_y : 3400 * (n : ℝ) ^ 2 ≤ yv7L - -(redH n : ℝ) := by
      have h' : yv7L - -(redH n : ℝ) = (redAlpha n : ℝ) + 3400 * (n : ℝ) ^ 2 := by
        dsimp only [yv7L]; ring
      linarith only [h', hα0]
    have hden_pos : 0 < xC3R n r + 1000 - xv7L := by rw [← hxR_eq]; linarith
    have hden_le : xC3R n r + 1000 - xv7L ≤ 2100 * (n : ℝ) := by
      rw [xC3R_eq_gadBx_last hn]; dsimp only [xv7L]; linarith
    by_cases hxC3 : x ≤ xC3R n r
    · have h1' := hmain_le_yAnc hxC3
      have hfrac : 1000 / (2100 * (n : ℝ)) ≤ (xC3R n r + 1000 - x) / (xC3R n r + 1000 - xv7L) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith only [hden_le, hxC3, h1]
      have hmul : 1000 * (n : ℝ) ≤
          (yv7L - -(redH n : ℝ)) * ((xC3R n r + 1000 - x) / (xC3R n r + 1000 - xv7L)) := by
        have h1'' := mul_le_mul hfrac hgap_y (by positivity)
          (div_nonneg (by linarith only [hxC3]) hden_pos.le)
        have hn0 : (n : ℝ) ≠ 0 := by linarith only [h1]
        have h2'' : 1000 / (2100 * (n : ℝ)) * (3400 * (n : ℝ) ^ 2) = (34000 / 21) * (n : ℝ) := by
          field_simp [hn0]; ring
        linarith only [h1'', h2'', h1]
      rw [hopp_line]; linarith only [h1', hmul, h1, hyA]
    · push Not at hxC3
      have hno_main_last : ∀ v ∈ mainCh,
          ¬ (pMainEnd.1 < v.1 ∧ v.1 < (qToR (redRightPtQ n ψ.length)).1) := by
        intro v hv ⟨hv1, hv2⟩; rw [hxR_eq] at hv2
        exact no_vertex_in_gap_xR hn hrlast (hmain_mem_or v hv) ⟨hv1, hv2⟩
      have hmain_val : yLoc r (evalPL mainCh x) = -(redH n : ℝ) := by
        rw [evalPL_eq_line_of_no_vertex_between hmain_s (hmain_of_round _ hpMainEnd_in)
          hright_main (by rw [hxR_eq]; dsimp only [pMainEnd]; linarith) hno_main_last
          hxC3.le hxR.le]
        rw [hright_eq, ← hrlast]; dsimp only [pMainEnd]; simp [yLoc_yLoc]
      rw [hmain_val, hopp_line]
      have hpos1 : 0 < yv7L - -(redH n : ℝ) := by
        have h1sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h1]
        linarith only [hgap_y, h1sq]
      have hpos2 : 0 < (xC3R n r + 1000 - x) / (xC3R n r + 1000 - xv7L) :=
        div_pos (by rw [← hxR_eq]; linarith only [hxR]) hden_pos
      have hprod := mul_pos hpos1 hpos2
      linarith only [hprod]

private theorem red_floor_lt_ceil {n : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) :
    ∀ x : ℝ, (qToR (redLeftPtQ n)).1 < x → x < (qToR (redRightPtQ n ψ.length)).1 →
      evalPL ((redFloorQ n ψ).map qToR) x < evalPL ((redCeilQ n ψ).map qToR) x := by
  intro x hxL hxR
  by_cases hx_left : x < -(redX0 n : ℝ)
  · exact red_floor_lt_ceil_left hn hm hxL hx_left
  · push Not at hx_left
    by_cases hx_zero : x ≤ 0
    · exact red_floor_lt_ceil_start hn hm hxL hx_left hx_zero
    · push Not at hx_zero
      obtain ⟨r, hr, hPr_le, hPr_next⟩ := exists_round_of_nonneg (n := n) hm hx_zero.le
      exact red_floor_lt_ceil_round hn hm hr hPr_le hPr_next hxR

/-! ### Valid `XMonotoneChains` Realization and Vertex-List Bridge -/

/-- The reduction polygon realized as `XMonotoneChains` for `1 ≤ n` and `1 ≤ ψ.length`. -/
noncomputable def redChains (n : ℕ) (ψ : CNF ℕ) (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) :
    XMonotoneChains where
  floor := (redFloorQ n ψ).map qToR
  ceil := (redCeilQ n ψ).map qToR
  floor_two_le := by simp [redFloorQ_eq]; omega
  ceil_two_le := by simp [redCeilQ_eq]; omega
  floor_sorted := redFloor_sorted hn hm
  ceil_sorted := redCeil_sorted hn hm
  left_eq := by simp [redFloorQ_eq, redCeilQ_eq]
  right_eq := by simp [redFloorQ_eq, redCeilQ_eq]
  floor_lt_ceil := by
    intro x h1 h2
    have hhead : (((redFloorQ n ψ).map qToR).head (by simp [redFloorQ_eq])).1 =
        (qToR (redLeftPtQ n)).1 := by simp [redFloorQ_eq]
    have hlast : (((redFloorQ n ψ).map qToR).getLast (by simp [redFloorQ_eq])).1 =
        (qToR (redRightPtQ n ψ.length)).1 := by simp [redFloorQ_eq]
    rw [hhead] at h1; rw [hlast] at h2
    exact red_floor_lt_ceil hn hm x h1 h2

theorem redChains_floor (n : ℕ) (ψ : CNF ℕ) (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) :
    (redChains n ψ hn hm).floor = (redFloorQ n ψ).map qToR := by rfl

theorem redChains_ceil (n : ℕ) (ψ : CNF ℕ) (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) :
    (redChains n ψ hn hm).ceil = (redCeilQ n ψ).map qToR := by rfl

theorem redChains_xL (n : ℕ) (ψ : CNF ℕ) (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) :
    (redChains n ψ hn hm).xL = -(redX0 n : ℝ) - 1000 := by
  rw [XMonotoneChains.xL_eq, XMonotoneChains.leftPt_eq_floor_head]
  simp [redChains, redFloorQ_eq, redLeftPtQ_eq, qToR_eq]

theorem redChains_xR (n : ℕ) (ψ : CNF ℕ) (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) :
    (redChains n ψ hn hm).xR = xC3R n (ψ.length - 1) + 1000 := by
  rw [XMonotoneChains.xR_eq, XMonotoneChains.rightPt_eq_floor_getLast]
  simp [redChains, redFloorQ_eq, redRightPtQ_eq, qToR_eq, xC3R_val]

/-- Exact vertex-list equality bridging `redVertsQ` to `(redChains n ψ hn hm).vertList`. -/
theorem redChains_vertList (n : ℕ) (ψ : CNF ℕ) (hn : 1 ≤ n) (hm : 1 ≤ ψ.length) :
    (redVertsQ n ψ).map qToR = (redChains n ψ hn hm).vertList := by
  rw [XMonotoneChains.vertList_eq, redChains_floor, redChains_ceil]
  simp only [redVertsQ_eq, List.map_append, List.map_reverse, List.map_take, List.map_drop,
    List.length_drop, List.dropLast_eq_take, List.length_map]

/-! ### Global Region `y`-Bounds and Polarity-Unified Pocket Forcing -/

/-- Every point `g ∈ (redChains n ψ hn hm).region` satisfies `|g 1| ≤ H + 701 * n`. -/
theorem mem_redChains_y_bounds {n : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    {g : EuclideanSpace ℝ (Fin 2)} (hg : g ∈ (redChains n ψ hn hm).region) :
    -(redH n : ℝ) - 701 * (n : ℝ) ≤ g 1 ∧ g 1 ≤ (redH n : ℝ) + 701 * (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hgb := (redChains n ψ hn hm).mem_region_iff.mp hg
  have hfl_ge : -(redH n : ℝ) - 701 * (n : ℝ) ≤ (redChains n ψ hn hm).floorFun (g 0) := by
    have hfl_s := (redChains n ψ hn hm).floor_sorted
    have hL : (redChains n ψ hn hm).leftPt ∈ (redChains n ψ hn hm).floor := by
      rw [XMonotoneChains.leftPt_eq_floor_head]; exact List.head_mem _
    have hR : (redChains n ψ hn hm).rightPt ∈ (redChains n ψ hn hm).floor := by
      rw [XMonotoneChains.rightPt_eq_floor_getLast]; exact List.getLast_mem _
    refine evalPL_ge_of_interval hfl_s hL hR hgb.1 hgb.2.1 fun v hv _ _ ↦ ?_
    rw [redChains_floor] at hv
    rcases mem_redFloor_cases hv with rfl | ⟨k, hk, hv⟩ | ⟨r, _, hv⟩ | rfl
    · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_neg]; linarith
    · have h := (startFloor_pairwise_and_bounds hn hk).2 v hv; linarith
    · simp only [roundFloorQ_eq] at hv; split_ifs at hv with hpar
      · have h := (roundMain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 v hv
        simp only [yLoc_eq, hpar, ↓reduceIte] at h; linarith
      · have h := (roundOpp_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 v hv
        simp only [yLoc_eq, hpar, ↓reduceIte] at h; nlinarith
    · simp only [redRightPtQ_eq, qToR_eq]
      split_ifs <;> ((try simp only [Rat.cast_neg]); nlinarith only [h1, hH])
  have hcl_le : (redChains n ψ hn hm).ceilFun (g 0) ≤ (redH n : ℝ) + 701 * (n : ℝ) := by
    have hcl_s := (redChains n ψ hn hm).ceil_sorted
    have hL : (redChains n ψ hn hm).leftPt ∈ (redChains n ψ hn hm).ceil := by
      rw [XMonotoneChains.leftPt_eq_ceil_head]; exact List.head_mem _
    have hR : (redChains n ψ hn hm).rightPt ∈ (redChains n ψ hn hm).ceil := by
      rw [XMonotoneChains.rightPt_eq_ceil_getLast]; exact List.getLast_mem _
    refine evalPL_le_of_interval hcl_s hL hR hgb.1 hgb.2.1 fun u hu _ _ ↦ ?_
    rw [redChains_ceil] at hu
    rcases mem_redCeil_cases hu with rfl | ⟨k, hk, hu⟩ | ⟨r, _, hu⟩ | rfl
    · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_neg]; nlinarith
    · have h := (startCeil_pairwise_and_bounds hn hk).2 u hu; linarith
    · simp only [roundCeilQ_eq] at hu; split_ifs at hu with hpar
      · have h := (roundOpp_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 u hu
        simp only [yLoc_eq, hpar, ↓reduceIte] at h; nlinarith
      · have h := (roundMain_pairwise_and_bounds (ψ := ψ) (r := r) hn).2 u hu
        simp only [yLoc_eq, hpar, ↓reduceIte] at h; linarith
    · simp only [redRightPtQ_eq, qToR_eq]
      split_ifs <;> ((try simp only [Rat.cast_neg]); nlinarith only [h1, hH])
  exact ⟨hfl_ge.trans hgb.2.2.1, hgb.2.2.2.trans hcl_le⟩

/-- Polarity-unified main-chain pocket forcing lemma for round `r`. -/
theorem halfSees_main_pocket_imp {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {g : EuclideanSpace ℝ (Fin 2)} {x₀ y₀ s η : ℝ} (hη : 0 < η)
    (hv : (x₀, yLoc r y₀) ∈ (roundMainQ n ψ r).map qToR)
    (hsees : HalfSees (redChains n ψ hn hm).toSimplePolygon g
      (mkPlane (x₀ + η) (yLoc r (y₀ - s * η)))) :
    g 0 ≤ x₀ + η ∧ (g 0 < x₀ → y₀ + s * (x₀ - g 0) ≤ yLoc r (g 1)) := by
  rw [List.mem_map] at hv; rcases hv with ⟨q, hq, hqe⟩
  by_cases hpar : r % 2 = 0
  · have hmem : (x₀, y₀) ∈ (redChains n ψ hn hm).floor := by
      have h1 := mem_redFloor_of_round hr (by simpa [roundFloorQ_eq, hpar] using hq)
      simpa [redChains_floor, hqe, yLoc_eq, hpar] using h1
    have hs' : HalfSees (redChains n ψ hn hm).toSimplePolygon g
        (mkPlane (x₀ + η) (y₀ - s * η)) := by simpa [yLoc_eq, hpar] using hsees
    simpa [yLoc_eq, hpar] using halfSees_floor_pocket_imp (redChains n ψ hn hm) hη hmem hs'
  · have hmem : (x₀, -y₀) ∈ (redChains n ψ hn hm).ceil := by
      have h1 := mem_redCeil_of_round hr (by simpa [roundCeilQ_eq, hpar] using hq)
      simpa [redChains_ceil, hqe, yLoc_eq, hpar] using h1
    have hs' : HalfSees (redChains n ψ hn hm).toSimplePolygon g
        (mkPlane (x₀ + η) (-y₀ + s * η)) := by
      convert hsees using 2; simp only [yLoc_eq, hpar, ↓reduceIte]; ring
    have hres := halfSees_ceil_pocket_imp (redChains n ψ hn hm) hη hmem hs'
    refine ⟨hres.1, fun hlt ↦ ?_⟩
    have := hres.2 hlt; simp only [yLoc_eq, hpar, ↓reduceIte]; linarith

/-- Polarity-unified opposite-chain pocket forcing lemma for round `r`. -/
theorem halfSees_opp_pocket_imp {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {g : EuclideanSpace ℝ (Fin 2)} {x₀ y₀ s η : ℝ} (hη : 0 < η)
    (hu : (x₀, yLoc r y₀) ∈ (roundOppQ n ψ r).map qToR)
    (hsees : HalfSees (redChains n ψ hn hm).toSimplePolygon g
      (mkPlane (x₀ + η) (yLoc r (y₀ + s * η)))) :
    g 0 ≤ x₀ + η ∧ (g 0 < x₀ → yLoc r (g 1) ≤ y₀ - s * (x₀ - g 0)) := by
  rw [List.mem_map] at hu; rcases hu with ⟨q, hq, hqe⟩
  by_cases hpar : r % 2 = 0
  · have hmem : (x₀, y₀) ∈ (redChains n ψ hn hm).ceil := by
      have h1 := mem_redCeil_of_round hr (by simpa [roundCeilQ_eq, hpar] using hq)
      simpa [redChains_ceil, hqe, yLoc_eq, hpar] using h1
    have hs' : HalfSees (redChains n ψ hn hm).toSimplePolygon g
        (mkPlane (x₀ + η) (y₀ + s * η)) := by simpa [yLoc_eq, hpar] using hsees
    simpa [yLoc_eq, hpar] using halfSees_ceil_pocket_imp (redChains n ψ hn hm) hη hmem hs'
  · have hmem : (x₀, -y₀) ∈ (redChains n ψ hn hm).floor := by
      have h1 := mem_redFloor_of_round hr (by simpa [roundFloorQ_eq, hpar] using hq)
      simpa [redChains_floor, hqe, yLoc_eq, hpar] using h1
    have hs' : HalfSees (redChains n ψ hn hm).toSimplePolygon g
        (mkPlane (x₀ + η) (-y₀ - s * η)) := by
      convert hsees using 2; simp only [yLoc_eq, hpar, ↓reduceIte]; ring
    have hres := halfSees_floor_pocket_imp (redChains n ψ hn hm) hη hmem hs'
    refine ⟨hres.1, fun hlt ↦ ?_⟩
    have := hres.2 hlt; simp only [yLoc_eq, hpar, ↓reduceIte]; linarith

/-- Polarity-unified main-chain blocker lemma for round `r`. -/
theorem halfSees_main_blocker {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {g q : EuclideanSpace ℝ (Fin 2)} {vx vy : ℝ}
    (hv : (vx, yLoc r vy) ∈ (roundMainQ n ψ r).map qToR)
    (hsees : HalfSees (redChains n ψ hn hm).toSimplePolygon g q)
    (hgv : g 0 < vx) (hvq : vx < q 0) :
    vy ≤ yLoc r (g 1) + (yLoc r (q 1) - yLoc r (g 1)) * ((vx - g 0) / (q 0 - g 0)) := by
  have hreg := (redChains n ψ hn hm).polygonRegion_toSimplePolygon
  have hg_reg : g ∈ (redChains n ψ hn hm).region := hreg ▸ ((halfSees_iff _ _ _).mp hsees).1
  have hq_reg : q ∈ (redChains n ψ hn hm).region := hreg ▸ ((halfSees_iff _ _ _).mp hsees).2.1
  have hverts :=
    (halfSees_iff_vertices (redChains n ψ hn hm) hg_reg hq_reg (hgv.trans hvq)).mp hsees
  rw [List.mem_map] at hv; rcases hv with ⟨p, hp, hpe⟩
  by_cases hpar : r % 2 = 0
  · have hmem : (vx, vy) ∈ (redChains n ψ hn hm).floor := by
      have h1 := mem_redFloor_of_round hr (by simpa [roundFloorQ_eq, hpar] using hp)
      simpa [redChains_floor, hpe, yLoc_eq, hpar] using h1
    simpa [lineHeight_eq, yLoc_eq, hpar] using hverts.1 (vx, vy) hmem hgv hvq
  · have hmem : (vx, -vy) ∈ (redChains n ψ hn hm).ceil := by
      have h1 := mem_redCeil_of_round hr (by simpa [roundCeilQ_eq, hpar] using hp)
      simpa [redChains_ceil, hpe, yLoc_eq, hpar] using h1
    have hblk := hverts.2 (vx, -vy) hmem hgv hvq
    simp only [lineHeight_eq, yLoc_eq, hpar, ↓reduceIte] at hblk ⊢; linarith

/-- Polarity-unified opposite-chain blocker lemma for round `r`. -/
theorem halfSees_opp_blocker {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr : r < ψ.length) {g q : EuclideanSpace ℝ (Fin 2)} {ux uy : ℝ}
    (hu : (ux, yLoc r uy) ∈ (roundOppQ n ψ r).map qToR)
    (hsees : HalfSees (redChains n ψ hn hm).toSimplePolygon g q)
    (hgu : g 0 < ux) (huq : ux < q 0) :
    yLoc r (g 1) + (yLoc r (q 1) - yLoc r (g 1)) * ((ux - g 0) / (q 0 - g 0)) ≤ uy := by
  have hreg := (redChains n ψ hn hm).polygonRegion_toSimplePolygon
  have hg_reg : g ∈ (redChains n ψ hn hm).region := hreg ▸ ((halfSees_iff _ _ _).mp hsees).1
  have hq_reg : q ∈ (redChains n ψ hn hm).region := hreg ▸ ((halfSees_iff _ _ _).mp hsees).2.1
  have hverts :=
    (halfSees_iff_vertices (redChains n ψ hn hm) hg_reg hq_reg (hgu.trans huq)).mp hsees
  rw [List.mem_map] at hu; rcases hu with ⟨p, hp, hpe⟩
  by_cases hpar : r % 2 = 0
  · have hmem : (ux, uy) ∈ (redChains n ψ hn hm).ceil := by
      have h1 := mem_redCeil_of_round hr (by simpa [roundCeilQ_eq, hpar] using hp)
      simpa [redChains_ceil, hpe, yLoc_eq, hpar] using h1
    simpa [lineHeight_eq, yLoc_eq, hpar] using hverts.2 (ux, uy) hmem hgu huq
  · have hmem : (ux, -uy) ∈ (redChains n ψ hn hm).floor := by
      have h1 := mem_redFloor_of_round hr (by simpa [roundFloorQ_eq, hpar] using hp)
      simpa [redChains_floor, hpe, yLoc_eq, hpar] using h1
    have hblk := hverts.1 (ux, -uy) hmem hgu huq
    simp only [lineHeight_eq, yLoc_eq, hpar, ↓reduceIte] at hblk ⊢; linarith

end Papers.arxiv_2204_13143

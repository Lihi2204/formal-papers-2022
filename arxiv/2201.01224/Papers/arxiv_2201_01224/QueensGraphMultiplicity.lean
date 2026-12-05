module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos M. Cardoso, Inês Serôdio Costa,
   Rui Duarte, "Sharp bounds on the least eigenvalue of a graph determined from edge clique
   partitions", arXiv:2201.01224, https://arxiv.org/abs/2201.01224, DOI:
   https://doi.org/10.1007/s10801-023-01247-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01224.QueensGraphECP

/-!
# Multiplicity `(n - 3)^2` of the Least Eigenvalue `-4` of the `n`-Queens' Graph

Section 4.2 Theorem 4.3, `\eqref{ev_components}`, Table 2, and the `6n - 2` linear-system corank
discussion
(`main.tex:409-531`) of `arXiv:2201.01224`: for `4 ≤ n`, the `-4`-eigenspace of
`queenGraph (squareBoard n)` (and `queenGraphFin n`) has dimension and algebraic multiplicity
`(n - 3)^2` with explicit shifted-`X₄` basis `queensEigenvecFamily n`, and the `6n - 2`
line-sum and corner system `queensLineSystemMap n` (codomain dimension
`finrank_queensLineSystem_codomain`) has rank `6n - 9` (`n^2 - (6n - 9) = (n - 3)^2`,
standard Lean axioms). Includes the corrected `x_{(n-1,n-1)}` identity
`boardExtend_sub_one_sub_one_eq` together with disproof witnesses
`queensX4_sub_one_sub_one_ne_sum_from_two` (`main.tex:522` omits `i = 1`) and
`queensLineSystem_equation_count` (`main.tex:410` omits `- 2` from `6n - 2`).
-/

public section

namespace Papers.arxiv_2201_01224

open Finset SimpleGraph Combinatorics.Chessboard

/-! ### 1. Shifted `-4`-Eigenvector Family `F_n` and Table 2 Check -/

/-- Shifted copy of `queensX4` on `{a..a+3} × {b..b+3}` (`\eqref{ev_components}`). -/
def queensEigenvec (n : ℕ) (a b : ℤ) (v : squareBoard n) : ℝ :=
  boardExtend 4 queensX4 (v.1.1 - a + 1, v.1.2 - b + 1)

theorem queensEigenvec_def (n : ℕ) (a b : ℤ) :
    queensEigenvec n a b =
      fun v ↦ boardExtend 4 queensX4 (v.1.1 - a + 1, v.1.2 - b + 1) := by rfl

@[simp] theorem queensEigenvec_apply (n : ℕ) (a b : ℤ) (v : squareBoard n) :
    queensEigenvec n a b v = boardExtend 4 queensX4 (v.1.1 - a + 1, v.1.2 - b + 1) := by rfl

theorem queensEigenvec_eq_zero_of_notMem {n : ℕ} {a b : ℤ} {v : squareBoard n}
    (hv : (v.1.1 - a + 1, v.1.2 - b + 1) ∉ squareBoard 4) : queensEigenvec n a b v = 0 := by
  rw [queensEigenvec_apply]; exact boardExtend_eq_zero_of_notMem queensX4 hv

theorem queensEigenvec_eq_zero_of_notMem_block {n : ℕ} {a b : ℤ} {v : squareBoard n}
    (hv : ¬ (a ≤ v.1.1 ∧ v.1.1 ≤ a + 3 ∧ b ≤ v.1.2 ∧ v.1.2 ≤ b + 3)) :
    queensEigenvec n a b v = 0 :=
  queensEigenvec_eq_zero_of_notMem fun h ↦
    hv (by rw [mem_squareBoard_iff] at h; dsimp at h; omega)

private lemma boardExtend_queensX4_eval (i j : ℤ) :
    boardExtend 4 queensX4 (i, j) =
      if (i, j) = (1, 2) ∨ (i, j) = (2, 4) ∨ (i, j) = (3, 1) ∨ (i, j) = (4, 3) then 1
      else if (i, j) = (1, 3) ∨ (i, j) = (2, 1) ∨ (i, j) = (3, 4) ∨ (i, j) = (4, 2) then -1
      else 0 := by
  rw [boardExtend_def]
  by_cases h1 : 1 ≤ (i, j).1 ∧ (i, j).1 ≤ (4 : ℕ) ∧ 1 ≤ (i, j).2 ∧ (i, j).2 ≤ (4 : ℕ)
  · rw [dite_eq_left_of_eq_true (eq_true h1), queensX4_apply]
  · rw [dite_eq_right_of_eq_false (eq_false h1)]; split_ifs with h2 h3
    · exfalso; apply h1; rcases h2 with h | h | h | h <;> rw [Prod.ext_iff] at h <;> omega
    · exfalso; apply h1; rcases h3 with h | h | h | h <;> rw [Prod.ext_iff] at h <;> omega
    · rfl

private lemma boardExtend_queensX4_corner :
    boardExtend 4 queensX4 (1, 1) = 0 ∧ boardExtend 4 queensX4 (1, 4) = 0 ∧
      boardExtend 4 queensX4 (4, 1) = 0 ∧ boardExtend 4 queensX4 (4, 4) = 0 := by
  simp [boardExtend_queensX4_eval]

private lemma queensX4_ext_eq_zero_of_outer {i j : ℤ} (hi : i ≤ 1 ∨ 4 ≤ i)
    (hj : j ≤ 1 ∨ 4 ≤ j) : boardExtend 4 queensX4 (i, j) = 0 := by
  by_cases hmem : (i, j) ∈ squareBoard 4
  · rw [mem_squareBoard_iff] at hmem; dsimp at hmem
    rcases (by omega : i = 1 ∨ i = 4) with rfl | rfl <;>
      rcases (by omega : j = 1 ∨ j = 4) with rfl | rfl
    exacts [boardExtend_queensX4_corner.1, boardExtend_queensX4_corner.2.1,
      boardExtend_queensX4_corner.2.2.1, boardExtend_queensX4_corner.2.2.2]
  · exact boardExtend_eq_zero_of_notMem queensX4 hmem

private lemma boardExtend_queensEigenvec {n : ℕ} {a b : ℤ} (ha1 : 1 ≤ a) (ha2 : a + 3 ≤ n)
    (hb1 : 1 ≤ b) (hb2 : b + 3 ≤ n) (z : ℤ × ℤ) :
    boardExtend n (queensEigenvec n a b) z = boardExtend 4 queensX4 (z.1 - a + 1, z.2 - b + 1) := by
  rw [boardExtend_def]; split_ifs with h
  · exact queensEigenvec_apply n a b ⟨z, mem_squareBoard_iff.mpr h⟩
  · symm; exact boardExtend_eq_zero_of_notMem queensX4 fun h4 ↦
      h (by rw [mem_squareBoard_iff] at h4; dsimp at h4; omega)

private lemma sum_Icc_shift_sub_one {n : ℕ} {c : ℤ} (hc1 : 1 ≤ c) (hc2 : c + 3 ≤ (n : ℤ))
    (f : ℤ → ℝ) (hf : ∀ t : ℤ, t ∉ Finset.Icc (1 : ℤ) 4 → f t = 0) :
    ∑ i ∈ Finset.Icc (1 : ℤ) n, f (i - c + 1) = ∑ t ∈ Finset.Icc (1 : ℤ) 4, f t := by
  have hsub : Finset.Icc c (c + 3) ⊆ Finset.Icc (1 : ℤ) n := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi ⊢; omega
  rw [← Finset.sum_subset hsub (fun i _ hni ↦ hf _ (by rw [Finset.mem_Icc] at hni ⊢; omega))]
  exact Finset.sum_bij (fun i _ ↦ i - c + 1)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega) (fun _ _ _ _ h ↦ by omega)
    (fun t ht ↦ ⟨t + c - 1, by rw [Finset.mem_Icc] at ht ⊢; omega, by omega⟩) (fun _ _ ↦ rfl)

private lemma boardExtend_queensX4_eq_zero_of_notMem_rowcol {i j : ℤ}
    (h : i ∉ Finset.Icc (1 : ℤ) 4 ∨ j ∉ Finset.Icc (1 : ℤ) 4) :
    boardExtend 4 queensX4 (i, j) = 0 :=
  boardExtend_eq_zero_of_notMem queensX4 fun hm ↦ by
    rw [mem_squareBoard_iff] at hm; simp only [Finset.mem_Icc] at h; dsimp at hm; omega

private lemma sum_boardExtend_queensX4_antidiag {d : ℤ} :
    ∑ t ∈ Finset.Icc (1 : ℤ) 4, boardExtend 4 queensX4 (t, d - t) = 0 := by
  by_cases hd : d ∈ Finset.Icc (3 : ℤ) 7
  · rw [Finset.mem_Icc] at hd
    have h := ((mem_eigenspace_neg_four_queenGraph_iff (n := 4) (by omega) queensX4).mp
      queensX4_mem_eigenspace).2.1 (d - 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [sum_queensAntidiagFinset_eq_sum_Icc, sub_add_cancel] at h; exact h
  · rw [Finset.mem_Icc] at hd
    refine Finset.sum_eq_zero fun t ht ↦ ?_; rw [Finset.mem_Icc] at ht
    by_cases hmem : (t, d - t) ∈ squareBoard 4
    · rw [mem_squareBoard_iff] at hmem; dsimp at hmem
      rcases (by omega : (t = 1 ∧ d = 2) ∨ (t = 4 ∧ d = 8)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [boardExtend_queensX4_corner.1, boardExtend_queensX4_corner.2.2.2]
    · exact boardExtend_eq_zero_of_notMem queensX4 hmem

private lemma sum_boardExtend_queensX4_diag {c : ℤ} :
    ∑ t ∈ Finset.Icc (1 : ℤ) 4, boardExtend 4 queensX4 (t, t - c) = 0 := by
  by_cases hc : c ∈ Finset.Icc (-2 : ℤ) 2
  · rw [Finset.mem_Icc] at hc
    have h := ((mem_eigenspace_neg_four_queenGraph_iff (n := 4) (by omega) queensX4).mp
      queensX4_mem_eigenspace).2.2.1 (c + 3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [sum_queensDiagFinset_eq_sum_Icc, show c + 3 + 1 - ((4 : ℕ) : ℤ) = c by ring] at h; exact h
  · rw [Finset.mem_Icc] at hc
    refine Finset.sum_eq_zero fun t ht ↦ ?_; rw [Finset.mem_Icc] at ht
    by_cases hmem : (t, t - c) ∈ squareBoard 4
    · rw [mem_squareBoard_iff] at hmem; dsimp at hmem
      rcases (by omega : (t = 1 ∧ c = -3) ∨ (t = 4 ∧ c = 3)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [boardExtend_queensX4_corner.2.1, boardExtend_queensX4_corner.2.2.1]
    · exact boardExtend_eq_zero_of_notMem queensX4 hmem

/-- Every shifted vector `queensEigenvec n a b` with `1 ≤ a, b ≤ n - 3` lies in the
`-4`-eigenspace of `queenGraph (squareBoard n)` (`4 ≤ n`). -/
theorem queensEigenvec_mem_eigenspace {n : ℕ} (hn : 4 ≤ n) {a b : ℤ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ (n : ℤ) - 3) (hb1 : 1 ≤ b) (hb2 : b ≤ (n : ℤ) - 3) :
    queensEigenvec n a b ∈ (queenGraph (squareBoard n)).eigenspace (-4) := by
  rw [mem_eigenspace_neg_four_queenGraph_iff (by omega)]
  have hX4 := (mem_eigenspace_neg_four_queenGraph_iff (n := 4) (by omega) queensX4).mp
    queensX4_mem_eigenspace
  have hext := boardExtend_queensEigenvec (n := n) ha1 (by omega) hb1 (by omega)
  refine ⟨fun k _ ↦ ⟨?_, ?_⟩, fun k _ ↦ ?_, fun k _ ↦ ?_, ?_⟩
  · rw [sum_queensColFinset_eq_sum_Icc]; simp_rw [hext]
    rw [sum_Icc_shift_sub_one hb1 (by omega) (fun t ↦ boardExtend 4 queensX4 (k - a + 1, t))
      (fun _ ht ↦ boardExtend_queensX4_eq_zero_of_notMem_rowcol (.inr ht))]
    by_cases hk : k - a + 1 ∈ Finset.Icc (1 : ℤ) 4
    · have hc := (hX4.1 (k - a + 1) hk).1; rwa [sum_queensColFinset_eq_sum_Icc] at hc
    · exact Finset.sum_eq_zero fun _ _ ↦ boardExtend_queensX4_eq_zero_of_notMem_rowcol (.inl hk)
  · rw [sum_queensRowFinset_eq_sum_Icc]; simp_rw [hext]
    rw [sum_Icc_shift_sub_one ha1 (by omega) (fun t ↦ boardExtend 4 queensX4 (t, k - b + 1))
      (fun _ ht ↦ boardExtend_queensX4_eq_zero_of_notMem_rowcol (.inl ht))]
    by_cases hk : k - b + 1 ∈ Finset.Icc (1 : ℤ) 4
    · have hr := (hX4.1 (k - b + 1) hk).2; rwa [sum_queensRowFinset_eq_sum_Icc] at hr
    · exact Finset.sum_eq_zero fun _ _ ↦ boardExtend_queensX4_eq_zero_of_notMem_rowcol (.inr hk)
  · rw [sum_queensAntidiagFinset_eq_sum_Icc]; simp_rw [hext]
    simp_rw [show ∀ i : ℤ, k + 2 - i - b + 1 = (k + 4 - a - b) - (i - a + 1) by intro; ring]
    rw [sum_Icc_shift_sub_one ha1 (by omega)
      (fun t ↦ boardExtend 4 queensX4 (t, (k + 4 - a - b) - t))
      (fun _ ht ↦ boardExtend_queensX4_eq_zero_of_notMem_rowcol (.inl ht))]
    exact sum_boardExtend_queensX4_antidiag
  · rw [sum_queensDiagFinset_eq_sum_Icc]; simp_rw [hext]
    simp_rw [show ∀ i : ℤ, i - (k + 1 - n) - b + 1 =
      (i - a + 1) - (k + 1 - n + b - a) by intro; ring]
    rw [sum_Icc_shift_sub_one ha1 (by omega)
      (fun t ↦ boardExtend 4 queensX4 (t, t - (k + 1 - n + b - a)))
      (fun _ ht ↦ boardExtend_queensX4_eq_zero_of_notMem_rowcol (.inl ht))]
    exact sum_boardExtend_queensX4_diag
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [queensEigenvec_apply] <;>
      exact queensX4_ext_eq_zero_of_outer (by omega) (by omega)

/-- The `(n - 3)^2`-element family `F_n` of shifted `-4`-eigenvectors indexed by
`Fin (n - 3) × Fin (n - 3)`. -/
def queensEigenvecFamily (n : ℕ) : Fin (n - 3) × Fin (n - 3) → squareBoard n → ℝ :=
  fun p ↦ queensEigenvec n (p.1 + 1) (p.2 + 1)

theorem queensEigenvecFamily_def (n : ℕ) :
    queensEigenvecFamily n = fun p ↦ queensEigenvec n (p.1 + 1) (p.2 + 1) := by rfl

@[simp] theorem queensEigenvecFamily_apply (n : ℕ) (p : Fin (n - 3) × Fin (n - 3))
    (v : squareBoard n) :
    queensEigenvecFamily n p v = queensEigenvec n (p.1 + 1) (p.2 + 1) v := by rfl

theorem queensEigenvecFamily_mem_eigenspace {n : ℕ} (hn : 4 ≤ n)
    (p : Fin (n - 3) × Fin (n - 3)) :
    queensEigenvecFamily n p ∈ (queenGraph (squareBoard n)).eigenspace (-4) := by
  rw [queensEigenvecFamily_def]
  exact queensEigenvec_mem_eigenspace hn
    (by omega) (by have := p.1.isLt; omega) (by omega) (by have := p.2.isLt; omega)

/-- The family `F_n` packaged inside `(queenGraph (squareBoard n)).eigenspace (-4)` (`4 ≤ n`). -/
def queensEigenvecSubFamily (n : ℕ) (hn : 4 ≤ n) :
    Fin (n - 3) × Fin (n - 3) → (queenGraph (squareBoard n)).eigenspace (-4) :=
  fun p ↦ ⟨queensEigenvecFamily n p, queensEigenvecFamily_mem_eigenspace hn p⟩

theorem queensEigenvecSubFamily_def (n : ℕ) (hn : 4 ≤ n) :
    queensEigenvecSubFamily n hn =
      fun p ↦ ⟨queensEigenvecFamily n p, queensEigenvecFamily_mem_eigenspace hn p⟩ := by rfl

@[simp] theorem queensEigenvecSubFamily_apply (n : ℕ) (hn : 4 ≤ n)
    (p : Fin (n - 3) × Fin (n - 3)) :
    (queensEigenvecSubFamily n hn p : squareBoard n → ℝ) = queensEigenvecFamily n p := by rfl

/-- For `n = 4`, the single vector in `queensEigenvecFamily 4` coincides with Table 1 (`X₄`). -/
theorem queensEigenvecFamily_four : queensEigenvecFamily 4 (0, 0) = queensX4 := by
  ext v; simp [queensEigenvecFamily_apply, queensEigenvec_apply]

/-- Explicit Table 2 verification for `n = 5`: the four vectors
`queensEigenvecFamily 5` match Table 2 coordinatewise and belong to the `-4`-eigenspace. -/
theorem queensEigenvecFamily_five_table (v : squareBoard 5) :
    (∀ p : Fin 2 × Fin 2,
      queensEigenvecFamily 5 p ∈ (queenGraph (squareBoard 5)).eigenspace (-4)) ∧
    (queensEigenvecFamily 5 (0, 0) v =
      if v.1 = (1, 2) ∨ v.1 = (2, 4) ∨ v.1 = (3, 1) ∨ v.1 = (4, 3) then 1
      else if v.1 = (1, 3) ∨ v.1 = (2, 1) ∨ v.1 = (3, 4) ∨ v.1 = (4, 2) then -1 else 0) ∧
    (queensEigenvecFamily 5 (0, 1) v =
      if v.1 = (1, 3) ∨ v.1 = (2, 5) ∨ v.1 = (3, 2) ∨ v.1 = (4, 4) then 1
      else if v.1 = (1, 4) ∨ v.1 = (2, 2) ∨ v.1 = (3, 5) ∨ v.1 = (4, 3) then -1 else 0) ∧
    (queensEigenvecFamily 5 (1, 0) v =
      if v.1 = (2, 2) ∨ v.1 = (3, 4) ∨ v.1 = (4, 1) ∨ v.1 = (5, 3) then 1
      else if v.1 = (2, 3) ∨ v.1 = (3, 1) ∨ v.1 = (4, 4) ∨ v.1 = (5, 2) then -1 else 0) ∧
    (queensEigenvecFamily 5 (1, 1) v =
      if v.1 = (2, 3) ∨ v.1 = (3, 5) ∨ v.1 = (4, 2) ∨ v.1 = (5, 4) then 1
      else if v.1 = (2, 4) ∨ v.1 = (3, 2) ∨ v.1 = (4, 5) ∨ v.1 = (5, 3) then -1 else 0) := by
  refine ⟨fun p ↦ queensEigenvecFamily_mem_eigenspace (n := 5) (by decide) p, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [queensEigenvecFamily_apply, queensEigenvec_apply, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, Nat.one_mod, Nat.cast_zero, Nat.cast_one, boardExtend_queensX4_eval]
    rcases v with ⟨⟨i, j⟩, hv⟩; simp only [Prod.mk.injEq]
    have hlt := mem_squareBoard_iff.mp hv
    have hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-! ### 2. Linear Independence of `F_n` (`main.tex:488-500`) -/

/-- For `4 ≤ n`, the family `queensEigenvecFamily n` is linearly independent over `ℝ`. -/
theorem linearIndependent_queensEigenvecFamily (n : ℕ) (hn : 4 ≤ n) :
    LinearIndependent ℝ (queensEigenvecFamily n) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne; push Not at hne
  let S : Finset (Fin (n - 3) × Fin (n - 3)) := Finset.univ.filter fun p ↦ c p ≠ 0
  have hS : S.Nonempty := let ⟨p, hp⟩ := hne; ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  obtain ⟨p₀, hp₀S, hp₀min⟩ := S.exists_min_image (fun p ↦ (n - 3) * p.1.1 + p.2.1) hS
  have hp₀ne : c p₀ ≠ 0 := (Finset.mem_filter.mp hp₀S).2
  let v₀ : squareBoard n := ⟨((p₀.1 : ℤ) + 1, (p₀.2 : ℤ) + 2), by
    have h1 := p₀.1.isLt; have h2 := p₀.2.isLt; rw [mem_squareBoard_iff]; omega⟩
  have hsum : (∑ p : Fin (n - 3) × Fin (n - 3), c p * queensEigenvecFamily n p v₀) = 0 := by
    simpa [Finset.sum_apply, smul_eq_mul] using congrFun hc v₀
  have hsingle : ∀ p : Fin (n - 3) × Fin (n - 3), p ≠ p₀ →
      c p * queensEigenvecFamily n p v₀ = 0 := by
    intro p hpp₀
    by_cases hcp : c p = 0
    · rw [hcp, zero_mul]
    · have hlex := hp₀min p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hcp⟩)
      have hp1 := p.1.isLt; have hp2 := p.2.isLt
      have h01 := p₀.1.isLt; have h02 := p₀.2.isLt
      have hcoord : (p₀.1 : ℕ) < p.1 ∨ ((p.1 : ℕ) = p₀.1 ∧ (p₀.2 : ℕ) < p.2) := by
        by_contra hnot
        rcases eq_or_lt_of_le (by omega : (p.1 : ℕ) ≤ p₀.1) with heq | _
        · rcases eq_or_lt_of_le (by omega : (p.2 : ℕ) ≤ p₀.2) with heq2 | _
          · exact hpp₀ (Prod.ext (Fin.ext heq) (Fin.ext heq2))
          · rw [heq] at hlex; omega
        · nlinarith
      have hq : queensEigenvecFamily n p v₀ = 0 := by
        rw [queensEigenvecFamily_apply, queensEigenvec_apply]
        rcases hcoord with _ | ⟨_, _⟩
        · exact boardExtend_eq_zero_of_notMem queensX4 fun h ↦ by
            rw [mem_squareBoard_iff] at h; dsimp [v₀] at h; omega
        · by_cases hb1 : (p.2 : ℕ) = (p₀.2 : ℕ) + 1
          · rw [show (((v₀.1.1 - ((p.1 : ℤ) + 1) + 1), (v₀.1.2 - ((p.2 : ℤ) + 1) + 1)) : ℤ × ℤ) =
                (1, 1) by ext <;> dsimp [v₀] <;> omega]
            exact boardExtend_queensX4_corner.1
          · exact boardExtend_eq_zero_of_notMem queensX4 fun h ↦ by
              rw [mem_squareBoard_iff] at h; dsimp [v₀] at h; omega
      rw [hq, mul_zero]
  have hp₀val : queensEigenvecFamily n p₀ v₀ = 1 := by
    rw [queensEigenvecFamily_apply, queensEigenvec_apply,
      show (((v₀.1.1 - ((p₀.1 : ℤ) + 1) + 1), (v₀.1.2 - ((p₀.2 : ℤ) + 1) + 1)) : ℤ × ℤ) =
        (1, 2) by ext <;> dsimp [v₀] <;> omega, boardExtend_queensX4_eval]
    norm_num
  rw [Finset.sum_eq_single p₀ (fun p _ hne ↦ hsingle p hne)
    (fun habs ↦ absurd (Finset.mem_univ p₀) habs), hp₀val, mul_one] at hsum
  exact hp₀ne hsum

/-- For `4 ≤ n`, `queensEigenvecSubFamily n hn` is linearly independent inside
`(queenGraph (squareBoard n)).eigenspace (-4)`. -/
theorem linearIndependent_queensEigenvecSubFamily (n : ℕ) (hn : 4 ≤ n) :
    LinearIndependent ℝ (queensEigenvecSubFamily n hn) :=
  (linearIndependent_queensEigenvecFamily n hn).of_comp
    ((queenGraph (squareBoard n)).eigenspace (-4)).subtype

/-! ### 3. Full Coordinate Determination and Kernel Triviality (`main.tex:502-530`) -/

/-- Linear restriction of a `-4`-eigenvector on `squareBoard n` to its `(n - 3)^2` interior
entries `((i + 1, j + 2))` (`1 ≤ i ≤ n - 3`, `2 ≤ j ≤ n - 2`). -/
def queensInteriorRestrict (n : ℕ) (hn : 4 ≤ n) :
    (queenGraph (squareBoard n)).eigenspace (-4) →ₗ[ℝ]
      (Fin (n - 3) × Fin (n - 3) → ℝ) where
  toFun X p := X.1 ⟨((p.1 : ℤ) + 1, (p.2 : ℤ) + 2),
    mem_squareBoard_iff.mpr (by have := p.1.isLt; have := p.2.isLt; omega)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem queensInteriorRestrict_def (n : ℕ) (hn : 4 ≤ n) :
    (queensInteriorRestrict n hn : _ → _) = fun X p ↦ X.1 ⟨((p.1 : ℤ) + 1, (p.2 : ℤ) + 2),
      mem_squareBoard_iff.mpr (by have := p.1.isLt; have := p.2.isLt; omega)⟩ := by rfl

@[simp] theorem queensInteriorRestrict_apply (n : ℕ) (hn : 4 ≤ n)
    (X : (queenGraph (squareBoard n)).eigenspace (-4)) (p : Fin (n - 3) × Fin (n - 3)) :
    queensInteriorRestrict n hn X p = X.1 ⟨((p.1 : ℤ) + 1, (p.2 : ℤ) + 2),
      mem_squareBoard_iff.mpr (by have := p.1.isLt; have := p.2.isLt; omega)⟩ := by rfl

private lemma sum_Icc_left {a b : ℤ} (h : a ≤ b) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_Icc.mpr ⟨le_rfl, h⟩)]
  refine congrArg (f a + ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

private lemma sum_Icc_right {a b : ℤ} (h : a ≤ b) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc a b, f k = (∑ k ∈ Finset.Icc a (b - 1), f k) + f b := by
  rw [← Finset.sum_erase_add _ f (Finset.mem_Icc.mpr ⟨h, le_rfl⟩)]
  refine congrArg (· + f b) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

private lemma eigenspace_col_sum {n : ℕ} (hn : 3 ≤ n) {X : squareBoard n → ℝ}
    (hX : X ∈ (queenGraph (squareBoard n)).eigenspace (-4)) {a : ℤ} (ha1 : 1 ≤ a) (ha2 : a ≤ n) :
    ∑ j ∈ Finset.Icc (1 : ℤ) n, boardExtend n X (a, j) = 0 := by
  have h := ((mem_eigenspace_neg_four_queenGraph_iff hn X).mp hX).1 a
    (Finset.mem_Icc.mpr ⟨ha1, ha2⟩)
  rw [sum_queensColFinset_eq_sum_Icc] at h; exact h.1

private lemma eigenspace_row_sum {n : ℕ} (hn : 3 ≤ n) {X : squareBoard n → ℝ}
    (hX : X ∈ (queenGraph (squareBoard n)).eigenspace (-4)) {b : ℤ} (hb1 : 1 ≤ b) (hb2 : b ≤ n) :
    ∑ i ∈ Finset.Icc (1 : ℤ) n, boardExtend n X (i, b) = 0 := by
  have h := ((mem_eigenspace_neg_four_queenGraph_iff hn X).mp hX).1 b
    (Finset.mem_Icc.mpr ⟨hb1, hb2⟩)
  rw [sum_queensRowFinset_eq_sum_Icc] at h; exact h.2

private lemma eigenspace_antidiag_sum {n : ℕ} (hn : 3 ≤ n) {X : squareBoard n → ℝ}
    (hX : X ∈ (queenGraph (squareBoard n)).eigenspace (-4)) {d : ℤ}
    (hd1 : 3 ≤ d) (hd2 : d ≤ 2 * (n : ℤ) - 1) :
    ∑ i ∈ Finset.Icc (max 1 (d - n)) (min n (d - 1)), boardExtend n X (i, d - i) = 0 := by
  have h := ((mem_eigenspace_neg_four_queenGraph_iff hn X).mp hX).2.1 (d - 2)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [sum_queensAntidiagFinset_eq_sum_Icc, show d - 2 + 2 = d by ring] at h
  have hsub : Finset.Icc (max 1 (d - n)) (min n (d - 1)) ⊆ Finset.Icc (1 : ℤ) n := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi ⊢; omega
  rwa [← Finset.sum_subset hsub (fun i hi hni ↦ boardExtend_eq_zero_of_notMem X fun hm ↦ by
    rw [Finset.mem_Icc] at hi hni; rw [mem_squareBoard_iff] at hm; dsimp at hm; omega)] at h

private lemma eigenspace_diag_sum {n : ℕ} (hn : 3 ≤ n) {X : squareBoard n → ℝ}
    (hX : X ∈ (queenGraph (squareBoard n)).eigenspace (-4)) {c : ℤ}
    (hc1 : 2 - (n : ℤ) ≤ c) (hc2 : c ≤ (n : ℤ) - 2) :
    ∑ i ∈ Finset.Icc (max 1 (1 + c)) (min n (n + c)), boardExtend n X (i, i - c) = 0 := by
  have h := ((mem_eigenspace_neg_four_queenGraph_iff hn X).mp hX).2.2.1 (c + n - 1)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [sum_queensDiagFinset_eq_sum_Icc, show c + n - 1 + 1 - n = c by ring] at h
  have hsub : Finset.Icc (max 1 (1 + c)) (min n (n + c)) ⊆ Finset.Icc (1 : ℤ) n := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi ⊢; omega
  rwa [← Finset.sum_subset hsub (fun i hi hni ↦ boardExtend_eq_zero_of_notMem X fun hm ↦ by
    rw [Finset.mem_Icc] at hi hni; rw [mem_squareBoard_iff] at hm; dsimp at hm; omega)] at h

private lemma eigenspace_corners {n : ℕ} (hn : 3 ≤ n) {X : squareBoard n → ℝ}
    (hX : X ∈ (queenGraph (squareBoard n)).eigenspace (-4)) :
    boardExtend n X (1, 1) = 0 ∧ boardExtend n X (1, n) = 0 ∧
      boardExtend n X (n, 1) = 0 ∧ boardExtend n X (n, n) = 0 := by
  have hc := ((mem_eigenspace_neg_four_queenGraph_iff hn X).mp hX).2.2.2
  exact ⟨(boardExtend_coe n X ⟨(1, 1), _⟩).trans hc.1,
    (boardExtend_coe n X ⟨(1, n), _⟩).trans hc.2.1,
    (boardExtend_coe n X ⟨(n, 1), _⟩).trans hc.2.2.1,
    (boardExtend_coe n X ⟨(n, n), _⟩).trans hc.2.2.2⟩

/-- Explicit corrected row-sum identity for `x_{(n-1,n-1)}` on any `-4`-eigenvector of
`queenGraph (squareBoard n)` (`4 ≤ n`). Note: `main.tex:522` erroneously starts this sum at
`i = 2` instead of `i = 1`. -/
theorem boardExtend_sub_one_sub_one_eq {n : ℕ} (hn : 4 ≤ n) {X : squareBoard n → ℝ}
    (hX : X ∈ (queenGraph (squareBoard n)).eigenspace (-4)) :
    boardExtend n X (n - 1, n - 1) =
      -∑ i ∈ Finset.Icc (1 : ℤ) (n - 2), boardExtend n X (i, n - 1) -
        boardExtend n X (n, n - 1) := by
  have hrow := eigenspace_row_sum (by omega) hX (b := n - 1) (by omega) (by omega)
  rw [sum_Icc_right (by omega : (1 : ℤ) ≤ n),
    sum_Icc_right (by omega : (1 : ℤ) ≤ (n : ℤ) - 1),
    show (n : ℤ) - 1 - 1 = n - 2 by ring] at hrow
  linarith

private lemma step1_eq_zero {n : ℕ} (hn : 4 ≤ n) {X : squareBoard n → ℝ}
    (hX : X ∈ (queenGraph (squareBoard n)).eigenspace (-4))
    (hint : ∀ i j : ℤ, 1 ≤ i → i ≤ (n : ℤ) - 3 → 2 ≤ j → j ≤ (n : ℤ) - 2 →
      boardExtend n X (i, j) = 0) :
    ∀ i ∈ Finset.Icc (1 : ℤ) n, boardExtend n X (i, 1) = 0 := by
  have hc := eigenspace_corners (by omega) hX
  have hmid : ∀ i : ℤ, 2 ≤ i → i ≤ (n : ℤ) - 2 → boardExtend n X (i, 1) = 0 := by
    intro i hi1 hi2
    have had := eigenspace_antidiag_sum (by omega) hX (d := i + 1) (by omega) (by omega)
    rw [show max (1 : ℤ) (i + 1 - n) = 1 by omega, show min (n : ℤ) (i + 1 - 1) = i by omega]
      at had
    have hbij : ∑ p ∈ Finset.Icc (1 : ℤ) i, boardExtend n X (p, i + 1 - p) =
        ∑ k ∈ Finset.Icc (1 : ℤ) i, boardExtend n X (i + 1 - k, k) :=
      Finset.sum_bij (fun p _ ↦ i + 1 - p) (fun p hp ↦ by rw [Finset.mem_Icc] at hp ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨i + 1 - k, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
        (fun _ _ ↦ by ring_nf)
    rw [hbij, sum_Icc_left (by omega : (1 : ℤ) ≤ i), show i + 1 - 1 = i by ring,
      show (1 : ℤ) + 1 = 2 by ring, Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; exact hint (i + 1 - k) k (by omega) (by omega) hk.1 (by omega),
      add_zero] at had
    exact had
  have hn1 : boardExtend n X (n - 1, 1) = 0 := by
    have hrow := eigenspace_row_sum (by omega) hX (b := 1) le_rfl (by omega)
    rw [sum_Icc_left (by omega : (1 : ℤ) ≤ n), show (1 : ℤ) + 1 = 2 by ring,
      sum_Icc_right (by omega : (2 : ℤ) ≤ n), sum_Icc_right (by omega : (2 : ℤ) ≤ (n : ℤ) - 1),
      show (n : ℤ) - 1 - 1 = n - 2 by ring, Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; exact hmid k hk.1 hk.2] at hrow
    linarith [hc.1, hc.2.2.1]
  intro i hi; rw [Finset.mem_Icc] at hi
  rcases eq_or_lt_of_le hi.1 with rfl | _; · exact hc.1
  rcases eq_or_lt_of_le hi.2 with rfl | _; · exact hc.2.2.1
  by_cases hi_le : i ≤ (n : ℤ) - 2
  · exact hmid i (by omega) hi_le
  · rw [show i = (n : ℤ) - 1 by omega]; exact hn1

private lemma step2_eq_zero {n : ℕ} (hn : 4 ≤ n) {X : squareBoard n → ℝ}
    (hX : X ∈ (queenGraph (squareBoard n)).eigenspace (-4))
    (hint : ∀ i j : ℤ, 1 ≤ i → i ≤ (n : ℤ) - 3 → 2 ≤ j → j ≤ (n : ℤ) - 2 →
      boardExtend n X (i, j) = 0)
    (hstep1 : ∀ i ∈ Finset.Icc (1 : ℤ) n, boardExtend n X (i, 1) = 0) :
    ∀ i ∈ Finset.Icc (1 : ℤ) n,
      boardExtend n X (i, n - 1) = 0 ∧ boardExtend n X (i, n) = 0 := by
  have hc := eigenspace_corners (by omega) hX
  have heq2a : ∀ i : ℤ, 1 ≤ i → i ≤ (n : ℤ) - 3 →
      boardExtend n X (i, n - 1) = -boardExtend n X (i, n) := by
    intro i hi1 hi2
    have hcol := eigenspace_col_sum (by omega) hX (a := i) hi1 (by omega)
    rw [sum_Icc_right (by omega : (1 : ℤ) ≤ n),
      sum_Icc_right (by omega : (1 : ℤ) ≤ (n : ℤ) - 1),
      show (n : ℤ) - 1 - 1 = n - 2 by ring, Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rcases eq_or_lt_of_le hj.1 with rfl | _
        · exact hstep1 i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
        · exact hint i j hi1 hi2 (by omega) hj.2] at hcol
    linarith
  have heq2b : ∀ i : ℤ, 1 ≤ i → i ≤ (n : ℤ) - 3 →
      boardExtend n X (i + 1, n) = -boardExtend n X (i, n - 1) := by
    intro i hi1 hi2
    have hdiag := eigenspace_diag_sum (by omega) hX (c := i + 1 - n) (by omega) (by omega)
    rw [show max (1 : ℤ) (1 + (i + 1 - n)) = 1 by omega,
      show min (n : ℤ) (n + (i + 1 - n)) = i + 1 by omega,
      sum_Icc_right (by omega : (1 : ℤ) ≤ i + 1), show i + 1 - 1 = i by ring,
      sum_Icc_right (by omega : (1 : ℤ) ≤ i), Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact hint k (k - (i + 1 - n)) hk.1 (by omega) (by omega) (by omega),
      show i + 1 - (i + 1 - n) = (n : ℤ) by ring,
      show i - (i + 1 - n) = (n : ℤ) - 1 by ring, zero_add] at hdiag
    linarith
  have hind : ∀ m : ℕ, m ≤ n - 3 → boardExtend n X ((m : ℤ) + 1, n) = 0 ∧
      (m < n - 3 → boardExtend n X ((m : ℤ) + 1, n - 1) = 0) := by
    intro m; induction m with
    | zero =>
      intro _; have h1n : boardExtend n X ((0 : ℕ) + 1, n) = 0 := by simpa using hc.2.1
      exact ⟨h1n, fun _ ↦ by simpa [heq2a 1 le_rfl (by omega)] using h1n⟩
    | succ m ih =>
      intro hm; obtain ⟨_, ih_n1⟩ := ih (by omega)
      have hsucc : boardExtend n X (((m + 1 : ℕ) : ℤ) + 1, n) = 0 := by
        rw [Nat.cast_succ, heq2b ((m : ℤ) + 1) (by omega) (by omega), ih_n1 (by omega), neg_zero]
      refine ⟨hsucc, fun _ ↦ ?_⟩
      rw [Nat.cast_succ, show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring,
        heq2a ((m : ℤ) + 2) (by omega) (by omega)]
      simpa [Nat.cast_succ, add_assoc] using congrArg Neg.neg hsucc
  have hcol_n : ∀ i : ℤ, 1 ≤ i → i ≤ (n : ℤ) - 2 → boardExtend n X (i, n) = 0 := fun i _ _ ↦ by
    have h := (hind (i - 1).toNat (by omega)).1
    rwa [show ((i - 1).toNat : ℤ) + 1 = i by omega] at h
  have hcol_n1 : ∀ i : ℤ, 1 ≤ i → i ≤ (n : ℤ) - 3 → boardExtend n X (i, n - 1) = 0 :=
    fun i _ _ ↦ by
      have h := (hind (i - 1).toNat (by omega)).2 (by omega)
      rwa [show ((i - 1).toNat : ℤ) + 1 = i by omega] at h
  have hn1_n : boardExtend n X (n - 1, n) = 0 := by
    have hrow := eigenspace_row_sum (by omega) hX (b := n) (by omega) le_rfl
    rw [sum_Icc_left (by omega : (1 : ℤ) ≤ n), show (1 : ℤ) + 1 = 2 by ring,
      sum_Icc_right (by omega : (2 : ℤ) ≤ n), sum_Icc_right (by omega : (2 : ℤ) ≤ (n : ℤ) - 1),
      show (n : ℤ) - 1 - 1 = n - 2 by ring, Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; exact hcol_n i (by omega) hi.2] at hrow
    linarith [hc.2.1, hc.2.2.2]
  have hn2_n1 : boardExtend n X (n - 2, n - 1) = 0 := by
    have hdiag := eigenspace_diag_sum (by omega) hX (c := -1) (by omega) (by omega)
    rw [show max (1 : ℤ) (1 + -1) = 1 by omega, show min (n : ℤ) (n + -1) = (n : ℤ) - 1 by omega,
      sum_Icc_right (by omega : (1 : ℤ) ≤ (n : ℤ) - 1), show (n : ℤ) - 1 - 1 = n - 2 by ring,
      sum_Icc_right (by omega : (1 : ℤ) ≤ (n : ℤ) - 2), show (n : ℤ) - 2 - 1 = n - 3 by ring,
      show (n : ℤ) - 1 - -1 = n by ring, show (n : ℤ) - 2 - -1 = n - 1 by ring,
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; exact hint k (k - -1) hk.1 hk.2 (by omega) (by omega),
      zero_add, hn1_n, add_zero] at hdiag; exact hdiag
  have hn_n1 : boardExtend n X (n, n - 1) = 0 := by
    have had := eigenspace_antidiag_sum (by omega) hX (d := 2 * n - 1) (by omega) (by omega)
    rw [show max (1 : ℤ) (2 * n - 1 - n) = (n : ℤ) - 1 by omega,
      show min (n : ℤ) (2 * n - 1 - 1) = n by omega, sum_Icc_right (by omega : (n : ℤ) - 1 ≤ n),
      show (n : ℤ) - 1 = n - 1 by ring, Finset.Icc_self, Finset.sum_singleton,
      show 2 * (n : ℤ) - 1 - (n - 1) = n by ring,
      show 2 * (n : ℤ) - 1 - n = n - 1 by ring, hn1_n, zero_add] at had; exact had
  have hn1_n1 : boardExtend n X (n - 1, n - 1) = 0 := by
    rw [boardExtend_sub_one_sub_one_eq hn hX, hn_n1, sub_zero, Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; by_cases hi3 : i ≤ (n : ℤ) - 3
      · exact hcol_n1 i hi.1 hi3
      · rw [show i = (n : ℤ) - 2 by omega]; exact hn2_n1, neg_zero]
  intro i hi; rw [Finset.mem_Icc] at hi; refine ⟨?_, ?_⟩
  · by_cases hi3 : i ≤ (n : ℤ) - 3
    · exact hcol_n1 i hi.1 hi3
    · rcases (by omega : i = (n : ℤ) - 2 ∨ i = n - 1 ∨ i = n) with rfl | rfl | rfl
      exacts [hn2_n1, hn1_n1, hn_n1]
  · by_cases hi2 : i ≤ (n : ℤ) - 2
    · exact hcol_n i hi.1 hi2
    · rcases (by omega : i = (n : ℤ) - 1 ∨ i = n) with rfl | rfl; exacts [hn1_n, hc.2.2.2]

/-- **Kernel triviality** (`main.tex:502-530`): if `4 ≤ n`, `X` lies in the `-4`-eigenspace of
`queenGraph (squareBoard n)`, and all `(n - 3)^2` interior coordinates `X (i + 1, j + 2)` vanish,
then `X = 0`. -/
theorem eq_zero_of_mem_eigenspace_neg_four_of_interior_eq_zero {n : ℕ} (hn : 4 ≤ n)
    {X : squareBoard n → ℝ} (hX : X ∈ (queenGraph (squareBoard n)).eigenspace (-4))
    (hint : ∀ i j : Fin (n - 3), X ⟨((i : ℤ) + 1, (j : ℤ) + 2), by
      have := i.isLt; have := j.isLt; rw [mem_squareBoard_iff]; omega⟩ = 0) :
    X = 0 := by
  have hintZ : ∀ i j : ℤ, 1 ≤ i → i ≤ (n : ℤ) - 3 → 2 ≤ j → j ≤ (n : ℤ) - 2 →
      boardExtend n X (i, j) = 0 := fun i j hi1 hi2 hj1 hj2 ↦
    (congrArg (boardExtend n X) (Prod.ext (by dsimp; omega) (by dsimp; omega))).symm.trans
      ((boardExtend_coe n X ⟨(((i - 1).toNat : ℤ) + 1, ((j - 2).toNat : ℤ) + 2), by
        rw [mem_squareBoard_iff]; omega⟩).trans
        (hint ⟨(i - 1).toNat, by omega⟩ ⟨(j - 2).toNat, by omega⟩))
  have hstep1 := step1_eq_zero hn hX hintZ
  have hstep2 := step2_eq_zero hn hX hintZ hstep1
  have hrow_zero : ∀ m : ℕ, (n : ℤ) - m ∈ Finset.Icc (1 : ℤ) n →
      ∀ i ∈ Finset.Icc (1 : ℤ) n, boardExtend n X (i, (n : ℤ) - m) = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm i hi; rw [Finset.mem_Icc] at hm; set j : ℤ := (n : ℤ) - m
      by_cases hm0 : m = 0; · subst hm0; simpa [j] using (hstep2 i hi).2
      by_cases hm1 : m = 1; · subst hm1; simpa [j] using (hstep2 i hi).1
      by_cases hj1 : j = 1; · rw [hj1]; exact hstep1 i hi
      have hj2 : 2 ≤ j ∧ j ≤ (n : ℤ) - 2 := by omega
      have hnj : boardExtend n X (n, j) = 0 := by
        have had := eigenspace_antidiag_sum (by omega) hX (d := n + j) (by omega) (by omega)
        rw [show max (1 : ℤ) (n + j - n) = j by omega,
          show min (n : ℤ) (n + j - 1) = n by omega, sum_Icc_right (by omega : j ≤ n),
          Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_Icc] at hk; rw [show n + j - k = (n : ℤ) - (k - j).toNat by omega]
            exact ih (k - j).toNat (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          zero_add, add_sub_cancel_left] at had; exact had
      have hn2j : boardExtend n X (n - 2, j) = 0 := by
        have hdiag := eigenspace_diag_sum (by omega) hX (c := n - 2 - j) (by omega) (by omega)
        rw [show max (1 : ℤ) (1 + (n - 2 - j)) = n - 1 - j by omega,
          show min (n : ℤ) (n + (n - 2 - j)) = n by omega] at hdiag
        have hbij : ∑ p ∈ Finset.Icc (n - 1 - j) n, boardExtend n X (p, p - (n - 2 - j)) =
            ∑ k ∈ Finset.Icc (1 : ℤ) (j + 2), boardExtend n X (n - 2 - j + k, k) :=
          Finset.sum_bij (fun p _ ↦ p - (n - 2 - j))
            (fun p hp ↦ by rw [Finset.mem_Icc] at hp ⊢; omega) (fun _ _ _ _ h ↦ by omega)
            (fun k hk ↦ ⟨n - 2 - j + k, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
            (fun _ _ ↦ congrArg (boardExtend n X) (Prod.ext (by ring) (by ring)))
        rw [hbij, sum_Icc_right (by omega : (1 : ℤ) ≤ j + 2), show j + 2 - 1 = j + 1 by ring,
          sum_Icc_right (by omega : (1 : ℤ) ≤ j + 1), show j + 1 - 1 = j by ring,
          sum_Icc_right (by omega : (1 : ℤ) ≤ j), Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_Icc] at hk; rcases eq_or_lt_of_le hk.1 with rfl | _
            · exact hstep1 _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            · exact hintZ _ k (by omega) (by omega) (by omega) (by omega)] at hdiag
        have h1 : boardExtend n X (n - 2 - j + (j + 1), j + 1) = 0 :=
          (congrArg (boardExtend n X) (Prod.ext (by ring) (by omega))).trans
            (ih (m - 1) (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (n - 1)
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        have h2 : boardExtend n X (n - 2 - j + (j + 2), j + 2) = 0 :=
          (congrArg (boardExtend n X) (Prod.ext (by ring) (by omega))).trans
            (ih (m - 2) (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) n
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        rw [show (n : ℤ) - 2 - j + j = n - 2 by ring, h1, h2] at hdiag; linarith
      have hn1j : boardExtend n X (n - 1, j) = 0 := by
        have hrow := eigenspace_row_sum (by omega) hX (b := j) (by omega) (by omega)
        rw [sum_Icc_right (by omega : (1 : ℤ) ≤ n),
          sum_Icc_right (by omega : (1 : ℤ) ≤ (n : ℤ) - 1), show (n : ℤ) - 1 - 1 = n - 2 by ring,
          sum_Icc_right (by omega : (1 : ℤ) ≤ (n : ℤ) - 2),
          show (n : ℤ) - 2 - 1 = n - 3 by ring, Finset.sum_eq_zero fun i' hi' ↦ by
            rw [Finset.mem_Icc] at hi'; exact hintZ i' j hi'.1 hi'.2 hj2.1 hj2.2] at hrow
        linarith
      rw [Finset.mem_Icc] at hi; by_cases hi3 : i ≤ (n : ℤ) - 3
      · exact hintZ i j hi.1 hi3 hj2.1 hj2.2
      · rcases (by omega : i = (n : ℤ) - 2 ∨ i = n - 1 ∨ i = n) with rfl | rfl | rfl
        exacts [hn2j, hn1j, hnj]
  ext v; have hv := mem_squareBoard_iff.mp v.2
  have h0 := hrow_zero ((n : ℤ) - v.1.2).toNat
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) v.1.1 (Finset.mem_Icc.mpr ⟨hv.1, hv.2.1⟩)
  rwa [show (n : ℤ) - (((n : ℤ) - v.1.2).toNat : ℤ) = v.1.2 by omega, boardExtend_coe] at h0

/-- The interior restriction map `queensInteriorRestrict n hn` is injective (`ker = ⊥`). -/
theorem ker_queensInteriorRestrict {n : ℕ} (hn : 4 ≤ n) :
    LinearMap.ker (queensInteriorRestrict n hn) = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro X hX; ext v
  have hv : ∀ i j : Fin (n - 3), X.1 ⟨((i : ℤ) + 1, (j : ℤ) + 2), by
      have := i.isLt; have := j.isLt; rw [mem_squareBoard_iff]; omega⟩ = 0 := fun i j ↦ by
    simpa [queensInteriorRestrict_apply] using congrFun hX (i, j)
  exact congrFun (eq_zero_of_mem_eigenspace_neg_four_of_interior_eq_zero hn X.2 hv) v

theorem finrank_eigenspace_neg_four_queenGraph_le {n : ℕ} (hn : 4 ≤ n) :
    Module.finrank ℝ ((queenGraph (squareBoard n)).eigenspace (-4)) ≤ (n - 3) ^ 2 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (queensInteriorRestrict n hn)
  rw [ker_queensInteriorRestrict hn, finrank_bot, add_zero] at hrn
  have hle := Submodule.finrank_le (LinearMap.range (queensInteriorRestrict n hn))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, ← sq] at hle; omega

/-! ### 4. Theorem 4.3, Basis, Transport to `queenGraphFin`, and Linear System Rank `6n - 9` -/

/-- **Theorem 4.3** (, dimension form on `squareBoard n`): for `4 ≤ n`,
`Module.finrank ℝ ((queenGraph (squareBoard n)).eigenspace (-4)) = (n - 3) ^ 2`. -/
theorem finrank_eigenspace_neg_four_queenGraph {n : ℕ} (hn : 4 ≤ n) :
    Module.finrank ℝ ((queenGraph (squareBoard n)).eigenspace (-4)) = (n - 3) ^ 2 := by
  refine le_antisymm (finrank_eigenspace_neg_four_queenGraph_le hn) ?_
  have hli := (linearIndependent_queensEigenvecSubFamily n hn).fintype_card_le_finrank
  rwa [Fintype.card_prod, Fintype.card_fin, ← sq] at hli

/-- **Theorem 4.3** (, algebraic multiplicity on `squareBoard n`):
for `4 ≤ n`, `(queenGraph (squareBoard n)).eigenvalueMultiplicity (-4) = (n - 3) ^ 2`. -/
theorem eigenvalueMultiplicity_neg_four_queenGraph {n : ℕ} (hn : 4 ≤ n) :
    (queenGraph (squareBoard n)).eigenvalueMultiplicity (-4) = (n - 3) ^ 2 := by
  rw [← SimpleGraph.finrank_eigenspace_eq_eigenvalueMultiplicity,
    finrank_eigenspace_neg_four_queenGraph hn]

/-- For `4 ≤ n`, `-4` belongs to `(queenGraph (squareBoard n)).spectrumMultiset` via its
positive multiplicity `(n - 3) ^ 2`. -/
theorem neg_four_mem_spectrumMultiset_queenGraph_of_finrank {n : ℕ} (hn : 4 ≤ n) :
    (-4 : ℝ) ∈ (queenGraph (squareBoard n)).spectrumMultiset := by
  rw [(queenGraph (squareBoard n)).mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
    eigenvalueMultiplicity_neg_four_queenGraph hn]
  exact Nat.pow_pos (by omega)

/-- For `4 ≤ n`, `queensEigenvecSubFamily n hn` spans the `-4`-eigenspace. -/
theorem span_queensEigenvecSubFamily_eq_top {n : ℕ} (hn : 4 ≤ n) :
    Submodule.span ℝ (Set.range (queensEigenvecSubFamily n hn)) = ⊤ :=
  Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card (linearIndependent_queensEigenvecSubFamily n hn),
      Fintype.card_prod, Fintype.card_fin, ← sq, finrank_eigenspace_neg_four_queenGraph hn])

/-- **Theorem 4.3** (, explicit basis of `E_{Q(n)}(-4)`): for `4 ≤ n`,
`queensEigenvecSubFamily n hn` is an `ℝ`-basis of `(queenGraph (squareBoard n)).eigenspace (-4)`. -/
noncomputable def queensEigenvecBasis (n : ℕ) (hn : 4 ≤ n) :
    Module.Basis (Fin (n - 3) × Fin (n - 3)) ℝ ((queenGraph (squareBoard n)).eigenspace (-4)) :=
  Module.Basis.mk (linearIndependent_queensEigenvecSubFamily n hn)
    (span_queensEigenvecSubFamily_eq_top hn).ge

theorem queensEigenvecBasis_def (n : ℕ) (hn : 4 ≤ n) :
    queensEigenvecBasis n hn = Module.Basis.mk (linearIndependent_queensEigenvecSubFamily n hn)
      (span_queensEigenvecSubFamily_eq_top hn).ge := by rfl

@[simp] theorem queensEigenvecBasis_apply (n : ℕ) (hn : 4 ≤ n) (p : Fin (n - 3) × Fin (n - 3)) :
    queensEigenvecBasis n hn p = queensEigenvecSubFamily n hn p := Module.Basis.mk_apply _ _ p

/-- Transported **Theorem 4.3** on `queenGraphFin n`: for `4 ≤ n`,
`Module.finrank ℝ ((queenGraphFin n).eigenspace (-4)) = (n - 3) ^ 2`. -/
theorem finrank_eigenspace_neg_four_queenGraphFin {n : ℕ} (hn : 4 ≤ n) :
    Module.finrank ℝ ((queenGraphFin n).eigenspace (-4)) = (n - 3) ^ 2 := by
  rw [← ((queenGraphFinIso n).eigenspaceLinearEquiv (-4)).finrank_eq,
    finrank_eigenspace_neg_four_queenGraph hn]

/-- Transported **Theorem 4.3** on `queenGraphFin n`: for `4 ≤ n`,
`(queenGraphFin n).eigenvalueMultiplicity (-4) = (n - 3) ^ 2`. -/
theorem eigenvalueMultiplicity_neg_four_queenGraphFin {n : ℕ} (hn : 4 ≤ n) :
    (queenGraphFin n).eigenvalueMultiplicity (-4) = (n - 3) ^ 2 := by
  rw [← (queenGraphFinIso n).eigenvalueMultiplicity_eq (-4),
    eigenvalueMultiplicity_neg_four_queenGraph hn]

/-- Transported explicit `ℝ`-basis of `(queenGraphFin n).eigenspace (-4)` for `4 ≤ n`. -/
noncomputable def queensFinEigenvecBasis (n : ℕ) (hn : 4 ≤ n) :
    Module.Basis (Fin (n - 3) × Fin (n - 3)) ℝ ((queenGraphFin n).eigenspace (-4)) :=
  (queensEigenvecBasis n hn).map ((queenGraphFinIso n).eigenspaceLinearEquiv (-4))

theorem queensFinEigenvecBasis_def (n : ℕ) (hn : 4 ≤ n) :
    queensFinEigenvecBasis n hn =
      (queensEigenvecBasis n hn).map ((queenGraphFinIso n).eigenspaceLinearEquiv (-4)) := by rfl

@[simp] theorem queensFinEigenvecBasis_apply (n : ℕ) (hn : 4 ≤ n) (p : Fin (n - 3) × Fin (n - 3)) :
    queensFinEigenvecBasis n hn p =
      (queenGraphFinIso n).eigenspaceLinearEquiv (-4) (queensEigenvecSubFamily n hn p) := by
  rw [queensFinEigenvecBasis_def, Module.Basis.map_apply, queensEigenvecBasis_apply]

private lemma boardExtend_add (n : ℕ) (X Y : squareBoard n → ℝ) (z : ℤ × ℤ) :
    boardExtend n (X + Y) z = boardExtend n X z + boardExtend n Y z := by
  rw [boardExtend_def]; split_ifs with h <;> simp [boardExtend_def, h]

private lemma boardExtend_smul (n : ℕ) (c : ℝ) (X : squareBoard n → ℝ) (z : ℤ × ℤ) :
    boardExtend n (c • X) z = c * boardExtend n X z := by
  rw [boardExtend_def]; split_ifs with h <;> simp [boardExtend_def, h]

/-- The `6n - 2` linear equation map encoding `\ref{nessuf_1}`–`\ref{nessuf_4}` (`main.tex:409`):
`Fin n` column sums, `Fin n` row sums, `Fin (2 * n - 3)` antidiagonal sums, `Fin (2 * n - 3)`
diagonal sums, and `Fin 4` corner evaluations. (Note: `main.tex:410` omits `- 2` and writes
`6n`.) -/
def queensLineSystemMap (n : ℕ) :
    (squareBoard n → ℝ) →ₗ[ℝ]
      (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * n - 3) → ℝ) ×
        (Fin (2 * n - 3) → ℝ) × (Fin 4 → ℝ) where
  toFun X :=
    ( fun k : Fin n ↦ ∑ v ∈ queensColFinset n ((k : ℤ) + 1), X v,
      fun k : Fin n ↦ ∑ v ∈ queensRowFinset n ((k : ℤ) + 1), X v,
      fun k : Fin (2 * n - 3) ↦ ∑ v ∈ queensAntidiagFinset n ((k : ℤ) + 3), X v,
      fun k : Fin (2 * n - 3) ↦ ∑ v ∈ queensDiagFinset n ((k : ℤ) + 2 - n), X v,
      fun i : Fin 4 ↦ if i = 0 then boardExtend n X (1, 1)
        else if i = 1 then boardExtend n X (1, n)
        else if i = 2 then boardExtend n X (n, 1) else boardExtend n X (n, n) )
  map_add' X Y := by
    ext k <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
    fin_cases k <;> simp [boardExtend_add]
  map_smul' c X := by
    ext k <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, RingHom.id_apply]
    fin_cases k <;> simp [boardExtend_smul]

theorem queensLineSystemMap_def (n : ℕ) :
    (queensLineSystemMap n : (squareBoard n → ℝ) →
        (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * n - 3) → ℝ) ×
          (Fin (2 * n - 3) → ℝ) × (Fin 4 → ℝ)) = fun X ↦
      ( fun k : Fin n ↦ ∑ v ∈ queensColFinset n ((k : ℤ) + 1), X v,
        fun k : Fin n ↦ ∑ v ∈ queensRowFinset n ((k : ℤ) + 1), X v,
        fun k : Fin (2 * n - 3) ↦ ∑ v ∈ queensAntidiagFinset n ((k : ℤ) + 3), X v,
        fun k : Fin (2 * n - 3) ↦ ∑ v ∈ queensDiagFinset n ((k : ℤ) + 2 - n), X v,
        fun i : Fin 4 ↦ if i = 0 then boardExtend n X (1, 1)
          else if i = 1 then boardExtend n X (1, n)
          else if i = 2 then boardExtend n X (n, 1) else boardExtend n X (n, n) ) := by rfl

@[simp] theorem queensLineSystemMap_apply (n : ℕ) (X : squareBoard n → ℝ) :
    queensLineSystemMap n X =
      ( fun k : Fin n ↦ ∑ v ∈ queensColFinset n ((k : ℤ) + 1), X v,
        fun k : Fin n ↦ ∑ v ∈ queensRowFinset n ((k : ℤ) + 1), X v,
        fun k : Fin (2 * n - 3) ↦ ∑ v ∈ queensAntidiagFinset n ((k : ℤ) + 3), X v,
        fun k : Fin (2 * n - 3) ↦ ∑ v ∈ queensDiagFinset n ((k : ℤ) + 2 - n), X v,
        fun i : Fin 4 ↦ if i = 0 then boardExtend n X (1, 1)
          else if i = 1 then boardExtend n X (1, n)
          else if i = 2 then boardExtend n X (n, 1) else boardExtend n X (n, n) ) := by rfl

/-- For `2 ≤ n`, the codomain of `queensLineSystemMap n` has dimension `6 * n - 2`. -/
theorem finrank_queensLineSystem_codomain {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * n - 3) → ℝ) ×
        (Fin (2 * n - 3) → ℝ) × (Fin 4 → ℝ)) = 6 * n - 2 := by
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega

/-- For `3 ≤ n`, the kernel of the `6n - 2` line-and-corner system `queensLineSystemMap n`
equals `(queenGraph (squareBoard n)).eigenspace (-4)`. -/
theorem ker_queensLineSystemMap {n : ℕ} (hn : 3 ≤ n) :
    LinearMap.ker (queensLineSystemMap n) = (queenGraph (squareBoard n)).eigenspace (-4) := by
  ext X
  rw [LinearMap.mem_ker, queensLineSystemMap_apply, Prod.ext_iff, Prod.ext_iff,
    Prod.ext_iff, Prod.ext_iff, mem_eigenspace_neg_four_queenGraph_iff hn]
  simp only [Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.zero_apply]
  constructor
  · rintro ⟨hcol, hrow, hadiag, hdiag, hcor⟩
    refine ⟨fun k hk ↦ ⟨?_, ?_⟩, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
    · rw [Finset.mem_Icc] at hk; have h := hcol ⟨(k - 1).toNat, by omega⟩
      rwa [show (((⟨(k - 1).toNat, by omega⟩ : Fin n) : ℤ) + 1) = k by dsimp; omega] at h
    · rw [Finset.mem_Icc] at hk; have h := hrow ⟨(k - 1).toNat, by omega⟩
      rwa [show (((⟨(k - 1).toNat, by omega⟩ : Fin n) : ℤ) + 1) = k by dsimp; omega] at h
    · rw [Finset.mem_Icc] at hk; have h := hadiag ⟨(k - 1).toNat, by omega⟩
      rwa [show (((⟨(k - 1).toNat, by omega⟩ : Fin (2 * n - 3)) : ℤ) + 3) = k + 2 by
        dsimp; omega] at h
    · rw [Finset.mem_Icc] at hk; have h := hdiag ⟨(k - 1).toNat, by omega⟩
      rwa [show (((⟨(k - 1).toNat, by omega⟩ : Fin (2 * n - 3)) : ℤ) + 2 - n) = k + 1 - n by
        dsimp; omega] at h
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← boardExtend_coe n X ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩]; exact hcor 0
      · rw [← boardExtend_coe n X ⟨(1, n), by rw [mem_squareBoard_iff]; omega⟩]; simpa using hcor 1
      · rw [← boardExtend_coe n X ⟨(n, 1), by rw [mem_squareBoard_iff]; omega⟩]; simpa using hcor 2
      · rw [← boardExtend_coe n X ⟨(n, n), by rw [mem_squareBoard_iff]; omega⟩]; simpa using hcor 3
  · rintro ⟨hcr, hadiag, hdiag, h11, h1n, hn1, hnn⟩
    refine ⟨fun k ↦ (hcr ((k : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1,
      fun k ↦ (hcr ((k : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2,
      fun k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩
    · simpa [show ((k : ℤ) + 1) + 2 = (k : ℤ) + 3 by ring] using
        hadiag ((k : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := k.isLt; omega⟩)
    · simpa [show ((k : ℤ) + 1) + 1 - n = (k : ℤ) + 2 - n by ring] using
        hdiag ((k : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := k.isLt; omega⟩)
    · fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      · rw [boardExtend_coe n X ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩]; exact h11
      · rw [boardExtend_coe n X ⟨(1, n), by rw [mem_squareBoard_iff]; omega⟩]; exact h1n
      · rw [boardExtend_coe n X ⟨(n, 1), by rw [mem_squareBoard_iff]; omega⟩]; exact hn1
      · rw [boardExtend_coe n X ⟨(n, n), by rw [mem_squareBoard_iff]; omega⟩]; exact hnn

/-- For `4 ≤ n`, the rank of the `6n - 2` linear system `queensLineSystemMap n` is
`6 * n - 9` (`n ^ 2 - (6 * n - 9) = (n - 3) ^ 2`, `main.tex:409-410`). -/
theorem finrank_range_queensLineSystemMap {n : ℕ} (hn : 4 ≤ n) :
    Module.finrank ℝ (LinearMap.range (queensLineSystemMap n)) = 6 * n - 9 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (queensLineSystemMap n)
  rw [ker_queensLineSystemMap (by omega), finrank_eigenspace_neg_four_queenGraph hn,
    Module.finrank_fintype_fun_eq_card, card_squareBoard] at hrn
  zify [show 3 ≤ n by omega, show 9 ≤ 6 * n by omega] at hrn ⊢; nlinarith

/-- Witness for the `main.tex:522` summation-index erratum: for `n = 4` and `queensX4 ∈
(queenGraph (squareBoard 4)).eigenspace (-4)`, the literal RHS starting at `i = 2` evaluates to
`-1 ≠ 0 = boardExtend 4 queensX4 (3, 3)`. -/
theorem queensX4_sub_one_sub_one_ne_sum_from_two :
    boardExtend 4 queensX4 ((4 : ℤ) - 1, (4 : ℤ) - 1) ≠
      -(∑ i ∈ Finset.Icc (2 : ℤ) ((4 : ℤ) - 2), boardExtend 4 queensX4 (i, (4 : ℤ) - 1)) -
        boardExtend 4 queensX4 (4, (4 : ℤ) - 1) := by
  have hIcc : Finset.Icc (2 : ℤ) ((4 : ℤ) - 2) = {2} := by decide
  rw [hIcc, Finset.sum_singleton]
  simp [boardExtend_queensX4_eval]

/-- Exact equation count for `\ref{nessuf_1}--\ref{nessuf_4}` (`main.tex:409` vs `410`): for
`2 ≤ n`, the `n` columns, `n` rows, `2n - 3` antidiagonals, `2n - 3` diagonals, and `4` corners
total `6 * n - 2` equations (strictly distinct from `6 * n`). -/
theorem queensLineSystem_equation_count {n : ℕ} (hn : 2 ≤ n) :
    n + n + (2 * n - 3) + (2 * n - 3) + 4 = 6 * n - 2 ∧
      n + n + (2 * n - 3) + (2 * n - 3) + 4 ≠ 6 * n := by
  omega

end Papers.arxiv_2201_01224

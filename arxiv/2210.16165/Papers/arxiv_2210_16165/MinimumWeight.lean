module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manish K Gupta, "On Modular Gray Map", arXiv:2210.16165 (v1), https://arxiv.org/abs/2210.16165.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import Papers.arxiv_2210_16165.Weights

/-!
# Minimum Weights of Modular Codes

This module formalizes the minimum Hamming, Lee, Euclidean, Chinese Euclidean, and homogeneous
weights of codes over modular residue rings, establishing attainment on codes containing a
nonzero codeword, lower-bound characterizations, positivity criteria, specializations to
Hamming and Lee weights, and coincidence with minimum pairwise distances on additive codes.

## Main declarations

* **Minimum Hamming weight**: `Papers.arxiv_2210_16165.hammingMinWeight`,
  `Papers.arxiv_2210_16165.exists_hammingNorm_eq_hammingMinWeight`,
  `Papers.arxiv_2210_16165.le_hammingMinWeight_iff`,
  `Papers.arxiv_2210_16165.hammingMinWeight_eq_hammingMinDist`.
* **Minimum Lee weight**: `Papers.arxiv_2210_16165.leeMinWeight`,
  `Papers.arxiv_2210_16165.exists_leeWeight_eq_leeMinWeight`,
  `Papers.arxiv_2210_16165.le_leeMinWeight_iff`,
  `Papers.arxiv_2210_16165.leeMinWeight_eq_sInf_leeDist`.
* **Minimum Euclidean weight**: `Papers.arxiv_2210_16165.euclideanMinWeight`,
  `Papers.arxiv_2210_16165.exists_euclideanWeight_eq_euclideanMinWeight`,
  `Papers.arxiv_2210_16165.le_euclideanMinWeight_iff`,
  `Papers.arxiv_2210_16165.euclideanMinWeight_eq_sInf_euclideanDist`.
* **Minimum Chinese Euclidean weight**: `Papers.arxiv_2210_16165.chineseEuclideanMinWeight`,
  `Papers.arxiv_2210_16165.exists_chineseEuclideanWeight_eq_chineseEuclideanMinWeight`,
  `Papers.arxiv_2210_16165.le_chineseEuclideanMinWeight_iff`,
  `Papers.arxiv_2210_16165.chineseEuclideanMinWeight_eq_sInf_chineseEuclideanDist`.
* **Minimum homogeneous weight**: `Papers.arxiv_2210_16165.homogeneousMinWeight`,
  `Papers.arxiv_2210_16165.exists_homogeneousWeight_eq_homogeneousMinWeight`,
  `Papers.arxiv_2210_16165.le_homogeneousMinWeight_iff`,
  `Papers.arxiv_2210_16165.homogeneousMinWeight_eq_sInf_homogeneousDist`,
  `Papers.arxiv_2210_16165.homogeneousMinWeight_one_exp`,
  `Papers.arxiv_2210_16165.homogeneousMinWeight_two_two`.

## Source correspondence

All references are to `mgray.tex` (`arXiv:2210.16165v1`):
* Section 2 (Preliminaries and Notations, lines 199–203 and 299–304): minimum Hamming, Lee,
  Euclidean, Chinese Euclidean, and homogeneous weights `d_H`, `d_L`, `d_E`, `d_{CE}`, and
  `d_{HW}` of codes over modular residue rings, and their agreement with minimum pairwise
  distances for additive codes.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_16165

section MinWeights

private lemma sInf_weight_eq_sInf_dist {α β : Type*} [AddGroup α] [InfSet β]
    {w : α → β} {C : AddSubgroup α} :
    sInf {d | ∃ x ∈ (C : Set α), x ≠ 0 ∧ w x = d} =
      sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ w (x - y) = d} := by
  congr 1
  ext d
  constructor
  · rintro ⟨x, hx, hx0, rfl⟩
    exact ⟨x, hx, 0, C.zero_mem, hx0, by simp⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x - y, C.sub_mem hx hy, sub_ne_zero.mpr hxy, rfl⟩

/-! ### Minimum Hamming weight -/

section HammingMin

section General

variable {ι R : Type*} [Fintype ι] [DecidableEq R] [Zero R]

/-- The minimum Hamming weight among nonzero codewords of `C`, or `0` if `C` contains no nonzero
codeword. -/
noncomputable def hammingMinWeight (C : Set (ι → R)) : ℕ :=
  sInf {d | ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = d}

theorem hammingMinWeight_def (C : Set (ι → R)) :
    hammingMinWeight C = sInf {d | ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = d} := (rfl)

/-- A code containing no nonzero codeword has minimum Hamming weight `0`. -/
theorem hammingMinWeight_eq_zero_of_forall_eq_zero {C : Set (ι → R)}
    (hC : ∀ x ∈ C, x = 0) : hammingMinWeight C = 0 := by
  rw [hammingMinWeight_def, Nat.sInf_eq_zero]
  exact .inr <| Set.eq_empty_of_forall_notMem fun _ ⟨x, hx, hx0, _⟩ ↦ hx0 (hC x hx)

@[simp]
theorem hammingMinWeight_empty : hammingMinWeight (∅ : Set (ι → R)) = 0 :=
  hammingMinWeight_eq_zero_of_forall_eq_zero fun _ hx ↦ hx.elim

@[simp]
theorem hammingMinWeight_singleton_zero : hammingMinWeight ({0} : Set (ι → R)) = 0 :=
  hammingMinWeight_eq_zero_of_forall_eq_zero fun _ hx ↦ hx

/-- The minimum Hamming weight bounds the Hamming norm of every nonzero codeword. -/
theorem hammingMinWeight_le {C : Set (ι → R)} {x : ι → R}
    (hx : x ∈ C) (hx0 : x ≠ 0) : hammingMinWeight C ≤ hammingNorm x := by
  rw [hammingMinWeight_def]
  exact Nat.sInf_le ⟨x, hx, hx0, rfl⟩

/-- Any code containing a nonzero codeword attains its minimum Hamming weight. -/
theorem exists_hammingNorm_eq_hammingMinWeight {C : Set (ι → R)} (hC : ∃ x ∈ C, x ≠ 0) :
    ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = hammingMinWeight C := by
  obtain ⟨x, hx, hx0⟩ := hC
  rw [hammingMinWeight_def]
  exact Nat.sInf_mem (s := {d | ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = d}) ⟨_, x, hx, hx0, rfl⟩

/-- Lower bounds on minimum Hamming weight are equivalent to lower bounds on all nonzero
codewords. -/
theorem le_hammingMinWeight_iff {C : Set (ι → R)} (hC : ∃ x ∈ C, x ≠ 0) {d : ℕ} :
    d ≤ hammingMinWeight C ↔ ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
  refine ⟨fun hd x hx hx0 ↦ hd.trans (hammingMinWeight_le hx hx0), fun hd ↦ ?_⟩
  obtain ⟨x, hx, hx0, hwt⟩ := exists_hammingNorm_eq_hammingMinWeight hC
  exact hwt ▸ hd x hx hx0

@[simp]
theorem hammingMinWeight_pos_iff {C : Set (ι → R)} :
    0 < hammingMinWeight C ↔ ∃ x ∈ C, x ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun hC ↦ ?_⟩
  · by_contra hno
    push Not at hno
    exact h.ne' (hammingMinWeight_eq_zero_of_forall_eq_zero hno)
  · obtain ⟨x, hx, hx0, hwt⟩ := exists_hammingNorm_eq_hammingMinWeight hC
    rw [← hwt, Nat.pos_iff_ne_zero]
    simp [hx0]

end General

section Additive

variable {ι R : Type*} [Fintype ι] [DecidableEq R] [AddGroup R]

/-- For an additive code, the minimum Hamming weight equals the minimum Hamming distance. -/
theorem hammingMinWeight_eq_hammingMinDist (C : AddSubgroup (ι → R)) :
    hammingMinWeight (C : Set (ι → R)) = Set.hammingMinDist (C : Set (ι → R)) := by
  rw [hammingMinWeight_def, Set.hammingMinDist_eq_sInf_hammingNorm]
  simp only [SetLike.mem_coe]

/-- Any nonzero additive code attains its minimum Hamming weight at a nonzero codeword. -/
theorem exists_hammingNorm_eq_hammingMinWeight_of_ne_bot {C : AddSubgroup (ι → R)}
    (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = hammingMinWeight (C : Set (ι → R)) := by
  obtain ⟨x, hx, hx0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
  exact exists_hammingNorm_eq_hammingMinWeight ⟨x, hx, hx0⟩

/-- Lower bounds on the minimum Hamming weight of a nonzero additive code are equivalent to lower
bounds on all nonzero codewords. -/
theorem le_hammingMinWeight_iff_of_ne_bot {C : AddSubgroup (ι → R)}
    (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ hammingMinWeight (C : Set (ι → R)) ↔ ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
  obtain ⟨x, hx, hx0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
  exact le_hammingMinWeight_iff ⟨x, hx, hx0⟩

end Additive

end HammingMin

/-! ### Minimum Lee weight -/

section LeeMin

variable {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m]

/-- The minimum Lee weight among nonzero codewords of `C`, or `0` if `C` contains no nonzero
codeword. -/
noncomputable def leeMinWeight (C : Set (ι → ZMod m)) : ℕ :=
  sInf {d | ∃ x ∈ C, x ≠ 0 ∧ leeWeight x = d}

theorem leeMinWeight_def (C : Set (ι → ZMod m)) :
    leeMinWeight C = sInf {d | ∃ x ∈ C, x ≠ 0 ∧ leeWeight x = d} := (rfl)

/-- A code containing no nonzero codeword has minimum Lee weight `0`. -/
theorem leeMinWeight_eq_zero_of_forall_eq_zero {C : Set (ι → ZMod m)}
    (hC : ∀ x ∈ C, x = 0) : leeMinWeight C = 0 := by
  rw [leeMinWeight_def, Nat.sInf_eq_zero]
  exact .inr <| Set.eq_empty_of_forall_notMem fun _ ⟨x, hx, hx0, _⟩ ↦ hx0 (hC x hx)

@[simp]
theorem leeMinWeight_empty : leeMinWeight (∅ : Set (ι → ZMod m)) = 0 :=
  leeMinWeight_eq_zero_of_forall_eq_zero fun _ hx ↦ hx.elim

@[simp]
theorem leeMinWeight_singleton_zero : leeMinWeight ({0} : Set (ι → ZMod m)) = 0 :=
  leeMinWeight_eq_zero_of_forall_eq_zero fun _ hx ↦ hx

/-- The minimum Lee weight bounds the Lee weight of every nonzero codeword. -/
theorem leeMinWeight_le {C : Set (ι → ZMod m)} {x : ι → ZMod m}
    (hx : x ∈ C) (hx0 : x ≠ 0) : leeMinWeight C ≤ leeWeight x := by
  rw [leeMinWeight_def]
  exact Nat.sInf_le ⟨x, hx, hx0, rfl⟩

/-- Any code containing a nonzero codeword attains its minimum Lee weight. -/
theorem exists_leeWeight_eq_leeMinWeight {C : Set (ι → ZMod m)} (hC : ∃ x ∈ C, x ≠ 0) :
    ∃ x ∈ C, x ≠ 0 ∧ leeWeight x = leeMinWeight C := by
  obtain ⟨x, hx, hx0⟩ := hC
  rw [leeMinWeight_def]
  exact Nat.sInf_mem (s := {d | ∃ x ∈ C, x ≠ 0 ∧ leeWeight x = d}) ⟨_, x, hx, hx0, rfl⟩

/-- Lower bounds on minimum Lee weight are equivalent to lower bounds on all nonzero codewords. -/
theorem le_leeMinWeight_iff {C : Set (ι → ZMod m)} (hC : ∃ x ∈ C, x ≠ 0) {d : ℕ} :
    d ≤ leeMinWeight C ↔ ∀ x ∈ C, x ≠ 0 → d ≤ leeWeight x := by
  refine ⟨fun hd x hx hx0 ↦ hd.trans (leeMinWeight_le hx hx0), fun hd ↦ ?_⟩
  obtain ⟨x, hx, hx0, hwt⟩ := exists_leeWeight_eq_leeMinWeight hC
  exact hwt ▸ hd x hx hx0

@[simp]
theorem leeMinWeight_pos_iff {C : Set (ι → ZMod m)} :
    0 < leeMinWeight C ↔ ∃ x ∈ C, x ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun hC ↦ ?_⟩
  · by_contra hno
    push Not at hno
    exact h.ne' (leeMinWeight_eq_zero_of_forall_eq_zero hno)
  · obtain ⟨x, hx, hx0, hwt⟩ := exists_leeWeight_eq_leeMinWeight hC
    rw [← hwt, Nat.pos_iff_ne_zero]
    simp [hx0]

/-- For an additive code, the minimum Lee weight equals the infimum Lee distance between distinct
codewords. -/
theorem leeMinWeight_eq_sInf_leeDist (C : AddSubgroup (ι → ZMod m)) :
    leeMinWeight (C : Set (ι → ZMod m)) =
      sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ leeDist x y = d} := by
  rw [leeMinWeight_def]
  simpa only [leeDist_def] using
    (sInf_weight_eq_sInf_dist (w := leeWeight (ι := ι) (m := m)) (C := C))

/-- Any nonzero additive code attains its minimum Lee weight at a nonzero codeword. -/
theorem exists_leeWeight_eq_leeMinWeight_of_ne_bot {C : AddSubgroup (ι → ZMod m)}
    (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧ leeWeight x = leeMinWeight (C : Set (ι → ZMod m)) := by
  obtain ⟨x, hx, hx0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
  exact exists_leeWeight_eq_leeMinWeight ⟨x, hx, hx0⟩

/-- Lower bounds on the minimum Lee weight of a nonzero additive code are equivalent to lower
bounds on all nonzero codewords. -/
theorem le_leeMinWeight_iff_of_ne_bot {C : AddSubgroup (ι → ZMod m)}
    (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ leeMinWeight (C : Set (ι → ZMod m)) ↔ ∀ x ∈ C, x ≠ 0 → d ≤ leeWeight x := by
  obtain ⟨x, hx, hx0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
  exact le_leeMinWeight_iff ⟨x, hx, hx0⟩

end LeeMin

/-! ### Minimum Euclidean weight -/

section EuclideanMin

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- The minimum Euclidean weight among nonzero codewords of `C`, or `0` if `C` contains no nonzero
codeword. -/
noncomputable def euclideanMinWeight (C : Set (ι → ZMod m)) : ℕ :=
  sInf {d | ∃ x ∈ C, x ≠ 0 ∧ TauCeti.euclideanWeight x = d}

theorem euclideanMinWeight_def (C : Set (ι → ZMod m)) :
    euclideanMinWeight C = sInf {d | ∃ x ∈ C, x ≠ 0 ∧ TauCeti.euclideanWeight x = d} := (rfl)

/-- A code containing no nonzero codeword has minimum Euclidean weight `0`. -/
theorem euclideanMinWeight_eq_zero_of_forall_eq_zero {C : Set (ι → ZMod m)}
    (hC : ∀ x ∈ C, x = 0) : euclideanMinWeight C = 0 := by
  rw [euclideanMinWeight_def, Nat.sInf_eq_zero]
  exact .inr <| Set.eq_empty_of_forall_notMem fun _ ⟨x, hx, hx0, _⟩ ↦ hx0 (hC x hx)

@[simp]
theorem euclideanMinWeight_empty : euclideanMinWeight (∅ : Set (ι → ZMod m)) = 0 :=
  euclideanMinWeight_eq_zero_of_forall_eq_zero fun _ hx ↦ hx.elim

@[simp]
theorem euclideanMinWeight_singleton_zero : euclideanMinWeight ({0} : Set (ι → ZMod m)) = 0 :=
  euclideanMinWeight_eq_zero_of_forall_eq_zero fun _ hx ↦ hx

/-- The minimum Euclidean weight bounds the Euclidean weight of every nonzero codeword. -/
theorem euclideanMinWeight_le {C : Set (ι → ZMod m)} {x : ι → ZMod m}
    (hx : x ∈ C) (hx0 : x ≠ 0) : euclideanMinWeight C ≤ TauCeti.euclideanWeight x := by
  rw [euclideanMinWeight_def]
  exact Nat.sInf_le ⟨x, hx, hx0, rfl⟩

/-- Any code containing a nonzero codeword attains its minimum Euclidean weight. -/
theorem exists_euclideanWeight_eq_euclideanMinWeight {C : Set (ι → ZMod m)}
    (hC : ∃ x ∈ C, x ≠ 0) :
    ∃ x ∈ C, x ≠ 0 ∧ TauCeti.euclideanWeight x = euclideanMinWeight C := by
  obtain ⟨x, hx, hx0⟩ := hC
  rw [euclideanMinWeight_def]
  exact Nat.sInf_mem (s := {d | ∃ x ∈ C, x ≠ 0 ∧ TauCeti.euclideanWeight x = d})
    ⟨_, x, hx, hx0, rfl⟩

/-- Lower bounds on minimum Euclidean weight are equivalent to lower bounds on all nonzero
codewords. -/
theorem le_euclideanMinWeight_iff {C : Set (ι → ZMod m)} (hC : ∃ x ∈ C, x ≠ 0) {d : ℕ} :
    d ≤ euclideanMinWeight C ↔ ∀ x ∈ C, x ≠ 0 → d ≤ TauCeti.euclideanWeight x := by
  refine ⟨fun hd x hx hx0 ↦ hd.trans (euclideanMinWeight_le hx hx0), fun hd ↦ ?_⟩
  obtain ⟨x, hx, hx0, hwt⟩ := exists_euclideanWeight_eq_euclideanMinWeight hC
  exact hwt ▸ hd x hx hx0

@[simp]
theorem euclideanMinWeight_pos_iff {C : Set (ι → ZMod m)} :
    0 < euclideanMinWeight C ↔ ∃ x ∈ C, x ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun hC ↦ ?_⟩
  · by_contra hno
    push Not at hno
    exact h.ne' (euclideanMinWeight_eq_zero_of_forall_eq_zero hno)
  · obtain ⟨x, hx, hx0, hwt⟩ := exists_euclideanWeight_eq_euclideanMinWeight hC
    rw [← hwt, Nat.pos_iff_ne_zero]
    simp [hx0]

/-- For an additive code, the minimum Euclidean weight equals the infimum Euclidean distance
between distinct codewords. -/
theorem euclideanMinWeight_eq_sInf_euclideanDist (C : AddSubgroup (ι → ZMod m)) :
    euclideanMinWeight (C : Set (ι → ZMod m)) =
      sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ euclideanDist x y = d} := by
  rw [euclideanMinWeight_def]
  simpa only [euclideanDist_def] using
    (sInf_weight_eq_sInf_dist (w := TauCeti.euclideanWeight (ι := ι) (n := m)) (C := C))

/-- Any nonzero additive code attains its minimum Euclidean weight at a nonzero codeword. -/
theorem exists_euclideanWeight_eq_euclideanMinWeight_of_ne_bot {C : AddSubgroup (ι → ZMod m)}
    (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧
      TauCeti.euclideanWeight x = euclideanMinWeight (C : Set (ι → ZMod m)) := by
  obtain ⟨x, hx, hx0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
  exact exists_euclideanWeight_eq_euclideanMinWeight ⟨x, hx, hx0⟩

/-- Lower bounds on the minimum Euclidean weight of a nonzero additive code are equivalent to
lower bounds on all nonzero codewords. -/
theorem le_euclideanMinWeight_iff_of_ne_bot {C : AddSubgroup (ι → ZMod m)}
    (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ euclideanMinWeight (C : Set (ι → ZMod m)) ↔
      ∀ x ∈ C, x ≠ 0 → d ≤ TauCeti.euclideanWeight x := by
  obtain ⟨x, hx, hx0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
  exact le_euclideanMinWeight_iff ⟨x, hx, hx0⟩

end EuclideanMin

/-! ### Minimum Chinese Euclidean weight -/

section ChineseEuclideanMin

variable {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m]

/-- The minimum Chinese Euclidean weight among nonzero codewords of `C`, or `0` if `C` contains no
nonzero codeword. -/
noncomputable def chineseEuclideanMinWeight (C : Set (ι → ZMod m)) : ℝ :=
  sInf {d | ∃ x ∈ C, x ≠ 0 ∧ chineseEuclideanWeight x = d}

theorem chineseEuclideanMinWeight_def (C : Set (ι → ZMod m)) :
    chineseEuclideanMinWeight C =
      sInf {d | ∃ x ∈ C, x ≠ 0 ∧ chineseEuclideanWeight x = d} := (rfl)

private lemma bddBelow_chineseEuclideanWeights (C : Set (ι → ZMod m)) :
    BddBelow {d : ℝ | ∃ x ∈ C, x ≠ 0 ∧ chineseEuclideanWeight x = d} :=
  ⟨0, by rintro _ ⟨x, _, _, rfl⟩; exact chineseEuclideanWeight_nonneg x⟩

/-- A code containing no nonzero codeword has minimum Chinese Euclidean weight `0`. -/
theorem chineseEuclideanMinWeight_eq_zero_of_forall_eq_zero {C : Set (ι → ZMod m)}
    (hC : ∀ x ∈ C, x = 0) : chineseEuclideanMinWeight C = 0 := by
  have hempty : {d : ℝ | ∃ x ∈ C, x ≠ 0 ∧ chineseEuclideanWeight x = d} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨x, hx, hx0, _⟩ ↦ hx0 (hC x hx)
  rw [chineseEuclideanMinWeight_def, hempty, Real.sInf_empty]

@[simp]
theorem chineseEuclideanMinWeight_empty :
    chineseEuclideanMinWeight (∅ : Set (ι → ZMod m)) = 0 :=
  chineseEuclideanMinWeight_eq_zero_of_forall_eq_zero fun _ hx ↦ hx.elim

@[simp]
theorem chineseEuclideanMinWeight_singleton_zero :
    chineseEuclideanMinWeight ({0} : Set (ι → ZMod m)) = 0 :=
  chineseEuclideanMinWeight_eq_zero_of_forall_eq_zero fun _ hx ↦ hx

/-- The minimum Chinese Euclidean weight of any code is nonnegative. -/
theorem chineseEuclideanMinWeight_nonneg (C : Set (ι → ZMod m)) :
    0 ≤ chineseEuclideanMinWeight C := by
  rw [chineseEuclideanMinWeight_def]
  by_cases hne : ({d : ℝ | ∃ x ∈ C, x ≠ 0 ∧ chineseEuclideanWeight x = d}).Nonempty
  · exact le_csInf hne (by rintro _ ⟨x, _, _, rfl⟩; exact chineseEuclideanWeight_nonneg x)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- The minimum Chinese Euclidean weight bounds the Chinese Euclidean weight of every nonzero
codeword. -/
theorem chineseEuclideanMinWeight_le {C : Set (ι → ZMod m)} {x : ι → ZMod m}
    (hx : x ∈ C) (hx0 : x ≠ 0) :
    chineseEuclideanMinWeight C ≤ chineseEuclideanWeight x := by
  rw [chineseEuclideanMinWeight_def]
  exact csInf_le (bddBelow_chineseEuclideanWeights C) ⟨x, hx, hx0, rfl⟩

/-- Any code over a nonzero modulus containing a nonzero codeword attains its minimum Chinese
Euclidean weight. -/
theorem exists_chineseEuclideanWeight_eq_chineseEuclideanMinWeight {C : Set (ι → ZMod m)}
    (hC : ∃ x ∈ C, x ≠ 0) :
    ∃ x ∈ C, x ≠ 0 ∧ chineseEuclideanWeight x = chineseEuclideanMinWeight C := by
  classical
  obtain ⟨x, hx, hx0⟩ := hC
  let S : Set ℝ := {d | ∃ x ∈ C, x ≠ 0 ∧ chineseEuclideanWeight x = d}
  have hS_ne : S.Nonempty := ⟨_, x, hx, hx0, rfl⟩
  have hS_fin : S.Finite :=
    (Set.finite_range (chineseEuclideanWeight (ι := ι) (m := m))).subset
      (by rintro _ ⟨y, _, _, rfl⟩; exact ⟨y, rfl⟩)
  let F : Finset ℝ := hS_fin.toFinset
  have hF_ne : F.Nonempty := hS_fin.toFinset_nonempty.mpr hS_ne
  have hmem : F.min' hF_ne ∈ S := hS_fin.mem_toFinset.mp (F.min'_mem hF_ne)
  have hmin : sInf S = F.min' hF_ne := by
    apply le_antisymm
    · exact csInf_le (bddBelow_chineseEuclideanWeights C) hmem
    · exact le_csInf hS_ne fun d hd ↦ F.min'_le d (hS_fin.mem_toFinset.mpr hd)
  rcases hmem with ⟨y, hy, hy0, hyd⟩
  exact ⟨y, hy, hy0, hyd.trans (hmin.symm.trans (by simp [S, chineseEuclideanMinWeight_def]))⟩

/-- Lower bounds on minimum Chinese Euclidean weight are equivalent to lower bounds on all nonzero
codewords. -/
theorem le_chineseEuclideanMinWeight_iff {C : Set (ι → ZMod m)}
    (hC : ∃ x ∈ C, x ≠ 0) {d : ℝ} :
    d ≤ chineseEuclideanMinWeight C ↔ ∀ x ∈ C, x ≠ 0 → d ≤ chineseEuclideanWeight x := by
  refine ⟨fun hd x hx hx0 ↦ hd.trans (chineseEuclideanMinWeight_le hx hx0), fun hd ↦ ?_⟩
  obtain ⟨x, hx, hx0, hwt⟩ := exists_chineseEuclideanWeight_eq_chineseEuclideanMinWeight hC
  exact hwt ▸ hd x hx hx0

@[simp]
theorem chineseEuclideanMinWeight_pos_iff {C : Set (ι → ZMod m)} :
    0 < chineseEuclideanMinWeight C ↔ ∃ x ∈ C, x ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun hC ↦ ?_⟩
  · by_contra hno
    push Not at hno
    exact h.ne' (chineseEuclideanMinWeight_eq_zero_of_forall_eq_zero hno)
  · obtain ⟨x, hx, hx0, hwt⟩ := exists_chineseEuclideanWeight_eq_chineseEuclideanMinWeight hC
    rw [← hwt]
    exact lt_of_le_of_ne' (chineseEuclideanWeight_nonneg x)
      (chineseEuclideanWeight_eq_zero_iff.not.mpr hx0)

/-- For an additive code, the minimum Chinese Euclidean weight equals the infimum Chinese
Euclidean distance between distinct codewords. -/
theorem chineseEuclideanMinWeight_eq_sInf_chineseEuclideanDist (C : AddSubgroup (ι → ZMod m)) :
    chineseEuclideanMinWeight (C : Set (ι → ZMod m)) =
      sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ chineseEuclideanDist x y = d} := by
  rw [chineseEuclideanMinWeight_def]
  simpa only [chineseEuclideanDist_def] using
    (sInf_weight_eq_sInf_dist (w := chineseEuclideanWeight (ι := ι) (m := m)) (C := C))

/-- Any nonzero additive code over a nonzero modulus attains its minimum Chinese Euclidean weight
at a nonzero codeword. -/
theorem exists_chineseEuclideanWeight_eq_chineseEuclideanMinWeight_of_ne_bot
    {C : AddSubgroup (ι → ZMod m)} (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧
      chineseEuclideanWeight x = chineseEuclideanMinWeight (C : Set (ι → ZMod m)) := by
  obtain ⟨x, hx, hx0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
  exact exists_chineseEuclideanWeight_eq_chineseEuclideanMinWeight ⟨x, hx, hx0⟩

/-- Lower bounds on the minimum Chinese Euclidean weight of a nonzero additive code are equivalent
to lower bounds on all nonzero codewords. -/
theorem le_chineseEuclideanMinWeight_iff_of_ne_bot {C : AddSubgroup (ι → ZMod m)}
    (hC : C ≠ ⊥) {d : ℝ} :
    d ≤ chineseEuclideanMinWeight (C : Set (ι → ZMod m)) ↔
      ∀ x ∈ C, x ≠ 0 → d ≤ chineseEuclideanWeight x := by
  obtain ⟨x, hx, hx0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
  exact le_chineseEuclideanMinWeight_iff ⟨x, hx, hx0⟩

end ChineseEuclideanMin

/-! ### Minimum homogeneous weight -/

section HomogeneousMin

variable {ι : Type*} [Fintype ι]

/-- The minimum homogeneous weight among nonzero codewords of `C`, or `0` if `C` contains no
nonzero codeword. -/
noncomputable def homogeneousMinWeight (p s : ℕ) (C : Set (ι → ZMod (p ^ s))) : ℕ :=
  sInf {d | ∃ x ∈ C, x ≠ 0 ∧ homogeneousWeight p s x = d}

theorem homogeneousMinWeight_def (p s : ℕ) (C : Set (ι → ZMod (p ^ s))) :
    homogeneousMinWeight p s C =
      sInf {d | ∃ x ∈ C, x ≠ 0 ∧ homogeneousWeight p s x = d} := (rfl)

/-- A code containing no nonzero codeword has minimum homogeneous weight `0`. -/
theorem homogeneousMinWeight_eq_zero_of_forall_eq_zero {p s : ℕ}
    {C : Set (ι → ZMod (p ^ s))} (hC : ∀ x ∈ C, x = 0) :
    homogeneousMinWeight p s C = 0 := by
  rw [homogeneousMinWeight_def, Nat.sInf_eq_zero]
  exact .inr <| Set.eq_empty_of_forall_notMem fun _ ⟨x, hx, hx0, _⟩ ↦ hx0 (hC x hx)

@[simp]
theorem homogeneousMinWeight_empty (p s : ℕ) :
    homogeneousMinWeight p s (∅ : Set (ι → ZMod (p ^ s))) = 0 :=
  homogeneousMinWeight_eq_zero_of_forall_eq_zero fun _ hx ↦ hx.elim

@[simp]
theorem homogeneousMinWeight_singleton_zero (p s : ℕ) :
    homogeneousMinWeight p s ({0} : Set (ι → ZMod (p ^ s))) = 0 :=
  homogeneousMinWeight_eq_zero_of_forall_eq_zero fun _ hx ↦ hx

/-- The minimum homogeneous weight bounds the homogeneous weight of every nonzero codeword. -/
theorem homogeneousMinWeight_le {p s : ℕ} {C : Set (ι → ZMod (p ^ s))}
    {x : ι → ZMod (p ^ s)} (hx : x ∈ C) (hx0 : x ≠ 0) :
    homogeneousMinWeight p s C ≤ homogeneousWeight p s x := by
  rw [homogeneousMinWeight_def]
  exact Nat.sInf_le ⟨x, hx, hx0, rfl⟩

/-- Any code containing a nonzero codeword attains its minimum homogeneous weight. -/
theorem exists_homogeneousWeight_eq_homogeneousMinWeight {p s : ℕ}
    {C : Set (ι → ZMod (p ^ s))} (hC : ∃ x ∈ C, x ≠ 0) :
    ∃ x ∈ C, x ≠ 0 ∧ homogeneousWeight p s x = homogeneousMinWeight p s C := by
  obtain ⟨x, hx, hx0⟩ := hC
  rw [homogeneousMinWeight_def]
  exact Nat.sInf_mem (s := {d | ∃ x ∈ C, x ≠ 0 ∧ homogeneousWeight p s x = d})
    ⟨_, x, hx, hx0, rfl⟩

/-- Lower bounds on minimum homogeneous weight are equivalent to lower bounds on all nonzero
codewords. -/
theorem le_homogeneousMinWeight_iff {p s : ℕ} {C : Set (ι → ZMod (p ^ s))}
    (hC : ∃ x ∈ C, x ≠ 0) {d : ℕ} :
    d ≤ homogeneousMinWeight p s C ↔ ∀ x ∈ C, x ≠ 0 → d ≤ homogeneousWeight p s x := by
  refine ⟨fun hd x hx hx0 ↦ hd.trans (homogeneousMinWeight_le hx hx0), fun hd ↦ ?_⟩
  obtain ⟨x, hx, hx0, hwt⟩ := exists_homogeneousWeight_eq_homogeneousMinWeight hC
  exact hwt ▸ hd x hx hx0

@[simp]
theorem homogeneousMinWeight_pos_iff {p s : ℕ} [Fact p.Prime] {C : Set (ι → ZMod (p ^ s))} :
    0 < homogeneousMinWeight p s C ↔ ∃ x ∈ C, x ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun hC ↦ ?_⟩
  · by_contra hno
    push Not at hno
    exact h.ne' (homogeneousMinWeight_eq_zero_of_forall_eq_zero hno)
  · obtain ⟨x, hx, hx0, hwt⟩ := exists_homogeneousWeight_eq_homogeneousMinWeight hC
    rw [← hwt, Nat.pos_iff_ne_zero]
    simp [hx0]

/-- For an additive code, the minimum homogeneous weight equals the infimum homogeneous distance
between distinct codewords. -/
theorem homogeneousMinWeight_eq_sInf_homogeneousDist (p s : ℕ)
    (C : AddSubgroup (ι → ZMod (p ^ s))) :
    homogeneousMinWeight p s (C : Set (ι → ZMod (p ^ s))) =
      sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ homogeneousDist p s x y = d} := by
  rw [homogeneousMinWeight_def]
  simpa only [homogeneousDist_def] using
    (sInf_weight_eq_sInf_dist (w := homogeneousWeight p s (ι := ι)) (C := C))

/-- Any nonzero additive code attains its minimum homogeneous weight at a nonzero codeword. -/
theorem exists_homogeneousWeight_eq_homogeneousMinWeight_of_ne_bot {p s : ℕ}
    {C : AddSubgroup (ι → ZMod (p ^ s))} (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧
      homogeneousWeight p s x = homogeneousMinWeight p s (C : Set (ι → ZMod (p ^ s))) := by
  obtain ⟨x, hx, hx0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
  exact exists_homogeneousWeight_eq_homogeneousMinWeight ⟨x, hx, hx0⟩

/-- Lower bounds on the minimum homogeneous weight of a nonzero additive code are equivalent to
lower bounds on all nonzero codewords. -/
theorem le_homogeneousMinWeight_iff_of_ne_bot {p s : ℕ}
    {C : AddSubgroup (ι → ZMod (p ^ s))} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ homogeneousMinWeight p s (C : Set (ι → ZMod (p ^ s))) ↔
      ∀ x ∈ C, x ≠ 0 → d ≤ homogeneousWeight p s x := by
  obtain ⟨x, hx, hx0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
  exact le_homogeneousMinWeight_iff ⟨x, hx, hx0⟩

/-- For `s = 1`, the minimum homogeneous weight of any code over `ZMod (p ^ 1)` equals its minimum
Hamming weight. -/
theorem homogeneousMinWeight_one_exp_eq_hammingMinWeight (p : ℕ)
    (C : Set (ι → ZMod (p ^ 1))) :
    homogeneousMinWeight p 1 C = hammingMinWeight C := by
  simp [homogeneousMinWeight_def, hammingMinWeight_def, homogeneousWeight_one_exp]

/-- For `s = 1`, the minimum homogeneous weight of an additive code over `ZMod (p ^ 1)` equals
its minimum Hamming distance. -/
theorem homogeneousMinWeight_one_exp (p : ℕ) (C : AddSubgroup (ι → ZMod (p ^ 1))) :
    homogeneousMinWeight p 1 (C : Set (ι → ZMod (p ^ 1))) =
      Set.hammingMinDist (C : Set (ι → ZMod (p ^ 1))) := by
  rw [homogeneousMinWeight_one_exp_eq_hammingMinWeight, hammingMinWeight_eq_hammingMinDist]

/-- For `p = 2` and `s = 2`, the minimum homogeneous weight equals the minimum Lee weight. -/
theorem homogeneousMinWeight_two_two (C : Set (ι → ZMod (2 ^ 2))) :
    homogeneousMinWeight 2 2 C = leeMinWeight C := by
  simp [homogeneousMinWeight_def, leeMinWeight_def, homogeneousWeight_two_two]

end HomogeneousMin

end MinWeights

end Papers.arxiv_2210_16165

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: José Pedro Gaivão, "Hausdorff dimension of the exceptional
set of interval piecewise affine contractions", arXiv:2211.14140 (v1,
2022-11-25), https://arxiv.org/abs/2211.14140. Original paper copyright (c) 2022
the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2211_14140.IFSAPI
public import Mathlib.Analysis.Convex.Basic

/-!
# Singular Sets, Open Continuity Pieces, Preimage Traces, and Symbolic Coding API

This module develops foundational lemmas for the symbolic and singular-set objects introduced in
`Papers.arxiv_2211_14140.Defs` for José Pedro Gaivão, *Hausdorff dimension of the exceptional
set of interval piecewise affine contractions* (`arXiv:2211.14140v1`), strictly inside
`namespace Papers.arxiv_2211_14140`:
1. **Singular sets and singular connections**: finiteness of $S_a$, translation covariance under
   `shiftBreakpoints`, and the pointwise breakpoint equation characterization of
   `HasSingularConnection`.
2. **Open continuity pieces**: explicit interval formulas for `openPiece a i` (first, middle, and
   last pieces), openness, convexity, pairwise disjointness, partition of $\mathbb{R} \setminus
   S_a$, agreement of $f_{\Phi, a}$ with $\Phi_i$ on $X_i$, boundary behavior in
   $\overline{X_i} \setminus S_a$, and continuity of $f_{\Phi, a}$ away from $S_a$.
3. **Singular preimage traces**: membership and finiteness of iterated preimage levels $D_a^{(n)}$
   and cumulative preimage unions $Q_a^{(n)}$, equivalence between $n$-regularity and membership
   in $K_\Phi \setminus Q_a^{(n)}$, and membership in the compact trace $Q_a$.
4. **Symbolic itineraries and $\omega$-coding sets**: identification of $f_{\Phi, a}^n(x)$ with
   $\phi_\omega(x)$ along regular orbits, finiteness of $\mathcal{I}_{\Phi, a}^{(n)}$ and
   $\mathcal{I}_{\Phi, a}^{(n)}(\varepsilon)$, monotonicity in $\varepsilon$, and closedness of
   $\Omega_{\Phi, a}^\varepsilon$.

## Main declarations

- `Papers.arxiv_2211_14140.finite_singularSet`
- `Papers.arxiv_2211_14140.singularSet_shiftBreakpoints`
- `Papers.arxiv_2211_14140.hasSingularConnection_iff_exists_eq`
- `Papers.arxiv_2211_14140.openPiece_first`, `Papers.arxiv_2211_14140.openPiece_mid`,
  `Papers.arxiv_2211_14140.openPiece_last`
- `Papers.arxiv_2211_14140.isOpen_openPiece`, `Papers.arxiv_2211_14140.convex_openPiece`
- `Papers.arxiv_2211_14140.pairwise_disjoint_openPiece`
- `Papers.arxiv_2211_14140.iUnion_openPiece_eq_compl_singularSet`
- `Papers.arxiv_2211_14140.piecewiseContraction_eq_of_mem_openPiece`
- `Papers.arxiv_2211_14140.closure_openPiece_diff_singularSet_subset_openPiece`
- `Papers.arxiv_2211_14140.continuousAt_piecewiseContraction_of_notMem_singularSet`
- `Papers.arxiv_2211_14140.mem_preimageLevel_iff`,
  `Papers.arxiv_2211_14140.finite_preimageLevel`
- `Papers.arxiv_2211_14140.mem_preimageUnion_iff`,
  `Papers.arxiv_2211_14140.preimageUnion_zero`, `Papers.arxiv_2211_14140.preimageUnion_succ`,
  `Papers.arxiv_2211_14140.preimageUnion_mono`,
  `Papers.arxiv_2211_14140.finite_preimageUnion`,
  `Papers.arxiv_2211_14140.isRegularPt_iff_mem_diff_preimageUnion`,
  `Papers.arxiv_2211_14140.mem_preimageInCompact_iff`
- `Papers.arxiv_2211_14140.iterate_eq_wordMap_of_forall_mem_openPiece`,
  `Papers.arxiv_2211_14140.exists_word_of_forall_notMem_singularSet`
- `Papers.arxiv_2211_14140.finite_itinerarySet`,
  `Papers.arxiv_2211_14140.mem_thickenedItinerarySet_iff`,
  `Papers.arxiv_2211_14140.finite_thickenedItinerarySet`,
  `Papers.arxiv_2211_14140.thickenedItinerarySet_mono`,
  `Papers.arxiv_2211_14140.mem_omegaCodingSet_iff`,
  `Papers.arxiv_2211_14140.isClosed_omegaCodingSet`

## Source correspondence

- Section 2 (`prelim`): foundational properties of the singular set $S_a$, singular connections,
  continuity intervals $X_i$, regularity away from $S_a$, singular preimage traces $D_a^{(n)}$,
  $Q_a^{(n)}$, $Q_a$, symbolic itineraries $\mathcal{I}_{\Phi, a}^{(n)}(\varepsilon)$, and the
  asymptotic coding set $\Omega_{\Phi, a}^\varepsilon$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14140

open Set Filter
open scoped NNReal Topology

/-! ### 1. Singular Sets and Singular Connections -/

section SingularSets

/-- The singular set $S_a$ is finite. -/
theorem finite_singularSet {k : ℕ} (a : Fin (k - 1) → ℝ) : (singularSet a).Finite := by
  rw [singularSet_def]
  exact Set.finite_range a

/-- Shifting breakpoints by $\delta$ translates the singular set by $\delta$. -/
theorem singularSet_shiftBreakpoints {k : ℕ} (a : Fin (k - 1) → ℝ) (δ : ℝ) :
    singularSet (shiftBreakpoints a δ) = (fun x ↦ x + δ) '' singularSet a := by
  ext y
  simp only [mem_singularSet_iff, Set.mem_image, shiftBreakpoints_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨a i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hy⟩ ↦ ⟨i, hy⟩⟩

/-- Pointwise breakpoint equation characterization of `HasSingularConnection`: there exist
$n \ge 1$, $\omega : \mathrm{Fin}\,n \to \mathrm{Fin}\,k$, and indices $i, j$ with
$\phi_\omega(a_i) = a_j$. -/
theorem hasSingularConnection_iff_exists_eq {k : ℕ} {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} :
    HasSingularConnection Φ a ↔
      ∃ (n : ℕ) (_ : 1 ≤ n) (ω : Fin n → Fin k) (i j : Fin (k - 1)), wordMap Φ ω (a i) = a j := by
  simp only [hasSingularConnection_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_image,
    mem_singularSet_iff]
  exact ⟨fun ⟨n, hn, ω, _, ⟨_, ⟨i, rfl⟩, rfl⟩, ⟨j, hj⟩⟩ ↦ ⟨n, hn, ω, i, j, hj.symm⟩,
    fun ⟨n, hn, ω, i, j, hij⟩ ↦ ⟨n, hn, ω, a j, ⟨a i, ⟨i, rfl⟩, hij⟩, ⟨j, rfl⟩⟩⟩

end SingularSets

/-! ### 2. Open Continuity Pieces and Piecewise Contraction Regularity -/

section OpenPieces

/-- For $k \ge 2$, the first open piece is $(-\infty, a_1)$. -/
theorem openPiece_first {k : ℕ} (hk : 2 ≤ k) (a : Fin (k - 1) → ℝ) :
    openPiece a ⟨0, by omega⟩ = Set.Iio (a ⟨0, by omega⟩) := by
  rw [openPiece_def, dite_eq_left hk]
  dsimp only
  rw [ite_eq_left rfl]

/-- For $k \ge 2$ and $1 \le i < k - 1$, the $i$-th open piece is $(a_{i-1}, a_i)$. -/
theorem openPiece_mid {k : ℕ} (hk : 2 ≤ k) (a : Fin (k - 1) → ℝ) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i < k - 1) :
    openPiece a ⟨i, by omega⟩ = Set.Ioo (a ⟨i - 1, by omega⟩) (a ⟨i, hi2⟩) := by
  rw [openPiece_def, dite_eq_left hk]
  dsimp only
  rw [ite_eq_right (by omega), dite_eq_left hi2]

/-- For $k \ge 2$, the last open piece is $(a_{k-1}, +\infty)$. -/
theorem openPiece_last {k : ℕ} (hk : 2 ≤ k) (a : Fin (k - 1) → ℝ) :
    openPiece a ⟨k - 1, by omega⟩ = Set.Ioi (a ⟨k - 2, by omega⟩) := by
  rw [openPiece_def, dite_eq_left hk]
  dsimp only
  rw [ite_eq_right (by omega), dite_eq_right (by omega)]

/-- Every `openPiece a i` is an open subset of $\mathbb{R}$. -/
theorem isOpen_openPiece {k : ℕ} (a : Fin (k - 1) → ℝ) (i : Fin k) : IsOpen (openPiece a i) := by
  rw [openPiece_def]
  split_ifs <;> simp [isOpen_Iio, isOpen_Ioo, isOpen_Ioi]

/-- Every `openPiece a i` is a convex subset of $\mathbb{R}$. -/
theorem convex_openPiece {k : ℕ} (a : Fin (k - 1) → ℝ) (i : Fin k) :
    Convex ℝ (openPiece a i) := by
  rw [openPiece_def]
  split_ifs <;> simp [convex_Iio, convex_Ioo, convex_Ioi, convex_univ]

private lemma lt_breakpoint_of_mem_openPiece {k : ℕ} (hk : 2 ≤ k) {a : Fin (k - 1) → ℝ}
    {i : Fin k} (hi : i.1 < k - 1) {x : ℝ} (hx : x ∈ openPiece a i) : x < a ⟨i.1, hi⟩ := by
  rw [openPiece_def, dite_eq_left hk] at hx
  by_cases h0 : i.1 = 0
  · rw [ite_eq_left h0] at hx
    have hfin : (⟨0, by omega⟩ : Fin (k - 1)) = ⟨i.1, hi⟩ := Fin.ext h0.symm
    rwa [← hfin]
  · rw [ite_eq_right h0, dite_eq_left hi] at hx
    exact hx.2

private lemma breakpoint_lt_of_mem_openPiece {k : ℕ} (hk : 2 ≤ k) {a : Fin (k - 1) → ℝ}
    {j : Fin k} (hj : 1 ≤ j.1) {y : ℝ} (hy : y ∈ openPiece a j) : a ⟨j.1 - 1, by omega⟩ < y := by
  have hj_bound : j.1 < k := j.2
  rw [openPiece_def, dite_eq_left hk, ite_eq_right (by omega)] at hy
  by_cases hj2 : j.1 < k - 1
  · rw [dite_eq_left hj2] at hy
    exact hy.1
  · rw [dite_eq_right hj2] at hy
    have hfin : (⟨k - 2, by omega⟩ : Fin (k - 1)) = ⟨j.1 - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [← hfin]

private lemma disjoint_openPiece_of_lt {k : ℕ} (hk : 2 ≤ k) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) {i j : Fin k} (hij : i < j) :
    Disjoint (openPiece a i) (openPiece a j) := by
  have ha' : StrictMono a := mem_omegaSimplex_iff.mp ha
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi_lt : i.1 < k - 1 := by omega
  have h1 : x < a ⟨i.1, hi_lt⟩ := lt_breakpoint_of_mem_openPiece hk hi_lt hxi
  have h2 : a ⟨j.1 - 1, by omega⟩ < x := breakpoint_lt_of_mem_openPiece hk (by omega) hxj
  have h3 : a ⟨i.1, hi_lt⟩ ≤ a ⟨j.1 - 1, by omega⟩ :=
    ha'.monotone (show i.1 ≤ j.1 - 1 by omega)
  linarith

/-- For $k \ge 2$ and $a \in \Omega_k$, the open pieces `openPiece a i` are pairwise disjoint. -/
theorem pairwise_disjoint_openPiece {k : ℕ} (hk : 2 ≤ k) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) :
    Pairwise fun i j : Fin k ↦ Disjoint (openPiece a i) (openPiece a j) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact disjoint_openPiece_of_lt hk ha hlt
  · exact (hij rfl).elim
  · exact (disjoint_openPiece_of_lt hk ha hgt).symm

/-- For $k \ge 2$ and $a \in \Omega_k$, the union of all open pieces equals $\mathbb{R} \setminus
S_a$. -/
theorem iUnion_openPiece_eq_compl_singularSet {k : ℕ} (hk : 2 ≤ k) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) :
    (⋃ i : Fin k, openPiece a i) = (singularSet a)ᶜ := by
  have ha' : StrictMono a := mem_omegaSimplex_iff.mp ha
  ext x
  simp only [Set.mem_iUnion, Set.mem_compl_iff, mem_singularSet_iff, not_exists]
  constructor
  · rintro ⟨i, hx⟩ m rfl
    have hi_bound : i.1 < k := i.2
    rw [openPiece_def, dite_eq_left hk] at hx
    by_cases h0 : i.1 = 0
    · rw [ite_eq_left h0] at hx
      exact hx.not_ge (ha'.monotone (Nat.zero_le m.1))
    · rw [ite_eq_right h0] at hx
      by_cases hi1 : i.1 < k - 1
      · rw [dite_eq_left hi1] at hx
        have hlt1 : i.1 - 1 < m.1 := (ha'.lt_iff_lt).mp hx.1
        have hlt2 : m.1 < i.1 := (ha'.lt_iff_lt).mp hx.2
        omega
      · rw [dite_eq_right hi1] at hx
        have hlt : k - 2 < m.1 := (ha'.lt_iff_lt).mp hx
        omega
  · intro hnot
    by_cases hfirst : x < a ⟨0, by omega⟩
    · exact ⟨⟨0, by omega⟩, by rwa [openPiece_first hk]⟩
    · by_cases hlast : a ⟨k - 2, by omega⟩ ≤ x
      · have hlast' : a ⟨k - 2, by omega⟩ < x := lt_of_le_of_ne hlast (hnot ⟨k - 2, by omega⟩)
        exact ⟨⟨k - 1, by omega⟩, by rwa [openPiece_last hk]⟩
      · push Not at hfirst hlast
        classical
        have hex : ∃ j : ℕ, ∃ hj : j < k - 1, x < a ⟨j, hj⟩ := ⟨k - 2, by omega, hlast⟩
        let j := Nat.find hex
        obtain ⟨hj_lt, hj_x⟩ := Nat.find_spec hex
        have hj_pos : 1 ≤ j := by
          by_contra! hj0
          have hfin : (⟨j, hj_lt⟩ : Fin (k - 1)) = ⟨0, by omega⟩ := Fin.ext (show j = 0 by omega)
          rw [hfin] at hj_x
          exact hfirst.not_gt hj_x
        have hprev_le : a ⟨j - 1, by omega⟩ ≤ x := by
          by_contra! hlt
          exact Nat.find_min hex (by omega) ⟨by omega, hlt⟩
        refine ⟨⟨j, by omega⟩, ?_⟩
        rw [openPiece_mid hk a hj_pos hj_lt]
        exact ⟨lt_of_le_of_ne hprev_le (hnot ⟨j - 1, by omega⟩), hj_x⟩

/-- On each open piece `openPiece a i`, the piecewise contraction $f_{\Phi, a}$ agrees with branch
$\Phi_i$. -/
theorem piecewiseContraction_eq_of_mem_openPiece {k : ℕ} (hk : 2 ≤ k) (Φ : Fin k → ℝ → ℝ)
    {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k) {i : Fin k} {x : ℝ}
    (hx : x ∈ openPiece a i) : piecewiseContraction Φ a x = Φ i x := by
  have hi_bound : i.1 < k := i.2
  rw [openPiece_def, dite_eq_left hk] at hx
  by_cases h0 : i.1 = 0
  · rw [ite_eq_left h0] at hx
    rw [show i = ⟨0, by omega⟩ from Fin.ext h0]
    exact piecewiseContraction_of_lt_first hk Φ ha hx
  · rw [ite_eq_right h0] at hx
    by_cases hi1 : i.1 < k - 1
    · rw [dite_eq_left hi1] at hx
      exact piecewiseContraction_of_mem_Ico hk Φ ha i.1 (by omega) hi1 ⟨hx.1.le, hx.2⟩
    · rw [dite_eq_right hi1] at hx
      rw [show i = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact piecewiseContraction_of_last_le hk Φ ha hx.le

/-- Any point in the closure of `openPiece a i` that does not belong to the singular set $S_a$ lies
in `openPiece a i`. -/
theorem closure_openPiece_diff_singularSet_subset_openPiece {k : ℕ} (a : Fin (k - 1) → ℝ)
    (i : Fin k) : closure (openPiece a i) \ singularSet a ⊆ openPiece a i := by
  rintro x ⟨hx_cl, hx_ns⟩
  rw [mem_singularSet_iff, not_exists] at hx_ns
  rw [openPiece_def] at hx_cl ⊢
  split_ifs at hx_cl ⊢ with hk h0 hi1
  · rw [closure_Iio, Set.mem_Iic] at hx_cl
    exact lt_of_le_of_ne hx_cl fun h ↦ hx_ns ⟨0, by omega⟩ h.symm
  · have hx_icc := closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc hx_cl
    exact ⟨lt_of_le_of_ne hx_icc.1 fun h ↦ hx_ns ⟨i.1 - 1, by omega⟩ h,
      lt_of_le_of_ne hx_icc.2 fun h ↦ hx_ns ⟨i.1, hi1⟩ h.symm⟩
  · rw [closure_Ioi, Set.mem_Ici] at hx_cl
    exact lt_of_le_of_ne hx_cl fun h ↦ hx_ns ⟨k - 2, by omega⟩ h
  · exact Set.mem_univ x

/-- For $k \ge 2$, a hyperbolic IFS $\Phi$, and $a \in \Omega_k$, the piecewise contraction
$f_{\Phi, a}$ is continuous at every point $x \notin S_a$. -/
theorem continuousAt_piecewiseContraction_of_notMem_singularSet {k : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) {x : ℝ} (hx : x ∉ singularSet a) :
    ContinuousAt (piecewiseContraction Φ a) x := by
  have hx_mem : x ∈ ⋃ i : Fin k, openPiece a i := by
    rwa [iUnion_openPiece_eq_compl_singularSet hk ha]
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_mem
  refine (hΦ.continuous i).continuousAt.congr ?_
  exact Filter.eventually_of_mem ((isOpen_openPiece a i).mem_nhds hxi) fun y hy ↦
    (piecewiseContraction_eq_of_mem_openPiece hk Φ ha hy).symm

end OpenPieces

/-! ### 3. Singular Preimage Levels, Cumulative Unions, and Compact Trace -/

section PreimageTraces

/-- Membership characterization for `preimageLevel`: $x \in D_a^{(n)} \iff f_{\Phi, a}^n(x) \in
S_a$. -/
theorem mem_preimageLevel_iff {k : ℕ} {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} {n : ℕ} {x : ℝ} :
    x ∈ preimageLevel Φ a n ↔ (piecewiseContraction Φ a)^[n] x ∈ singularSet a := by
  rw [preimageLevel_def]
  rfl

/-- For an injective IFS $\Phi$, each singular preimage level $D_a^{(n)}$ is finite. -/
theorem finite_preimageLevel {k : ℕ} {Φ : Fin k → ℝ → ℝ} (hΦ : IsInjectiveIFS Φ)
    (a : Fin (k - 1) → ℝ) (n : ℕ) : (preimageLevel Φ a n).Finite := by
  by_cases hk : 0 < k
  · induction n with
    | zero =>
      rw [preimageLevel_zero]
      exact finite_singularSet a
    | succ n ih =>
      rw [preimageLevel_succ]
      refine (Set.finite_iUnion fun i : Fin k ↦ ih.preimage (hΦ.injective i).injOn).subset
        fun x hx ↦ ?_
      obtain ⟨i, hi⟩ := exists_branch_eq_piecewiseContraction hk Φ a x
      exact Set.mem_iUnion.mpr ⟨i, by simpa [Set.mem_preimage, ← hi] using hx⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    have hempty : singularSet a = ∅ := by ext x; simp
    rw [preimageLevel_def, hempty, Set.preimage_empty]
    exact Set.finite_empty

/-- Membership characterization for `preimageUnion`. -/
theorem mem_preimageUnion_iff {k : ℕ} {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} {n : ℕ} {x : ℝ} :
    x ∈ preimageUnion Φ a n ↔ ∃ i < n, x ∈ preimageLevel Φ a i := by
  rw [preimageUnion_def]
  simp

/-- Empty base union $Q_a^{(0)} = \emptyset$. -/
@[simp]
theorem preimageUnion_zero {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) :
    preimageUnion Φ a 0 = ∅ := by
  rw [preimageUnion_def]
  simp

/-- Step decomposition $Q_a^{(n+1)} = Q_a^{(n)} \cup D_a^{(n)}$. -/
theorem preimageUnion_succ {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ) :
    preimageUnion Φ a (n + 1) = preimageUnion Φ a n ∪ preimageLevel Φ a n := by
  ext x
  simp only [mem_preimageUnion_iff, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, hx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact Or.inl ⟨i, hlt, hx⟩
    · exact Or.inr hx
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
    · exact ⟨n, Nat.lt_succ_self n, hx⟩

/-- Monotonicity of $n \mapsto Q_a^{(n)}$. -/
theorem preimageUnion_mono {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) :
    Monotone (preimageUnion Φ a) := fun _ _ hmn _ hx ↦ by
  rw [mem_preimageUnion_iff] at hx ⊢
  obtain ⟨i, hi, hxi⟩ := hx
  exact ⟨i, lt_of_lt_of_le hi hmn, hxi⟩

/-- For an injective IFS $\Phi$, each cumulative preimage set $Q_a^{(n)}$ is finite. -/
theorem finite_preimageUnion {k : ℕ} {Φ : Fin k → ℝ → ℝ} (hΦ : IsInjectiveIFS Φ)
    (a : Fin (k - 1) → ℝ) (n : ℕ) : (preimageUnion Φ a n).Finite := by
  rw [preimageUnion_def]
  exact (Set.finite_lt_nat n).biUnion fun i _ ↦ finite_preimageLevel hΦ a i

/-- Equivalence between $n$-regularity and membership in $K_\Phi \setminus Q_a^{(n)}$. -/
theorem isRegularPt_iff_mem_diff_preimageUnion {k : ℕ} {Φ : Fin k → ℝ → ℝ}
    {a : Fin (k - 1) → ℝ} {n : ℕ} {x : ℝ} :
    IsRegularPt Φ a n x ↔ x ∈ attractingInterval Φ \ preimageUnion Φ a n := by
  simp [isRegularPt_iff, mem_preimageUnion_iff, mem_preimageLevel_iff]

/-- Membership characterization for `preimageInCompact`: $x \in Q_a$ if and only if $x \in K_\Phi$
and $x \in D_a^{(i)}$ for some $i \in \mathbb{N}$. -/
theorem mem_preimageInCompact_iff {k : ℕ} {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} {x : ℝ} :
    x ∈ preimageInCompact Φ a ↔ x ∈ attractingInterval Φ ∧ ∃ i : ℕ, x ∈ preimageLevel Φ a i := by
  simp only [preimageInCompact_def, Set.mem_inter_iff, Set.mem_iUnion, mem_preimageUnion_iff]
  exact ⟨fun ⟨⟨_, i, _, hxi⟩, hxK⟩ ↦ ⟨hxK, i, hxi⟩,
    fun ⟨hxK, i, hxi⟩ ↦ ⟨⟨i + 1, i, Nat.lt_succ_self i, hxi⟩, hxK⟩⟩

end PreimageTraces

/-! ### 4. Symbolic Itineraries, Thickened Itinerary Sets, and $\omega$-Coding Sets -/

section SymbolicCoding

/-- If the first $n$ iterates of $x$ under $f_{\Phi, a}$ visit the open pieces
$X_{\omega(0)}, \dots, X_{\omega(n-1)}$ with $k \ge 2$ and $a \in \Omega_k$, then
$f_{\Phi, a}^n(x) = \phi_\omega(x)$. -/
theorem iterate_eq_wordMap_of_forall_mem_openPiece {k n : ℕ} (hk : 2 ≤ k) (Φ : Fin k → ℝ → ℝ)
    {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k) {ω : Fin n → Fin k} {x : ℝ}
    (h : ∀ j : Fin n, (piecewiseContraction Φ a)^[j.1] x ∈ openPiece a (ω j)) :
    (piecewiseContraction Φ a)^[n] x = wordMap Φ ω x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_mem : (piecewiseContraction Φ a)^[n] x ∈ openPiece a (ω (Fin.last n)) := h (Fin.last n)
    rw [Function.iterate_succ_apply', wordMap_succ_last,
      piecewiseContraction_eq_of_mem_openPiece hk Φ ha hn_mem, ih (fun j ↦ h j.castSucc)]
    rfl

/-- For $k \ge 2$ and $a \in \Omega_k$, if the first $r$ iterates of $y$ under $f_{\Phi, a}$ avoid
the singular set $S_a$, then there exists a word $\omega : \mathrm{Fin}\,r \to \mathrm{Fin}\,k$
whose open pieces $X_{\omega(j)}$ contain $f_{\Phi, a}^j(y)$ for $0 \le j < r$ and satisfy
$f_{\Phi, a}^r(y) = \phi_\omega(y)$. -/
theorem exists_word_of_forall_notMem_singularSet {k r : ℕ} (hk : 2 ≤ k)
    (Φ : Fin k → ℝ → ℝ) {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k) {y : ℝ}
    (hreg : ∀ j < r, (piecewiseContraction Φ a)^[j] y ∉ singularSet a) :
    ∃ ω : Fin r → Fin k, (∀ j : Fin r, (piecewiseContraction Φ a)^[j.1] y ∈ openPiece a (ω j)) ∧
      (piecewiseContraction Φ a)^[r] y = wordMap Φ ω y := by
  classical
  have hunion : ∀ j : Fin r, (piecewiseContraction Φ a)^[j.1] y ∈ ⋃ i : Fin k, openPiece a i :=
    fun j ↦ by rw [iUnion_openPiece_eq_compl_singularSet hk ha]; exact hreg j.1 j.2
  exact ⟨fun j ↦ Classical.choose (Set.mem_iUnion.mp (hunion j)),
    fun j ↦ Classical.choose_spec (Set.mem_iUnion.mp (hunion j)),
    iterate_eq_wordMap_of_forall_mem_openPiece hk Φ ha
      fun j ↦ Classical.choose_spec (Set.mem_iUnion.mp (hunion j))⟩

/-- The itinerary set $\mathcal{I}_{\Phi, a}^{(n)}$ is finite. -/
theorem finite_itinerarySet {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ) :
    (itinerarySet Φ a n).Finite := Set.toFinite _

/-- Membership characterization for `thickenedItinerarySet`. -/
theorem mem_thickenedItinerarySet_iff {k : ℕ} {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} {n : ℕ}
    {ε : ℝ} {ω : Fin n → Fin k} :
    ω ∈ thickenedItinerarySet Φ a n ε ↔
      ∃ δ ∈ Set.Icc (-ε) ε, ω ∈ itinerarySet Φ (shiftBreakpoints a δ) n := by
  rw [thickenedItinerarySet_def]
  simp

/-- The thickened itinerary set $\mathcal{I}_{\Phi, a}^{(n)}(\varepsilon)$ is finite. -/
theorem finite_thickenedItinerarySet {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ)
    (ε : ℝ) : (thickenedItinerarySet Φ a n ε).Finite := Set.toFinite _

/-- Monotonicity of $\varepsilon \mapsto \mathcal{I}_{\Phi, a}^{(n)}(\varepsilon)$. -/
theorem thickenedItinerarySet_mono {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (n : ℕ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    thickenedItinerarySet Φ a n ε₁ ⊆ thickenedItinerarySet Φ a n ε₂ := by
  rw [thickenedItinerarySet_def, thickenedItinerarySet_def]
  exact Set.biUnion_mono (Set.Icc_subset_Icc (neg_le_neg hε) hε) fun _ _ ↦ Subset.rfl

/-- Membership characterization for `omegaCodingSet`. -/
theorem mem_omegaCodingSet_iff {k : ℕ} {Φ : Fin k → ℝ → ℝ} {a : Fin (k - 1) → ℝ} {ε x : ℝ} :
    x ∈ omegaCodingSet Φ a ε ↔ ∀ m : ℕ, 1 ≤ m →
      x ∈ closure (⋃ (n : ℕ) (_ : m ≤ n) (ω ∈ thickenedItinerarySet Φ a n ε),
        ({wordMap Φ ω 0} : Set ℝ)) := by
  rw [omegaCodingSet_def]
  simp

/-- The asymptotic coding set $\Omega_{\Phi, a}^\varepsilon$ is closed. -/
theorem isClosed_omegaCodingSet {k : ℕ} (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ) (ε : ℝ) :
    IsClosed (omegaCodingSet Φ a ε) := by
  rw [omegaCodingSet_def]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

end SymbolicCoding

end Papers.arxiv_2211_14140

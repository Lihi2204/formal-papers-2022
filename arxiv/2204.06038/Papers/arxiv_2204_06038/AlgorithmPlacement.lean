module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rory McClenagan, "Perfectly packing a cube
   by cubes of nearly harmonic sidelength", arXiv:2204.06038, https://arxiv.org/abs/2204.06038v1,
   DOI: https://doi.org/10.4153/s0008439523000140. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06038.PackingDefs

/-!
# Brick-Packing Algorithm: Mixed-Radix Indexing, Cube Placement, and Disjointness

This module formalizes the explicit cube placement algorithm of Section 4 of
McClenagan (`arXiv:2204.06038`):

1. Mixed-radix bijection `(∀ k : Fin d, Fin (M k)) ≃ Fin (∏ k, M k)` and reverse-lexicographic
   monotonicity.
2. Non-increasing cube sidelength ordering `sortedCubeWidth`.
3. Explicit corner coordinates `algoCorner` (`x^k_{\vec{i}}`) and placed cubes `algoCube`
   (`C_{\vec{i}}`).
4. Configuration compatibility (`algoCube_isConfigurationOf`), box containment bounds
   (`algoCorner_nonneg`, `algoCorner_add_width_le`, `algoCube_subset_originBrick`), adjacent
   cube contact along coordinate axes (`algoCorner_update_succ`, `algoCube_coord_inter_succ`,
   Claim (i)), disjointness of interiors (`algoCube_disjoint_interior_of_le` and
   `algoCube_coord_inter_subsingleton_of_le` for Claim (ii) and all coordinatewise-comparable
   pairs, `algoCube_isBrickPacking_of_dim_le_two` for `d ≤ 2`, and
   `algoCube_isBrickPacking_of_discrepancy_eq_zero`), and the lattice approximation estimate
   (`abs_algoCorner_sub_mul_le`, equation `\label{pack-lattice}`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Mixed-radix indexing: `MProd`, `mixedRadixWeight`, `mixedRadixEquiv`,
  `mixedRadixEquiv_lt_of_exists_lt`, `mixedRadixEquiv_le_of_forall_le`.
* Descending cube widths: `sortDescPerm`, `sortedCubeWidth`, `sortedCubeWidth_pos`,
  `sortedCubeWidth_le_max`, `sortedCubeWidth_zero_eq_max`, `min_le_sortedCubeWidth`,
  `sortedCubeWidth_anti_of_revLex`, `sortedCubeWidth_anti_le`.
* Cube placement and packing: `algoCorner`, `algoCube`, `algoCube_isConfigurationOf`,
  `algoCorner_nonneg`, `algoCorner_add_width_le`, `algoCube_subset_originBrick`,
  `algoCorner_update_succ`, `algoCube_coord_inter_succ`, `algoCube_disjoint_interior_of_le`,
  `algoCube_coord_inter_subsingleton_of_le`, `algoCube_isBrickPacking_of_dim_le_two`,
  `algoCube_isBrickPacking_of_discrepancy_eq_zero`, `abs_algoCorner_sub_mul_le`.

## Source correspondence

* `main.tex` Section 4, equations for
  `n_{i_1,\dots,i_d}` and `x^k_{\vec{i}}`, equation `\label{pack-lattice}`, Figure `fig-C_i`,
  and Claims (i)–(ii).

## Formalization notes

* In `main.tex:231–279` (`arXiv:2204.06038v1`, Section 4), Claims (i)–(ii)
  establish disjoint interiors for adjacent pairs `\vec{i}` and `\vec{i} + \vec{e}`
  (`\vec{e} \in \{0, 1\}^d \setminus \{0\}`), and in fact hold unconditionally for all
  coordinatewise-comparable pairs `\vec{i} \le \vec{j}` (`algoCube_disjoint_interior_of_le`) as
  well as for all pairs when `d ≤ 2` (`algoCube_isBrickPacking_of_dim_le_two`). For `d ≥ 3` and
  `ε > 0`, diagonal incomparable pairs such as `\vec{i} = (1, 0, 1)` and `\vec{j} = (0, 1, 1)`
  can overlap by `O(ε w)` under the unperturbed formula `x^k_{\vec{i}}` (verified by
  `exists_dim_three_algoCube_not_isBrickPacking`; see `Papers/arxiv_2204_06038/README.md`,
  `## Formalization Notes`), whereas Theorem `\label{r-pack}` holds in full generality via the
  overlap-free placements in `BrickPackingTheorem.lean` and `ZeroDeltaPacking.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2204_06038

/-! ### Mixed-radix indexing and reverse-lexicographic order -/

section MixedRadix

/-- Total number of grid cells `∏ k, M k`. -/
def MProd {d : ℕ} (M : Fin d → ℕ) : ℕ := ∏ k : Fin d, M k
theorem MProd_def {d : ℕ} (M : Fin d → ℕ) : MProd M = ∏ k : Fin d, M k := rfl
theorem MProd_pos {d : ℕ} {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k) : 0 < MProd M :=
  Finset.prod_pos fun k _ ↦ hM k

/-- Mixed-radix place value `∏_{r < k} M r` at coordinate `k`. -/
def mixedRadixWeight {d : ℕ} (M : Fin d → ℕ) (k : Fin d) : ℕ :=
  ∏ r ∈ Finset.univ.filter (· < k), M r
theorem mixedRadixWeight_def {d : ℕ} (M : Fin d → ℕ) (k : Fin d) :
    mixedRadixWeight M k = ∏ r ∈ Finset.univ.filter (· < k), M r := rfl
theorem mixedRadixWeight_pos {d : ℕ} {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k) (k : Fin d) :
    0 < mixedRadixWeight M k :=
  Finset.prod_pos fun r _ ↦ hM r

/-- Mixed-radix integer value `∑ k, (i k : ℕ) * ∏_{r < k} M r`. -/
def mixedRadixVal {d : ℕ} (M : Fin d → ℕ) (i : ∀ k : Fin d, Fin (M k)) : ℕ :=
  ∑ k : Fin d, (i k : ℕ) * mixedRadixWeight M k

private theorem mixedRadixWeight_castSucc {m : ℕ} (M : Fin (m + 1) → ℕ) (k : Fin m) :
    mixedRadixWeight M k.castSucc = mixedRadixWeight (Fin.init M) k := by
  simp only [mixedRadixWeight_def, Fin.init]
  symm
  refine Finset.prod_bij (fun (r : Fin m) _ ↦ r.castSucc)
    (fun r hr ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ (r.castSucc),
        Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
    (fun (s : Fin (m + 1)) hs ↦ ?_) (fun _ _ ↦ rfl)
  have hslt : s < k.castSucc := (Finset.mem_filter.mp hs).2
  have hsne : s ≠ Fin.last m := fun h ↦ by subst h; exact not_lt_of_ge (Fin.le_last _) hslt
  obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hsne
  exact ⟨r, Finset.mem_filter.mpr
    ⟨Finset.mem_univ r, Fin.castSucc_lt_castSucc_iff.mp hslt⟩, rfl⟩

private theorem mixedRadixWeight_last {m : ℕ} (M : Fin (m + 1) → ℕ) :
    mixedRadixWeight M (Fin.last m) = MProd (Fin.init M) := by
  simp only [mixedRadixWeight_def, MProd_def, Fin.init]
  symm
  refine Finset.prod_bij (fun (r : Fin m) _ ↦ r.castSucc)
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ (r.castSucc), Fin.castSucc_lt_last r⟩)
    (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
    (fun (s : Fin (m + 1)) hs ↦ ?_) (fun _ _ ↦ rfl)
  have hsne : s ≠ Fin.last m := (Finset.mem_filter.mp hs).2.ne
  obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hsne
  exact ⟨r, Finset.mem_univ r, rfl⟩

private theorem mixedRadixVal_succ {m : ℕ} (M : Fin (m + 1) → ℕ)
    (i : ∀ k : Fin (m + 1), Fin (M k)) :
    mixedRadixVal M i =
      mixedRadixVal (Fin.init M) (fun k ↦ i k.castSucc) +
        (i (Fin.last m) : ℕ) * MProd (Fin.init M) := by
  simp only [mixedRadixVal]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [mixedRadixWeight_castSucc]
  · rw [mixedRadixWeight_last]

theorem mixedRadixVal_lt {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (i : ∀ k : Fin d, Fin (M k)) : mixedRadixVal M i < MProd M := by
  induction d with
  | zero => simp [mixedRadixVal, MProd_def]
  | succ m ih =>
    have hprod : MProd M = MProd (Fin.init M) * M (Fin.last m) := Fin.prod_univ_castSucc M
    rw [mixedRadixVal_succ, hprod]
    have ha : mixedRadixVal (Fin.init M) (fun k ↦ i k.castSucc) < MProd (Fin.init M) :=
      ih (Fin.init M) (fun k ↦ hM k.castSucc) (fun k ↦ i k.castSucc)
    have hb : (i (Fin.last m) : ℕ) < M (Fin.last m) := (i (Fin.last m)).isLt
    nlinarith

theorem mixedRadixVal_injective {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k) :
    Function.Injective (mixedRadixVal M) := by
  induction d with
  | zero => intro i j _; ext k; exact k.elim0
  | succ m ih =>
    intro i j hij
    rw [mixedRadixVal_succ, mixedRadixVal_succ] at hij
    have ha₁ := mixedRadixVal_lt (Fin.init M) (fun k ↦ hM k.castSucc) (fun k ↦ i k.castSucc)
    have ha₂ := mixedRadixVal_lt (Fin.init M) (fun k ↦ hM k.castSucc) (fun k ↦ j k.castSucc)
    have hlast : (i (Fin.last m) : ℕ) = (j (Fin.last m) : ℕ) := by
      by_contra hne
      rcases lt_trichotomy (i (Fin.last m) : ℕ) (j (Fin.last m) : ℕ) with hlt | heq | hgt
      · nlinarith
      · exact hne heq
      · nlinarith
    have hinit : mixedRadixVal (Fin.init M) (fun k ↦ i k.castSucc) =
        mixedRadixVal (Fin.init M) (fun k ↦ j k.castSucc) := by nlinarith
    have hinit_eq := ih (Fin.init M) (fun k ↦ hM k.castSucc) hinit
    ext k
    refine Fin.lastCases ?_ (fun r ↦ congrArg Fin.val (congrFun hinit_eq r)) k
    exact hlast

/-- Explicit mixed-radix bijection `(∀ k : Fin d, Fin (M k)) ≃ Fin (∏ k, M k)` sending
`i` to `∑ k, (i k : ℕ) * ∏_{r < k} M r`. -/
noncomputable def mixedRadixEquiv {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k) :
    (∀ k : Fin d, Fin (M k)) ≃ Fin (∏ k : Fin d, M k) :=
  Equiv.ofBijective
    (fun i ↦ ⟨mixedRadixVal M i, mixedRadixVal_lt M hM i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ mixedRadixVal_injective M hM (Fin.mk.inj h),
       by simp [Fintype.card_pi]⟩)

@[simp, grind =] theorem mixedRadixEquiv_apply_val {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (i : ∀ k : Fin d, Fin (M k)) :
    (mixedRadixEquiv M hM i : ℕ) =
      ∑ k : Fin d, (i k : ℕ) * ∏ r ∈ Finset.univ.filter (· < k), M r := rfl

theorem mixedRadixEquiv_zero {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k) :
    (mixedRadixEquiv M hM (fun k ↦ ⟨0, hM k⟩) : ℕ) = 0 := by
  simp [mixedRadixEquiv_apply_val]

@[simp] theorem mixedRadixEquiv_symm_zero {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k) :
    (mixedRadixEquiv M hM).symm ⟨0, MProd_pos hM⟩ = fun k ↦ ⟨0, hM k⟩ := by
  apply (mixedRadixEquiv M hM).injective
  ext; simp

/-- Reverse-lexicographic strict monotonicity of mixed-radix indices: if `i` and `j` agree on all
coordinates `r > k` and `(i k : ℕ) < (j k : ℕ)`, then `mixedRadixEquiv` strictly increases. -/
theorem mixedRadixEquiv_lt_of_exists_lt {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    {i j : ∀ k : Fin d, Fin (M k)}
    (h : ∃ k : Fin d, (i k : ℕ) < (j k : ℕ) ∧ ∀ r : Fin d, k < r → i r = j r) :
    (mixedRadixEquiv M hM i : ℕ) < (mixedRadixEquiv M hM j : ℕ) := by
  change mixedRadixVal M i < mixedRadixVal M j
  induction d with
  | zero => obtain ⟨k, _⟩ := h; exact k.elim0
  | succ m ih =>
    obtain ⟨k, hlt, hgt⟩ := h
    rw [mixedRadixVal_succ, mixedRadixVal_succ]
    revert hlt hgt
    refine Fin.lastCases ?_ ?_ k
    · intro hlt _
      have ha : mixedRadixVal (Fin.init M) (fun r ↦ i r.castSucc) < MProd (Fin.init M) :=
        mixedRadixVal_lt (Fin.init M) (fun r ↦ hM r.castSucc) (fun r ↦ i r.castSucc)
      nlinarith
    · intro k₀ hlt hgt
      have hlast : i (Fin.last m) = j (Fin.last m) := hgt (Fin.last m) (Fin.castSucc_lt_last k₀)
      have hinit : mixedRadixVal (Fin.init M) (fun r ↦ i r.castSucc) <
          mixedRadixVal (Fin.init M) (fun r ↦ j r.castSucc) :=
        ih (Fin.init M) (fun r ↦ hM r.castSucc)
          ⟨k₀, hlt, fun r hr ↦ hgt r.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hr)⟩
      rw [hlast]
      omega

/-- Coordinatewise `≤` implies `≤` in the mixed-radix ordering. -/
theorem mixedRadixEquiv_le_of_forall_le {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    {i j : ∀ k : Fin d, Fin (M k)} (h : ∀ r : Fin d, (i r : ℕ) ≤ (j r : ℕ)) :
    (mixedRadixEquiv M hM i : ℕ) ≤ (mixedRadixEquiv M hM j : ℕ) := by
  classical
  by_cases hij : i = j
  · subst hij; exact le_rfl
  · let S : Finset (Fin d) := Finset.univ.filter (fun r : Fin d ↦ i r ≠ j r)
    have hS : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hij; funext r
      by_contra hne
      have hr : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hempty] at hr; exact Finset.notMem_empty r hr
    let k := S.max' hS
    have hk_mem : k ∈ S := Finset.max'_mem S hS
    have hkne : (i k : ℕ) ≠ (j k : ℕ) := fun heq ↦ (Finset.mem_filter.mp hk_mem).2 (Fin.ext heq)
    refine (mixedRadixEquiv_lt_of_exists_lt M hM
      ⟨k, lt_of_le_of_ne (h k) hkne, fun r hr ↦ ?_⟩).le
    by_contra hne
    have hle : r ≤ k := Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    exact not_lt_of_ge hle hr

theorem mixedRadixEquiv_zero_le {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (i : ∀ k : Fin d, Fin (M k)) :
    (mixedRadixEquiv M hM (fun k ↦ ⟨0, hM k⟩) : ℕ) ≤ (mixedRadixEquiv M hM i : ℕ) :=
  mixedRadixEquiv_le_of_forall_le M hM fun _ ↦ Nat.zero_le _

end MixedRadix

/-! ### Non-increasing cube width ordering -/

section DescendingWidth

/-- Permutation sorting `Fin (∏ k, M k)` in non-increasing order of `(C n).width`. -/
noncomputable def sortDescPerm {d : ℕ} (M : Fin d → ℕ)
    (C : Fin (∏ k, M k) → Brick d) : Equiv.Perm (Fin (∏ k, M k)) :=
  Tuple.sort (fun n ↦ -(C n).width)

theorem sortDescPerm_def {d : ℕ} (M : Fin d → ℕ) (C : Fin (∏ k, M k) → Brick d) :
    sortDescPerm M C = Tuple.sort (fun n ↦ -(C n).width) := rfl

theorem sortDescPerm_antitone {d : ℕ} (M : Fin d → ℕ) (C : Fin (∏ k, M k) → Brick d) :
    Antitone (fun n : Fin (∏ k, M k) ↦ (C (sortDescPerm M C n)).width) := by
  intro a b hab
  have hmon := Tuple.monotone_sort (fun n : Fin (∏ k, M k) ↦ -(C n).width) hab
  dsimp only [Function.comp_apply] at hmon
  change -(C (sortDescPerm M C a)).width ≤ -(C (sortDescPerm M C b)).width at hmon
  linarith

/-- Width `w_{\vec{i}}` of the cube assigned to grid index `i` in non-increasing order. -/
noncomputable def sortedCubeWidth {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) : ℝ :=
  (C (sortDescPerm M C (mixedRadixEquiv M hM i))).width

theorem sortedCubeWidth_def {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) :
    sortedCubeWidth M hM C i = (C (sortDescPerm M C (mixedRadixEquiv M hM i))).width := rfl

theorem sortedCubeWidth_pos {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (i : ∀ k : Fin d, Fin (M k)) :
    0 < sortedCubeWidth M hM C i :=
  (C _).width_pos hd

theorem sortedCubeWidth_nonneg {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) :
    0 ≤ sortedCubeWidth M hM C i :=
  (C _).width_nonneg

theorem sortedCubeWidth_le_max {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) :
    have : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
    sortedCubeWidth M hM C i ≤ brickMaxWidth C := by
  have _ : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  exact width_le_brickMaxWidth C _

theorem sortedCubeWidth_zero_eq_max {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) :
    have : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
    sortedCubeWidth M hM C (fun k ↦ ⟨0, hM k⟩) = brickMaxWidth C := by
  have _ : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  refine le_antisymm (sortedCubeWidth_le_max M hM C _) ?_
  obtain ⟨n₀, hn₀⟩ := exists_width_eq_brickMaxWidth C
  let m₀ := (sortDescPerm M C).symm n₀
  have hle : mixedRadixEquiv M hM (fun k ↦ ⟨0, hM k⟩) ≤ m₀ := by
    rw [Fin.le_def, mixedRadixEquiv_zero]; exact Nat.zero_le _
  have hanti := sortDescPerm_antitone M C hle
  change (C (sortDescPerm M C m₀)).width ≤ sortedCubeWidth M hM C (fun k ↦ ⟨0, hM k⟩) at hanti
  rwa [Equiv.apply_symm_apply, hn₀] at hanti

theorem min_le_sortedCubeWidth {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) :
    have : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
    brickMinWidth C ≤ sortedCubeWidth M hM C i := by
  have _ : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  exact brickMinWidth_le_width C _

theorem sortedCubeWidth_anti_of_revLex {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) {i j : ∀ k : Fin d, Fin (M k)}
    (hij : (mixedRadixEquiv M hM i : ℕ) ≤ (mixedRadixEquiv M hM j : ℕ)) :
    sortedCubeWidth M hM C j ≤ sortedCubeWidth M hM C i :=
  sortDescPerm_antitone M C (Fin.mk_le_mk.mpr hij)

theorem sortedCubeWidth_anti_le {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) {i j : ∀ k : Fin d, Fin (M k)}
    (h : ∀ r : Fin d, (i r : ℕ) ≤ (j r : ℕ)) :
    sortedCubeWidth M hM C j ≤ sortedCubeWidth M hM C i :=
  sortedCubeWidth_anti_of_revLex M hM C (mixedRadixEquiv_le_of_forall_le M hM h)

theorem sortedCubeWidth_anti_of_exists_lt {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) {i j : ∀ k : Fin d, Fin (M k)}
    (h : ∃ k : Fin d, (i k : ℕ) < (j k : ℕ) ∧ ∀ r : Fin d, k < r → i r = j r) :
    sortedCubeWidth M hM C j ≤ sortedCubeWidth M hM C i :=
  sortedCubeWidth_anti_of_revLex M hM C (mixedRadixEquiv_lt_of_exists_lt M hM h).le

end DescendingWidth

/-! ### Explicit cube placement coordinates and packing properties -/

section AlgorithmPlacement

private def prefixSliceIdx {d : ℕ} {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) (r : Fin (M k)) : ∀ j : Fin d, Fin (M j) :=
  fun j ↦ if j < k then i j else if hj : j = k then hj ▸ r else ⟨0, hM j⟩

private theorem prefixSliceIdx_le_update {d : ℕ} {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) (r : Fin (M k)) (j : Fin d) :
    (prefixSliceIdx hM i k r j : ℕ) ≤ (Function.update i k r j : ℕ) := by
  dsimp only [prefixSliceIdx]
  split_ifs with hlt heq
  · rw [Function.update_of_ne (ne_of_lt hlt)]
  · subst heq; simp
  · exact Nat.zero_le _

/-- Lower corner coordinate `x^k_{\vec{i}}` of cube `C_{\vec{i}}` along axis `k`
(`main.tex` Section 4). -/
noncomputable def algoCorner {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) : ℝ :=
  (∑ r : Fin (M k), sortedCubeWidth M hM C
    (fun j ↦ if j < k then i j else if hj : j = k then hj ▸ r else ⟨0, hM j⟩)) -
  (∑ r ∈ Finset.univ.filter (fun r : Fin (M k) ↦ (i k : ℕ) ≤ (r : ℕ)),
    sortedCubeWidth M hM C (Function.update i k r))

theorem algoCorner_def {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    algoCorner M hM C i k =
      (∑ r : Fin (M k), sortedCubeWidth M hM C
        (fun j ↦ if j < k then i j else if hj : j = k then hj ▸ r else ⟨0, hM j⟩)) -
      (∑ r ∈ Finset.univ.filter (fun r : Fin (M k) ↦ (i k : ℕ) ≤ (r : ℕ)),
        sortedCubeWidth M hM C (Function.update i k r)) := rfl

/-- Placed cube `C_{\vec{i}} = [x^1_{\vec{i}}, x^1_{\vec{i}} + w_{\vec{i}}] × ⋯` in `ℝ^d`. -/
noncomputable def algoCube {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (i : ∀ k : Fin d, Fin (M k)) : Brick d :=
  Brick.cube d (algoCorner M hM C i) (sortedCubeWidth M hM C i)
    (sortedCubeWidth_pos M hM C hd i)

theorem algoCube_def {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (i : ∀ k : Fin d, Fin (M k)) :
    algoCube M hM C hd i = Brick.cube d (algoCorner M hM C i) (sortedCubeWidth M hM C i)
      (sortedCubeWidth_pos M hM C hd i) := rfl

@[simp, grind =] theorem lower_algoCube {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    (algoCube M hM C hd i).lower k = algoCorner M hM C i k := rfl

@[simp, grind =] theorem upper_algoCube {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    (algoCube M hM C hd i).upper k = algoCorner M hM C i k + sortedCubeWidth M hM C i := rfl

@[simp, grind =] theorem sideLen_algoCube {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    (algoCube M hM C hd i).sideLen k = sortedCubeWidth M hM C i := by
  simp [algoCube_def]

@[simp, grind =] theorem width_algoCube {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (i : ∀ k : Fin d, Fin (M k)) :
    (algoCube M hM C hd i).width = sortedCubeWidth M hM C i := by
  simp [algoCube_def, hd]

@[simp] theorem isCube_algoCube {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (i : ∀ k : Fin d, Fin (M k)) :
    (algoCube M hM C hd i).IsCube := by
  simp [algoCube_def]

/-- Reindexed by the descending width permutation, `algoCube` is a configuration of `C`. -/
theorem algoCube_isConfigurationOf {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (hcube : ∀ n, (C n).IsCube) :
    IsConfigurationOf C
      (fun n ↦ algoCube M hM C hd
        (((mixedRadixEquiv M hM).trans (sortDescPerm M C)).symm n)) := by
  rw [isConfigurationOf_iff_forall_isCube_and_width_eq hd hcube]
  intro n
  refine ⟨isCube_algoCube M hM C hd _, ?_⟩
  simp [width_algoCube, sortedCubeWidth_def]

/-- `algoCube` is a configuration of the non-increasingly sorted cube family `C ∘ sortDescPerm`. -/
theorem algoCube_isConfigurationOf_sorted {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (hcube : ∀ n, (C n).IsCube) :
    IsConfigurationOf (C ∘ sortDescPerm M C)
      (fun n ↦ algoCube M hM C hd ((mixedRadixEquiv M hM).symm n)) := by
  change IsConfigurationOf (fun n ↦ C (sortDescPerm M C n))
    (fun n ↦ algoCube M hM C hd ((mixedRadixEquiv M hM).symm n))
  rw [isConfigurationOf_iff_forall_isCube_and_width_eq hd (fun n ↦ hcube _)]
  intro n
  refine ⟨isCube_algoCube M hM C hd _, ?_⟩
  simp [width_algoCube, sortedCubeWidth_def]

/-- Every lower corner coordinate `x^k_{\vec{i}}` is non-negative. -/
theorem algoCorner_nonneg {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    0 ≤ algoCorner M hM C i k := by
  rw [algoCorner_def, sub_nonneg]
  let p : Fin (M k) → Prop := fun r ↦ (i k : ℕ) ≤ (r : ℕ)
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ p
    (fun r ↦ sortedCubeWidth M hM C (prefixSliceIdx hM i k r))
  have hle : ∑ r ∈ Finset.univ.filter p, sortedCubeWidth M hM C (Function.update i k r) ≤
      ∑ r ∈ Finset.univ.filter p, sortedCubeWidth M hM C (prefixSliceIdx hM i k r) :=
    Finset.sum_le_sum fun r _ ↦
      sortedCubeWidth_anti_le M hM C (prefixSliceIdx_le_update hM i k r)
  have hrest : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r ↦ ¬ p r),
      sortedCubeWidth M hM C (prefixSliceIdx hM i k r) :=
    Finset.sum_nonneg fun r _ ↦ sortedCubeWidth_nonneg M hM C _
  change ∑ r ∈ Finset.univ.filter p, sortedCubeWidth M hM C (Function.update i k r) ≤
    ∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM i k r)
  linarith

/-- Explicit formula for the upper coordinate `x^k_{\vec{i}} + w_{\vec{i}}`. -/
theorem algoCorner_add_width_eq {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    algoCorner M hM C i k + sortedCubeWidth M hM C i =
      (∑ r : Fin (M k), sortedCubeWidth M hM C
        (fun j ↦ if j < k then i j else if hj : j = k then hj ▸ r else ⟨0, hM j⟩)) -
      (∑ r ∈ Finset.univ.filter (fun r : Fin (M k) ↦ (i k : ℕ) < (r : ℕ)),
        sortedCubeWidth M hM C (Function.update i k r)) := by
  classical
  rw [algoCorner_def]
  let S_ge := Finset.univ.filter (fun r : Fin (M k) ↦ (i k : ℕ) ≤ (r : ℕ))
  let S_gt := Finset.univ.filter (fun r : Fin (M k) ↦ (i k : ℕ) < (r : ℕ))
  have hmem : i k ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have herase : S_ge.erase (i k) = S_gt := by
    ext r
    simp only [S_ge, S_gt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle (Fin.val_ne_of_ne hne.symm),
      fun hlt ↦ ⟨(Fin.val_ne_iff.mp hlt.ne'), hlt.le⟩⟩
  have hdecomp := Finset.add_sum_erase S_ge
    (fun r ↦ sortedCubeWidth M hM C (Function.update i k r)) hmem
  rw [herase, Function.update_eq_self] at hdecomp
  linarith

/-- Every placed cube lies inside `[0, M_k w]` along each coordinate `k`. -/
theorem algoCorner_add_width_le {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    have : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
    algoCorner M hM C i k + sortedCubeWidth M hM C i ≤ (M k : ℝ) * brickMaxWidth C := by
  have _ : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  rw [algoCorner_add_width_eq]
  have hsub : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (M k) ↦ (i k : ℕ) < (r : ℕ)),
      sortedCubeWidth M hM C (Function.update i k r) :=
    Finset.sum_nonneg fun r _ ↦ sortedCubeWidth_nonneg M hM C _
  have hsum : ∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM i k r) ≤
      (M k : ℝ) * brickMaxWidth C := by
    calc
      ∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM i k r)
          ≤ ∑ _r : Fin (M k), brickMaxWidth C :=
            Finset.sum_le_sum fun r _ ↦ sortedCubeWidth_le_max M hM C _
      _ = (M k : ℝ) * brickMaxWidth C := by simp
  change (∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM i k r)) - _ ≤ _
  linarith

/-- Every placed cube `algoCube M hM C hd i` is contained in the bounding brick
`[0, M_0 w] × ⋯ × [0, M_{d-1} w]`. -/
theorem algoCube_subset_originBrick {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (i : ∀ k : Fin d, Fin (M k)) :
    have : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
    (algoCube M hM C hd i).toSet ⊆
      (Brick.ofOrigin (fun k ↦ (M k : ℝ) * brickMaxWidth C)
        (fun k ↦ mul_pos (Nat.cast_pos.mpr (hM k)) (brickMaxWidth_pos C hd))).toSet := by
  intro _ x hx k
  exact ⟨(algoCorner_nonneg M hM C i k).trans (hx k).1,
    (hx k).2.trans (algoCorner_add_width_le M hM C i k)⟩

private theorem coordProj_image_brick_toSet {d : ℕ} (B : Brick d) (k : Fin d) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) '' B.toSet = Set.Icc (B.lower k) (B.upper k) := by
  ext y
  simp only [Set.mem_image, Brick.mem_toSet, Set.mem_Icc]
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx k, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun r ↦ if r = k then y else B.lower r)
  have hx (r : Fin d) : x r = if r = k then y else B.lower r := rfl
  refine ⟨x, fun r ↦ ?_, by simp [hx]⟩
  rw [hx]
  split_ifs with hr
  · subst hr; exact ⟨hlo, hhi⟩
  · exact ⟨le_rfl, (B.lower_lt_upper r).le⟩

/-- Claim (i) (`main.tex` Section 4): advancing `i` by `1` in coordinate `k` places the next cube
flush against the upper face of `C_{\vec{i}}`, i.e.,
`x^k_{\vec{i} + \vec{e}_k} = x^k_{\vec{i}} + w_{\vec{i}}`. -/
theorem algoCorner_update_succ {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d)
    (hk : (i k : ℕ) + 1 < M k) :
    algoCorner M hM C (Function.update i k ⟨(i k : ℕ) + 1, hk⟩) k =
      algoCorner M hM C i k + sortedCubeWidth M hM C i := by
  rw [algoCorner_def, algoCorner_add_width_eq]
  have hfilter :
      Finset.univ.filter (fun r : Fin (M k) ↦
        ((Function.update i k ⟨(i k : ℕ) + 1, hk⟩ k : Fin (M k)) : ℕ) ≤ (r : ℕ)) =
      Finset.univ.filter (fun r : Fin (M k) ↦ (i k : ℕ) < (r : ℕ)) := by
    ext r
    simp only [Function.update_self, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.succ_le_iff
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; funext j
    by_cases hlt : j < k
    · simp [hlt, Function.update_of_ne (ne_of_lt hlt)]
    · simp [hlt]
  · rw [hfilter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Function.update_idem]

/-- Claim (i) (`main.tex` Section 4, coordinate projection form): advancing `i` by `1` in
coordinate `k` makes the `k`-th coordinate projections `π_k(C_{\vec{i}})` and
`π_k(C_{\vec{i} + \vec{e}_k})` intersect in the singleton `{x^k_{\vec{i}} + w_{\vec{i}}}`. -/
theorem algoCube_coord_inter_succ {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d)
    (hk : (i k : ℕ) + 1 < M k) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) '' (algoCube M hM C hd i).toSet ∩
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ''
        (algoCube M hM C hd (Function.update i k ⟨(i k : ℕ) + 1, hk⟩)).toSet =
      {algoCorner M hM C i k + sortedCubeWidth M hM C i} := by
  rw [coordProj_image_brick_toSet, coordProj_image_brick_toSet]
  simp only [lower_algoCube, upper_algoCube, algoCorner_update_succ M hM C i k hk]
  have ha : algoCorner M hM C i k ≤ algoCorner M hM C i k + sortedCubeWidth M hM C i :=
    le_add_of_nonneg_right (sortedCubeWidth_pos M hM C hd i).le
  have hc : algoCorner M hM C i k + sortedCubeWidth M hM C i ≤
      algoCorner M hM C i k + sortedCubeWidth M hM C i +
        sortedCubeWidth M hM C (Function.update i k ⟨(i k : ℕ) + 1, hk⟩) :=
    le_add_of_nonneg_right (sortedCubeWidth_pos M hM C hd _).le
  ext y
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
  exact ⟨fun ⟨⟨_, h₁⟩, ⟨h₂, _⟩⟩ ↦ le_antisymm h₁ h₂,
    fun h ↦ by rw [h]; exact ⟨⟨ha, le_rfl⟩, ⟨le_rfl, hc⟩⟩⟩

/-- At the upper boundary `i_k = M_k - 1`, `x^k_{\vec{i}} + w_{\vec{i}}` equals the full
prefix-slice width sum `∑_{r=0}^{M_k-1} w_{i_1,\dots,i_{k-1},r,0,\dots,0}`. -/
theorem algoCorner_add_width_eq_sum_of_eq_sub_one {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d)
    (hik : (i k : ℕ) = M k - 1) :
    algoCorner M hM C i k + sortedCubeWidth M hM C i =
      ∑ r : Fin (M k), sortedCubeWidth M hM C
        (fun j ↦ if j < k then i j else if hj : j = k then hj ▸ r else ⟨0, hM j⟩) := by
  rw [algoCorner_add_width_eq]
  have hemp : Finset.univ.filter (fun r : Fin (M k) ↦ (i k : ℕ) < (r : ℕ)) = ∅ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
    have hr := r.isLt
    omega
  rw [hemp, Finset.sum_empty, sub_zero]

/-! ### Disjointness of interiors for adjacent and comparable indices -/

private theorem algoCorner_add_width_le_of_prefix_eq {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) {i j : ∀ k : Fin d, Fin (M k)} (k : Fin d)
    (hk_lt : (i k : ℕ) < (j k : ℕ))
    (h_pre : ∀ r : Fin d, r < k → i r = j r)
    (h_post : (∀ r : Fin d, k < r → i r = j r) ∨
      ∃ m : Fin d, k < m ∧ (i m : ℕ) < (j m : ℕ) ∧ ∀ r : Fin d, m < r → i r = j r) :
    algoCorner M hM C i k + sortedCubeWidth M hM C i ≤ algoCorner M hM C j k := by
  classical
  rw [algoCorner_add_width_eq, algoCorner_def]
  have hsum1 :
      ∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM i k r) =
        ∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM j k r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hslice : prefixSliceIdx hM i k r = prefixSliceIdx hM j k r := by
      funext s; dsimp only [prefixSliceIdx]
      split_ifs with hs_lt hs_eq
      · exact h_pre s hs_lt
      · rfl
      · rfl
    rw [hslice]
  let S_j := Finset.univ.filter (fun r : Fin (M k) ↦ (j k : ℕ) ≤ (r : ℕ))
  let S_i := Finset.univ.filter (fun r : Fin (M k) ↦ (i k : ℕ) < (r : ℕ))
  have hsub : S_j ⊆ S_i := by
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_univ _, lt_of_lt_of_le hk_lt hr.2⟩
  have hsum2_terms :
      ∑ r ∈ S_j, sortedCubeWidth M hM C (Function.update j k r) ≤
        ∑ r ∈ S_j, sortedCubeWidth M hM C (Function.update i k r) := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rcases h_post with heq_post | ⟨m, hm_gt, hm_lt, hm_after⟩
    · have hupd : Function.update j k r = Function.update i k r := by
        funext s
        rcases lt_trichotomy s k with hs_lt | rfl | hs_gt
        · simp [Function.update_of_ne (ne_of_lt hs_lt), (h_pre s hs_lt).symm]
        · simp
        · simp [Function.update_of_ne (ne_of_gt hs_gt), (heq_post s hs_gt).symm]
      rw [hupd]
    · refine sortedCubeWidth_anti_of_exists_lt M hM C ⟨m, ?_, ?_⟩
      · simp [Function.update_of_ne (ne_of_gt hm_gt), hm_lt]
      · intro s hs_gt
        have hsk : s ≠ k := ne_of_gt (lt_trans hm_gt hs_gt)
        simp [Function.update_of_ne hsk, hm_after s hs_gt]
  have hsum2_le :
      ∑ r ∈ S_j, sortedCubeWidth M hM C (Function.update j k r) ≤
        ∑ r ∈ S_i, sortedCubeWidth M hM C (Function.update i k r) :=
    hsum2_terms.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun r _ _ ↦ sortedCubeWidth_nonneg M hM C _)
  change (∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM i k r)) -
      ∑ r ∈ S_i, sortedCubeWidth M hM C (Function.update i k r) ≤
    (∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM j k r)) -
      ∑ r ∈ S_j, sortedCubeWidth M hM C (Function.update j k r)
  linarith

/-- Claim (ii) (`main.tex` Section 4): any two distinct grid indices `i ≠ j` with `i ≤ j`
coordinatewise (in particular all adjacent pairs `i` and `i + e` with `e ∈ {0, 1}^d \ {0}`)
produce cubes with disjoint open interiors. -/
theorem algoCube_disjoint_interior_of_le {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) {i j : ∀ k : Fin d, Fin (M k)}
    (hij : i ≠ j) (hle : ∀ r : Fin d, (i r : ℕ) ≤ (j r : ℕ)) :
    Disjoint (interior (algoCube M hM C hd i).toSet)
      (interior (algoCube M hM C hd j).toSet) := by
  classical
  rw [Brick.disjoint_interior_iff_exists_coord_sep]
  let S_ne : Finset (Fin d) := Finset.univ.filter (fun r : Fin d ↦ i r ≠ j r)
  have hS_ne : S_ne.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hij; funext r; by_contra hne
    have hr : r ∈ S_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hempty] at hr; exact Finset.notMem_empty r hr
  let k := S_ne.min' hS_ne
  have hk_mem : k ∈ S_ne := Finset.min'_mem S_ne hS_ne
  have hkne : (i k : ℕ) ≠ (j k : ℕ) := fun heq ↦ (Finset.mem_filter.mp hk_mem).2 (Fin.ext heq)
  have hk_lt : (i k : ℕ) < (j k : ℕ) := lt_of_le_of_ne (hle k) hkne
  have h_pre : ∀ r : Fin d, r < k → i r = j r := by
    intro r hr; by_contra hne
    have hle_k : k ≤ r := Finset.min'_le S_ne r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    exact not_lt_of_ge hle_k hr
  let S_gt : Finset (Fin d) := S_ne.filter (k < ·)
  have h_post : (∀ r : Fin d, k < r → i r = j r) ∨
      ∃ m : Fin d, k < m ∧ (i m : ℕ) < (j m : ℕ) ∧ ∀ r : Fin d, m < r → i r = j r := by
    by_cases hS_gt : S_gt.Nonempty
    · right
      let m := S_gt.max' hS_gt
      have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S_gt hS_gt)
      have hm_ne : (i m : ℕ) ≠ (j m : ℕ) :=
        fun heq ↦ (Finset.mem_filter.mp hm_mem.1).2 (Fin.ext heq)
      refine ⟨m, hm_mem.2, lt_of_le_of_ne (hle m) hm_ne, fun r hr ↦ ?_⟩
      by_contra hne
      have hr_gt : r ∈ S_gt := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, lt_trans hm_mem.2 hr⟩
      exact not_lt_of_ge (Finset.le_max' S_gt r hr_gt) hr
    · left
      intro r hr; by_contra hne
      exact hS_gt ⟨r, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hr⟩⟩
  refine ⟨k, Or.inl ?_⟩
  exact algoCorner_add_width_le_of_prefix_eq M hM C k hk_lt h_pre h_post

/-- Claim (ii) (`main.tex` Section 4, coordinate projection form): for any two distinct grid
indices `i ≠ j` with `i ≤ j` coordinatewise, there exists a coordinate `k` such that
`π_k(C_{\vec{i}}) ∩ π_k(C_{\vec{j}})` contains at most one point. -/
theorem algoCube_coord_inter_subsingleton_of_le {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) {i j : ∀ k : Fin d, Fin (M k)}
    (hij : i ≠ j) (hle : ∀ r : Fin d, (i r : ℕ) ≤ (j r : ℕ)) :
    ∃ k : Fin d, ((fun x : EuclideanSpace ℝ (Fin d) ↦ x k) '' (algoCube M hM C hd i).toSet ∩
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ''
        (algoCube M hM C hd j).toSet).Subsingleton := by
  classical
  let S_ne : Finset (Fin d) := Finset.univ.filter (fun r : Fin d ↦ i r ≠ j r)
  have hS_ne : S_ne.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hij; funext r; by_contra hne
    have hr : r ∈ S_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hempty] at hr; exact Finset.notMem_empty r hr
  let k := S_ne.min' hS_ne
  have hk_mem : k ∈ S_ne := Finset.min'_mem S_ne hS_ne
  have hkne : (i k : ℕ) ≠ (j k : ℕ) := fun heq ↦ (Finset.mem_filter.mp hk_mem).2 (Fin.ext heq)
  have hk_lt : (i k : ℕ) < (j k : ℕ) := lt_of_le_of_ne (hle k) hkne
  have h_pre : ∀ r : Fin d, r < k → i r = j r := by
    intro r hr; by_contra hne
    have hle_k : k ≤ r := Finset.min'_le S_ne r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    exact not_lt_of_ge hle_k hr
  let S_gt : Finset (Fin d) := S_ne.filter (k < ·)
  have h_post : (∀ r : Fin d, k < r → i r = j r) ∨
      ∃ m : Fin d, k < m ∧ (i m : ℕ) < (j m : ℕ) ∧ ∀ r : Fin d, m < r → i r = j r := by
    by_cases hS_gt : S_gt.Nonempty
    · right
      let m := S_gt.max' hS_gt
      have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S_gt hS_gt)
      have hm_ne : (i m : ℕ) ≠ (j m : ℕ) :=
        fun heq ↦ (Finset.mem_filter.mp hm_mem.1).2 (Fin.ext heq)
      refine ⟨m, hm_mem.2, lt_of_le_of_ne (hle m) hm_ne, fun r hr ↦ ?_⟩
      by_contra hne
      have hr_gt : r ∈ S_gt := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, lt_trans hm_mem.2 hr⟩
      exact not_lt_of_ge (Finset.le_max' S_gt r hr_gt) hr
    · left
      intro r hr; by_contra hne
      exact hS_gt ⟨r, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hr⟩⟩
  have hsep : algoCorner M hM C i k + sortedCubeWidth M hM C i ≤ algoCorner M hM C j k :=
    algoCorner_add_width_le_of_prefix_eq M hM C k hk_lt h_pre h_post
  refine ⟨k, ?_⟩
  rw [coordProj_image_brick_toSet, coordProj_image_brick_toSet]
  simp only [lower_algoCube, upper_algoCube]
  intro y₁ hy₁ y₂ hy₂
  simp only [Set.mem_inter_iff, Set.mem_Icc] at hy₁ hy₂
  linarith

/-- In dimensions `d ≤ 2` (as in Figure `fig-C_i`), `algoCube` always forms a brick packing for
arbitrary cube widths. -/
theorem algoCube_isBrickPacking_of_dim_le_two {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (hd2 : d ≤ 2) :
    IsBrickPacking (algoCube M hM C hd) := by
  intro i j hij
  by_cases hle1 : ∀ r : Fin d, (i r : ℕ) ≤ (j r : ℕ)
  · exact algoCube_disjoint_interior_of_le M hM C hd hij hle1
  · by_cases hle2 : ∀ r : Fin d, (j r : ℕ) ≤ (i r : ℕ)
    · exact (algoCube_disjoint_interior_of_le M hM C hd hij.symm hle2).symm
    · have hd_eq : d = 2 := by
        interval_cases d
        · exfalso; apply hle1; intro r; fin_cases r; simp only [Fin.zero_eta]
          by_cases h0 : (i 0 : ℕ) ≤ (j 0 : ℕ)
          · exact h0
          · exfalso; apply hle2; intro r'; fin_cases r'; simp only [Fin.zero_eta]; omega
        · rfl
      subst hd_eq
      classical
      have hupd_eq (u : ∀ k : Fin 2, Fin (M k)) (r : Fin (M 1)) :
          Function.update u 1 r = prefixSliceIdx hM u 1 r := by
        funext s; fin_cases s <;> simp [prefixSliceIdx]
      have hcorner_eq (u : ∀ k : Fin 2, Fin (M k)) :
          algoCorner M hM C u 1 =
            ∑ r ∈ Finset.univ.filter (fun r : Fin (M 1) ↦ (r : ℕ) < (u 1 : ℕ)),
              sortedCubeWidth M hM C (prefixSliceIdx hM u 1 r) := by
        rw [algoCorner_def]
        have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun r : Fin (M 1) ↦ (u 1 : ℕ) ≤ (r : ℕ))
          (fun r ↦ sortedCubeWidth M hM C (prefixSliceIdx hM u 1 r))
        have hnot : Finset.univ.filter (fun r : Fin (M 1) ↦ ¬ (u 1 : ℕ) ≤ (r : ℕ)) =
            Finset.univ.filter (fun r : Fin (M 1) ↦ (r : ℕ) < (u 1 : ℕ)) := by
          ext r; simp [not_le]
        simp_rw [hupd_eq]
        change (∑ r : Fin (M 1), sortedCubeWidth M hM C (prefixSliceIdx hM u 1 r)) -
          (∑ r ∈ Finset.univ.filter (fun r : Fin (M 1) ↦ (u 1 : ℕ) ≤ (r : ℕ)),
            sortedCubeWidth M hM C (prefixSliceIdx hM u 1 r)) = _
        rw [← hnot]; linarith
      have hupper_eq (u : ∀ k : Fin 2, Fin (M k)) :
          algoCorner M hM C u 1 + sortedCubeWidth M hM C u =
            ∑ r ∈ Finset.univ.filter (fun r : Fin (M 1) ↦ (r : ℕ) ≤ (u 1 : ℕ)),
              sortedCubeWidth M hM C (prefixSliceIdx hM u 1 r) := by
        rw [algoCorner_add_width_eq]
        have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun r : Fin (M 1) ↦ (u 1 : ℕ) < (r : ℕ))
          (fun r ↦ sortedCubeWidth M hM C (prefixSliceIdx hM u 1 r))
        have hnot : Finset.univ.filter (fun r : Fin (M 1) ↦ ¬ (u 1 : ℕ) < (r : ℕ)) =
            Finset.univ.filter (fun r : Fin (M 1) ↦ (r : ℕ) ≤ (u 1 : ℕ)) := by
          ext r; simp [not_lt]
        simp_rw [hupd_eq]
        change (∑ r : Fin (M 1), sortedCubeWidth M hM C (prefixSliceIdx hM u 1 r)) -
          (∑ r ∈ Finset.univ.filter (fun r : Fin (M 1) ↦ (u 1 : ℕ) < (r : ℕ)),
            sortedCubeWidth M hM C (prefixSliceIdx hM u 1 r)) = _
        rw [← hnot]; linarith
      rw [Brick.disjoint_interior_iff_exists_coord_sep]
      have h0_ne : (i 0 : ℕ) ≠ (j 0 : ℕ) := by
        intro h0; apply hle1; intro r; fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one]
        · exact le_of_eq h0
        · by_contra h1; apply hle2; intro r'; fin_cases r' <;> simp only [Fin.zero_eta, Fin.mk_one]
          · exact le_of_eq h0.symm
          · omega
      rcases lt_or_gt_of_ne h0_ne with h0_lt | h0_gt
      · have h1_gt : (j 1 : ℕ) < (i 1 : ℕ) := by
          by_contra h1_le; apply hle1; intro r; fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one]
          · exact h0_lt.le
          · omega
        refine ⟨1, Or.inr ?_⟩
        simp only [upper_algoCube, lower_algoCube]
        rw [hupper_eq, hcorner_eq]
        have hsub : Finset.univ.filter (fun r : Fin (M 1) ↦ (r : ℕ) ≤ (j 1 : ℕ)) ⊆
            Finset.univ.filter (fun r : Fin (M 1) ↦ (r : ℕ) < (i 1 : ℕ)) := by
          intro r hr; rw [Finset.mem_filter] at hr ⊢
          exact ⟨Finset.mem_univ _, lt_of_le_of_lt hr.2 h1_gt⟩
        refine (Finset.sum_le_sum fun r _ ↦
          sortedCubeWidth_anti_of_exists_lt M hM C ⟨0, ?_, ?_⟩).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ sortedCubeWidth_nonneg M hM C _)
        · simp [prefixSliceIdx, h0_lt]
        · intro s hs; fin_cases s
          · exact absurd hs (lt_irrefl _)
          · simp [prefixSliceIdx]
      · have h1_lt : (i 1 : ℕ) < (j 1 : ℕ) := by
          by_contra h1_le; apply hle2; intro r; fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one]
          · exact h0_gt.le
          · omega
        refine ⟨1, Or.inl ?_⟩
        simp only [upper_algoCube, lower_algoCube]
        rw [hupper_eq, hcorner_eq]
        have hsub : Finset.univ.filter (fun r : Fin (M 1) ↦ (r : ℕ) ≤ (i 1 : ℕ)) ⊆
            Finset.univ.filter (fun r : Fin (M 1) ↦ (r : ℕ) < (j 1 : ℕ)) := by
          intro r hr; rw [Finset.mem_filter] at hr ⊢
          exact ⟨Finset.mem_univ _, lt_of_le_of_lt hr.2 h1_lt⟩
        refine (Finset.sum_le_sum fun r _ ↦
          sortedCubeWidth_anti_of_exists_lt M hM C ⟨0, ?_, ?_⟩).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ sortedCubeWidth_nonneg M hM C _)
        · simp [prefixSliceIdx, h0_gt]
        · intro s hs; fin_cases s
          · exact absurd hs (lt_irrefl _)
          · simp [prefixSliceIdx]

/-! ### Lattice approximation bound -/

private theorem card_filter_ge_fin {n : ℕ} (a : Fin n) :
    (Finset.univ.filter (fun r : Fin n ↦ (a : ℕ) ≤ (r : ℕ))).card = n - (a : ℕ) := by
  have hbij : (Finset.univ.filter (fun r : Fin n ↦ (a : ℕ) ≤ (r : ℕ))).card =
      (Finset.Ico (a : ℕ) n).card :=
    Finset.card_bij (fun (r : Fin n) _ ↦ (r : ℕ))
      (fun r hr ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]

/-- Equation `\label{pack-lattice}` (`main.tex` Section 4): when the size discrepancy of `C` is at
most `ε`, each corner coordinate `x^k_{\vec{i}}` approximates `i_k w` within `M_k ε w`. -/
theorem abs_algoCorner_sub_mul_le {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (hdisc : have : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩; brickSizeDiscrepancy C ≤ ε)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    have : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
    |algoCorner M hM C i k - ((i k : ℕ) : ℝ) * brickMaxWidth C| ≤
      (M k : ℝ) * ε * brickMaxWidth C := by
  have _ : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  generalize hw_eq : brickMaxWidth C = w
  let w_min := brickMinWidth C
  have hw_pos : 0 < w := hw_eq ▸ brickMaxWidth_pos C hd
  have hwmin_pos : 0 < w_min := brickMinWidth_pos C hd
  have hdiv : w / w_min ≤ 1 + ε := by
    have h := hdisc
    dsimp only at h
    rw [brickSizeDiscrepancy_def, hw_eq] at h
    linarith
  have hw_le : w ≤ (1 + ε) * w_min := (div_le_iff₀ hwmin_pos).mp hdiv
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hw_div_le : w / (1 + ε) ≤ w_min := (div_le_iff₀ h1ε_pos).mpr (by linarith)
  have hsub_le : w - ε * w ≤ w / (1 + ε) := by
    have h1 : w / (1 + ε) * (1 + ε) = w := div_mul_cancel₀ w h1ε_pos.ne'
    nlinarith [mul_nonneg hε.le hw_pos.le]
  have hwidth_bounds : ∀ u : ∀ r : Fin d, Fin (M r),
      w - ε * w ≤ sortedCubeWidth M hM C u ∧ sortedCubeWidth M hM C u ≤ w := by
    intro u
    exact ⟨hsub_le.trans (hw_div_le.trans (min_le_sortedCubeWidth M hM C u)),
      hw_eq ▸ sortedCubeWidth_le_max M hM C u⟩
  let S_ge := Finset.univ.filter (fun r : Fin (M k) ↦ (i k : ℕ) ≤ (r : ℕ))
  have hcard : (S_ge.card : ℝ) = (M k : ℝ) - ((i k : ℕ) : ℝ) := by
    rw [card_filter_ge_fin (i k), Nat.cast_sub (i k).isLt.le]
  have hcard_nonneg : 0 ≤ (S_ge.card : ℝ) := Nat.cast_nonneg _
  have hik_nonneg : (0 : ℝ) ≤ ((i k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsum1_lo : (M k : ℝ) * (w - ε * w) ≤
      ∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM i k r) := by
    calc
      (M k : ℝ) * (w - ε * w) = ∑ _r : Fin (M k), (w - ε * w) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM i k r) :=
          Finset.sum_le_sum fun r _ ↦ (hwidth_bounds _).1
  have hsum1_hi : ∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM i k r) ≤
      (M k : ℝ) * w := by
    calc
      ∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM i k r)
          ≤ ∑ _r : Fin (M k), w := Finset.sum_le_sum fun r _ ↦ (hwidth_bounds _).2
      _ = (M k : ℝ) * w := by simp
  have hsum2_lo : (S_ge.card : ℝ) * (w - ε * w) ≤
      ∑ r ∈ S_ge, sortedCubeWidth M hM C (Function.update i k r) := by
    calc
      (S_ge.card : ℝ) * (w - ε * w) = ∑ _r ∈ S_ge, (w - ε * w) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ S_ge, sortedCubeWidth M hM C (Function.update i k r) :=
          Finset.sum_le_sum fun r _ ↦ (hwidth_bounds _).1
  have hsum2_hi : ∑ r ∈ S_ge, sortedCubeWidth M hM C (Function.update i k r) ≤
      (S_ge.card : ℝ) * w := by
    calc
      ∑ r ∈ S_ge, sortedCubeWidth M hM C (Function.update i k r)
          ≤ ∑ _r ∈ S_ge, w := Finset.sum_le_sum fun r _ ↦ (hwidth_bounds _).2
      _ = (S_ge.card : ℝ) * w := by simp
  rw [algoCorner_def, abs_le, hw_eq]
  change -((M k : ℝ) * ε * w) ≤
      (∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM i k r)) -
        (∑ r ∈ S_ge, sortedCubeWidth M hM C (Function.update i k r)) -
        ((i k : ℕ) : ℝ) * w ∧
    (∑ r : Fin (M k), sortedCubeWidth M hM C (prefixSliceIdx hM i k r)) -
      (∑ r ∈ S_ge, sortedCubeWidth M hM C (Function.update i k r)) -
      ((i k : ℕ) : ℝ) * w ≤ (M k : ℝ) * ε * w
  rw [hcard] at hsum2_lo hsum2_hi
  have hlin1 : (M k : ℝ) * (w - ε * w) = (M k : ℝ) * w - (M k : ℝ) * (ε * w) := by ring
  have hlin2 : ((M k : ℝ) - ((i k : ℕ) : ℝ)) * (w - ε * w) =
      ((M k : ℝ) - ((i k : ℕ) : ℝ)) * w - ((M k : ℝ) - ((i k : ℕ) : ℝ)) * (ε * w) := by ring
  rw [hlin1] at hsum1_lo
  rw [hlin2] at hsum2_lo
  have hew_nonneg : 0 ≤ ε * w := mul_nonneg hε.le hw_pos.le
  constructor <;> nlinarith

/-- When all cubes have identical width (`brickSizeDiscrepancy C = 0`), `algoCube` forms a brick
packing in any dimension `d`. -/
theorem algoCube_isBrickPacking_of_discrepancy_eq_zero {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d)
    (hdisc : have : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩;
      brickSizeDiscrepancy C = 0) :
    IsBrickPacking (algoCube M hM C hd) := by
  have _ : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  have hconst : ∀ u : ∀ r : Fin d, Fin (M r), sortedCubeWidth M hM C u = brickMaxWidth C := by
    intro u
    have hmin_eq : brickMinWidth C = brickMaxWidth C := by
      have h := hdisc
      dsimp only at h
      rw [brickSizeDiscrepancy_def, sub_eq_zero,
        div_eq_one_iff_eq (brickMinWidth_pos C hd).ne'] at h
      exact h.symm
    exact le_antisymm (sortedCubeWidth_le_max M hM C u)
      (hmin_eq ▸ min_le_sortedCubeWidth M hM C u)
  have hcorner : ∀ (u : ∀ r : Fin d, Fin (M r)) (k : Fin d),
      algoCorner M hM C u k = ((u k : ℕ) : ℝ) * brickMaxWidth C := by
    intro u k
    rw [algoCorner_def]
    simp_rw [hconst]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      card_filter_ge_fin, Nat.cast_sub (u k).isLt.le]
    ring
  intro i j hij
  rw [Brick.disjoint_interior_iff_exists_coord_sep]
  have hex : ∃ k : Fin d, i k ≠ j k := by
    by_contra hnot; push Not at hnot; exact hij (funext hnot)
  obtain ⟨k, hk⟩ := hex
  have hkne : (i k : ℕ) ≠ (j k : ℕ) := Fin.val_ne_of_ne hk
  rcases lt_or_gt_of_ne hkne with hlt | hgt
  · refine ⟨k, Or.inl ?_⟩
    simp only [upper_algoCube, lower_algoCube, hcorner, hconst]
    have hstep : ((i k : ℕ) : ℝ) + 1 ≤ ((j k : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [brickMaxWidth_pos C hd]
  · refine ⟨k, Or.inr ?_⟩
    simp only [upper_algoCube, lower_algoCube, hcorner, hconst]
    have hstep : ((j k : ℕ) : ℝ) + 1 ≤ ((i k : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    nlinarith [brickMaxWidth_pos C hd]

/-- Counterexample in dimension `d = 3` (`M = (2, 2, 2)`, `Monotone M`): for every `ε > 0`, there
exists a monotone tuple `M` and a family `C` of `∏ k, M k` cubes with `brickSizeDiscrepancy C = ε`
such that the unperturbed placement `algoCube` has overlapping interiors at the diagonal
incomparable indices `(1, 0, 1)` and `(0, 1, 1)`. -/
theorem exists_dim_three_algoCube_not_isBrickPacking {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : Fin 3 → ℕ) (hM : ∀ k, 1 ≤ M k) (C : Fin (∏ k, M k) → Brick 3),
      have : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
      Monotone M ∧
      (∀ n, (C n).IsCube) ∧
      brickSizeDiscrepancy C = ε ∧
      ¬ IsBrickPacking (algoCube M hM C (by omega)) := by
  let M : Fin 3 → ℕ := fun _ ↦ 2
  have hM : ∀ k : Fin 3, 1 ≤ M k := fun _ ↦ by dsimp only [M]; omega
  have _ : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  let w_small : ℝ := 1 / (1 + ε)
  have h1ε : 0 < 1 + ε := by linarith
  have hw_small_pos : 0 < w_small := div_pos zero_lt_one h1ε
  have hw_small_lt : w_small < 1 := (div_lt_one h1ε).mpr (by linarith)
  let C : Fin (∏ k, M k) → Brick 3 := fun n ↦
    Brick.originCube 3 (if (n : ℕ) = 7 then w_small else 1) (by split_ifs <;> positivity)
  refine ⟨M, hM, C, fun _ _ _ ↦ le_rfl, fun _ ↦ Brick.isCube_originCube _ _, ?_, ?_⟩
  · have hwidth_n (n : Fin (∏ k, M k)) :
        (C n).width = if (n : ℕ) = 7 then w_small else 1 := by
      simp [C, Brick.width_originCube]
    have hmax : brickMaxWidth C = 1 := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le _ _ fun n _ ↦ by rw [hwidth_n]; split_ifs <;> linarith
      · have h0 : (C ⟨0, by decide⟩).width = 1 := by simp [hwidth_n]
        exact h0 ▸ width_le_brickMaxWidth C ⟨0, by decide⟩
    have hmin : brickMinWidth C = w_small := by
      refine le_antisymm ?_ ?_
      · have h7 : (C ⟨7, by decide⟩).width = w_small := by simp [hwidth_n]
        exact h7 ▸ brickMinWidth_le_width C ⟨7, by decide⟩
      · exact Finset.le_inf' _ _ fun n _ ↦ by rw [hwidth_n]; split_ifs <;> linarith
    rw [brickSizeDiscrepancy_def, hmax, hmin]
    have hdiv : (1 : ℝ) / w_small = 1 + ε := by
      dsimp only [w_small]; rw [one_div_one_div]
    linarith
  · intro hpack
    have hwidth_n (n : Fin (∏ k, M k)) :
        (C n).width = if (n : ℕ) = 7 then w_small else 1 := by
      simp [C, Brick.width_originCube]
    let n7 : Fin (∏ k, M k) := ⟨7, by decide⟩
    have hperm_lt : ∀ m : Fin (∏ k, M k), (m : ℕ) < 7 →
        (C (sortDescPerm M C m)).width = 1 := by
      intro m hm
      have hne7 : sortDescPerm M C m ≠ n7 := by
        intro heq
        let m' : Fin (∏ k, M k) := ⟨(m : ℕ) + 1, by
          change (m : ℕ) + 1 < 8; omega⟩
        have hmm' : m < m' := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
        have hne7' : sortDescPerm M C m' ≠ n7 :=
          heq ▸ (sortDescPerm M C).injective.ne (ne_of_gt hmm')
        have hw_m' : (C (sortDescPerm M C m')).width = 1 := by
          rw [hwidth_n]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.val_ne_of_ne hne7')
        have hw_m : (C (sortDescPerm M C m)).width = w_small := by
          rw [heq, hwidth_n]; simp [n7]
        have hanti := sortDescPerm_antitone M C hmm'.le
        dsimp only at hanti
        linarith
      rw [hwidth_n]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.val_ne_of_ne hne7)
    have hsum_perm : ∑ m : Fin (∏ k, M k), (C (sortDescPerm M C m)).width = 7 + w_small := by
      rw [Equiv.sum_comp (sortDescPerm M C) (fun n ↦ (C n).width)]
      have hsum8 : ∑ n : Fin (∏ k, M k), (C n).width =
          ∑ n ∈ Finset.univ.erase n7, (C n).width + (C n7).width :=
        (Finset.add_sum_erase Finset.univ (fun n ↦ (C n).width) (Finset.mem_univ n7)).symm.trans
          (add_comm _ _)
      have herase : ∑ n ∈ Finset.univ.erase n7, (C n).width = 7 := by
        have h1 : ∀ n ∈ Finset.univ.erase n7, (C n).width = 1 := by
          intro n hn
          rw [hwidth_n]
          exact ite_eq_right_iff.mpr fun h ↦
            absurd h (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hn))
        rw [Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ n7)]
        simp [Finset.card_univ, Fintype.card_fin, M]
      have hw7 : (C n7).width = w_small := by simp [hwidth_n, n7]
      linarith
    have hperm_7 : (C (sortDescPerm M C n7)).width = w_small := by
      have hsum8 : ∑ m : Fin (∏ k, M k), (C (sortDescPerm M C m)).width =
          ∑ m ∈ Finset.univ.erase n7, (C (sortDescPerm M C m)).width +
            (C (sortDescPerm M C n7)).width :=
        (Finset.add_sum_erase Finset.univ
          (fun m ↦ (C (sortDescPerm M C m)).width) (Finset.mem_univ n7)).symm.trans
          (add_comm _ _)
      have herase : ∑ m ∈ Finset.univ.erase n7, (C (sortDescPerm M C m)).width = 7 := by
        have h1 : ∀ m ∈ Finset.univ.erase n7, (C (sortDescPerm M C m)).width = 1 := by
          intro m hm
          have hne := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hm)
          have hlt8 : (m : ℕ) < 8 := m.isLt
          exact hperm_lt m (by change (m : ℕ) ≠ 7 at hne; omega)
        rw [Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ n7)]
        simp [Finset.card_univ, Fintype.card_fin, M]
      linarith
    have hscw (u : ∀ k : Fin 3, Fin (M k)) :
        sortedCubeWidth M hM C u = if (mixedRadixEquiv M hM u : ℕ) = 7 then w_small else 1 := by
      rw [sortedCubeWidth_def]
      split_ifs with h7
      · have heq : mixedRadixEquiv M hM u = n7 := Fin.ext h7
        rw [heq, hperm_7]
      · have hlt8 := (mixedRadixEquiv M hM u).isLt
        change _ < 8 at hlt8
        exact hperm_lt _ (by omega)
    let i : ∀ k : Fin 3, Fin (M k) := fun k ↦ (![1, 0, 1] : Fin 3 → Fin 2) k
    let j : ∀ k : Fin 3, Fin (M k) := fun k ↦ (![0, 1, 1] : Fin 3 → Fin 2) k
    have hij : i ≠ j := by
      intro h; have h0 := congrFun h 0; simp [i, j] at h0
    have hdisj := hpack hij
    dsimp only at hdisj
    rw [Brick.disjoint_interior_iff_exists_coord_sep] at hdisj
    have hcard1 : (Finset.univ.filter (fun x : Fin 3 ↦ x = 0)).card = 1 := by decide
    have hcard2 : (Finset.univ.filter (fun x : Fin 3 ↦ x < 2)).card = 2 := by decide
    have hci0 : algoCorner M hM C i 0 = 1 := by
      rw [algoCorner_def]
      simp [hscw, mixedRadixEquiv_apply_val, i, M, Finset.sum_filter, Fin.sum_univ_three,
        Fin.sum_univ_two, hcard1, hcard2]
    have hci1 : algoCorner M hM C i 1 = 1 - w_small := by
      rw [algoCorner_def]
      simp [hscw, mixedRadixEquiv_apply_val, i, M, Fin.sum_univ_three,
        Fin.sum_univ_two, hcard1, hcard2]
    have hci2 : algoCorner M hM C i 2 = 1 := by
      rw [algoCorner_def]
      simp [hscw, mixedRadixEquiv_apply_val, i, M, Finset.sum_filter, Fin.sum_univ_three,
        Fin.sum_univ_two, hcard1, hcard2]
    have hcj0 : algoCorner M hM C j 0 = 1 - w_small := by
      rw [algoCorner_def]
      simp [hscw, mixedRadixEquiv_apply_val, j, M, Fin.sum_univ_three,
        Fin.sum_univ_two, hcard1, hcard2]
    have hcj1 : algoCorner M hM C j 1 = 1 := by
      rw [algoCorner_def]
      simp [hscw, mixedRadixEquiv_apply_val, j, M, Finset.sum_filter, Fin.sum_univ_three,
        Fin.sum_univ_two, hcard1, hcard2]
    have hcj2 : algoCorner M hM C j 2 = 1 := by
      rw [algoCorner_def]
      simp [hscw, mixedRadixEquiv_apply_val, j, M, Finset.sum_filter, Fin.sum_univ_three,
        Fin.sum_univ_two, hcard1, hcard2]
    have hwi : sortedCubeWidth M hM C i = 1 := by
      simp [hscw, mixedRadixEquiv_apply_val, i, M, Fin.sum_univ_three, hcard1, hcard2]
    have hwj : sortedCubeWidth M hM C j = 1 := by
      simp [hscw, mixedRadixEquiv_apply_val, j, M, Fin.sum_univ_three, hcard1, hcard2]
    obtain ⟨k, hsep⟩ := hdisj
    fin_cases k <;>
      simp only [upper_algoCube, lower_algoCube, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hci0, hci1, hci2, hcj0, hcj1, hcj2, hwi, hwj] at hsep <;>
      rcases hsep with hsep | hsep <;> linarith

end AlgorithmPlacement

end Papers.arxiv_2204_06038

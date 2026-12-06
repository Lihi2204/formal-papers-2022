module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Sang T. Truong, Jeffrey
   Uhlmann, "A Simple and Scalable Tensor Completion Algorithm via Latent Invariant Constraint
   for Recommendation System", arXiv:2206.13355 (v1), https://arxiv.org/abs/2206.13355v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2206_13355.Uniqueness

/-!
# Consensus Ordering Guarantee and Counterexample Analysis

Formalization of Definition 2 and Theorem 4 in Section 3.3.3 of `arXiv:2206.13355v1`, together
with an explicit `3 × 3` counterexample demonstrating why slice-wide consensus support is required
and concrete `2D` and `3D` joint-hypothesis non-vacuity witnesses.

## Main declarations

- `singleModeSubtensor`: the `(D - 1)`-dimensional subtensor fixing a single coordinate `m` to
  `v` and leaving the remaining `D - 1` modes free.
- `SliceIdx`: partial multi-index fixing all modes except a distinguished mode `d`.
- `obsSliceOrdered`, `unobsSliceOrdered`: observed order-preserving slices `I_γ^{obs}` and
  unobserved slices `I_γ^{unobs}`.
- `IsSliceConsensusOrdered`: sharp slice-consensus condition requiring all observed entries
  in slices `γ_a, γ_b` (`a < b`) to belong to `I_γ^{obs}` with `I_γ^{obs}` nonempty.
- `consensusOrdering`, `consensusOrdering_lastDim`, `consensusOrdering_all_slices`: repaired
  Consensus Ordering theorem for `TCA(A, D - 1)` along any mode `d : Fin D`, along the last mode,
  and across all slices.
- `consensusOrdering_counterexample`, `theorem4_unguarded_false`: concrete `3 × 3` fully supported
  matrix with nonempty `I_γ^{obs}` where `MCA(A)[1, 1] < MCA(A)[1, 0]`, refuting the unguarded
  statement.
- `consensusOrdering_nonvacuous_2D`, `consensusOrdering_nonvacuous_3D`: unconditional
  non-degenerate joint-hypothesis witnesses for Theorem 4 in `2D` and `3D`.

## Source correspondence

- `SliceIdx`, `obsSliceOrdered`, `unobsSliceOrdered`:
  `main.tex` Section 3.3.3, Definition 2 (`main.tex:307–322`).
- `consensusOrdering`, `consensusOrdering_lastDim`, `consensusOrdering_all_slices`:
  `main.tex` Section 3.3.3, Theorem 4 (`main.tex:324–351`).

## Source notes

One mathematical discrepancy in Section 3.3.3 of `arXiv:2206.13355v1` is resolved here and
documented under `## Formalization Notes` in `README.md`:
- In Eq. (23) (`main.tex:341–344`), the subtensor normalization product ranges over all observed
  entries in slice `γ_{d_l}`, not only `I_γ^{obs}`; `consensusOrdering_counterexample` and
  `theorem4_unguarded_false` exhibit a `3 × 3` fully supported matrix with `I_γ^{obs} ≠ ∅` where
  the unguarded inequality reverses, requiring the slice-wide consensus support hypothesis
  `IsSliceConsensusOrdered A d γ`.
-/

namespace Papers.arxiv_2206_13355

public section

/-- The `(D - 1)`-dimensional subtensor fixing a single coordinate `m` to `v` and leaving the
remaining `D - 1` modes free. -/
def singleModeSubtensor {D : ℕ} (I : Fin D → ℕ) (m : Fin D) (v : Fin (I m)) :
    SubtensorIdx I (D - 1) where
  coords := fun d ↦ if h : d = m then some (h ▸ v) else none
  card_eq := by
    classical
    have heq : (Finset.univ.filter fun d : Fin D ↦
        (if h : d = m then some (h ▸ v) else none).isNone) = Finset.univ.erase m := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hd : d = m
      · subst hd; simp
      · simp [hd]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]

theorem singleModeSubtensor_coords {D : ℕ} (I : Fin D → ℕ) (m : Fin D) (v : Fin (I m))
    (d : Fin D) :
    (singleModeSubtensor I m v).coords d = if h : d = m then some (h ▸ v) else none := by
  rfl

theorem singleModeSubtensor_coords_self {D : ℕ} (I : Fin D → ℕ) (m : Fin D) (v : Fin (I m)) :
    (singleModeSubtensor I m v).coords m = some v := by
  simp [singleModeSubtensor]

theorem singleModeSubtensor_coords_of_ne {D : ℕ} (I : Fin D → ℕ) {m d : Fin D} (h : d ≠ m)
    (v : Fin (I m)) :
    (singleModeSubtensor I m v).coords d = none := by
  simp [singleModeSubtensor, h]

theorem memSubtensor_singleModeSubtensor_iff {D : ℕ} {I : Fin D → ℕ}
    (i : (d : Fin D) → Fin (I d)) (m : Fin D) (v : Fin (I m)) :
    memSubtensor i (singleModeSubtensor I m v) ↔ i m = v := by
  rw [memSubtensor_iff]
  constructor
  · intro h
    exact h m v (singleModeSubtensor_coords_self I m v)
  · intro him d w hdw
    by_cases hd : d = m
    · subst hd
      rw [singleModeSubtensor_coords_self] at hdw
      cases hdw
      exact him
    · rw [singleModeSubtensor_coords_of_ne I hd] at hdw
      cases hdw

theorem containingSubtensors_sub_one_eq_image {D : ℕ} (hD : 0 < D) (I : Fin D → ℕ)
    (i : (d : Fin D) → Fin (I d)) :
    containingSubtensors (D - 1) i =
      Finset.univ.image (fun m : Fin D ↦ singleModeSubtensor I m (i m)) := by
  ext p
  rw [mem_containingSubtensors, Finset.mem_image]
  constructor
  · intro hp
    rw [memSubtensor_iff] at hp
    have hcard1 : (Finset.univ.filter fun m : Fin D ↦ (p.coords m).isSome).card = 1 := by
      have hsum := Finset.card_filter_add_card_filter_not
        (fun m : Fin D ↦ (p.coords m).isSome) (s := Finset.univ)
      have hnone : ((Finset.univ.filter fun m : Fin D ↦ ¬ (p.coords m).isSome).card) =
          (Finset.univ.filter fun m : Fin D ↦ (p.coords m).isNone).card := by
        congr 1
        ext m
        simp
      rw [hnone, p.card_eq, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard1
    have hmsome : m ∈ Finset.univ.filter fun d : Fin D ↦ (p.coords d).isSome := by
      rw [hm]; exact Finset.mem_singleton_self m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none] at hmsome
    cases hpm : p.coords m with
    | none => exact absurd hpm hmsome
    | some v =>
      have him : i m = v := hp m v hpm
      refine ⟨m, Finset.mem_univ m, ?_⟩
      ext d
      by_cases hd : d = m
      · subst hd
        simp [singleModeSubtensor_coords_self, hpm, him]
      · have hdnot : d ∉ Finset.univ.filter fun r : Fin D ↦ (p.coords r).isSome := by
          rw [hm, Finset.mem_singleton]
          exact hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none,
          ne_eq, Decidable.not_not] at hdnot
        rw [singleModeSubtensor_coords_of_ne I hd, hdnot]
  · rintro ⟨m, _, rfl⟩
    exact (memSubtensor_singleModeSubtensor_iff i m (i m)).mpr rfl

theorem prod_containingSubtensors_sub_one {D : ℕ} (hD : 0 < D) (I : Fin D → ℕ)
    (Z : SubtensorIdx I (D - 1) → ℝ) (i : (d : Fin D) → Fin (I d)) :
    (∏ p ∈ containingSubtensors (D - 1) i, Z p) =
      ∏ m : Fin D, Z (singleModeSubtensor I m (i m)) := by
  rw [containingSubtensors_sub_one_eq_image hD, Finset.prod_image]
  intro m₁ _ m₂ _ heq
  by_contra hne
  have h1 := congrArg (fun p : SubtensorIdx I (D - 1) ↦ p.coords m₁) heq
  rw [singleModeSubtensor_coords_self, singleModeSubtensor_coords_of_ne I hne] at h1
  cases h1

/-- A slice index along mode `d`, fixing all coordinates `m ≠ d` and leaving mode `d` free. -/
@[ext]
structure SliceIdx {D : ℕ} (I : Fin D → ℕ) (d : Fin D) : Type where
  /-- Coordinate assignment (`some v` for `m ≠ d`, `none` for `m = d`). -/
  coords : (m : Fin D) → Option (Fin (I m))
  /-- Exactly the coordinates `m ≠ d` are fixed. -/
  isSome_iff : ∀ m, (coords m).isSome ↔ m ≠ d

noncomputable instance instFintypeSliceIdx {D : ℕ} (I : Fin D → ℕ) (d : Fin D) :
    Fintype (SliceIdx I d) :=
  Fintype.ofEquiv
    { s : (m : Fin D) → Option (Fin (I m)) // ∀ m, (s m).isSome ↔ m ≠ d }
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun s ↦ ⟨s.coords, s.isSome_iff⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

noncomputable instance instDecidableEqSliceIdx {D : ℕ} (I : Fin D → ℕ) (d : Fin D) :
    DecidableEq (SliceIdx I d) :=
  Classical.decEq _

/-- Fill the free mode `d` of slice `s` with value `v : Fin (I d)`. -/
def SliceIdx.fill {D : ℕ} {I : Fin D → ℕ} {d : Fin D}
    (s : SliceIdx I d) (v : Fin (I d)) : (m : Fin D) → Fin (I m) :=
  fun m ↦
    if h : m = d then h ▸ v
    else (s.coords m).get ((s.isSome_iff m).mpr h)

@[simp]
theorem SliceIdx.fill_self {D : ℕ} {I : Fin D → ℕ} {d : Fin D}
    (s : SliceIdx I d) (v : Fin (I d)) :
    s.fill v d = v := by
  change (if h : d = d then h ▸ v else (s.coords d).get ((s.isSome_iff d).mpr h)) = v
  simp

theorem SliceIdx.fill_of_ne {D : ℕ} {I : Fin D → ℕ} {d : Fin D}
    (s : SliceIdx I d) (v : Fin (I d)) {m : Fin D} (hm : m ≠ d) :
    s.fill v m = (s.coords m).get ((s.isSome_iff m).mpr hm) := by
  change (if h : m = d then h ▸ v else (s.coords m).get ((s.isSome_iff m).mpr h)) = _
  simp [hm]

theorem SliceIdx.fill_eq_iff {D : ℕ} {I : Fin D → ℕ} {d : Fin D}
    {s₁ s₂ : SliceIdx I d} {v₁ v₂ : Fin (I d)} :
    s₁.fill v₁ = s₂.fill v₂ ↔ s₁ = s₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    have hv : v₁ = v₂ := by
      have hd := congrFun h d
      simpa using hd
    refine ⟨?_, hv⟩
    ext m
    by_cases hm : m = d
    · subst hm
      have h1 : ¬ (s₁.coords m).isSome := by simp [s₁.isSome_iff]
      have h2 : ¬ (s₂.coords m).isSome := by simp [s₂.isSome_iff]
      rw [Option.not_isSome_iff_eq_none.mp h1, Option.not_isSome_iff_eq_none.mp h2]
    · have hm_eq := congrFun h m
      rw [s₁.fill_of_ne v₁ hm, s₂.fill_of_ne v₂ hm] at hm_eq
      have hs1 := Option.some_get ((s₁.isSome_iff m).mpr hm)
      have hs2 := Option.some_get ((s₂.isSome_iff m).mpr hm)
      rw [← hs1, ← hs2, hm_eq]
  · rintro ⟨rfl, rfl⟩
    rfl

theorem SliceIdx.fill_injective {D : ℕ} {I : Fin D → ℕ} {d : Fin D} (v : Fin (I d)) :
    Function.Injective (fun s : SliceIdx I d ↦ s.fill v) := by
  intro s₁ s₂ h
  exact (SliceIdx.fill_eq_iff.mp h).1

theorem SliceIdx.exists_fill_of_coord_eq {D : ℕ} {I : Fin D → ℕ} {d : Fin D}
    (i : (m : Fin D) → Fin (I m)) (v : Fin (I d)) (hiv : i d = v) :
    ∃ s : SliceIdx I d, s.fill v = i := by
  refine ⟨⟨fun m ↦ if m = d then none else some (i m), fun m ↦ ?_⟩, ?_⟩
  · by_cases hm : m = d <;> simp [hm]
  · ext m
    by_cases hm : m = d
    · subst hm; simp [hiv]
    · simp [SliceIdx.fill, hm]

/-- Observed order-preserving slices `I_γ^{obs}` along mode `d` for a permutation/ranking vector
`γ : Fin L → Fin (I d)`. -/
noncomputable def obsSliceOrdered {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (d : Fin D)
    {L : ℕ} (γ : Fin L → Fin (I d)) : Finset (SliceIdx I d) := by
  classical
  exact Finset.univ.filter fun s ↦
    (∀ l : Fin L, s.fill (γ l) ∈ obsIndices A) ∧
      ∀ a b : Fin L, a < b → A (s.fill (γ a)) < A (s.fill (γ b))

@[simp]
theorem mem_obsSliceOrdered {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {d : Fin D}
    {L : ℕ} {γ : Fin L → Fin (I d)} {s : SliceIdx I d} :
    s ∈ obsSliceOrdered A d γ ↔
      (∀ l : Fin L, s.fill (γ l) ∈ obsIndices A) ∧
        ∀ a b : Fin L, a < b → A (s.fill (γ a)) < A (s.fill (γ b)) := by
  classical
  simp [obsSliceOrdered]

/-- Unobserved slices `I_γ^{unobs}` along mode `d`. -/
noncomputable def unobsSliceOrdered {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (d : Fin D)
    {L : ℕ} (γ : Fin L → Fin (I d)) : Finset (SliceIdx I d) := by
  classical
  exact Finset.univ.filter fun s ↦ ∀ l : Fin L, s.fill (γ l) ∈ unobsIndices A

@[simp]
theorem mem_unobsSliceOrdered {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {d : Fin D}
    {L : ℕ} {γ : Fin L → Fin (I d)} {s : SliceIdx I d} :
    s ∈ unobsSliceOrdered A d γ ↔ ∀ l : Fin L, s.fill (γ l) ∈ unobsIndices A := by
  classical
  simp [unobsSliceOrdered]

/-- Sharp slice-consensus condition: `I_γ^{obs}` is nonempty and contains every slice observed at
any ranked value `γ l`. -/
def IsSliceConsensusOrdered {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (d : Fin D)
    {L : ℕ} (γ : Fin L → Fin (I d)) : Prop :=
  (obsSliceOrdered A d γ).Nonempty ∧
    ∀ (s : SliceIdx I d) (l : Fin L), s.fill (γ l) ∈ obsIndices A → s ∈ obsSliceOrdered A d γ

theorem isSliceConsensusOrdered_iff {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {d : Fin D}
    {L : ℕ} {γ : Fin L → Fin (I d)} :
    IsSliceConsensusOrdered A d γ ↔
      (obsSliceOrdered A d γ).Nonempty ∧
        ∀ (s : SliceIdx I d) (l : Fin L), s.fill (γ l) ∈ obsIndices A → s ∈ obsSliceOrdered A d γ :=
  by rfl

private theorem subtensorObsIndices_singleMode_eq_image {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} {d : Fin D} {L : ℕ} {γ : Fin L → Fin (I d)}
    (hcons : IsSliceConsensusOrdered A d γ) (l : Fin L) :
    subtensorObsIndices A (singleModeSubtensor I d (γ l)) =
      (obsSliceOrdered A d γ).image (fun s ↦ s.fill (γ l)) := by
  ext i
  rw [mem_subtensorObsIndices, memSubtensor_singleModeSubtensor_iff, Finset.mem_image]
  constructor
  · rintro ⟨hiobs, hid⟩
    obtain ⟨s, rfl⟩ := SliceIdx.exists_fill_of_coord_eq i (γ l) hid
    exact ⟨s, hcons.2 s l hiobs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(mem_obsSliceOrdered.mp hs).1 l, SliceIdx.fill_self s (γ l)⟩

/-- **Theorem 4 (`main.tex:324–327`, Repaired Consensus Ordering along mode `d`)**:
For `1 ≤ D`, a positive-observed tensor `A` satisfying `IsSliceConsensusOrdered A d γ`, and any
LLI solution `(A', Z)` with `k = D - 1`, every unobserved slice `s' ∈ I_γ^{unobs}` satisfies
`tcaOfScaling A (D - 1) Z (s'.fill (γ a)) < tcaOfScaling A (D - 1) Z (s'.fill (γ b))` whenever
`a < b`. -/
theorem consensusOrdering_of_isLLISolution {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (d : Fin D)
    {L : ℕ} {γ : Fin L → Fin (I d)} (hcons : IsSliceConsensusOrdered A d γ)
    {A' : RTensor I} {Z : SubtensorIdx I (D - 1) → ℝ} (hsol : IsLLISolution A (D - 1) A' Z)
    {s' : SliceIdx I d} (hs' : s' ∈ unobsSliceOrdered A d γ)
    {a b : Fin L} (hab : a < b) :
    tcaOfScaling A (D - 1) Z (s'.fill (γ a)) < tcaOfScaling A (D - 1) Z (s'.fill (γ b)) := by
  have hD : 0 < D := Nat.zero_lt_of_lt d.isLt
  have hZpos : ∀ p, 0 < Z p := hsol.scale_pos
  have hinv_lt :
      (Z (singleModeSubtensor I d (γ a)))⁻¹ < (Z (singleModeSubtensor I d (γ b)))⁻¹ := by
    have hpos_entry : ∀ s ∈ obsSliceOrdered A d γ,
        0 < A' (s.fill (γ a)) * (Z (singleModeSubtensor I d (γ a)))⁻¹ := by
      intro s hs
      have hposA' : 0 < A' (s.fill (γ a)) :=
        (isPosOnObs_iff.mp (hsol.isPosOnObs hA)) _
          (by rw [← mem_obsIndices, hsol.obsIndices_eq]; exact (mem_obsSliceOrdered.mp hs).1 a)
      exact mul_pos hposA' (inv_pos.mpr (hZpos _))
    have hlt_entry : ∀ s ∈ obsSliceOrdered A d γ,
        A' (s.fill (γ a)) * (Z (singleModeSubtensor I d (γ a)))⁻¹ <
          A' (s.fill (γ b)) * (Z (singleModeSubtensor I d (γ b)))⁻¹ := by
      intro s hs
      have hord := (mem_obsSliceOrdered.mp hs).2 a b hab
      have hA'a : A' (s.fill (γ a)) =
          Z (singleModeSubtensor I d (γ a)) *
            (∏ m ∈ Finset.univ.erase d, Z (singleModeSubtensor I m (s.fill (γ a) m))) *
            A (s.fill (γ a)) := by
        rw [hsol.eq_latentScale, latentScale_apply, prod_containingSubtensors_sub_one hD,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d), SliceIdx.fill_self]
      have hA'b : A' (s.fill (γ b)) =
          Z (singleModeSubtensor I d (γ b)) *
            (∏ m ∈ Finset.univ.erase d, Z (singleModeSubtensor I m (s.fill (γ b) m))) *
            A (s.fill (γ b)) := by
        rw [hsol.eq_latentScale, latentScale_apply, prod_containingSubtensors_sub_one hD,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d), SliceIdx.fill_self]
      have hrest_eq :
          (∏ m ∈ Finset.univ.erase d, Z (singleModeSubtensor I m (s.fill (γ a) m))) =
            ∏ m ∈ Finset.univ.erase d, Z (singleModeSubtensor I m (s.fill (γ b) m)) := by
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        have hmd : m ≠ d := (Finset.mem_erase.mp hm).1
        rw [s.fill_of_ne _ hmd, s.fill_of_ne _ hmd]
      have hrest_pos :
          0 < ∏ m ∈ Finset.univ.erase d, Z (singleModeSubtensor I m (s.fill (γ a) m)) :=
        Finset.prod_pos fun m _ ↦ hZpos _
      have hZa_ne : Z (singleModeSubtensor I d (γ a)) ≠ 0 := (hZpos _).ne'
      have hZb_ne : Z (singleModeSubtensor I d (γ b)) ≠ 0 := (hZpos _).ne'
      have hcancel_a :
          A' (s.fill (γ a)) * (Z (singleModeSubtensor I d (γ a)))⁻¹ =
            (∏ m ∈ Finset.univ.erase d, Z (singleModeSubtensor I m (s.fill (γ a) m))) *
              A (s.fill (γ a)) := by
        rw [hA'a]; field_simp [hZa_ne]
      have hcancel_b :
          A' (s.fill (γ b)) * (Z (singleModeSubtensor I d (γ b)))⁻¹ =
            (∏ m ∈ Finset.univ.erase d, Z (singleModeSubtensor I m (s.fill (γ a) m))) *
              A (s.fill (γ b)) := by
        rw [hA'b, ← hrest_eq]; field_simp [hZb_ne]
      rw [hcancel_a, hcancel_b]
      exact mul_lt_mul_of_pos_left hord hrest_pos
    have hprod_lt :
        (∏ s ∈ obsSliceOrdered A d γ,
          (A' (s.fill (γ a)) * (Z (singleModeSubtensor I d (γ a)))⁻¹)) <
        (∏ s ∈ obsSliceOrdered A d γ,
          (A' (s.fill (γ b)) * (Z (singleModeSubtensor I d (γ b)))⁻¹)) := by
      suffices h : ∀ T : Finset (SliceIdx I d),
          T ⊆ obsSliceOrdered A d γ → T.Nonempty →
          (∏ s ∈ T, (A' (s.fill (γ a)) * (Z (singleModeSubtensor I d (γ a)))⁻¹)) <
            (∏ s ∈ T, (A' (s.fill (γ b)) * (Z (singleModeSubtensor I d (γ b)))⁻¹)) from
        h _ (Finset.Subset.refl _) hcons.1
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _ hne; exact absurd hne Finset.not_nonempty_empty
      | cons s S hsS ih =>
        intro hsub _
        rw [Finset.prod_cons, Finset.prod_cons]
        have hs : s ∈ obsSliceOrdered A d γ := hsub (Finset.mem_cons_self s S)
        have hSsub : S ⊆ obsSliceOrdered A d γ := fun x hx ↦ hsub (Finset.mem_cons_of_mem hx)
        by_cases hSne : S.Nonempty
        · exact mul_lt_mul'' (hlt_entry s hs) (ih hSsub hSne)
            (le_of_lt (hpos_entry s hs))
            (Finset.prod_nonneg fun x hx ↦ le_of_lt (hpos_entry x (hSsub hx)))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.prod_empty, Finset.prod_empty,
            mul_one, mul_one]
          exact hlt_entry s hs
    have hprod_one : ∀ l : Fin L, ∏ s ∈ obsSliceOrdered A d γ, A' (s.fill (γ l)) = 1 := by
      intro l
      have h1 := hsol.subtensor_prod_eq_one (singleModeSubtensor I d (γ l))
      rw [subtensorObsIndices_singleMode_eq_image hcons l,
        Finset.prod_image (fun s₁ _ s₂ _ h ↦ SliceIdx.fill_injective (γ l) h)] at h1
      exact h1
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hprod_one a, hprod_one b,
      one_mul, one_mul, Finset.prod_const, Finset.prod_const] at hprod_lt
    have hcard_pos : 0 < (obsSliceOrdered A d γ).card := Finset.card_pos.mpr hcons.1
    by_contra hnot
    push Not at hnot
    have hpow :
        ((Z (singleModeSubtensor I d (γ b)))⁻¹) ^ (obsSliceOrdered A d γ).card ≤
          ((Z (singleModeSubtensor I d (γ a)))⁻¹) ^ (obsSliceOrdered A d γ).card :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hZpos _).le) hnot _
    linarith
  have hunobs_a : s'.fill (γ a) ∈ unobsIndices A := (mem_unobsSliceOrdered.mp hs') a
  have hunobs_b : s'.fill (γ b) ∈ unobsIndices A := (mem_unobsSliceOrdered.mp hs') b
  rw [tcaOfScaling_apply_of_mem_unobsIndices Z hunobs_a,
    tcaOfScaling_apply_of_mem_unobsIndices Z hunobs_b,
    Finset.prod_inv_distrib, Finset.prod_inv_distrib,
    prod_containingSubtensors_sub_one hD, prod_containingSubtensors_sub_one hD,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d),
    SliceIdx.fill_self, SliceIdx.fill_self, mul_inv, mul_inv]
  have hrest_eq :
      (∏ m ∈ Finset.univ.erase d, Z (singleModeSubtensor I m (s'.fill (γ a) m))) =
        ∏ m ∈ Finset.univ.erase d, Z (singleModeSubtensor I m (s'.fill (γ b) m)) := by
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hmd : m ≠ d := (Finset.mem_erase.mp hm).1
    rw [s'.fill_of_ne _ hmd, s'.fill_of_ne _ hmd]
  have hrest_inv_pos :
      0 < (∏ m ∈ Finset.univ.erase d, Z (singleModeSubtensor I m (s'.fill (γ a) m)))⁻¹ :=
    inv_pos.mpr (Finset.prod_pos fun m _ ↦ hZpos _)
  rw [← hrest_eq]
  exact mul_lt_mul_of_pos_right hinv_lt hrest_inv_pos

/-- Canonical `TCA(A, D - 1)` Consensus Ordering along mode `d`. -/
theorem consensusOrdering {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (d : Fin D)
    {L : ℕ} {γ : Fin L → Fin (I d)} (hcons : IsSliceConsensusOrdered A d γ)
    {s' : SliceIdx I d} (hs' : s' ∈ unobsSliceOrdered A d γ)
    {a b : Fin L} (hab : a < b) :
    tca hA (D - 1) (s'.fill (γ a)) < tca hA (D - 1) (s'.fill (γ b)) := by
  rw [tca_def]
  exact consensusOrdering_of_isLLISolution hA d hcons (lliTensor_isLLISolution hA (D - 1)) hs' hab

/-- Specialization of `consensusOrdering` to the last mode `Fin.last n` (`D = n + 1`). -/
theorem consensusOrdering_lastDim {n : ℕ} {I : Fin (n + 1) → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A)
    {L : ℕ} {γ : Fin L → Fin (I (Fin.last n))}
    (hcons : IsSliceConsensusOrdered A (Fin.last n) γ)
    {s' : SliceIdx I (Fin.last n)} (hs' : s' ∈ unobsSliceOrdered A (Fin.last n) γ)
    {a b : Fin L} (hab : a < b) :
    tca hA n (s'.fill (γ a)) < tca hA n (s'.fill (γ b)) :=
  consensusOrdering hA (Fin.last n) hcons hs' hab

/-- Consensus Ordering along mode `d` across every slice `s : SliceIdx I d` (both observed
order-preserving slices and unobserved slices) under `IsSliceConsensusOrdered A d γ`. -/
theorem consensusOrdering_all_slices {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (d : Fin D)
    {L : ℕ} {γ : Fin L → Fin (I d)} (hcons : IsSliceConsensusOrdered A d γ)
    (s : SliceIdx I d) {a b : Fin L} (hab : a < b) :
    tca hA (D - 1) (s.fill (γ a)) < tca hA (D - 1) (s.fill (γ b)) := by
  by_cases hex : ∃ l : Fin L, s.fill (γ l) ∈ obsIndices A
  · obtain ⟨l, hl⟩ := hex
    obtain ⟨hall_obs, hord⟩ := mem_obsSliceOrdered.mp (hcons.2 s l hl)
    rw [tca_def, tcaOfScaling_apply_of_mem_obsIndices _ (hall_obs a),
      tcaOfScaling_apply_of_mem_obsIndices _ (hall_obs b)]
    exact hord a b hab
  · push Not at hex
    have hs_unobs : s ∈ unobsSliceOrdered A d γ := by
      rw [mem_unobsSliceOrdered]
      intro l
      exact not_mem_obsIndices_iff_mem_unobsIndices.mp (hex l)
    exact consensusOrdering hA d hcons hs_unobs hab

/-- Counterexample matrix `A ∈ ℝ^{3 × 3}` refuting Theorem 4 / Corollary 2 without slice-wide
consensus support: `A = [[1, 2, 1], [0, 0, 1], [100, 1, 1]]`. -/
def consensusCounterexampleMatrix : RTensor (fun _ : Fin 2 ↦ 3) :=
  fun i ↦
    match (i 0).1, (i 1).1 with
    | 0, 0 => 1
    | 0, 1 => 2
    | 0, 2 => 1
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => 1
    | 2, 0 => 100
    | 2, 1 => 1
    | 2, 2 => 1
    | _, _ => 0

theorem consensusCounterexampleMatrix_def (i : (d : Fin 2) → Fin 3) :
    consensusCounterexampleMatrix i =
      match (i 0).1, (i 1).1 with
      | 0, 0 => 1
      | 0, 1 => 2
      | 0, 2 => 1
      | 1, 0 => 0
      | 1, 1 => 0
      | 1, 2 => 1
      | 2, 0 => 100
      | 2, 1 => 1
      | 2, 2 => 1
      | _, _ => 0 := by
  rfl

private theorem forall_fin2_fin3 (P : ((d : Fin 2) → Fin 3) → Prop)
    (h : ∀ a b : Fin 3, P ![a, b]) (i : (d : Fin 2) → Fin 3) : P i := by
  have heq : (![i 0, i 1] : (d : Fin 2) → Fin 3) = i := by
    ext d; fin_cases d <;> rfl
  rw [← heq]
  exact h (i 0) (i 1)

theorem consensusCounterexampleMatrix_isPosOnObs :
    IsPosOnObs consensusCounterexampleMatrix := by
  rw [isPosOnObs_iff]
  refine forall_fin2_fin3 _ fun a b hi ↦ ?_
  fin_cases a <;> fin_cases b <;> simp [consensusCounterexampleMatrix] at hi ⊢

theorem consensusCounterexampleMatrix_isFullySupported :
    IsFullySupported consensusCounterexampleMatrix := by
  rw [isFullySupported_iff]
  refine forall_fin2_fin3 _ fun a b hi ↦ ?_
  rw [mem_unobsIndices] at hi
  fin_cases a <;> fin_cases b <;> simp [consensusCounterexampleMatrix] at hi
  · refine ⟨![1, 2], fun d ↦ by fin_cases d <;> decide, fun Δ hΔ ↦ ?_⟩
    rw [mem_obsIndices]
    cases hb0 : Δ 0 <;> cases hb1 : Δ 1
    · exact absurd (by ext d; fin_cases d <;> simp [hb0, hb1]) hΔ
    all_goals norm_num [consensusCounterexampleMatrix, cornerIdx_apply, hb0, hb1]
  · refine ⟨![1, 1], fun d ↦ by fin_cases d <;> decide, fun Δ hΔ ↦ ?_⟩
    rw [mem_obsIndices]
    cases hb0 : Δ 0 <;> cases hb1 : Δ 1
    · exact absurd (by ext d; fin_cases d <;> simp [hb0, hb1]) hΔ
    all_goals norm_num [consensusCounterexampleMatrix, cornerIdx_apply, hb0, hb1]

/-- **Counterexample to unguarded Consensus Ordering**: `consensusCounterexampleMatrix` is
positive on observed entries, fully supported, has injective `γ = [0, 1]` with `I_γ^{obs} ≠ ∅`,
and has unobserved row `1 ∈ I_γ^{unobs}`, yet `MCA(A)[1, 1] < MCA(A)[1, 0]`. -/
theorem consensusOrdering_counterexample :
    ∃ (γ : Fin 2 → Fin 3) (s_obs s_unobs : SliceIdx (fun _ : Fin 2 ↦ 3) 1),
      Function.Injective γ ∧
      s_obs ∈ obsSliceOrdered consensusCounterexampleMatrix 1 γ ∧
      s_unobs ∈ unobsSliceOrdered consensusCounterexampleMatrix 1 γ ∧
      mca consensusCounterexampleMatrix_isPosOnObs (s_unobs.fill (γ 1)) <
        mca consensusCounterexampleMatrix_isPosOnObs (s_unobs.fill (γ 0)) := by
  let γ : Fin 2 → Fin 3 := ![0, 1]
  let s_obs : SliceIdx (fun _ : Fin 2 ↦ 3) 1 :=
    { coords := fun m ↦ if m = 0 then some 0 else none
      isSome_iff := fun m ↦ by fin_cases m <;> decide }
  let s_unobs : SliceIdx (fun _ : Fin 2 ↦ 3) 1 :=
    { coords := fun m ↦ if m = 0 then some 1 else none
      isSome_iff := fun m ↦ by fin_cases m <;> decide }
  refine ⟨γ, s_obs, s_unobs, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp [γ] at hab ⊢
  · rw [mem_obsSliceOrdered]
    refine ⟨fun l ↦ ?_, fun a b hab ↦ ?_⟩
    · fin_cases l <;>
        norm_num [mem_obsIndices, s_obs, γ, SliceIdx.fill, consensusCounterexampleMatrix]
    · fin_cases a <;> fin_cases b <;> simp at hab
      norm_num [s_obs, γ, SliceIdx.fill, consensusCounterexampleMatrix]
  · rw [mem_unobsSliceOrdered]
    intro l
    fin_cases l <;>
      norm_num [mem_unobsIndices, s_unobs, γ, SliceIdx.fill, consensusCounterexampleMatrix]
  · have hsol := lliTensor_isLLISolution consensusCounterexampleMatrix_isPosOnObs 1
    set A' := lliTensor consensusCounterexampleMatrix_isPosOnObs 1
    set Z := lliScaling consensusCounterexampleMatrix_isPosOnObs 1
    have hZpos : ∀ p, 0 < Z p := hsol.scale_pos
    let r0 := singleModeSubtensor (fun _ : Fin 2 ↦ 3) 0 0
    let r1 := singleModeSubtensor (fun _ : Fin 2 ↦ 3) 0 1
    let r2 := singleModeSubtensor (fun _ : Fin 2 ↦ 3) 0 2
    let c0 := singleModeSubtensor (fun _ : Fin 2 ↦ 3) 1 0
    let c1 := singleModeSubtensor (fun _ : Fin 2 ↦ 3) 1 1
    have hcol0 : subtensorObsIndices consensusCounterexampleMatrix c0 =
        ({![0, 0], ![2, 0]} : Finset ((d : Fin 2) → Fin 3)) := by
      ext i
      rw [mem_subtensorObsIndices, memSubtensor_singleModeSubtensor_iff]
      revert i
      refine forall_fin2_fin3 _ fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;> norm_num [c0, consensusCounterexampleMatrix]
    have hcol1 : subtensorObsIndices consensusCounterexampleMatrix c1 =
        ({![0, 1], ![2, 1]} : Finset ((d : Fin 2) → Fin 3)) := by
      ext i
      rw [mem_subtensorObsIndices, memSubtensor_singleModeSubtensor_iff]
      revert i
      refine forall_fin2_fin3 _ fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;> norm_num [c1, consensusCounterexampleMatrix]
    have hp0 : ∏ i ∈ subtensorObsIndices consensusCounterexampleMatrix c0, A' i = 1 :=
      hsol.subtensor_prod_eq_one c0
    have hp1 : ∏ i ∈ subtensorObsIndices consensusCounterexampleMatrix c1, A' i = 1 :=
      hsol.subtensor_prod_eq_one c1
    rw [hcol0, Finset.prod_pair (by decide)] at hp0
    rw [hcol1, Finset.prod_pair (by decide)] at hp1
    have hA' : ∀ a b : Fin 3,
        A' ![a, b] =
          Z (singleModeSubtensor (fun _ : Fin 2 ↦ 3) 0 a) *
            Z (singleModeSubtensor (fun _ : Fin 2 ↦ 3) 1 b) *
            consensusCounterexampleMatrix ![a, b] := fun a b ↦ by
      rw [hsol.eq_latentScale, latentScale_apply, prod_containingSubtensors_sub_one (by decide),
        Fin.prod_univ_two]
      rfl
    rw [hA' 0 0, hA' 2 0] at hp0
    rw [hA' 0 1, hA' 2 1] at hp1
    norm_num [consensusCounterexampleMatrix] at hp0 hp1
    have hc_lt : (Z c1)⁻¹ < (Z c0)⁻¹ := by
      have hsq : (Z c0) ^ 2 < (Z c1) ^ 2 := by
        have hr02 : 0 < Z r0 * Z r2 := mul_pos (hZpos r0) (hZpos r2)
        nlinarith [sq_nonneg (Z c0), sq_nonneg (Z c1)]
      have hc01 : Z c0 < Z c1 := by nlinarith [hZpos c0, hZpos c1]
      exact inv_strictAnti₀ (hZpos c0) hc01
    have hu0 : s_unobs.fill (γ 0) = ![1, 0] := by
      ext m; fin_cases m <;> rfl
    have hu1 : s_unobs.fill (γ 1) = ![1, 1] := by
      ext m; fin_cases m <;> rfl
    have hun0 : s_unobs.fill (γ 0) ∈ unobsIndices consensusCounterexampleMatrix := by
      rw [hu0]; norm_num [mem_unobsIndices, consensusCounterexampleMatrix]
    have hun1 : s_unobs.fill (γ 1) ∈ unobsIndices consensusCounterexampleMatrix := by
      rw [hu1]; norm_num [mem_unobsIndices, consensusCounterexampleMatrix]
    rw [mca_def, tca_def, tcaOfScaling_apply_of_mem_unobsIndices _ hun1,
      tcaOfScaling_apply_of_mem_unobsIndices _ hun0,
      prod_containingSubtensors_sub_one (by decide),
      prod_containingSubtensors_sub_one (by decide),
      Fin.prod_univ_two, Fin.prod_univ_two, hu0, hu1]
    exact mul_lt_mul_of_pos_left hc_lt (inv_pos.mpr (hZpos r1))

/-- **Direct negation disproof of unguarded Theorem 4**: assuming only
`(obsSliceOrdered A d γ).Nonempty` (without slice-wide consensus support
`IsSliceConsensusOrdered A d γ`) does not imply that `TCA(A, D - 1)` preserves the ordering of `γ`
on unobserved slices. -/
theorem theorem4_unguarded_false :
    ¬ (∀ {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} (hA : IsPosOnObs A)
      (_hsupp : IsFullySupported A) (d : Fin D) {L : ℕ} {γ : Fin L → Fin (I d)}
      (_hγ : Function.Injective γ) (_hne : (obsSliceOrdered A d γ).Nonempty)
      {s' : SliceIdx I d} (_hs' : s' ∈ unobsSliceOrdered A d γ)
      {a b : Fin L} (_hab : a < b),
      tca hA (D - 1) (s'.fill (γ a)) < tca hA (D - 1) (s'.fill (γ b))) := by
  intro h
  obtain ⟨γ, s_obs, s_unobs, hγ, hobs, hunobs, hlt⟩ := consensusOrdering_counterexample
  have hcontra := h consensusCounterexampleMatrix_isPosOnObs
    consensusCounterexampleMatrix_isFullySupported 1 hγ ⟨s_obs, hobs⟩ hunobs
    (show (0 : Fin 2) < 1 by decide)
  rw [← mca_def] at hcontra
  linarith

/-- Non-degenerate `2D` joint-hypothesis witness for Theorem 4 on `A = [[1, 2, 1], [0, 0, 1],
[1, 2, 1]]` with `d = 1` and `γ = ![0, 1]`. -/
theorem consensusOrdering_nonvacuous_2D :
    ∃ (A : RTensor (fun _ : Fin 2 ↦ 3)) (γ : Fin 2 → Fin 3),
      IsPosOnObs A ∧
      IsFullySupported A ∧
      Function.Injective γ ∧
      IsSliceConsensusOrdered A 1 γ ∧
      (unobsSliceOrdered A 1 γ).Nonempty := by
  let A : RTensor (fun _ : Fin 2 ↦ 3) := fun i ↦
    if (i 0).1 = 1 then (if (i 1).1 = 2 then 1 else 0)
    else (if (i 1).1 = 1 then 2 else 1)
  let γ : Fin 2 → Fin 3 := ![0, 1]
  let s₀ : SliceIdx (fun _ : Fin 2 ↦ 3) 1 :=
    { coords := fun m ↦ if m = 0 then some 0 else none
      isSome_iff := fun m ↦ by fin_cases m <;> decide }
  let s₁ : SliceIdx (fun _ : Fin 2 ↦ 3) 1 :=
    { coords := fun m ↦ if m = 0 then some 1 else none
      isSome_iff := fun m ↦ by fin_cases m <;> decide }
  have hs₀ : s₀ ∈ obsSliceOrdered A 1 γ := by
    rw [mem_obsSliceOrdered]
    refine ⟨fun l ↦ ?_, fun a b hab ↦ ?_⟩
    · fin_cases l <;> norm_num [mem_obsIndices, s₀, γ, SliceIdx.fill, A]
    · fin_cases a <;> fin_cases b <;> simp at hab
      norm_num [s₀, γ, SliceIdx.fill, A]
  refine ⟨A, γ, ?_, ?_, ?_, ⟨⟨s₀, hs₀⟩, ?_⟩, ⟨s₁, ?_⟩⟩
  · rw [isPosOnObs_iff]
    refine forall_fin2_fin3 _ fun a b hi ↦ ?_
    fin_cases a <;> fin_cases b <;> simp [A] at hi ⊢
  · rw [isFullySupported_iff]
    refine forall_fin2_fin3 _ fun a b hi ↦ ?_
    rw [mem_unobsIndices] at hi
    fin_cases a <;> fin_cases b <;> simp [A] at hi
    · refine ⟨![1, 2], fun d ↦ by fin_cases d <;> decide, fun Δ hΔ ↦ ?_⟩
      rw [mem_obsIndices]
      cases hb0 : Δ 0 <;> cases hb1 : Δ 1
      · exact absurd (by ext d; fin_cases d <;> simp [hb0, hb1]) hΔ
      all_goals norm_num [A, cornerIdx_apply, hb0, hb1]
    · refine ⟨![1, 1], fun d ↦ by fin_cases d <;> decide, fun Δ hΔ ↦ ?_⟩
      rw [mem_obsIndices]
      cases hb0 : Δ 0 <;> cases hb1 : Δ 1
      · exact absurd (by ext d; fin_cases d <;> simp [hb0, hb1]) hΔ
      all_goals norm_num [A, cornerIdx_apply, hb0, hb1]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp [γ] at hab ⊢
  · intro s l hl
    obtain ⟨r, hr_eq⟩ : ∃ r, (s.coords 0).get ((s.isSome_iff 0).mpr (by decide)) = r := ⟨_, rfl⟩
    have hfill_val : ∀ x : Fin 3,
        A (s.fill x) = if r.1 = 1 then (if x.1 = 2 then 1 else 0)
                       else (if x.1 = 1 then 2 else 1) := by
      intro x
      have h0 : (s.fill x 0).1 = r.1 := by rw [s.fill_of_ne x (by decide), hr_eq]
      have h1 : (s.fill x 1).1 = x.1 := congrArg Fin.val (s.fill_self x)
      dsimp [A]; rw [h0, h1]
    have hr : r ≠ 1 := by
      intro h1
      have hval : A (s.fill (γ l)) = 0 := by
        rw [hfill_val, h1]; fin_cases l <;> simp [γ]
      exact (mem_obsIndices.mp hl) hval
    rw [mem_obsSliceOrdered]
    refine ⟨fun l' ↦ ?_, fun a b hab ↦ ?_⟩
    · rw [mem_obsIndices, hfill_val]
      fin_cases r <;> fin_cases l' <;> simp [γ] at hr ⊢
    · fin_cases a <;> fin_cases b <;> simp at hab
      rw [hfill_val, hfill_val]
      fin_cases r <;> simp [γ] at hr ⊢
  · rw [mem_unobsSliceOrdered]
    intro l
    fin_cases l <;> norm_num [mem_unobsIndices, s₁, γ, SliceIdx.fill, A]

private theorem forall_fin3_bool (P : (Fin 3 → Bool) → Prop)
    (h : ∀ b₀ b₁ b₂ : Bool, P ![b₀, b₁, b₂]) (Δ : Fin 3 → Bool) : P Δ := by
  have heq : (![Δ 0, Δ 1, Δ 2] : Fin 3 → Bool) = Δ := by
    ext d; fin_cases d <;> rfl
  rw [← heq]
  exact h (Δ 0) (Δ 1) (Δ 2)

private theorem consensusOrdering_nonvacuous_3D_aux
    (I : Fin 3 → ℕ) (hI0 : I 0 = 2) (hI1 : I 1 = 2) (hI2 : I 2 = 3) :
    ∃ (A : RTensor I) (γ : Fin 2 → Fin (I 2)),
      IsPosOnObs A ∧
      IsFullySupported A ∧
      Function.Injective γ ∧
      IsSliceConsensusOrdered A 2 γ ∧
      (unobsSliceOrdered A 2 γ).Nonempty := by
  let A : RTensor I := fun i ↦
    if (i 0).1 = 0 ∧ (i 1).1 = 0 then (if (i 2).1 = 2 then 1 else 0)
    else (if (i 2).1 = 1 then 2 else 1)
  let γ : Fin 2 → Fin (I 2) := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  let s_obs : SliceIdx I 2 :=
    { coords := fun m ↦
        if h0 : m = 0 then some (h0 ▸ (⟨1, by omega⟩ : Fin (I 0)))
        else if h1 : m = 1 then some (h1 ▸ (⟨0, by omega⟩ : Fin (I 1)))
        else none
      isSome_iff := fun m ↦ by fin_cases m <;> simp }
  let s_unobs : SliceIdx I 2 :=
    { coords := fun m ↦
        if h0 : m = 0 then some (h0 ▸ (⟨0, by omega⟩ : Fin (I 0)))
        else if h1 : m = 1 then some (h1 ▸ (⟨0, by omega⟩ : Fin (I 1)))
        else none
      isSome_iff := fun m ↦ by fin_cases m <;> simp }
  have hs_obs : s_obs ∈ obsSliceOrdered A 2 γ := by
    rw [mem_obsSliceOrdered]
    refine ⟨fun l ↦ ?_, fun a b hab ↦ ?_⟩
    · fin_cases l <;> norm_num [mem_obsIndices, s_obs, γ, SliceIdx.fill, A]
    · fin_cases a <;> fin_cases b <;> simp at hab
      norm_num [s_obs, γ, SliceIdx.fill, A]
  refine ⟨A, γ, ?_, ?_, ?_, ⟨⟨s_obs, hs_obs⟩, ?_⟩, ⟨s_unobs, ?_⟩⟩
  · rw [isPosOnObs_iff]
    intro i hi
    have h0 : (i 0).1 < 2 := by have := (i 0).2; omega
    have h1 : (i 1).1 < 2 := by have := (i 1).2; omega
    have h2 : (i 2).1 < 3 := by have := (i 2).2; omega
    dsimp [A] at hi ⊢
    interval_cases h0' : (i 0).1 <;> interval_cases h1' : (i 1).1 <;>
      interval_cases h2' : (i 2).1 <;> simp_all
  · rw [isFullySupported_iff]
    intro i hi
    rw [mem_unobsIndices] at hi
    have h0 : (i 0).1 < 2 := by have := (i 0).2; omega
    have h1 : (i 1).1 < 2 := by have := (i 1).2; omega
    have h2 : (i 2).1 < 3 := by have := (i 2).2; omega
    dsimp [A] at hi
    interval_cases h0' : (i 0).1 <;> interval_cases h1' : (i 1).1 <;>
      interval_cases h2' : (i 2).1 <;> simp at hi
    · refine ⟨![1, 1, 2], fun d ↦ by fin_cases d <;> simp <;> omega, ?_⟩
      refine forall_fin3_bool _ fun b₀ b₁ b₂ hΔ ↦ ?_
      rw [mem_obsIndices]
      fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        first | exact absurd (by decide) hΔ | norm_num [A, cornerIdx_apply, h0', h1', h2']
    · refine ⟨![1, 1, 1], fun d ↦ by fin_cases d <;> simp <;> omega, ?_⟩
      refine forall_fin3_bool _ fun b₀ b₁ b₂ hΔ ↦ ?_
      rw [mem_obsIndices]
      fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        first | exact absurd (by decide) hΔ | norm_num [A, cornerIdx_apply, h0', h1', h2']
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp [γ, Fin.ext_iff] at hab ⊢
  · intro s l hl
    set u := (s.coords 0).get ((s.isSome_iff 0).mpr (by decide))
    set f := (s.coords 1).get ((s.isSome_iff 1).mpr (by decide))
    have hu : u.1 < 2 := by have := u.2; omega
    have hf : f.1 < 2 := by have := f.2; omega
    have hfill_val : ∀ x : Fin (I 2),
        A (s.fill x) = if u.1 = 0 ∧ f.1 = 0 then (if x.1 = 2 then 1 else 0)
                       else (if x.1 = 1 then 2 else 1) := by
      intro x
      have h0 : (s.fill x 0).1 = u.1 := congrArg Fin.val (s.fill_of_ne x (by decide))
      have h1 : (s.fill x 1).1 = f.1 := congrArg Fin.val (s.fill_of_ne x (by decide))
      have h2 : (s.fill x 2).1 = x.1 := congrArg Fin.val (s.fill_self x)
      dsimp [A]
      rw [h0, h1, h2]
    have huf : ¬ (u.1 = 0 ∧ f.1 = 0) := by
      rintro ⟨hu0, hf0⟩
      have hval : A (s.fill (γ l)) = 0 := by
        rw [hfill_val, hu0, hf0]
        fin_cases l <;> simp [γ]
      exact (mem_obsIndices.mp hl) hval
    rw [mem_obsSliceOrdered]
    refine ⟨fun l' ↦ ?_, fun a b hab ↦ ?_⟩
    · rw [mem_obsIndices, hfill_val]
      interval_cases hu' : u.1 <;> interval_cases hf' : f.1 <;> fin_cases l' <;>
        simp [γ] at huf ⊢
    · fin_cases a <;> fin_cases b <;> simp at hab
      rw [hfill_val, hfill_val]
      interval_cases hu' : u.1 <;> interval_cases hf' : f.1 <;>
        simp [γ] at huf ⊢
  · rw [mem_unobsSliceOrdered]
    intro l
    fin_cases l <;> norm_num [mem_unobsIndices, s_unobs, γ, SliceIdx.fill, A]

/-- Non-degenerate `3D` joint-hypothesis witness for Theorem 4 on `A : RTensor ![2, 2, 3]` with
`A[0, 0, 0] = A[0, 0, 1] = 0`, `A[0, 0, 2] = 1`, and `A[u, f, 0] = 1`, `A[u, f, 1] = 2`,
`A[u, f, 2] = 1` for `(u, f) ≠ (0, 0)`, along mode `d = 2` with `γ = ![0, 1]`. -/
theorem consensusOrdering_nonvacuous_3D :
    ∃ (A : RTensor ![2, 2, 3]) (γ : Fin 2 → Fin 3),
      IsPosOnObs A ∧
      IsFullySupported A ∧
      Function.Injective γ ∧
      IsSliceConsensusOrdered A 2 γ ∧
      (unobsSliceOrdered A 2 γ).Nonempty :=
  consensusOrdering_nonvacuous_3D_aux ![2, 2, 3] rfl rfl rfl

end

end Papers.arxiv_2206_13355

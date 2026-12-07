module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Sang T. Truong, Jeffrey
   Uhlmann, "A Simple and Scalable Tensor Completion Algorithm via Latent Invariant Constraint
   for Recommendation System", arXiv:2206.13355 (v2), https://arxiv.org/abs/2206.13355v2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Tactic.IntervalCases
public import Papers.arxiv_2206_13355.ConsensusOrdering

/-!
# Recommendation System Procedure and Consensus Corollaries

Formalization of Section 4 of `arXiv:2206.13355v2`, deriving the 2D and 3D recommendation
scoring procedures and consensus-ordering guarantees from Theorem 4 (`consensusOrdering`).

## Main declarations

- `idx2D`, `idx3D`: dependent 2-mode and 3-mode multi-index constructors.
- `recScore2D`, `recScore3D`: 2D recommendation lookup `r_{u, p} = A'[u, p]` and 3D feature-max
  recommendation projection `r_{u, p} = max_f A'[u, f, p]` (Definition 3, Eq. (26) at
  `main.tex:368–370`).
- `rs3D_obs_feature_ordering`, `rs3D_unobs_feature_ordering`, `rs3D_le_recScore`:
  **Corollary 1**, feature-ranking preservation under `TCA(A, 2)` and
  max-feature projection for 3D tensors.
- `consensusOrdering2D_products`, `consensusOrdering2D_users`, `corollary2_unguarded_false`:
  **Corollary 2**, consensus ordering of 2D `MCA(A)` recommendations across
  products and across users, plus refutation of the unguarded 2D statement.
- `consensusOrdering3D_products`, `consensusOrdering3D_users`,
  `consensusOrdering3D_products_all_users`, `consensusOrdering3D_users_all_products`:
  **Corollary 3**, consensus ordering of 3D feature-maximized `TCA(A, 2)`
  recommendations across products and across users (both unobserved and all slices).
- `recommendation_2D_nonvacuous`, `recommendation_3D_nonvacuous`:
  unconditional non-degenerate joint-hypothesis witnesses for Corollaries 1, 2, and 3.

## Source correspondence

- `recScore2D`, `recScore3D`: `main.tex` Section 4, Definition 3 (`main.tex:356–358`).
- `rs3D_obs_feature_ordering`, `rs3D_unobs_feature_ordering`, `rs3D_le_recScore`:
  `main.tex` Section 4, Corollary 1 (`main.tex:362–372`).
- `consensusOrdering2D_products`, `consensusOrdering2D_users`, `corollary2_unguarded_false`:
  `main.tex` Section 4, Corollary 2 (`main.tex:377–392`).
- `consensusOrdering3D_products`, `consensusOrdering3D_users`,
  `consensusOrdering3D_products_all_users`, `consensusOrdering3D_users_all_products`:
  `main.tex` Section 4, Corollary 3 (`main.tex:394–407`).
-/

namespace Papers.arxiv_2206_13355

public section

/-- Dependent 2D multi-index `(u, p) : (d : Fin 2) → Fin (I d)`. -/
def idx2D {I : Fin 2 → ℕ} (u : Fin (I 0)) (p : Fin (I 1)) : (d : Fin 2) → Fin (I d) :=
  fun d ↦ if h0 : d = 0 then h0 ▸ u else (Fin.eq_one_of_ne_zero d h0) ▸ p

theorem idx2D_def {I : Fin 2 → ℕ} (u : Fin (I 0)) (p : Fin (I 1)) :
    idx2D u p = fun d ↦ if h0 : d = 0 then h0 ▸ u else (Fin.eq_one_of_ne_zero d h0) ▸ p := by
  rfl

/-- Dependent 3D multi-index `(u, f, p) : (d : Fin 3) → Fin (I d)`. -/
def idx3D {I : Fin 3 → ℕ} (u : Fin (I 0)) (f : Fin (I 1)) (p : Fin (I 2)) :
    (d : Fin 3) → Fin (I d) :=
  fun d ↦
    if h0 : d = 0 then h0 ▸ u
    else if h1 : d = 1 then h1 ▸ f
    else (by omega : d = 2) ▸ p

theorem idx3D_def {I : Fin 3 → ℕ} (u : Fin (I 0)) (f : Fin (I 1)) (p : Fin (I 2)) :
    idx3D u f p =
      fun d ↦
        if h0 : d = 0 then h0 ▸ u
        else if h1 : d = 1 then h1 ▸ f
        else (by omega : d = 2) ▸ p := by
  rfl

/-- **Definition 3 (2D Recommendation Score)**: For a 2D completed tensor `A'`, user `u`, and
product `p`, `r_{u, p} = A'[u, p]`. -/
def recScore2D {I : Fin 2 → ℕ} (A' : RTensor I) (u : Fin (I 0)) (p : Fin (I 1)) : ℝ :=
  A' (idx2D u p)

@[simp]
theorem recScore2D_apply {I : Fin 2 → ℕ} (A' : RTensor I) (u : Fin (I 0)) (p : Fin (I 1)) :
    recScore2D A' u p = A' (idx2D u p) := by
  rfl

theorem recScore2D_mca_eq {I : Fin 2 → ℕ} {A : RTensor I} (hA : IsPosOnObs A)
    (u : Fin (I 0)) (p : Fin (I 1)) :
    recScore2D (mca hA) u p = mca hA (idx2D u p) := by
  rfl

/-- **Definition 3 & Eq. (26) (`main.tex:368–370`, 3D Recommendation Score)**: For a 3D completed
tensor `A'` with nonempty feature mode `I 1`, user `u`, and product `p`,
`r_{u, p} = max_{f} A'[u, f, p]`. -/
noncomputable def recScore3D {I : Fin 3 → ℕ} [NeZero (I 1)] (A' : RTensor I)
    (u : Fin (I 0)) (p : Fin (I 2)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun f : Fin (I 1) ↦ A' (idx3D u f p))

theorem recScore3D_def {I : Fin 3 → ℕ} [NeZero (I 1)] (A' : RTensor I)
    (u : Fin (I 0)) (p : Fin (I 2)) :
    recScore3D A' u p =
      Finset.univ.sup' Finset.univ_nonempty (fun f : Fin (I 1) ↦ A' (idx3D u f p)) := by
  rfl

theorem le_recScore3D {I : Fin 3 → ℕ} [NeZero (I 1)] (A' : RTensor I)
    (u : Fin (I 0)) (f : Fin (I 1)) (p : Fin (I 2)) :
    A' (idx3D u f p) ≤ recScore3D A' u p :=
  Finset.le_sup' (fun g : Fin (I 1) ↦ A' (idx3D u g p)) (Finset.mem_univ f)

theorem recScore3D_lt_iff {I : Fin 3 → ℕ} [NeZero (I 1)] (A' : RTensor I)
    (u : Fin (I 0)) (p : Fin (I 2)) (r : ℝ) :
    recScore3D A' u p < r ↔ ∀ f : Fin (I 1), A' (idx3D u f p) < r := by
  rw [recScore3D_def, Finset.sup'_lt_iff]
  exact ⟨fun h f ↦ h f (Finset.mem_univ f), fun h f _ ↦ h f⟩

theorem lt_recScore3D_iff {I : Fin 3 → ℕ} [NeZero (I 1)] (A' : RTensor I)
    (u : Fin (I 0)) (p : Fin (I 2)) (r : ℝ) :
    r < recScore3D A' u p ↔ ∃ f : Fin (I 1), r < A' (idx3D u f p) := by
  rw [recScore3D_def, Finset.lt_sup'_iff]
  exact ⟨fun ⟨f, _, hf⟩ ↦ ⟨f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨f, Finset.mem_univ f, hf⟩⟩

theorem recScore3D_lt_recScore3D_of_pointwise {I : Fin 3 → ℕ} [NeZero (I 1)] (A' : RTensor I)
    {u₁ u₂ : Fin (I 0)} {p₁ p₂ : Fin (I 2)}
    (h : ∀ f : Fin (I 1), A' (idx3D u₁ f p₁) < A' (idx3D u₂ f p₂)) :
    recScore3D A' u₁ p₁ < recScore3D A' u₂ p₂ := by
  rw [recScore3D_lt_iff]
  intro f
  exact lt_of_lt_of_le (h f) (le_recScore3D A' u₂ f p₂)

/-- The 2D row slice fixing user `u` and leaving product mode `1` free. -/
def slice2DUser (I : Fin 2 → ℕ) (u : Fin (I 0)) : SliceIdx I 1 where
  coords := fun m ↦ if h0 : m = 0 then some (h0 ▸ u) else none
  isSome_iff := fun m ↦ by
    by_cases h0 : m = 0
    · subst h0; simp
    · simp [Fin.eq_one_of_ne_zero m h0]

theorem slice2DUser_coords (I : Fin 2 → ℕ) (u : Fin (I 0)) (m : Fin 2) :
    (slice2DUser I u).coords m = if h0 : m = 0 then some (h0 ▸ u) else none := by
  rfl

@[simp]
theorem slice2DUser_fill (I : Fin 2 → ℕ) (u : Fin (I 0)) (p : Fin (I 1)) :
    (slice2DUser I u).fill p = idx2D u p := by
  ext m
  fin_cases m
  · rw [SliceIdx.fill_of_ne _ _ (by decide)]; simp [slice2DUser, idx2D]
  · simp [idx2D]

/-- The 2D column slice fixing product `p` and leaving user mode `0` free. -/
def slice2DProd (I : Fin 2 → ℕ) (p : Fin (I 1)) : SliceIdx I 0 where
  coords := fun m ↦ if h1 : m = 1 then some (h1 ▸ p) else none
  isSome_iff := fun m ↦ by
    by_cases h1 : m = 1
    · subst h1; simp
    · have h0 : m = 0 := by omega
      subst h0; simp

theorem slice2DProd_coords (I : Fin 2 → ℕ) (p : Fin (I 1)) (m : Fin 2) :
    (slice2DProd I p).coords m = if h1 : m = 1 then some (h1 ▸ p) else none := by
  rfl

@[simp]
theorem slice2DProd_fill (I : Fin 2 → ℕ) (p : Fin (I 1)) (u : Fin (I 0)) :
    (slice2DProd I p).fill u = idx2D u p := by
  ext m
  fin_cases m
  · simp [idx2D]
  · rw [SliceIdx.fill_of_ne _ _ (by decide)]; simp [slice2DProd, idx2D]

/-- The 3D fiber fixing `(u, p)` and leaving user-feature mode `1` free. -/
def slice3DUserProd (I : Fin 3 → ℕ) (u : Fin (I 0)) (p : Fin (I 2)) : SliceIdx I 1 where
  coords := fun m ↦
    if h0 : m = 0 then some (h0 ▸ u)
    else if h2 : m = 2 then some (h2 ▸ p)
    else none
  isSome_iff := fun m ↦ by
    by_cases h0 : m = 0
    · subst h0; simp
    · by_cases h2 : m = 2
      · subst h2; simp
      · have h1 : m = 1 := by omega
        subst h1; simp

theorem slice3DUserProd_coords (I : Fin 3 → ℕ) (u : Fin (I 0)) (p : Fin (I 2)) (m : Fin 3) :
    (slice3DUserProd I u p).coords m =
      if h0 : m = 0 then some (h0 ▸ u)
      else if h2 : m = 2 then some (h2 ▸ p)
      else none := by
  rfl

@[simp]
theorem slice3DUserProd_fill (I : Fin 3 → ℕ) (u : Fin (I 0)) (p : Fin (I 2)) (f : Fin (I 1)) :
    (slice3DUserProd I u p).fill f = idx3D u f p := by
  ext m
  fin_cases m
  · rw [SliceIdx.fill_of_ne _ _ (by decide)]; simp [slice3DUserProd, idx3D]
  · simp [idx3D]
  · rw [SliceIdx.fill_of_ne _ _ (by decide)]; simp [slice3DUserProd, idx3D]

/-- The 3D fiber fixing `(u, f)` and leaving product mode `2` free. -/
def slice3DUserFeat (I : Fin 3 → ℕ) (u : Fin (I 0)) (f : Fin (I 1)) : SliceIdx I 2 where
  coords := fun m ↦
    if h0 : m = 0 then some (h0 ▸ u)
    else if h1 : m = 1 then some (h1 ▸ f)
    else none
  isSome_iff := fun m ↦ by
    by_cases h0 : m = 0
    · subst h0; simp
    · by_cases h1 : m = 1
      · subst h1; simp
      · have h2 : m = 2 := by omega
        subst h2; simp

theorem slice3DUserFeat_coords (I : Fin 3 → ℕ) (u : Fin (I 0)) (f : Fin (I 1)) (m : Fin 3) :
    (slice3DUserFeat I u f).coords m =
      if h0 : m = 0 then some (h0 ▸ u)
      else if h1 : m = 1 then some (h1 ▸ f)
      else none := by
  rfl

@[simp]
theorem slice3DUserFeat_fill (I : Fin 3 → ℕ) (u : Fin (I 0)) (f : Fin (I 1)) (p : Fin (I 2)) :
    (slice3DUserFeat I u f).fill p = idx3D u f p := by
  ext m
  fin_cases m
  · rw [SliceIdx.fill_of_ne _ _ (by decide)]; simp [slice3DUserFeat, idx3D]
  · rw [SliceIdx.fill_of_ne _ _ (by decide)]; simp [slice3DUserFeat, idx3D]
  · simp [idx3D]

/-- The 3D fiber fixing `(f, p)` and leaving user mode `0` free. -/
def slice3DFeatProd (I : Fin 3 → ℕ) (f : Fin (I 1)) (p : Fin (I 2)) : SliceIdx I 0 where
  coords := fun m ↦
    if h1 : m = 1 then some (h1 ▸ f)
    else if h2 : m = 2 then some (h2 ▸ p)
    else none
  isSome_iff := fun m ↦ by
    by_cases h1 : m = 1
    · subst h1; simp
    · by_cases h2 : m = 2
      · subst h2; simp
      · have h0 : m = 0 := by omega
        subst h0; simp

theorem slice3DFeatProd_coords (I : Fin 3 → ℕ) (f : Fin (I 1)) (p : Fin (I 2)) (m : Fin 3) :
    (slice3DFeatProd I f p).coords m =
      if h1 : m = 1 then some (h1 ▸ f)
      else if h2 : m = 2 then some (h2 ▸ p)
      else none := by
  rfl

@[simp]
theorem slice3DFeatProd_fill (I : Fin 3 → ℕ) (f : Fin (I 1)) (p : Fin (I 2)) (u : Fin (I 0)) :
    (slice3DFeatProd I f p).fill u = idx3D u f p := by
  ext m
  fin_cases m
  · simp [idx3D]
  · rw [SliceIdx.fill_of_ne _ _ (by decide)]; simp [slice3DFeatProd, idx3D]
  · rw [SliceIdx.fill_of_ne _ _ (by decide)]; simp [slice3DFeatProd, idx3D]

/-- **Corollary 1 (`main.tex:362–372`, Observed Feature Ordering)**: For an observed user-product
slice `[u, p] ∈ I_{γ_f}^{obs}`, `TCA(A, k)` preserves the strict feature ranking
`A'[u, γ_{f_a}, p] < A'[u, γ_{f_b}, p]` for `a < b`. -/
theorem rs3D_obs_feature_ordering {I : Fin 3 → ℕ} {A : RTensor I} (hA : IsPosOnObs A) (k : ℕ)
    {L : ℕ} {γ_f : Fin L → Fin (I 1)} {u : Fin (I 0)} {p : Fin (I 2)}
    (hs : slice3DUserProd I u p ∈ obsSliceOrdered A 1 γ_f) {a b : Fin L} (hab : a < b) :
    tca hA k (idx3D u (γ_f a) p) < tca hA k (idx3D u (γ_f b) p) := by
  obtain ⟨hobs, hord⟩ := mem_obsSliceOrdered.mp hs
  have ha_obs : idx3D u (γ_f a) p ∈ obsIndices A := by simpa using hobs a
  have hb_obs : idx3D u (γ_f b) p ∈ obsIndices A := by simpa using hobs b
  rw [tca_def, tcaOfScaling_apply_of_mem_obsIndices _ ha_obs,
    tcaOfScaling_apply_of_mem_obsIndices _ hb_obs]
  simpa using hord a b hab

/-- **Corollary 1 (`main.tex:362–372`, Unobserved Feature Ordering)**: Under slice-consensus
feature ordering `IsSliceConsensusOrdered A 1 γ_f`, every unobserved user-product pair
`[u, p] ∈ I_{γ_f}^{unobs}` satisfies `TCA(A, 2)[u, γ_{f_a}, p] < TCA(A, 2)[u, γ_{f_b}, p]` for
`a < b`. -/
theorem rs3D_unobs_feature_ordering {I : Fin 3 → ℕ} {A : RTensor I} (hA : IsPosOnObs A)
    {L : ℕ} {γ_f : Fin L → Fin (I 1)} (hcons : IsSliceConsensusOrdered A 1 γ_f)
    {u : Fin (I 0)} {p : Fin (I 2)}
    (hs' : slice3DUserProd I u p ∈ unobsSliceOrdered A 1 γ_f) {a b : Fin L} (hab : a < b) :
    tca hA 2 (idx3D u (γ_f a) p) < tca hA 2 (idx3D u (γ_f b) p) := by
  simpa using consensusOrdering hA 1 hcons hs' hab

/-- **Corollary 1 (`main.tex:362–372`, Max-Feature Projection Bound)**: Each feature score is
bounded above by the 3D recommendation score `r_{u, p} = max_f TCA(A, k)[u, f, p]`. -/
theorem rs3D_le_recScore {I : Fin 3 → ℕ} [NeZero (I 1)] {A : RTensor I} (hA : IsPosOnObs A)
    (k : ℕ) (u : Fin (I 0)) (f : Fin (I 1)) (p : Fin (I 2)) :
    tca hA k (idx3D u f p) ≤ recScore3D (tca hA k) u p :=
  le_recScore3D (tca hA k) u f p

/-- **Corollary 2.1 (`main.tex:377–392`, 2D Product Consensus Ordering)**: Given a product
ranking `γ_p` satisfying `IsSliceConsensusOrdered A 1 γ_p`, every unobserved user
`u ∈ I_{γ_p}^{unobs}` satisfies `r_{u, γ_{p_a}} < r_{u, γ_{p_b}}` when `a < b`. -/
theorem consensusOrdering2D_products {I : Fin 2 → ℕ} {A : RTensor I} (hA : IsPosOnObs A)
    {L : ℕ} {γ_p : Fin L → Fin (I 1)} (hcons : IsSliceConsensusOrdered A 1 γ_p)
    {u : Fin (I 0)} (hu : slice2DUser I u ∈ unobsSliceOrdered A 1 γ_p)
    {a b : Fin L} (hab : a < b) :
    recScore2D (mca hA) u (γ_p a) < recScore2D (mca hA) u (γ_p b) := by
  simpa [recScore2D_apply, mca_def] using consensusOrdering hA 1 hcons hu hab

/-- **Corollary 2.2 (`main.tex:377–392`, 2D User Consensus Ordering)**: Given a user ranking
`γ_u` satisfying `IsSliceConsensusOrdered A 0 γ_u`, every unobserved product `p ∈ I_{γ_u}^{unobs}`
satisfies `r_{γ_{u_a}, p} < r_{γ_{u_b}, p}` when `a < b`. -/
theorem consensusOrdering2D_users {I : Fin 2 → ℕ} {A : RTensor I} (hA : IsPosOnObs A)
    {L : ℕ} {γ_u : Fin L → Fin (I 0)} (hcons : IsSliceConsensusOrdered A 0 γ_u)
    {p : Fin (I 1)} (hp : slice2DProd I p ∈ unobsSliceOrdered A 0 γ_u)
    {a b : Fin L} (hab : a < b) :
    recScore2D (mca hA) (γ_u a) p < recScore2D (mca hA) (γ_u b) p := by
  simpa [recScore2D_apply, mca_def] using consensusOrdering hA 0 hcons hp hab

/-- **Direct negation disproof of unguarded Corollary 2.1**: on `2D` matrices, assuming only
`(obsSliceOrdered A 1 γ_p).Nonempty` (without `IsSliceConsensusOrdered A 1 γ_p`) does not imply
`recScore2D (mca hA) u (γ_p a) < recScore2D (mca hA) u (γ_p b)` for `u ∈ I_{γ_p}^{unobs}`. -/
theorem corollary2_unguarded_false :
    ¬ (∀ {I : Fin 2 → ℕ} {A : RTensor I} (hA : IsPosOnObs A) (_hsupp : IsFullySupported A)
      {L : ℕ} {γ_p : Fin L → Fin (I 1)} (_hγ : Function.Injective γ_p)
      (_hne : (obsSliceOrdered A 1 γ_p).Nonempty)
      {u : Fin (I 0)} (_hu : slice2DUser I u ∈ unobsSliceOrdered A 1 γ_p)
      {a b : Fin L} (_hab : a < b),
      recScore2D (mca hA) u (γ_p a) < recScore2D (mca hA) u (γ_p b)) := by
  intro h
  obtain ⟨γ, s_obs, s_unobs, hγ, hobs, hunobs, hlt⟩ := consensusOrdering_counterexample
  let u : Fin 3 := (s_unobs.coords 0).get ((s_unobs.isSome_iff 0).mpr (by decide))
  have hs_eq : slice2DUser (fun _ : Fin 2 ↦ 3) u = s_unobs := by
    ext m
    fin_cases m
    · simp [slice2DUser, u]
    · have h1 : s_unobs.coords 1 = none := by
        cases hc : s_unobs.coords 1 with
        | none => rfl
        | some v =>
          have hs := (s_unobs.isSome_iff 1).mp (by simp [hc])
          exact absurd rfl hs
      simp [slice2DUser, h1]
  have hu : slice2DUser (fun _ : Fin 2 ↦ 3) u ∈
      unobsSliceOrdered consensusCounterexampleMatrix 1 γ := by
    rwa [hs_eq]
  have hcontra := h consensusCounterexampleMatrix_isPosOnObs
    consensusCounterexampleMatrix_isFullySupported hγ ⟨s_obs, hobs⟩ hu
    (show (0 : Fin 2) < 1 by decide)
  simp only [recScore2D_apply, ← slice2DUser_fill, hs_eq] at hcontra
  linarith

/-- **Corollary 3.1 (`main.tex:394–407`, 3D Product Consensus Ordering)**: Given a product
ranking `γ_p` satisfying `IsSliceConsensusOrdered A 2 γ_p`, every user `u` whose fibers
`[u, f, ·]` lie in `I_{γ_p}^{unobs}` for all features `f` satisfies
`r_{u, γ_{p_a}} < r_{u, γ_{p_b}}` under `TCA(A, 2)` when `a < b`. -/
theorem consensusOrdering3D_products {I : Fin 3 → ℕ} [NeZero (I 1)]
    {A : RTensor I} (hA : IsPosOnObs A)
    {L : ℕ} {γ_p : Fin L → Fin (I 2)} (hcons : IsSliceConsensusOrdered A 2 γ_p)
    {u : Fin (I 0)} (hu : ∀ f : Fin (I 1), slice3DUserFeat I u f ∈ unobsSliceOrdered A 2 γ_p)
    {a b : Fin L} (hab : a < b) :
    recScore3D (tca hA 2) u (γ_p a) < recScore3D (tca hA 2) u (γ_p b) := by
  refine recScore3D_lt_recScore3D_of_pointwise (tca hA 2) fun f ↦ ?_
  simpa using consensusOrdering hA 2 hcons (hu f) hab

/-- **Corollary 3.1 (All-Users Extension)**: Under `IsSliceConsensusOrdered A 2 γ_p`, every user
`u` (whether observed or unobserved) satisfies `r_{u, γ_{p_a}} < r_{u, γ_{p_b}}` under
`TCA(A, 2)` when `a < b`. -/
theorem consensusOrdering3D_products_all_users {I : Fin 3 → ℕ} [NeZero (I 1)]
    {A : RTensor I} (hA : IsPosOnObs A)
    {L : ℕ} {γ_p : Fin L → Fin (I 2)} (hcons : IsSliceConsensusOrdered A 2 γ_p)
    (u : Fin (I 0)) {a b : Fin L} (hab : a < b) :
    recScore3D (tca hA 2) u (γ_p a) < recScore3D (tca hA 2) u (γ_p b) := by
  refine recScore3D_lt_recScore3D_of_pointwise (tca hA 2) fun f ↦ ?_
  simpa using consensusOrdering_all_slices hA 2 hcons (slice3DUserFeat I u f) hab

/-- **Corollary 3.2 (`main.tex:394–407`, 3D User Consensus Ordering)**: Given a user ranking
`γ_u` satisfying `IsSliceConsensusOrdered A 0 γ_u`, every product `p` whose fibers
`[·, f, p]` lie in `I_{γ_u}^{unobs}` for all features `f` satisfies
`r_{γ_{u_a}, p} < r_{γ_{u_b}, p}` under `TCA(A, 2)` when `a < b`. -/
theorem consensusOrdering3D_users {I : Fin 3 → ℕ} [NeZero (I 1)]
    {A : RTensor I} (hA : IsPosOnObs A)
    {L : ℕ} {γ_u : Fin L → Fin (I 0)} (hcons : IsSliceConsensusOrdered A 0 γ_u)
    {p : Fin (I 2)} (hp : ∀ f : Fin (I 1), slice3DFeatProd I f p ∈ unobsSliceOrdered A 0 γ_u)
    {a b : Fin L} (hab : a < b) :
    recScore3D (tca hA 2) (γ_u a) p < recScore3D (tca hA 2) (γ_u b) p := by
  refine recScore3D_lt_recScore3D_of_pointwise (tca hA 2) fun f ↦ ?_
  simpa using consensusOrdering hA 0 hcons (hp f) hab

/-- **Corollary 3.2 (All-Products Extension)**: Under `IsSliceConsensusOrdered A 0 γ_u`, every
product `p` (whether observed or unobserved) satisfies `r_{γ_{u_a}, p} < r_{γ_{u_b}, p}` under
`TCA(A, 2)` when `a < b`. -/
theorem consensusOrdering3D_users_all_products {I : Fin 3 → ℕ} [NeZero (I 1)]
    {A : RTensor I} (hA : IsPosOnObs A)
    {L : ℕ} {γ_u : Fin L → Fin (I 0)} (hcons : IsSliceConsensusOrdered A 0 γ_u)
    (p : Fin (I 2)) {a b : Fin L} (hab : a < b) :
    recScore3D (tca hA 2) (γ_u a) p < recScore3D (tca hA 2) (γ_u b) p := by
  refine recScore3D_lt_recScore3D_of_pointwise (tca hA 2) fun f ↦ ?_
  simpa using consensusOrdering_all_slices hA 0 hcons (slice3DFeatProd I f p) hab

private theorem forall_fin2_tensor {I : Fin 2 → ℕ} (P : ((d : Fin 2) → Fin (I d)) → Prop)
    (h : ∀ a b, P (idx2D a b)) (i : (d : Fin 2) → Fin (I d)) : P i := by
  have heq : idx2D (i 0) (i 1) = i := by
    ext d; fin_cases d <;> rfl
  rw [← heq]
  exact h (i 0) (i 1)

private theorem forall_fin2_bool (P : (Fin 2 → Bool) → Prop)
    (h : ∀ b₀ b₁ : Bool, P ![b₀, b₁]) (Δ : Fin 2 → Bool) : P Δ := by
  have heq : (![Δ 0, Δ 1] : Fin 2 → Bool) = Δ := by
    ext d; fin_cases d <;> rfl
  rw [← heq]
  exact h (Δ 0) (Δ 1)

private theorem forall_fin3_bool (P : (Fin 3 → Bool) → Prop)
    (h : ∀ b₀ b₁ b₂ : Bool, P ![b₀, b₁, b₂]) (Δ : Fin 3 → Bool) : P Δ := by
  have heq : (![Δ 0, Δ 1, Δ 2] : Fin 3 → Bool) = Δ := by
    ext d; fin_cases d <;> rfl
  rw [← heq]
  exact h (Δ 0) (Δ 1) (Δ 2)

private theorem isSliceConsensusOrdered_of_two {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} {d : Fin D} {γ : Fin 2 → Fin (I d)}
    (s₀ : SliceIdx I d)
    (hs₀ : A (s₀.fill (γ 0)) ≠ 0 ∧ A (s₀.fill (γ 1)) ≠ 0 ∧
      A (s₀.fill (γ 0)) < A (s₀.fill (γ 1)))
    (hall : ∀ (s : SliceIdx I d) (l : Fin 2), A (s.fill (γ l)) ≠ 0 →
      A (s.fill (γ 0)) ≠ 0 ∧ A (s.fill (γ 1)) ≠ 0 ∧
      A (s.fill (γ 0)) < A (s.fill (γ 1))) :
    IsSliceConsensusOrdered A d γ := by
  refine isSliceConsensusOrdered_iff.mpr ⟨⟨s₀, mem_obsSliceOrdered.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · intro l; fin_cases l <;> simp [mem_obsIndices, hs₀.1, hs₀.2.1]
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab; exact hs₀.2.2
  · intro s l hl
    have h := hall s l (mem_obsIndices.mp hl)
    refine mem_obsSliceOrdered.mpr ⟨fun l' ↦ ?_, fun a b hab ↦ ?_⟩
    · fin_cases l' <;> simp [mem_obsIndices, h.1, h.2.1]
    · fin_cases a <;> fin_cases b <;> simp at hab; exact h.2.2

/-- Unconditional non-degenerate `2D` joint-hypothesis witness for Corollary 2.1 (on `A ∈ ℝ^{3 × 3}`
with `A = [[1, 2, 1], [0, 0, 1], [1, 2, 1]]`, `γ_p = ![0, 1]`, unobserved user `u = 1`) and
Corollary 2.2 (via the transpose `Aᵀ` with `γ_u = ![0, 1]`, unobserved product `p = 1`). -/
theorem recommendation_2D_nonvacuous :
    (∃ (A : RTensor (fun _ : Fin 2 ↦ 3)) (γ_p : Fin 2 → Fin 3) (u : Fin 3),
      IsPosOnObs A ∧
      IsFullySupported A ∧
      Function.Injective γ_p ∧
      IsSliceConsensusOrdered A 1 γ_p ∧
      slice2DUser (fun _ : Fin 2 ↦ 3) u ∈ unobsSliceOrdered A 1 γ_p) ∧
    (∃ (B : RTensor (fun _ : Fin 2 ↦ 3)) (γ_u : Fin 2 → Fin 3) (p : Fin 3),
      IsPosOnObs B ∧
      IsFullySupported B ∧
      Function.Injective γ_u ∧
      IsSliceConsensusOrdered B 0 γ_u ∧
      slice2DProd (fun _ : Fin 2 ↦ 3) p ∈ unobsSliceOrdered B 0 γ_u) := by
  let A : RTensor (fun _ : Fin 2 ↦ 3) := fun i ↦
    if i 0 = 1 then (if i 1 = 2 then 1 else 0)
    else (if i 1 = 1 then 2 else 1)
  let γ : Fin 2 → Fin 3 := ![0, 1]
  have hA_pos : IsPosOnObs A :=
    isPosOnObs_iff.mpr <| forall_fin2_tensor _ fun a b hi ↦ by
      fin_cases a <;> fin_cases b <;> simp [A, idx2D] at hi ⊢
  have hA_supp : IsFullySupported A := by
    rw [isFullySupported_iff]
    refine forall_fin2_tensor _ fun a b hi ↦ ?_
    rw [mem_unobsIndices] at hi
    refine ⟨![1, if b = 0 then 2 else 1], fun d ↦ ?_, forall_fin2_bool _ fun b₀ b₁ hΔ ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp [A, idx2D] at hi <;> fin_cases d <;> decide
    · rw [mem_obsIndices]
      fin_cases a <;> fin_cases b <;> simp [A, idx2D] at hi <;>
        fin_cases b₀ <;> fin_cases b₁ <;>
        first | exact absurd (by decide) hΔ | norm_num [A, cornerIdx_apply, idx2D]
  have hγ_inj : Function.Injective γ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [γ] at hab ⊢
  have hcons_prod : IsSliceConsensusOrdered A 1 γ := by
    refine isSliceConsensusOrdered_of_two (slice2DUser (fun _ : Fin 2 ↦ 3) 0)
      (by norm_num [slice2DUser_fill, idx2D, γ, A]) fun s l hl ↦ ?_
    obtain ⟨r, hr⟩ : ∃ r, (s.coords 0).get ((s.isSome_iff 0).mpr (by decide)) = r := ⟨_, rfl⟩
    have hfill : ∀ x : Fin 3, s.fill x = idx2D r x := fun x ↦ by
      ext m; fin_cases m
      · rw [SliceIdx.fill_of_ne _ _ (by decide)]; simpa [idx2D] using congrArg Fin.val hr
      · simp [idx2D]
    simp only [hfill] at hl ⊢
    fin_cases r <;> fin_cases l <;> simp [idx2D, γ, A] at hl ⊢
  have hu_unobs : slice2DUser (fun _ : Fin 2 ↦ 3) 1 ∈ unobsSliceOrdered A 1 γ :=
    mem_unobsSliceOrdered.mpr fun l ↦ by
      fin_cases l <;> norm_num [mem_unobsIndices, slice2DUser_fill, idx2D, γ, A]
  let B : RTensor (fun _ : Fin 2 ↦ 3) := fun i ↦ A (idx2D (i 1) (i 0))
  have hB_pos : IsPosOnObs B :=
    isPosOnObs_iff.mpr fun i hi ↦ (isPosOnObs_iff.mp hA_pos) (idx2D (i 1) (i 0)) hi
  have hB_supp : IsFullySupported B := by
    rw [isFullySupported_iff]
    refine forall_fin2_tensor _ fun a b hi ↦ ?_
    rw [mem_unobsIndices] at hi
    refine ⟨![if a = 0 then 2 else 1, 1], fun d ↦ ?_, forall_fin2_bool _ fun b₀ b₁ hΔ ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp [B, A, idx2D] at hi <;> fin_cases d <;> decide
    · rw [mem_obsIndices]
      fin_cases a <;> fin_cases b <;> simp [B, A, idx2D] at hi <;>
        fin_cases b₀ <;> fin_cases b₁ <;>
        first | exact absurd (by decide) hΔ | norm_num [B, A, cornerIdx_apply, idx2D]
  have hcons_user : IsSliceConsensusOrdered B 0 γ := by
    refine isSliceConsensusOrdered_of_two (slice2DProd (fun _ : Fin 2 ↦ 3) 0)
      (by norm_num [slice2DProd_fill, idx2D, γ, B, A]) fun s l hl ↦ ?_
    obtain ⟨c, hc⟩ : ∃ c, (s.coords 1).get ((s.isSome_iff 1).mpr (by decide)) = c := ⟨_, rfl⟩
    have hfill : ∀ x : Fin 3, s.fill x = idx2D x c := fun x ↦ by
      ext m; fin_cases m
      · simp [idx2D]
      · rw [SliceIdx.fill_of_ne _ _ (by decide)]; simpa [idx2D] using congrArg Fin.val hc
    simp only [hfill] at hl ⊢
    fin_cases c <;> fin_cases l <;> simp [idx2D, γ, B, A] at hl ⊢
  have hp_unobs : slice2DProd (fun _ : Fin 2 ↦ 3) 1 ∈ unobsSliceOrdered B 0 γ :=
    mem_unobsSliceOrdered.mpr fun l ↦ by
      fin_cases l <;> norm_num [mem_unobsIndices, slice2DProd_fill, idx2D, γ, B, A]
  exact ⟨⟨A, γ, 1, hA_pos, hA_supp, hγ_inj, hcons_prod, hu_unobs⟩,
    ⟨B, γ, 1, hB_pos, hB_supp, hγ_inj, hcons_user, hp_unobs⟩⟩

private theorem rec3D_prod_witness_aux
    (I : Fin 3 → ℕ) (hI0 : I 0 = 2) (hI1 : I 1 = 2) (hI2 : I 2 = 3) :
    ∃ (A : RTensor I) (γ_p : Fin 2 → Fin (I 2)) (u : Fin (I 0)),
      IsPosOnObs A ∧
      Function.Injective γ_p ∧
      IsSliceConsensusOrdered A 2 γ_p ∧
      ∀ f : Fin (I 1), slice3DUserFeat I u f ∈ unobsSliceOrdered A 2 γ_p := by
  let A : RTensor I := fun i ↦
    if (i 0).1 = 0 then (if (i 2).1 = 2 then 1 else 0)
    else (if (i 2).1 = 1 then 2 else 1)
  let γ_p : Fin 2 → Fin (I 2) := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  let u₀ : Fin (I 0) := ⟨0, by omega⟩
  let u₁ : Fin (I 0) := ⟨1, by omega⟩
  let f₀ : Fin (I 1) := ⟨0, by omega⟩
  refine ⟨A, γ_p, u₀, ?_, ?_, ?_, fun f ↦ ?_⟩
  · refine isPosOnObs_iff.mpr fun i hi ↦ ?_
    have h0 : (i 0).1 < 2 := by have := (i 0).2; omega
    have h1 : (i 1).1 < 2 := by have := (i 1).2; omega
    have h2 : (i 2).1 < 3 := by have := (i 2).2; omega
    dsimp [A] at hi ⊢
    interval_cases h0' : (i 0).1 <;> interval_cases h1' : (i 1).1 <;>
      interval_cases h2' : (i 2).1 <;> simp_all
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp [γ_p, Fin.ext_iff] at hab ⊢
  · refine isSliceConsensusOrdered_of_two (slice3DUserFeat I u₁ f₀)
      (by norm_num [slice3DUserFeat_fill, idx3D, γ_p, u₁, f₀, A]) fun s l hl ↦ ?_
    set u := (s.coords 0).get ((s.isSome_iff 0).mpr (by decide))
    have hu : u.1 < 2 := by have := u.2; omega
    have hfill : ∀ x : Fin (I 2),
        A (s.fill x) = if u.1 = 0 then (if x.1 = 2 then 1 else 0)
                       else (if x.1 = 1 then 2 else 1) := fun x ↦ by
      have h0 : (s.fill x 0).1 = u.1 := congrArg Fin.val (s.fill_of_ne x (by decide))
      have h2 : (s.fill x 2).1 = x.1 := congrArg Fin.val (s.fill_self x)
      dsimp [A]; rw [h0, h2]
    simp only [hfill] at hl ⊢
    interval_cases hu' : u.1 <;> fin_cases l <;> simp [γ_p] at hl ⊢
  · exact mem_unobsSliceOrdered.mpr fun l ↦ by
      fin_cases l <;> norm_num [mem_unobsIndices, slice3DUserFeat_fill, idx3D, γ_p, u₀, A]

private theorem rec3D_feat_witness_aux
    (I : Fin 3 → ℕ) (hI0 : I 0 = 2) (hI1 : I 1 = 3) (hI2 : I 2 = 2) :
    ∃ (B : RTensor I) (γ_f : Fin 2 → Fin (I 1)) (u : Fin (I 0)) (p : Fin (I 2)),
      IsPosOnObs B ∧
      IsFullySupported B ∧
      Function.Injective γ_f ∧
      IsSliceConsensusOrdered B 1 γ_f ∧
      slice3DUserProd I u p ∈ unobsSliceOrdered B 1 γ_f := by
  let B : RTensor I := fun i ↦
    if (i 0).1 = 0 ∧ (i 2).1 = 0 then (if (i 1).1 = 2 then 1 else 0)
    else (if (i 1).1 = 1 then 2 else 1)
  let γ_f : Fin 2 → Fin (I 1) := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  let u₀ : Fin (I 0) := ⟨0, by omega⟩
  let u₁ : Fin (I 0) := ⟨1, by omega⟩
  let p₀ : Fin (I 2) := ⟨0, by omega⟩
  refine ⟨B, γ_f, u₀, p₀, ?_, ?_, ?_, ?_, ?_⟩
  · refine isPosOnObs_iff.mpr fun i hi ↦ ?_
    have h0 : (i 0).1 < 2 := by have := (i 0).2; omega
    have h1 : (i 1).1 < 3 := by have := (i 1).2; omega
    have h2 : (i 2).1 < 2 := by have := (i 2).2; omega
    dsimp [B] at hi ⊢
    interval_cases h0' : (i 0).1 <;> interval_cases h1' : (i 1).1 <;>
      interval_cases h2' : (i 2).1 <;> simp_all
  · refine isFullySupported_iff.mpr fun i hi ↦ ?_
    rw [mem_unobsIndices] at hi
    have h0 : (i 0).1 < 2 := by have := (i 0).2; omega
    have h1 : (i 1).1 < 3 := by have := (i 1).2; omega
    have h2 : (i 2).1 < 2 := by have := (i 2).2; omega
    have hcoord : (i 0).1 = 0 ∧ (i 2).1 = 0 ∧ ((i 1).1 = 0 ∨ (i 1).1 = 1) := by
      dsimp [B] at hi
      by_cases h02 : (i 0).1 = 0 ∧ (i 2).1 = 0
      · simp only [h02, and_self, ↓reduceIte] at hi
        by_cases h12 : (i 1).1 = 2
        · simp [h12] at hi
        · exact ⟨h02.1, h02.2, by omega⟩
      · simp only [h02, ↓reduceIte] at hi
        split_ifs at hi <;> norm_num at hi
    refine ⟨![1, if (i 1).1 = 0 then 2 else 1, 1], fun d ↦ ?_,
      forall_fin3_bool _ fun b₀ b₁ b₂ hΔ ↦ ?_⟩
    · rcases hcoord with ⟨h0', h2', h1' | h1'⟩ <;>
        fin_cases d <;> simp [h0', h1', h2'] <;> omega
    · rw [mem_obsIndices]
      rcases hcoord with ⟨h0', h2', h1' | h1'⟩ <;>
        fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        first | exact absurd (by decide) hΔ | norm_num [B, cornerIdx_apply, h0', h1', h2']
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp [γ_f, Fin.ext_iff] at hab ⊢
  · refine isSliceConsensusOrdered_of_two (slice3DUserProd I u₁ p₀)
      (by norm_num [slice3DUserProd_fill, idx3D, γ_f, u₁, p₀, B]) fun s l hl ↦ ?_
    set u := (s.coords 0).get ((s.isSome_iff 0).mpr (by decide))
    set p := (s.coords 2).get ((s.isSome_iff 2).mpr (by decide))
    have hu : u.1 < 2 := by have := u.2; omega
    have hp : p.1 < 2 := by have := p.2; omega
    have hfill : ∀ x : Fin (I 1),
        B (s.fill x) = if u.1 = 0 ∧ p.1 = 0 then (if x.1 = 2 then 1 else 0)
                       else (if x.1 = 1 then 2 else 1) := fun x ↦ by
      have h0 : (s.fill x 0).1 = u.1 := congrArg Fin.val (s.fill_of_ne x (by decide))
      have h1 : (s.fill x 1).1 = x.1 := congrArg Fin.val (s.fill_self x)
      have h2 : (s.fill x 2).1 = p.1 := congrArg Fin.val (s.fill_of_ne x (by decide))
      dsimp [B]; rw [h0, h1, h2]
    simp only [hfill] at hl ⊢
    interval_cases hu' : u.1 <;> interval_cases hp' : p.1 <;> fin_cases l <;>
      simp [γ_f] at hl ⊢
  · exact mem_unobsSliceOrdered.mpr fun l ↦ by
      fin_cases l <;> norm_num [mem_unobsIndices, slice3DUserProd_fill, idx3D, γ_f, u₀, p₀, B]

/-- Unconditional non-degenerate `3D` joint-hypothesis witnesses for Corollary 3.1 (on
`A : RTensor ![2, 2, 3]` with `γ_p = ![0, 1]` and unobserved user `u = 0` across all features) and
Corollary 1 (on fully supported `B : RTensor ![2, 3, 2]` with `γ_f = ![0, 1]` and unobserved
user-product pair `(u, p) = (0, 0)`). -/
theorem recommendation_3D_nonvacuous :
    (∃ (A : RTensor ![2, 2, 3]) (γ_p : Fin 2 → Fin 3) (u : Fin 2),
      IsPosOnObs A ∧
      Function.Injective γ_p ∧
      IsSliceConsensusOrdered A 2 γ_p ∧
      ∀ f : Fin 2, slice3DUserFeat ![2, 2, 3] u f ∈ unobsSliceOrdered A 2 γ_p) ∧
    (∃ (B : RTensor ![2, 3, 2]) (γ_f : Fin 2 → Fin 3) (u : Fin 2) (p : Fin 2),
      IsPosOnObs B ∧
      IsFullySupported B ∧
      Function.Injective γ_f ∧
      IsSliceConsensusOrdered B 1 γ_f ∧
      slice3DUserProd ![2, 3, 2] u p ∈ unobsSliceOrdered B 1 γ_f) :=
  ⟨rec3D_prod_witness_aux ![2, 2, 3] rfl rfl rfl,
   rec3D_feat_witness_aux ![2, 3, 2] rfl rfl rfl⟩

end

end Papers.arxiv_2206_13355

module

public import Papers.arxiv_2212_14705.NearFieldModel
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log

/-!
# Near-Field 2D Hierarchical Beam Training and Overhead Analysis

This module formalizes the two-dimensional polar-domain hierarchical beam training scheme
(Algorithm 3) and the beam training overhead analysis and comparisons (Section V-B and Table I)
from *Hierarchical Beam Training for Extremely Large-Scale MIMO: From Far-Field to Near-Field*
(`arXiv:2212.14705v1`).

## Main declarations

- `CoverageCell2D`, `angleSet`, `distanceSet`, `memCell`: Two-dimensional angle-distance coverage
  cell $B_{\mathbf{v},\theta} \times B_{\mathbf{v},r} = [\theta, \theta + B_\theta] \times
  [r, r + B_r]$ (`coverage`, Section V-A).
- `IsSubCellOf`, `IsSubCellOf.trans`, `memCell_of_isSubCellOf`: Child-cell containment
  $B^{l+1}_{v_{l+1,k},\theta} \subseteq B^l_{v_{l,k_{\mathrm{opt}}},\theta}$ and
  $B^{l+1}_{v_{l+1,k},r} \subseteq B^l_{v_{l,k_{\mathrm{opt}}},r}$ (Step 14 of Algorithm 3).
- `selectBestCandidate`, `hierarchicalBeamSearch`, `hierarchicalBeamSearch_tracks_target`:
  Layer-by-layer hierarchical codeword search (Steps 6–16 of Algorithm 3) and exact target-cell
  tracking across all $L$ resolution layers.
- `farFieldExhaustiveOverhead`, `nearFieldExhaustiveOverhead`, `timeDelayNearFieldOverhead`,
  `farFieldHierarchicalOverhead`, `nearFieldHierarchicalOverhead`: Training overhead formulas
  from Section V-B and Table I.
- `nearFieldHierarchicalOverhead_lt_exhaustive`, `nearFieldHierarchicalOverhead_logarithmic_bound`,
  `table1_overhead_comparison`: Strict overhead reduction over exhaustive near-field search,
  $\mathcal{O}(\log U + \log S)$ logarithmic scaling bound, and exact Table I benchmark values.

## Source correspondence

- Near-field 2D hierarchical beam training scheme and Algorithm 3, Section V-A.
- Comparison of beam training overhead and $\mathcal{O}(\log U + \log S)$ scaling, Section V-B.
- Numerical overhead comparison (`U = 512`, `S = 16`), Section VI and Table I.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14705

open scoped BigOperators

/-! ### 2D Polar-Domain Coverage Cells and Child Containment -/

/-- Two-dimensional polar-domain coverage cell
$B_{\mathbf{v},\theta} \times B_{\mathbf{v},r} = [\theta, \theta + B_\theta] \times
[r, r + B_r]$ (`coverage`, Section V-A). -/
@[ext]
structure CoverageCell2D where
  /-- Lower spatial-angle boundary $\theta$. -/
  θMin : ℝ
  /-- Spatial-angle sampling step $B_\theta$. -/
  Bθ : ℝ
  /-- Lower array-center distance boundary $r$. -/
  rMin : ℝ
  /-- Distance sampling step $B_r$. -/
  Br : ℝ

/-- Spatial-angle coverage interval $B_{\mathbf{v},\theta} = [\theta, \theta + B_\theta]$. -/
def angleSet (c : CoverageCell2D) : Set ℝ :=
  Set.Icc c.θMin (c.θMin + c.Bθ)

theorem angleSet_def (c : CoverageCell2D) :
    angleSet c = Set.Icc c.θMin (c.θMin + c.Bθ) := rfl

@[simp]
theorem mem_angleSet_iff (c : CoverageCell2D) (θ : ℝ) :
    θ ∈ angleSet c ↔ c.θMin ≤ θ ∧ θ ≤ c.θMin + c.Bθ :=
  Set.mem_Icc

/-- Distance coverage interval $B_{\mathbf{v},r} = [r, r + B_r]$. -/
def distanceSet (c : CoverageCell2D) : Set ℝ :=
  Set.Icc c.rMin (c.rMin + c.Br)

theorem distanceSet_def (c : CoverageCell2D) :
    distanceSet c = Set.Icc c.rMin (c.rMin + c.Br) := rfl

@[simp]
theorem mem_distanceSet_iff (c : CoverageCell2D) (r : ℝ) :
    r ∈ distanceSet c ↔ c.rMin ≤ r ∧ r ≤ c.rMin + c.Br :=
  Set.mem_Icc

/-- Membership of a user location $(\theta, r)$ in a 2D coverage cell
$B_{\mathbf{v},\theta} \times B_{\mathbf{v},r}$. -/
def memCell (θ r : ℝ) (c : CoverageCell2D) : Prop :=
  θ ∈ angleSet c ∧ r ∈ distanceSet c

theorem memCell_def (θ r : ℝ) (c : CoverageCell2D) :
    memCell θ r c ↔ θ ∈ angleSet c ∧ r ∈ distanceSet c := Iff.rfl

@[simp]
theorem memCell_iff (θ r : ℝ) (c : CoverageCell2D) :
    memCell θ r c ↔ θ ∈ angleSet c ∧ r ∈ distanceSet c := Iff.rfl

/-- Inside a 2D coverage cell `c`, the ideal beam pattern amplitude equals $\sqrt{C_{\bf v}}$. -/
theorem idealBeamAmplitude_cell_of_mem {c : CoverageCell2D} {C_v θ r : ℝ}
    (hmem : memCell θ r c) :
    idealBeamAmplitude (angleSet c) (distanceSet c) C_v θ r = Real.sqrt C_v :=
  idealBeamAmplitude_of_mem hmem.1 hmem.2

/-- Outside a 2D coverage cell `c`, the ideal beam pattern amplitude equals $0$. -/
theorem idealBeamAmplitude_cell_of_not_mem {c : CoverageCell2D} {C_v θ r : ℝ}
    (hmem : ¬memCell θ r c) :
    idealBeamAmplitude (angleSet c) (distanceSet c) C_v θ r = 0 :=
  idealBeamAmplitude_of_not_mem hmem

/-- Hierarchical child-cell containment: both the angle interval and distance interval of
`child` are contained in those of `parent` (Step 14 of Algorithm 3). -/
def IsSubCellOf (child parent : CoverageCell2D) : Prop :=
  angleSet child ⊆ angleSet parent ∧ distanceSet child ⊆ distanceSet parent

theorem isSubCellOf_def (child parent : CoverageCell2D) :
    IsSubCellOf child parent ↔
      angleSet child ⊆ angleSet parent ∧ distanceSet child ⊆ distanceSet parent := Iff.rfl

@[simp]
theorem isSubCellOf_iff (child parent : CoverageCell2D) :
    IsSubCellOf child parent ↔
      angleSet child ⊆ angleSet parent ∧ distanceSet child ⊆ distanceSet parent := Iff.rfl

/-- Every 2D coverage cell is a sub-cell of itself. -/
theorem IsSubCellOf.refl (c : CoverageCell2D) : IsSubCellOf c c :=
  ⟨Set.Subset.rfl, Set.Subset.rfl⟩

/-- Child-cell containment is transitive across multi-resolution codebook layers. -/
theorem IsSubCellOf.trans {c₁ c₂ c₃ : CoverageCell2D}
    (h₁₂ : IsSubCellOf c₁ c₂) (h₂₃ : IsSubCellOf c₂ c₃) :
    IsSubCellOf c₁ c₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- Any location $(\theta, r)$ covered by a child cell is also covered by its parent cell. -/
theorem memCell_of_isSubCellOf {θ r : ℝ} {child parent : CoverageCell2D}
    (hsub : IsSubCellOf child parent) (hmem : memCell θ r child) :
    memCell θ r parent :=
  ⟨hsub.1 hmem.1, hsub.2 hmem.2⟩

/-- Interval-endpoint criterion for child-cell containment. -/
theorem isSubCellOf_of_bounds {child parent : CoverageCell2D}
    (hθ₁ : parent.θMin ≤ child.θMin)
    (hθ₂ : child.θMin + child.Bθ ≤ parent.θMin + parent.Bθ)
    (hr₁ : parent.rMin ≤ child.rMin)
    (hr₂ : child.rMin + child.Br ≤ parent.rMin + parent.Br) :
    IsSubCellOf child parent := by
  refine ⟨fun θ hθ ↦ ?_, fun r hr ↦ ?_⟩
  · rw [mem_angleSet_iff] at hθ ⊢
    exact ⟨le_trans hθ₁ hθ.1, le_trans hθ.2 hθ₂⟩
  · rw [mem_distanceSet_iff] at hr ⊢
    exact ⟨le_trans hr₁ hr.1, le_trans hr.2 hr₂⟩

/-! ### Layer-by-Layer Hierarchical Beam Search (Algorithm 3) -/

/-- Decidable boolean test for child-cell containment (`IsSubCellOf`) used in Step 14 of
Algorithm 3 to filter layer-$(l+1)$ candidate codewords. -/
noncomputable def isSubCellBool (child parent : CoverageCell2D) : Bool :=
  decide
    ((child.θMin + child.Bθ < child.θMin ∨
        (parent.θMin ≤ child.θMin ∧ child.θMin + child.Bθ ≤ parent.θMin + parent.Bθ)) ∧
      (child.rMin + child.Br < child.rMin ∨
        (parent.rMin ≤ child.rMin ∧ child.rMin + child.Br ≤ parent.rMin + parent.Br)))

private theorem icc_subset_icc_iff {a b c d : ℝ} :
    Set.Icc a b ⊆ Set.Icc c d ↔ b < a ∨ (c ≤ a ∧ b ≤ d) := by
  constructor
  · intro hsub
    by_cases hab : a ≤ b
    · right
      have ha : a ∈ Set.Icc c d := hsub (Set.left_mem_Icc.mpr hab)
      have hb : b ∈ Set.Icc c d := hsub (Set.right_mem_Icc.mpr hab)
      exact ⟨ha.1, hb.2⟩
    · left
      exact lt_of_not_ge hab
  · rintro (hba | ⟨hca, hbd⟩) x hx
    · exfalso
      linarith [hx.1, hx.2]
    · exact ⟨le_trans hca hx.1, le_trans hx.2 hbd⟩

/-- `isSubCellBool` decides `IsSubCellOf` without extra nonemptiness assumptions. -/
theorem isSubCellBool_eq_true_iff (child parent : CoverageCell2D) :
    isSubCellBool child parent = true ↔ IsSubCellOf child parent := by
  rw [isSubCellBool, decide_eq_true_eq, isSubCellOf_iff, angleSet_def, angleSet_def,
    distanceSet_def, distanceSet_def, icc_subset_icc_iff, icc_subset_icc_iff]

/-- Single-layer candidate selection (Steps 8–13 of Algorithm 3): among eligible candidates
in `Fin (M + 1)`, selects an index maximizing `score`. -/
noncomputable def selectBestCandidate {M : ℕ} (score : Fin (M + 1) → ℝ)
    (eligible : Fin (M + 1) → Bool) : Fin (M + 1) :=
  (go (List.finRange (M + 1)) none).getD 0
where
  /-- Accumulates the highest-scoring eligible candidate over a list of indices. -/
  go : List (Fin (M + 1)) → Option (Fin (M + 1)) → Option (Fin (M + 1))
    | [], acc => acc
    | k :: ks, acc =>
      if eligible k then
        let acc' :=
          match acc with
          | none => some k
          | some best => if score best < score k then some k else some best
        go ks acc'
      else
        go ks acc

private theorem selectBestCandidate_go_some {M : ℕ} (score : Fin (M + 1) → ℝ)
    (eligible : Fin (M + 1) → Bool) :
    ∀ (ks : List (Fin (M + 1))) (b : Fin (M + 1)),
      eligible b = true →
      ∃ best, selectBestCandidate.go score eligible ks (some b) = some best ∧
        eligible best = true ∧
        score b ≤ score best ∧
        ∀ k ∈ ks, eligible k = true → score k ≤ score best
  | [], b, hb => ⟨b, rfl, hb, le_rfl, fun _ hk ↦ nomatch hk⟩
  | k :: ks, b, hb => by
    cases hk : eligible k
    · simp only [selectBestCandidate.go, hk, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨best, hfold, hbest_el, hb_le, hks⟩ :=
        selectBestCandidate_go_some score eligible ks b hb
      refine ⟨best, hfold, hbest_el, hb_le, fun x hx hxel ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx_mem
      · simp [hk] at hxel
      · exact hks x hx_mem hxel
    · set b' : Fin (M + 1) := if score b < score k then k else b
      have hsome_b' : (if score b < score k then some k else some b) = some b' := by
        dsimp only [b']; split_ifs <;> rfl
      have hb'_el : eligible b' = true := by dsimp only [b']; split_ifs <;> assumption
      have hb_le_b' : score b ≤ score b' := by
        dsimp only [b']; split_ifs with hlt <;> [exact le_of_lt hlt; exact le_rfl]
      have hk_le_b' : score k ≤ score b' := by
        dsimp only [b']; split_ifs with hlt <;> [exact le_rfl; exact le_of_not_gt hlt]
      obtain ⟨best, hfold, hbest_el, hb'_le, hks⟩ :=
        selectBestCandidate_go_some score eligible ks b' hb'_el
      simp only [selectBestCandidate.go, hk, ↓reduceIte, hsome_b']
      refine ⟨best, hfold, hbest_el, le_trans hb_le_b' hb'_le, fun x hx hxel ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx_mem
      · exact le_trans hk_le_b' hb'_le
      · exact hks x hx_mem hxel

private theorem selectBestCandidate_go_exists {M : ℕ} (score : Fin (M + 1) → ℝ)
    (eligible : Fin (M + 1) → Bool) :
    ∀ (ks : List (Fin (M + 1))),
      (∃ k₀ ∈ ks, eligible k₀ = true) →
      ∃ best, selectBestCandidate.go score eligible ks none = some best ∧
        eligible best = true ∧
        ∀ k ∈ ks, eligible k = true → score k ≤ score best
  | [], ⟨_, hk₀, _⟩ => nomatch hk₀
  | k :: ks, ⟨k₀, hk₀_mem, hk₀_el⟩ => by
    cases hk : eligible k
    · simp only [selectBestCandidate.go, hk, Bool.false_eq_true, ↓reduceIte]
      have hk₀_ks : k₀ ∈ ks := by
        rcases List.mem_cons.mp hk₀_mem with rfl | hmem
        · simp [hk] at hk₀_el
        · exact hmem
      obtain ⟨best, hfold, hbest_el, hks⟩ :=
        selectBestCandidate_go_exists score eligible ks ⟨k₀, hk₀_ks, hk₀_el⟩
      refine ⟨best, hfold, hbest_el, fun x hx hxel ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx_mem
      · simp [hk] at hxel
      · exact hks x hx_mem hxel
    · simp only [selectBestCandidate.go, hk, ↓reduceIte]
      obtain ⟨best, hfold, hbest_el, hk_le, hks⟩ :=
        selectBestCandidate_go_some score eligible ks k hk
      refine ⟨best, hfold, hbest_el, fun x hx hxel ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx_mem
      · exact hk_le
      · exact hks x hx_mem hxel

/-- Whenever at least one candidate in `Fin (M + 1)` is eligible, `selectBestCandidate` returns
an eligible candidate achieving the maximum score among all eligible candidates. -/
theorem selectBestCandidate_spec {M : ℕ} (score : Fin (M + 1) → ℝ)
    (eligible : Fin (M + 1) → Bool) (hex : ∃ k₀ : Fin (M + 1), eligible k₀ = true) :
    eligible (selectBestCandidate score eligible) = true ∧
      ∀ k : Fin (M + 1), eligible k = true →
        score k ≤ score (selectBestCandidate score eligible) := by
  obtain ⟨k₀, hk₀⟩ := hex
  obtain ⟨best, hfold, hbest_el, hmax⟩ :=
    selectBestCandidate_go_exists score eligible (List.finRange (M + 1))
      ⟨k₀, List.mem_finRange k₀, hk₀⟩
  have hsel : selectBestCandidate score eligible = best := by simp [selectBestCandidate, hfold]
  rw [hsel]
  exact ⟨hbest_el, fun k hk ↦ hmax k (List.mem_finRange k) hk⟩

/-- If an eligible candidate satisfies `P` and every eligible candidate satisfying `P` has
strictly greater score than every eligible candidate not satisfying `P`, then
`selectBestCandidate` selects a candidate satisfying `P`. -/
theorem selectBestCandidate_holds_of_dominance {M : ℕ} (score : Fin (M + 1) → ℝ)
    (eligible : Fin (M + 1) → Bool) (P : Fin (M + 1) → Prop)
    (hcov : ∃ k₀ : Fin (M + 1), eligible k₀ = true ∧ P k₀)
    (hdom : ∀ k₁ k₂ : Fin (M + 1),
      eligible k₁ = true → P k₁ → eligible k₂ = true → ¬P k₂ → score k₂ < score k₁) :
    P (selectBestCandidate score eligible) := by
  obtain ⟨k₀, hk₀_el, hk₀_P⟩ := hcov
  obtain ⟨hbest_el, hmax⟩ := selectBestCandidate_spec score eligible ⟨k₀, hk₀_el⟩
  by_contra hnotP
  have hlt : score (selectBestCandidate score eligible) < score k₀ :=
    hdom k₀ (selectBestCandidate score eligible) hk₀_el hk₀_P hbest_el hnotP
  linarith [hmax k₀ hk₀_el]

/-- Received baseband signal $y_{l,k} = {\bf h}^H {\bf v}_{l,k} s + n_{l,k}$ for candidate $k$ at
layer $l$ (Step 9 of Algorithm 3). -/
noncomputable def layerReceivedSignal {N M : ℕ} (h : EuclideanSpace ℂ (Fin N)) (s : ℂ)
    (codeword : ℕ → Fin (M + 1) → EuclideanSpace ℂ (Fin N))
    (noise : ℕ → Fin (M + 1) → ℂ) (l : ℕ) (k : Fin (M + 1)) : ℂ :=
  downlinkReceivedSignal h (codeword l k) s (noise l k)

/-- Layer-by-layer 2D hierarchical beam search over $L$ multi-resolution codebook layers
(Steps 6–16 of Algorithm 3), returning the optimal candidate index $k_{\mathrm{opt}}(l)$ at
layer $l$. -/
noncomputable def hierarchicalBeamSearch {N M : ℕ} (h : EuclideanSpace ℂ (Fin N)) (s : ℂ)
    (codeword : ℕ → Fin (M + 1) → EuclideanSpace ℂ (Fin N))
    (cell : ℕ → Fin (M + 1) → CoverageCell2D)
    (noise : ℕ → Fin (M + 1) → ℂ) : ℕ → Fin (M + 1)
  | 0 =>
    selectBestCandidate
      (fun k ↦ ‖layerReceivedSignal h s codeword noise 0 k‖)
      (fun _ ↦ true)
  | l + 1 =>
    let k_prev := hierarchicalBeamSearch h s codeword cell noise l
    selectBestCandidate
      (fun k ↦ ‖layerReceivedSignal h s codeword noise (l + 1) k‖)
      (fun k ↦ isSubCellBool (cell (l + 1) k) (cell l k_prev))

/-- Correctness of Algorithm 3 (`hierarchicalBeamSearch_tracks_target`): if a target user
location $(\theta^\star, r^\star)$ is covered at layer $0$, every covered cell at layer $l < L$
has a covering child cell at layer $l + 1$, and at each layer the received signal amplitude
$\|y_{l,k}\|$ on any cell covering $(\theta^\star, r^\star)$ strictly exceeds that on every
non-covering cell, then at every layer $l \le L$ the selected candidate $k_{\mathrm{opt}}(l)$
covers $(\theta^\star, r^\star)$. -/
theorem hierarchicalBeamSearch_tracks_target {N M L : ℕ} {θ_star r_star : ℝ}
    (h : EuclideanSpace ℂ (Fin N)) (s : ℂ)
    (codeword : ℕ → Fin (M + 1) → EuclideanSpace ℂ (Fin N))
    (cell : ℕ → Fin (M + 1) → CoverageCell2D)
    (noise : ℕ → Fin (M + 1) → ℂ)
    (h0 : ∃ k₀ : Fin (M + 1), memCell θ_star r_star (cell 0 k₀))
    (hrefine : ∀ l < L, ∀ k : Fin (M + 1), memCell θ_star r_star (cell l k) →
      ∃ k' : Fin (M + 1), IsSubCellOf (cell (l + 1) k') (cell l k) ∧
        memCell θ_star r_star (cell (l + 1) k'))
    (hdom : ∀ l ≤ L, ∀ k₁ k₂ : Fin (M + 1),
      memCell θ_star r_star (cell l k₁) → ¬memCell θ_star r_star (cell l k₂) →
        ‖layerReceivedSignal h s codeword noise l k₂‖ <
          ‖layerReceivedSignal h s codeword noise l k₁‖) :
    ∀ l ≤ L, memCell θ_star r_star (cell l (hierarchicalBeamSearch h s codeword cell noise l)) := by
  intro l
  induction l with
  | zero =>
    intro _
    obtain ⟨k₀, hk₀⟩ := h0
    simp only [hierarchicalBeamSearch]
    exact selectBestCandidate_holds_of_dominance _ _ _ ⟨k₀, rfl, hk₀⟩
      (fun k₁ k₂ _ hk₁ _ hk₂ ↦ hdom 0 (Nat.zero_le L) k₁ k₂ hk₁ hk₂)
  | succ l ih =>
    intro hl
    obtain ⟨k', hsub', hcov'⟩ :=
      hrefine l (Nat.lt_of_succ_le hl) _ (ih (Nat.le_of_succ_le hl))
    have hel' := (isSubCellBool_eq_true_iff _ _).mpr hsub'
    simp only [hierarchicalBeamSearch]
    exact selectBestCandidate_holds_of_dominance _ _ _ ⟨k', hel', hcov'⟩
      (fun k₁ k₂ _ hk₁ _ hk₂ ↦ hdom (l + 1) hl k₁ k₂ hk₁ hk₂)

/-- At the final layer $L$, `hierarchicalBeamSearch` outputs an optimal codeword index whose
coverage cell contains the target user location $(\theta^\star, r^\star)$. -/
theorem hierarchicalBeamSearch_final_tracks_target {N M L : ℕ} {θ_star r_star : ℝ}
    (h : EuclideanSpace ℂ (Fin N)) (s : ℂ)
    (codeword : ℕ → Fin (M + 1) → EuclideanSpace ℂ (Fin N))
    (cell : ℕ → Fin (M + 1) → CoverageCell2D)
    (noise : ℕ → Fin (M + 1) → ℂ)
    (h0 : ∃ k₀ : Fin (M + 1), memCell θ_star r_star (cell 0 k₀))
    (hrefine : ∀ l < L, ∀ k : Fin (M + 1), memCell θ_star r_star (cell l k) →
      ∃ k' : Fin (M + 1), IsSubCellOf (cell (l + 1) k') (cell l k) ∧
        memCell θ_star r_star (cell (l + 1) k'))
    (hdom : ∀ l ≤ L, ∀ k₁ k₂ : Fin (M + 1),
      memCell θ_star r_star (cell l k₁) → ¬memCell θ_star r_star (cell l k₂) →
        ‖layerReceivedSignal h s codeword noise l k₂‖ <
          ‖layerReceivedSignal h s codeword noise l k₁‖) :
    memCell θ_star r_star (cell L (hierarchicalBeamSearch h s codeword cell noise L)) :=
  hierarchicalBeamSearch_tracks_target h s codeword cell noise h0 hrefine hdom L le_rfl

/-- Whenever each layer $l < L$ admits at least one child cell of the selected layer-$l$ cell,
the selected cell at every layer $l \le L$ is nested inside the selected layer-$0$ cell. -/
theorem hierarchicalBeamSearch_subCell_initial {N M L : ℕ}
    (h : EuclideanSpace ℂ (Fin N)) (s : ℂ)
    (codeword : ℕ → Fin (M + 1) → EuclideanSpace ℂ (Fin N))
    (cell : ℕ → Fin (M + 1) → CoverageCell2D)
    (noise : ℕ → Fin (M + 1) → ℂ)
    (hnonempty : ∀ l < L, ∃ k' : Fin (M + 1),
      IsSubCellOf (cell (l + 1) k')
        (cell l (hierarchicalBeamSearch h s codeword cell noise l))) :
    ∀ l ≤ L, IsSubCellOf
      (cell l (hierarchicalBeamSearch h s codeword cell noise l))
      (cell 0 (hierarchicalBeamSearch h s codeword cell noise 0)) := by
  intro l
  induction l with
  | zero => intro _; exact IsSubCellOf.refl _
  | succ l ih =>
    intro hl
    obtain ⟨k', hk'⟩ := hnonempty l (Nat.lt_of_succ_le hl)
    have hel' := (isSubCellBool_eq_true_iff _ _).mpr hk'
    have hstep := (isSubCellBool_eq_true_iff _ _).mp
      (selectBestCandidate_spec
        (fun k ↦ ‖layerReceivedSignal h s codeword noise (l + 1) k‖)
        (fun k ↦ isSubCellBool (cell (l + 1) k)
          (cell l (hierarchicalBeamSearch h s codeword cell noise l)))
        ⟨k', hel'⟩).1
    exact hstep.trans (ih (Nat.le_of_succ_le hl))

/-! ### Beam Training Overhead Formulas and Bounds (Section V-B and Table I) -/

/-- Overhead of far-field exhaustive beam training: $U$ time slots (, Table I). -/
def farFieldExhaustiveOverhead (U : ℕ) : ℕ := U

theorem farFieldExhaustiveOverhead_def (U : ℕ) :
    farFieldExhaustiveOverhead U = U := rfl

@[simp]
theorem farFieldExhaustiveOverhead_apply (U : ℕ) :
    farFieldExhaustiveOverhead U = U := rfl

/-- Overhead of near-field exhaustive polar-domain beam training: $U S$ time slots
(Section V-B, Table I). -/
def nearFieldExhaustiveOverhead (U S : ℕ) : ℕ := U * S

theorem nearFieldExhaustiveOverhead_def (U S : ℕ) :
    nearFieldExhaustiveOverhead U S = U * S := rfl

@[simp]
theorem nearFieldExhaustiveOverhead_apply (U S : ℕ) :
    nearFieldExhaustiveOverhead U S = U * S := rfl

/-- Overhead of time-delay based near-field beam training: $S$ time slots
(Section V-B, Table I). -/
def timeDelayNearFieldOverhead (S : ℕ) : ℕ := S

theorem timeDelayNearFieldOverhead_def (S : ℕ) :
    timeDelayNearFieldOverhead S = S := rfl

@[simp]
theorem timeDelayNearFieldOverhead_apply (S : ℕ) :
    timeDelayNearFieldOverhead S = S := rfl

/-- Overhead of far-field hierarchical beam training across $L$ layers: $\sum_{l=1}^L U^{(l)}$
(Table I). -/
def farFieldHierarchicalOverhead {L : ℕ} (U_layer : Fin L → ℕ) : ℕ :=
  ∑ l : Fin L, U_layer l

theorem farFieldHierarchicalOverhead_def {L : ℕ} (U_layer : Fin L → ℕ) :
    farFieldHierarchicalOverhead U_layer = ∑ l : Fin L, U_layer l := rfl

/-- Overhead of the proposed near-field 2D hierarchical beam training across $L$ layers:
$\sum_{l=1}^L U^{(l)} S^{(l)}$ (Section V-B, Table I). -/
def nearFieldHierarchicalOverhead {L : ℕ} (U_layer S_layer : Fin L → ℕ) : ℕ :=
  ∑ l : Fin L, U_layer l * S_layer l

theorem nearFieldHierarchicalOverhead_def {L : ℕ} (U_layer S_layer : Fin L → ℕ) :
    nearFieldHierarchicalOverhead U_layer S_layer = ∑ l : Fin L, U_layer l * S_layer l := rfl

/-- Strict overhead reduction of 2D hierarchical beam training over exhaustive near-field
search whenever each of the $L \ge 1$ layers tests fewer than $US / L$ codewords. -/
theorem nearFieldHierarchicalOverhead_lt_exhaustive
    {L U S : ℕ} {U_layer S_layer : Fin L → ℕ}
    (hL : 1 ≤ L) (h_bound : ∀ l : Fin L, U_layer l * S_layer l < U * S / L) :
    nearFieldHierarchicalOverhead U_layer S_layer < nearFieldExhaustiveOverhead U S := by
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.mp (by omega)
  rw [nearFieldHierarchicalOverhead_def, nearFieldExhaustiveOverhead_apply]
  calc
    ∑ l : Fin L, U_layer l * S_layer l < ∑ _ : Fin L, (U * S / L) :=
      Finset.sum_lt_sum_of_nonempty hne fun l _ ↦ h_bound l
    _ = L * (U * S / L) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ U * S := Nat.mul_div_le (U * S) L

/-- Logarithmic $\mathcal{O}(\log U + \log S)$ overhead scaling bound for near-field 2D
hierarchical beam training (Section V-B): when binary bisection in angle and distance takes
$L_\theta$ and $L_r$ steps (`2 ^ (L_θ - 1) < U`, `2 ^ (L_r - 1) < S`), `L ≤ L_θ + L_r` layers,
and at most $B$ codewords per layer, the total overhead is bounded by $B (L_\theta + L_r)$ with
$L_\theta \le \lceil \log_2 U \rceil + 1$ and $L_r \le \lceil \log_2 S \rceil + 1$. -/
theorem nearFieldHierarchicalOverhead_logarithmic_bound
    {L L_θ L_r U S B : ℕ} {U_layer S_layer : Fin L → ℕ}
    (hL_θ : 1 ≤ L_θ) (hL_r : 1 ≤ L_r)
    (hL : L ≤ L_θ + L_r)
    (hU : 2 ^ (L_θ - 1) < U) (hS : 2 ^ (L_r - 1) < S)
    (hB : ∀ l : Fin L, U_layer l * S_layer l ≤ B) :
    nearFieldHierarchicalOverhead U_layer S_layer ≤ B * (L_θ + L_r) ∧
      L_θ ≤ Nat.clog 2 U + 1 ∧ L_r ≤ Nat.clog 2 S + 1 := by
  have hsum : nearFieldHierarchicalOverhead U_layer S_layer ≤ B * (L_θ + L_r) := by
    rw [nearFieldHierarchicalOverhead_def]
    calc
      ∑ l : Fin L, U_layer l * S_layer l ≤ ∑ _ : Fin L, B :=
        Finset.sum_le_sum fun l _ ↦ hB l
      _ = L * B := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = B * L := Nat.mul_comm L B
      _ ≤ B * (L_θ + L_r) := Nat.mul_le_mul_left B hL
  have hlog_θ : L_θ - 1 < Nat.clog 2 U :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hU
  have hlog_r : L_r - 1 < Nat.clog 2 S :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hS
  have hθ_le : L_θ ≤ Nat.clog 2 U + 1 := by
    have hsub := Nat.sub_add_cancel hL_θ
    omega
  have hr_le : L_r ≤ Nat.clog 2 S + 1 := by
    have hsub := Nat.sub_add_cancel hL_r
    omega
  exact ⟨hsum, hθ_le, hr_le⟩

/-- Exact numerical beam training overhead values and ordering from Table I
and Section VI for $U = 512$ angle grids, $S = 16$ distance grids, far-field hierarchical
layer sizes $(4, 4, 32)$, and near-field 2D hierarchical layer sizes $(64 \times 4, 8 \times 1,
4 \times 1)$. -/
theorem table1_overhead_comparison :
    farFieldExhaustiveOverhead 512 = 512 ∧
      nearFieldExhaustiveOverhead 512 16 = 8192 ∧
      timeDelayNearFieldOverhead 16 = 16 ∧
      farFieldHierarchicalOverhead (![4, 4, 32] : Fin 3 → ℕ) = 40 ∧
      nearFieldHierarchicalOverhead (![64, 8, 4] : Fin 3 → ℕ) (![4, 1, 1] : Fin 3 → ℕ) = 268 ∧
      268 < 512 ∧ 512 < 8192 := by
  simp [farFieldExhaustiveOverhead, nearFieldExhaustiveOverhead, timeDelayNearFieldOverhead,
    farFieldHierarchicalOverhead, nearFieldHierarchicalOverhead, Fin.sum_univ_three]

end Papers.arxiv_2212_14705

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "On the Longest Flip Sequence to Untangle Segments in the Plane",
   arXiv:2210.12036v3, https://arxiv.org/abs/2210.12036v3. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PointPerturbation
public import PaperLib.Geometry.Euclidean.SegmentCrossing

import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Potential Bounds for Untangling Segments (`arXiv:2210.12036`, §1.2)

Under standard Lean axioms, this module formalizes the geometric reconfiguration definitions of
Section 1.2 (`main.tex:95-109`) of Guilherme D. da Fonseca, Yan Gerard, and Bastien Rivier,
*"On the Longest Flip Sequence to Untangle Segments in the Plane"* (`arXiv:2210.12036`):

* Planar segments in `binom(P, 2)` (`ValidSeg`), segment-segment crossings (`SegmentsCross`),
  and line-segment crossings (`LineCrossesSegment`) on finite point sets `P` in general position
  (`EuclideanSpace.InAffineGeneralPosition`).
* Segment flips `f = (s₁, s₂ ↠ s₁', s₂')` (`Flip`, `Flip.IsValidOn`, `Flip.Applicable`,
  `Flip.apply`), preserving segment cardinality and vertex degrees (`vertexDegree`).
* Flip sequences `M₀, ..., M_m` of length `m` (`FlipSequence`), distinct 4-segment flip sets
  (`Flip.segmentSet`, `FlipSequence.distinctFlipSets`, `FlipSequence.distinctFlipCount`), and
  restriction to active degree-`≥ 1` vertices.
* The four problem versions (`IsMultigraphOn`, `IsMonochromaticMatchingOn`,
  `IsRedBlueMatchingOn`, `IsTSPTourOn`), general segment properties (`SegmentVersion`), and
  extremal flip-sequence lengths `D_Π(n)` (`maxFlipLength`, `dG`, `dMM`, `dRB`, `dTSP`),
  together with Van Leeuwen's `n³` upper bound (`flipSequence_length_le_cube`) establishing
  `BddAbove` for `sSup` and property monotonicity `maxFlipLength_mono`.
-/

public section

open scoped Affine Sym2

namespace Papers.arxiv_2210_12036

open PaperLib PaperLib.EuclideanGeometry

/-! ### Planar segments, crossings, and vertex degrees -/

/-- Ambient Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Recall proper interior crossing of two unordered planar segments (`main.tex:99`). -/
abbrev SegmentsCross (s₁ s₂ : Sym2 Plane) : Prop :=
  PaperLib.EuclideanGeometry.SegmentsCross s₁ s₂

/-- Recall proper interior crossing of an affine line and a planar segment (`main.tex:99-100`). -/
abbrev LineCrossesSegment (ℓ : AffineSubspace ℝ Plane) (s : Sym2 Plane) : Prop :=
  PaperLib.EuclideanGeometry.LineCrossesSegment ℓ s

/-- Cross-product characterization of `SegmentsCross s(a, b) s(c, d)`. -/
theorem segmentsCross_iff_cross2D {a b c d : Plane} :
    SegmentsCross s(a, b) s(c, d) ↔
      cross2D (b - a) (c - a) * cross2D (b - a) (d - a) < 0 ∧
        cross2D (d - c) (a - c) * cross2D (d - c) (b - c) < 0 :=
  segmentsCross_mk_iff_cross2D

/-- Symmetry of `SegmentsCross`. -/
theorem segmentsCross_comm_iff {s₁ s₂ : Sym2 Plane} :
    SegmentsCross s₁ s₂ ↔ SegmentsCross s₂ s₁ :=
  segmentsCross_comm

/-- Nonnegativity of Van Leeuwen's line-potential drop for `LineCrossesSegment`. -/
theorem vanLeeuwen_line_drop_nonneg' {u v p₁ p₂ p₃ p₄ : Plane}
    (huv : u ≠ v) (hcr : SegmentsCross s(p₁, p₃) s(p₂, p₄))
    [DecidablePred (LineCrossesSegment line[ℝ, u, v])] :
    (if LineCrossesSegment line[ℝ, u, v] s(p₁, p₄) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, u, v] s(p₂, p₃) then 1 else 0) ≤
    (if LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) then 1 else 0) :=
  vanLeeuwen_line_drop_nonneg huv hcr

/-- Unit drop of Van Leeuwen's line potential at a critical line for `LineCrossesSegment`. -/
theorem vanLeeuwen_line_drop_eq_one_of_critical' {u v p₁ p₂ p₃ p₄ : Plane}
    (huv : u ≠ v)
    (h1 : 0 ≤ cross2D (v - u) (p₁ - u))
    (h4 : 0 ≤ cross2D (v - u) (p₄ - u))
    (hz : cross2D (v - u) (p₁ - u) = 0 ∨ cross2D (v - u) (p₄ - u) = 0)
    (hsum : 0 < cross2D (v - u) (p₁ - u) + cross2D (v - u) (p₄ - u))
    (h2 : cross2D (v - u) (p₂ - u) < 0)
    (h3 : cross2D (v - u) (p₃ - u) < 0)
    [DecidablePred (LineCrossesSegment line[ℝ, u, v])] :
    (if LineCrossesSegment line[ℝ, u, v] s(p₁, p₄) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, u, v] s(p₂, p₃) then 1 else 0) + 1 =
    (if LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) then 1 else 0) :=
  (vanLeeuwen_line_drop_eq_one_of_critical huv h1 h4 hz hsum h2 h3).symm

/-- Double drop of Van Leeuwen's line potential at a strictly separating line for
`LineCrossesSegment`. -/
theorem vanLeeuwen_line_drop_eq_two_of_strictSep' {u v p₁ p₂ p₃ p₄ : Plane}
    (huv : u ≠ v)
    (hsep : (0 < cross2D (v - u) (p₁ - u) ∧ 0 < cross2D (v - u) (p₄ - u) ∧
        cross2D (v - u) (p₂ - u) < 0 ∧ cross2D (v - u) (p₃ - u) < 0) ∨
      (cross2D (v - u) (p₁ - u) < 0 ∧ cross2D (v - u) (p₄ - u) < 0 ∧
        0 < cross2D (v - u) (p₂ - u) ∧ 0 < cross2D (v - u) (p₃ - u)))
    [DecidablePred (LineCrossesSegment line[ℝ, u, v])] :
    (if LineCrossesSegment line[ℝ, u, v] s(p₁, p₄) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, u, v] s(p₂, p₃) then 1 else 0) + 2 =
    (if LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) then 1 else 0) :=
  (vanLeeuwen_line_drop_eq_two_of_strictSep huv hsep).symm

/-- An unordered segment `s` belongs to `binom(P, 2)` if it is nondegenerate (`¬ s.IsDiag`) and
both of its endpoints belong to `P`. -/
def ValidSeg (P : Finset Plane) (s : Sym2 Plane) : Prop :=
  ¬ s.IsDiag ∧ ∀ x ∈ s, x ∈ P

/-- Endpoint characterization of `ValidSeg P s(a, b)`. -/
theorem validSeg_mk_iff {P : Finset Plane} {a b : Plane} :
    ValidSeg P s(a, b) ↔ a ≠ b ∧ a ∈ P ∧ b ∈ P := by
  unfold ValidSeg
  simp only [Sym2.mk_isDiag_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

/-- Monotonicity of `ValidSeg` in the ambient point set `P`. -/
theorem ValidSeg.mono {P P' : Finset Plane} {s : Sym2 Plane}
    (h : ValidSeg P s) (hsub : P ⊆ P') : ValidSeg P' s :=
  ⟨h.1, fun x hx ↦ hsub (h.2 x hx)⟩

/-- Degree of a point `v` in a multiset `M` of unordered planar segments (`main.tex:103`). -/
noncomputable def vertexDegree (M : Multiset (Sym2 Plane)) (v : Plane) : ℕ := by
  classical
  exact (M.filter fun s ↦ v ∈ s).card

@[simp]
theorem vertexDegree_zero (v : Plane) : vertexDegree 0 v = 0 := by
  classical
  simp [vertexDegree]

/-- Additivity of `vertexDegree` on `s ::ₘ M`. -/
theorem vertexDegree_cons (s : Sym2 Plane) (M : Multiset (Sym2 Plane)) (v : Plane)
    [Decidable (v ∈ s)] :
    vertexDegree (s ::ₘ M) v = (if v ∈ s then 1 else 0) + vertexDegree M v := by
  classical
  unfold vertexDegree
  rw [Multiset.filter_cons]
  split_ifs with hv <;> simp [Nat.add_comm]

/-- Additivity of `vertexDegree` over multiset sum. -/
theorem vertexDegree_add (M₁ M₂ : Multiset (Sym2 Plane)) (v : Plane) :
    vertexDegree (M₁ + M₂) v = vertexDegree M₁ v + vertexDegree M₂ v := by
  classical
  unfold vertexDegree
  rw [Multiset.filter_add, Multiset.card_add]

/-- Handshaking identity on `P`: if every segment in `M` belongs to `binom(P, 2)`, then the sum
of vertex degrees over `P` equals `2 * M.card`. -/
theorem sum_vertexDegree_eq_two_mul_card {P : Finset Plane} {M : Multiset (Sym2 Plane)}
    (hM : ∀ s ∈ M, ValidSeg P s) :
    ∑ v ∈ P, vertexDegree M v = 2 * M.card := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons s M ih =>
    have hs : ValidSeg P s := hM s (Multiset.mem_cons_self s M)
    have hM' : ∀ s' ∈ M, ValidSeg P s' :=
      fun s' hs' ↦ hM s' (Multiset.mem_cons_of_mem hs')
    induction s using Sym2.ind with
    | _ a b =>
      rcases validSeg_mk_iff.mp hs with ⟨hab, haP, hbP⟩
      have hsum_cons :
          ∑ v ∈ P, vertexDegree (s(a, b) ::ₘ M) v =
            (∑ v ∈ P, if v ∈ s(a, b) then 1 else 0) + ∑ v ∈ P, vertexDegree M v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        exact vertexDegree_cons s(a, b) M v
      have htwo : (∑ v ∈ P, if v ∈ s(a, b) then (1 : ℕ) else 0) = 2 := by
        have hflt : (P.filter fun v ↦ v ∈ s(a, b)) = {a, b} := by
          ext v
          simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [← Finset.sum_filter, hflt, Finset.sum_pair hab]
      rw [hsum_cons, htwo, ih hM', Multiset.card_cons]
      ring

/-! ### Flips and flip sequences (`main.tex:101-106`) -/

/-- A planar segment **flip** `f = (s₁, s₂ ↠ s₁', s₂')` replacing crossing segments `{s₁, s₂}` by
opposite cycle segments `{s₁', s₂'}` (`main.tex:101-102`). -/
@[ext]
structure Flip where
  /-- First removed segment. -/
  s₁ : Sym2 Plane
  /-- Second removed segment. -/
  s₂ : Sym2 Plane
  /-- First added segment. -/
  s₁' : Sym2 Plane
  /-- Second added segment. -/
  s₂' : Sym2 Plane

/-- A flip `f` is geometrically valid on `P` if there exist four points `p₁, p₂, p₃, p₄ ∈ P`
such that `s₁ = s(p₁, p₃)` and `s₂ = s(p₂, p₄)` cross and `s₁' = s(p₁, p₄)`, `s₂' = s(p₂, p₃)`
complete a 4-cycle on `{p₁, p₂, p₃, p₄}` (`main.tex:101-102`). -/
def Flip.IsValidOn (P : Finset Plane) (f : Flip) : Prop :=
  ∃ p₁ ∈ P, ∃ p₂ ∈ P, ∃ p₃ ∈ P, ∃ p₄ ∈ P,
    SegmentsCross s(p₁, p₃) s(p₂, p₄) ∧
      f.s₁ = s(p₁, p₃) ∧ f.s₂ = s(p₂, p₄) ∧
      f.s₁' = s(p₁, p₄) ∧ f.s₂' = s(p₂, p₃)

/-- Every valid flip on `P` removes a pair of crossing segments `f.s₁` and `f.s₂`. -/
theorem Flip.IsValidOn.segmentsCross {P : Finset Plane} {f : Flip}
    (hf : f.IsValidOn P) : SegmentsCross f.s₁ f.s₂ := by
  rcases hf with ⟨p₁, _, p₂, _, p₃, _, p₄, _, hcr, hs1, hs2, _, _⟩
  rwa [hs1, hs2]

/-- All four segments of a valid flip on `P` belong to `binom(P, 2)`. -/
theorem Flip.IsValidOn.validSegs {P : Finset Plane} {f : Flip}
    (hf : f.IsValidOn P) :
    ValidSeg P f.s₁ ∧ ValidSeg P f.s₂ ∧ ValidSeg P f.s₁' ∧ ValidSeg P f.s₂' := by
  rcases hf with ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hcr, hs1, hs2, hs1', hs2'⟩
  rcases hcr.pairwise_ne with ⟨hp13, hp24, _, hp14, hp32, _⟩
  rw [hs1, hs2, hs1', hs2']
  exact ⟨validSeg_mk_iff.mpr ⟨hp13, hp₁, hp₃⟩,
    validSeg_mk_iff.mpr ⟨hp24, hp₂, hp₄⟩,
    validSeg_mk_iff.mpr ⟨hp14, hp₁, hp₄⟩,
    validSeg_mk_iff.mpr ⟨hp32.symm, hp₂, hp₃⟩⟩

/-- Monotonicity of `Flip.IsValidOn` in the ambient point set `P`. -/
theorem Flip.IsValidOn.mono {P P' : Finset Plane} {f : Flip}
    (hf : f.IsValidOn P) (hsub : P ⊆ P') : f.IsValidOn P' := by
  rcases hf with ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hcr, hs1, hs2, hs1', hs2'⟩
  exact ⟨p₁, hsub hp₁, p₂, hsub hp₂, p₃, hsub hp₃, p₄, hsub hp₄, hcr, hs1, hs2, hs1', hs2'⟩

/-- Set of four segments `{s₁, s₂, s₁', s₂'}` involved in a flip `f`, used to define distinct
flips (`main.tex:78, 226`). -/
noncomputable def Flip.segmentSet (f : Flip) : Finset (Sym2 Plane) := by
  classical
  exact {f.s₁, f.s₂, f.s₁', f.s₂'}

/-- Explicit four-element finset formula for `Flip.segmentSet`. -/
theorem Flip.segmentSet_eq (f : Flip) [DecidableEq (Sym2 Plane)] :
    f.segmentSet = {f.s₁, f.s₂, f.s₁', f.s₂'} := by
  unfold Flip.segmentSet
  congr!

/-- Characterization of `Flip.IsValidOn P f`. -/
theorem flip_isValidOn_iff {P : Finset Plane} {f : Flip} :
    f.IsValidOn P ↔
      ∃ p₁ ∈ P, ∃ p₂ ∈ P, ∃ p₃ ∈ P, ∃ p₄ ∈ P,
        SegmentsCross s(p₁, p₃) s(p₂, p₄) ∧
          f.s₁ = s(p₁, p₃) ∧ f.s₂ = s(p₂, p₄) ∧
          f.s₁' = s(p₁, p₄) ∧ f.s₂' = s(p₂, p₃) := Iff.rfl

/-- A flip `f` is applicable to a segment multiset `M` on `P` if `f` is valid on `P` and both
crossing segments `f.s₁` and `f.s₂` belong to `M` (`main.tex:102`). -/
def Flip.Applicable (P : Finset Plane) (f : Flip) (M : Multiset (Sym2 Plane)) : Prop :=
  f.IsValidOn P ∧ f.s₁ ∈ M ∧ f.s₂ ∈ M

/-- Characterization of `Flip.Applicable P f M`. -/
theorem flip_applicable_iff {P : Finset Plane} {f : Flip} {M : Multiset (Sym2 Plane)} :
    f.Applicable P M ↔ f.IsValidOn P ∧ f.s₁ ∈ M ∧ f.s₂ ∈ M := Iff.rfl

/-- Result `f(M) = (M \ {s₁, s₂}) ∪ {s₁', s₂'}` of applying a flip `f` to a segment multiset `M`
(`main.tex:102-103`). -/
noncomputable def Flip.apply (f : Flip) (M : Multiset (Sym2 Plane)) : Multiset (Sym2 Plane) := by
  classical
  exact (M.erase f.s₁).erase f.s₂ + (f.s₁' ::ₘ {f.s₂'})

/-- Canonical remainder decomposition when `f` is applicable to `M`: there exists a multiset `R`
such that `M = f.s₁ ::ₘ f.s₂ ::ₘ R` and `f.apply M = f.s₁' ::ₘ f.s₂' ::ₘ R`. -/
theorem Flip.Applicable.exists_decomp {P : Finset Plane} {f : Flip} {M : Multiset (Sym2 Plane)}
    (ha : f.Applicable P M) :
    ∃ R : Multiset (Sym2 Plane),
      M = f.s₁ ::ₘ f.s₂ ::ₘ R ∧ f.apply M = f.s₁' ::ₘ f.s₂' ::ₘ R := by
  classical
  rcases ha with ⟨hval, hm1, hm2⟩
  have hne : f.s₂ ≠ f.s₁ := hval.segmentsCross.ne.symm
  let R := (M.erase f.s₁).erase f.s₂
  have hm2_er : f.s₂ ∈ M.erase f.s₁ := (Multiset.mem_erase_of_ne hne).mpr hm2
  have hM : M = f.s₁ ::ₘ f.s₂ ::ₘ R := by
    calc M = f.s₁ ::ₘ M.erase f.s₁ := (Multiset.cons_erase hm1).symm
      _ = f.s₁ ::ₘ f.s₂ ::ₘ R := by rw [Multiset.cons_erase hm2_er]
  have happ : f.apply M = f.s₁' ::ₘ f.s₂' ::ₘ R := by
    unfold Flip.apply
    change R + (f.s₁' ::ₘ {f.s₂'}) = f.s₁' ::ₘ f.s₂' ::ₘ R
    rw [add_comm]
    simp
  exact ⟨R, hM, happ⟩

/-- Applying an applicable flip preserves the number of segments in `M`. -/
theorem Flip.Applicable.card_apply {P : Finset Plane} {f : Flip} {M : Multiset (Sym2 Plane)}
    (ha : f.Applicable P M) : (f.apply M).card = M.card := by
  obtain ⟨R, hM, happ⟩ := ha.exists_decomp
  rw [happ, hM, Multiset.card_cons, Multiset.card_cons, Multiset.card_cons, Multiset.card_cons]

/-- Applying an applicable flip preserves `ValidSeg P` for all segments in `M`. -/
theorem Flip.Applicable.validSeg_apply {P : Finset Plane} {f : Flip} {M : Multiset (Sym2 Plane)}
    (ha : f.Applicable P M) (hM : ∀ s ∈ M, ValidSeg P s) :
    ∀ s ∈ f.apply M, ValidSeg P s := by
  obtain ⟨R, hM_eq, happ⟩ := ha.exists_decomp
  rcases ha.1.validSegs with ⟨_, _, hs1', hs2'⟩
  rw [happ]
  intro s hs
  rcases Multiset.mem_cons.mp hs with rfl | hs
  · exact hs1'
  · rcases Multiset.mem_cons.mp hs with rfl | hsR
    · exact hs2'
    · exact hM s (by rw [hM_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hsR))

/-- Applying an applicable flip preserves the degree of every vertex in the plane
(`main.tex:103`). -/
theorem Flip.Applicable.vertexDegree_apply {P : Finset Plane} {f : Flip}
    {M : Multiset (Sym2 Plane)} (ha : f.Applicable P M) (v : Plane) :
    vertexDegree (f.apply M) v = vertexDegree M v := by
  classical
  obtain ⟨R, hM_eq, happ⟩ := ha.exists_decomp
  rcases ha.1 with ⟨p₁, _, p₂, _, p₃, _, p₄, _, hcr, hs1, hs2, hs1', hs2'⟩
  rcases hcr.pairwise_ne with ⟨hp13, hp24, hp12, hp14, hp32, hp34⟩
  rw [happ, hM_eq, hs1, hs2, hs1', hs2']
  rw [vertexDegree_cons, vertexDegree_cons, vertexDegree_cons, vertexDegree_cons]
  have hcount :
      (if v ∈ s(p₁, p₄) then 1 else 0) + (if v ∈ s(p₂, p₃) then 1 else 0) =
        (if v ∈ s(p₁, p₃) then 1 else 0) + (if v ∈ s(p₂, p₄) then 1 else 0) := by
    simp only [Sym2.mem_iff]
    by_cases hv1 : v = p₁ <;> by_cases hv2 : v = p₂ <;>
      by_cases hv3 : v = p₃ <;> by_cases hv4 : v = p₄ <;> simp_all
  omega

/-- A **flip sequence** of length `m` on `P` (`main.tex:105`): a sequence of `m + 1` segment
multisets `M₀, ..., M_m` and `m` flips `f₁, ..., f_m` with `M_i = f_i(M_{i-1})`. -/
@[ext]
structure FlipSequence (P : Finset Plane) (m : ℕ) where
  /-- Sequence of `m + 1` segment multisets `M₀, ..., M_m`. -/
  states : Fin (m + 1) → Multiset (Sym2 Plane)
  /-- Sequence of `m` flips `f₁, ..., f_m`. -/
  flips : Fin m → Flip
  /-- Applicability of `f_i` to `M_{i-1}` for every `i`. -/
  applicable : ∀ i : Fin m, (flips i).Applicable P (states i.castSucc)
  /-- Transition equation `M_i = f_i(M_{i-1})` for every `i`. -/
  step_eq : ∀ i : Fin m, states i.succ = (flips i).apply (states i.castSucc)

/-- Trivial length-`0` flip sequence starting at `M₀`. -/
def FlipSequence.nil (P : Finset Plane) (M₀ : Multiset (Sym2 Plane)) : FlipSequence P 0 where
  states := fun _ ↦ M₀
  flips := fun i ↦ i.elim0
  applicable := fun i ↦ i.elim0
  step_eq := fun i ↦ i.elim0

@[simp]
theorem FlipSequence.nil_states (P : Finset Plane) (M₀ : Multiset (Sym2 Plane)) (k : Fin 1) :
    (FlipSequence.nil P M₀).states k = M₀ := by rfl

/-- Finite set of distinct 4-segment flip sets occurring in a flip sequence (`main.tex:226`). -/
noncomputable def FlipSequence.distinctFlipSets {P : Finset Plane} {m : ℕ}
    (seq : FlipSequence P m) : Finset (Finset (Sym2 Plane)) := by
  classical
  exact Finset.univ.image fun i : Fin m ↦ (seq.flips i).segmentSet

/-- Explicit image characterization of `FlipSequence.distinctFlipSets`. -/
theorem FlipSequence.distinctFlipSets_eq {P : Finset Plane} {m : ℕ}
    (seq : FlipSequence P m) [DecidableEq (Finset (Sym2 Plane))] :
    seq.distinctFlipSets = Finset.univ.image (fun i : Fin m ↦ (seq.flips i).segmentSet) := by
  unfold FlipSequence.distinctFlipSets
  refine Finset.ext fun F ↦ ?_
  have h1 : F ∈ Finset.univ.image (fun i : Fin m ↦ (seq.flips i).segmentSet) ↔
      ∃ i : Fin m, (seq.flips i).segmentSet = F := by simp
  rw [h1]
  simp

/-- Number of distinct flips in a flip sequence (`main.tex:230`). -/
noncomputable def FlipSequence.distinctFlipCount {P : Finset Plane} {m : ℕ}
    (seq : FlipSequence P m) : ℕ :=
  seq.distinctFlipSets.card

/-- Cardinality formula for `FlipSequence.distinctFlipCount`. -/
theorem FlipSequence.distinctFlipCount_eq {P : Finset Plane} {m : ℕ}
    (seq : FlipSequence P m) :
    seq.distinctFlipCount = seq.distinctFlipSets.card := by rfl

/-- Every state in a flip sequence has the same segment cardinality as `M₀`. -/
theorem FlipSequence.card_states_eq {P : Finset Plane} {m : ℕ}
    (seq : FlipSequence P m) (k : Fin (m + 1)) :
    (seq.states k).card = (seq.states 0).card := by
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [seq.step_eq i, (seq.applicable i).card_apply, ih]

/-- Every state in a flip sequence preserves `vertexDegree` at every point `v`. -/
theorem FlipSequence.vertexDegree_states_eq {P : Finset Plane} {m : ℕ}
    (seq : FlipSequence P m) (k : Fin (m + 1)) (v : Plane) :
    vertexDegree (seq.states k) v = vertexDegree (seq.states 0) v := by
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [seq.step_eq i, (seq.applicable i).vertexDegree_apply v, ih]

/-- If `M₀` consists of valid segments on `P`, then every state `M_k` in `seq` consists of valid
segments on `P`. -/
theorem FlipSequence.validSeg_states {P : Finset Plane} {m : ℕ}
    (seq : FlipSequence P m) (h0 : ∀ s ∈ seq.states 0, ValidSeg P s)
    (k : Fin (m + 1)) : ∀ s ∈ seq.states k, ValidSeg P s := by
  induction k using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    rw [seq.step_eq i]
    exact (seq.applicable i).validSeg_apply ih

/-! ### Line potentials, crossing potentials, and Van Leeuwen's `n³` bound -/

/-- Potential `Φ_ℓ(M)` of an affine line `ℓ` (`main.tex:181, 233`): number of segments in `M`
(counted with multiplicity) crossed by `ℓ`. -/
noncomputable def linePotential (ℓ : AffineSubspace ℝ Plane) (M : Multiset (Sym2 Plane)) : ℕ := by
  classical
  exact (M.filter fun s ↦ LineCrossesSegment ℓ s).card

@[simp]
theorem linePotential_zero (ℓ : AffineSubspace ℝ Plane) : linePotential ℓ 0 = 0 := by
  classical
  simp [linePotential]

/-- Cons equation for `linePotential`. -/
theorem linePotential_cons (ℓ : AffineSubspace ℝ Plane) (s : Sym2 Plane)
    (M : Multiset (Sym2 Plane)) [Decidable (LineCrossesSegment ℓ s)] :
    linePotential ℓ (s ::ₘ M) =
      (if LineCrossesSegment ℓ s then 1 else 0) + linePotential ℓ M := by
  classical
  unfold linePotential
  rw [Multiset.filter_cons]
  split_ifs with h <;> simp [Nat.add_comm]

/-- For every line `ℓ`, `Φ_ℓ(M) ≤ M.card` (`main.tex:181`). -/
theorem linePotential_le_card (ℓ : AffineSubspace ℝ Plane) (M : Multiset (Sym2 Plane)) :
    linePotential ℓ M ≤ M.card := by
  classical
  exact Multiset.card_le_card (Multiset.filter_le _ M)

/-- Summed line potential `Φ_L(M) = ∑ ℓ ∈ L, Φ_ℓ(M)` over a finite set of lines `L`
(`main.tex:181, 233`). -/
noncomputable def totalLinePotential (L : Finset (AffineSubspace ℝ Plane))
    (M : Multiset (Sym2 Plane)) : ℕ :=
  ∑ ℓ ∈ L, linePotential ℓ M

/-- Sum representation of `totalLinePotential L M`. -/
theorem totalLinePotential_sum_eq (L : Finset (AffineSubspace ℝ Plane))
    (M : Multiset (Sym2 Plane)) :
    totalLinePotential L M = ∑ ℓ ∈ L, linePotential ℓ M := by rfl

@[simp]
theorem totalLinePotential_empty (M : Multiset (Sym2 Plane)) :
    totalLinePotential ∅ M = 0 := by
  simp [totalLinePotential]

/-- Disjoint-union additivity of `totalLinePotential`. -/
theorem totalLinePotential_union_disjoint {L₁ L₂ : Finset (AffineSubspace ℝ Plane)}
    (hdisj : Disjoint L₁ L₂) (M : Multiset (Sym2 Plane))
    [DecidableEq (AffineSubspace ℝ Plane)] :
    totalLinePotential (L₁ ∪ L₂) M = totalLinePotential L₁ M + totalLinePotential L₂ M := by
  unfold totalLinePotential
  exact Finset.sum_union hdisj

/-- Upper bound `Φ_L(M) ≤ L.card * M.card`. -/
theorem totalLinePotential_le (L : Finset (AffineSubspace ℝ Plane))
    (M : Multiset (Sym2 Plane)) :
    totalLinePotential L M ≤ L.card * M.card := by
  calc totalLinePotential L M
      = ∑ ℓ ∈ L, linePotential ℓ M := rfl
    _ ≤ ∑ _ℓ ∈ L, M.card := Finset.sum_le_sum fun ℓ _ ↦ linePotential_le_card ℓ M
    _ = L.card * M.card := by simp

/-- Set of all affine lines spanned by unordered pairs of distinct points in `P`
(`main.tex:233`). -/
noncomputable def allPointLines (P : Finset Plane) : Finset (AffineSubspace ℝ Plane) := by
  classical
  exact (P.sym2.filter fun s ↦ ¬ s.IsDiag).image segLine

/-- Membership characterization for `allPointLines P`. -/
theorem mem_allPointLines_iff {P : Finset Plane} {ℓ : AffineSubspace ℝ Plane} :
    ℓ ∈ allPointLines P ↔ ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ ℓ = line[ℝ, u, v] := by
  classical
  unfold allPointLines
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sym2_iff]
  constructor
  · rintro ⟨s, ⟨hsP, hdiag⟩, rfl⟩
    induction s using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hdiag
      exact ⟨u, hsP u (by simp), v, hsP v (by simp), huv, segLine_mk u v⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    refine ⟨s(u, v), ⟨?_, by simpa [Sym2.mk_isDiag_iff] using huv⟩, segLine_mk u v⟩
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

/-- Cardinality bound `(allPointLines P).card ≤ P.card.choose 2`. -/
theorem card_allPointLines_le_choose_two (P : Finset Plane) :
    (allPointLines P).card ≤ P.card.choose 2 := by
  classical
  unfold allPointLines
  have hle : (P.sym2.filter fun s ↦ ¬ s.IsDiag).card ≤ P.card.choose 2 := by
    have hsub : (P.sym2.filter fun s ↦ ¬ s.IsDiag) = P.offDiag.image (fun uv ↦ s(uv.1, uv.2)) := by
      ext s
      induction s using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mem_iff, forall_eq_or_imp,
          forall_eq, Sym2.mk_isDiag_iff, Finset.mem_image, Finset.mem_offDiag, Prod.exists,
          Sym2.eq_iff]
        constructor
        · rintro ⟨⟨hu, hv⟩, huv⟩
          exact ⟨u, v, ⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
        · rintro ⟨a, b, ⟨ha, hb, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨⟨ha, hb⟩, hab⟩
          · exact ⟨⟨hb, ha⟩, hab.symm⟩
    rw [hsub]
    have hfiber : ∀ s ∈ P.offDiag.image (fun uv ↦ s(uv.1, uv.2)),
        2 ≤ (P.offDiag.filter fun uv ↦ s(uv.1, uv.2) = s).card := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, hab_mem, rfl⟩
      rcases Finset.mem_offDiag.mp hab_mem with ⟨ha, hb, hab⟩
      have hpair_ne : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
      have hsub2 : ({(a, b), (b, a)} : Finset (Plane × Plane)) ⊆
          P.offDiag.filter (fun uv ↦ s(uv.1, uv.2) = s(a, b)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hab_mem, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb, ha, hab.symm⟩, Sym2.eq_swap⟩
      calc 2 = ({(a, b), (b, a)} : Finset (Plane × Plane)).card := (Finset.card_pair hpair_ne).symm
        _ ≤ (P.offDiag.filter fun uv ↦ s(uv.1, uv.2) = s(a, b)).card := Finset.card_le_card hsub2
    have hsum : 2 * (P.offDiag.image fun uv ↦ s(uv.1, uv.2)).card ≤ P.offDiag.card := by
      calc 2 * (P.offDiag.image fun uv ↦ s(uv.1, uv.2)).card
          = ∑ _s ∈ P.offDiag.image (fun uv ↦ s(uv.1, uv.2)), 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ s ∈ P.offDiag.image (fun uv ↦ s(uv.1, uv.2)),
              (P.offDiag.filter fun uv ↦ s(uv.1, uv.2) = s).card :=
            Finset.sum_le_sum hfiber
        _ = P.offDiag.card := (Finset.card_eq_sum_card_image _ _).symm
    have hchoose : 2 * P.card.choose 2 = P.offDiag.card := by
      rw [Finset.offDiag_card, Nat.choose_two_right,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self P.card).two_dvd]
      cases P.card with
      | zero => rfl
      | succ k => simp [Nat.succ_mul, Nat.mul_succ]
    omega
  exact Finset.card_image_le.trans hle

/-- Cardinality bound `(allPointLines P).card ≤ 2 * n ^ 2` whenever `P.card ≤ 2 * n`. -/
theorem card_allPointLines_le_two_mul_sq {P : Finset Plane} {n : ℕ} (hP : P.card ≤ 2 * n) :
    (allPointLines P).card ≤ 2 * n ^ 2 := by
  have h1 : (allPointLines P).card ≤ P.card.choose 2 := card_allPointLines_le_choose_two P
  have h2 : P.card.choose 2 ≤ (2 * n).choose 2 := Nat.choose_le_choose 2 hP
  have h3 : (2 * n).choose 2 ≤ 2 * n ^ 2 := by
    rw [Nat.choose_two_right]
    have hmul : 2 * n * (2 * n - 1) ≤ 2 * (2 * n ^ 2) := by
      calc 2 * n * (2 * n - 1) ≤ 2 * n * (2 * n) :=
            Nat.mul_le_mul_left (2 * n) (Nat.sub_le (2 * n) 1)
        _ = 2 * (2 * n ^ 2) := by ring
    exact Nat.div_le_of_le_mul hmul
  exact h1.trans (h2.trans h3)

/-- Van Leeuwen step monotonicity on `linePotential ℓ`: for any line `ℓ = line[ℝ, u, v]` (`u ≠ v`)
and any applicable flip `f` on `M`, `linePotential ℓ (f.apply M) ≤ linePotential ℓ M`. -/
theorem Flip.Applicable.linePotential_apply_le {P : Finset Plane} {f : Flip}
    {M : Multiset (Sym2 Plane)} (ha : f.Applicable P M)
    {u v : Plane} (huv : u ≠ v) :
    linePotential line[ℝ, u, v] (f.apply M) ≤ linePotential line[ℝ, u, v] M := by
  classical
  obtain ⟨R, hM, happ⟩ := ha.exists_decomp
  rcases ha.1 with ⟨p₁, _, p₂, _, p₃, _, p₄, _, hcr, hs1, hs2, hs1', hs2'⟩
  rw [happ, hM, hs1, hs2, hs1', hs2',
    linePotential_cons, linePotential_cons, linePotential_cons, linePotential_cons]
  have hdrop := vanLeeuwen_line_drop_nonneg huv hcr
  dsimp only [LineCrossesSegment] at *
  omega

/-- Every applicable flip on a general-position point set `P` decreases `totalLinePotential` over
`allPointLines P` by at least `2` (since both crossed diagonals drop by `1`). -/
theorem Flip.Applicable.totalLinePotential_allPointLines_drop {P : Finset Plane}
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    {f : Flip} {M : Multiset (Sym2 Plane)} (ha : f.Applicable P M) :
    totalLinePotential (allPointLines P) (f.apply M) + 2 ≤
      totalLinePotential (allPointLines P) M := by
  classical
  obtain ⟨R, hM, happ⟩ := ha.exists_decomp
  rcases ha.1 with ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hcr, hs1, hs2, hs1', hs2'⟩
  rcases hcr.pairwise_ne with ⟨hp13, hp24, hp12, hp14, _, _⟩
  let ℓ₁ := line[ℝ, p₁, p₃]
  let ℓ₂ := line[ℝ, p₂, p₄]
  have hℓ₁_mem : ℓ₁ ∈ allPointLines P :=
    mem_allPointLines_iff.mpr ⟨p₁, hp₁, p₃, hp₃, hp13, rfl⟩
  have hℓ₂_mem : ℓ₂ ∈ allPointLines P :=
    mem_allPointLines_iff.mpr ⟨p₂, hp₂, p₄, hp₄, hp24, rfl⟩
  have hℓ_ne : ℓ₁ ≠ ℓ₂ := by
    intro heq
    have hsym := (line_eq_line_iff_pair_eq_of_inAffineGeneralPosition hgp
      hp₁ hp₃ hp₂ hp₄ hp13 hp24).mp heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h, _⟩ | ⟨h, _⟩
    · exact hp12 h
    · exact hp14 h
  have hd1 : linePotential ℓ₁ M = linePotential ℓ₁ (f.apply M) + 1 := by
    rw [happ, hM, hs1, hs2, hs1', hs2',
      linePotential_cons, linePotential_cons, linePotential_cons, linePotential_cons]
    have hdiag := vanLeeuwen_line_drop_diag_left hcr
    dsimp only [LineCrossesSegment, ℓ₁] at *
    omega
  have hd2 : linePotential ℓ₂ M = linePotential ℓ₂ (f.apply M) + 1 := by
    rw [happ, hM, hs1, hs2, hs1', hs2',
      linePotential_cons, linePotential_cons, linePotential_cons, linePotential_cons]
    have hdiag := vanLeeuwen_line_drop_diag_right hcr
    dsimp only [LineCrossesSegment, ℓ₂] at *
    omega
  have hrest : ∀ ℓ ∈ ((allPointLines P).erase ℓ₁).erase ℓ₂,
      linePotential ℓ (f.apply M) ≤ linePotential ℓ M := by
    intro ℓ hℓ
    have hℓ_all : ℓ ∈ allPointLines P :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hℓ)
    rcases mem_allPointLines_iff.mp hℓ_all with ⟨u, _, v, _, huv, rfl⟩
    exact ha.linePotential_apply_le huv
  let L'' := ((allPointLines P).erase ℓ₁).erase ℓ₂
  have hℓ₂_er : ℓ₂ ∈ (allPointLines P).erase ℓ₁ :=
    Finset.mem_erase.mpr ⟨hℓ_ne.symm, hℓ₂_mem⟩
  have hsum_split : ∀ N : Multiset (Sym2 Plane),
      totalLinePotential (allPointLines P) N =
        linePotential ℓ₁ N + linePotential ℓ₂ N + ∑ ℓ ∈ L'', linePotential ℓ N := by
    intro N
    unfold totalLinePotential
    rw [← Finset.add_sum_erase _ _ hℓ₁_mem, ← Finset.add_sum_erase _ _ hℓ₂_er, add_assoc]
  rw [hsum_split (f.apply M), hsum_split M, hd1, hd2]
  have hsum_le : ∑ ℓ ∈ L'', linePotential ℓ (f.apply M) ≤ ∑ ℓ ∈ L'', linePotential ℓ M :=
    Finset.sum_le_sum hrest
  omega

/-- Active vertex subset `P₀ ⊆ P` of points having positive degree in `M₀`. -/
noncomputable def activeVertices (P : Finset Plane) (M₀ : Multiset (Sym2 Plane)) : Finset Plane :=
  P.filter fun v ↦ 0 < vertexDegree M₀ v

/-- `activeVertices P M₀` is always a subset of `P`. -/
theorem activeVertices_subset (P : Finset Plane) (M₀ : Multiset (Sym2 Plane)) :
    activeVertices P M₀ ⊆ P :=
  Finset.filter_subset _ P

/-- If `M₀` has `n` valid segments on `P`, then `(activeVertices P M₀).card ≤ 2 * n`. -/
theorem card_activeVertices_le {P : Finset Plane} {M₀ : Multiset (Sym2 Plane)}
    (hM₀ : ∀ s ∈ M₀, ValidSeg P s) :
    (activeVertices P M₀).card ≤ 2 * M₀.card := by
  calc (activeVertices P M₀).card
      = ∑ _v ∈ activeVertices P M₀, 1 := by simp
    _ ≤ ∑ v ∈ activeVertices P M₀, vertexDegree M₀ v :=
        Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ P, vertexDegree M₀ v :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ P)
    _ = 2 * M₀.card := sum_vertexDegree_eq_two_mul_card hM₀

/-- Restrict any flip sequence `seq : FlipSequence P m` to its active vertex set
`activeVertices P (seq.states 0)`. -/
noncomputable def FlipSequence.restrictActive {P : Finset Plane} {m : ℕ}
    (seq : FlipSequence P m) :
    FlipSequence (activeVertices P (seq.states 0)) m where
  states := seq.states
  flips := seq.flips
  applicable := fun i ↦ by
    rcases seq.applicable i with ⟨hval, hm1, hm2⟩
    refine ⟨?_, hm1, hm2⟩
    rcases hval with ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hcr, hs1, hs2, hs1', hs2'⟩
    have hpos_of_mem : ∀ {s : Sym2 Plane} {v : Plane},
        s ∈ seq.states i.castSucc → v ∈ s → v ∈ P →
        v ∈ activeVertices P (seq.states 0) := by
      intro s v hs hv hvP
      rw [activeVertices, Finset.mem_filter]
      refine ⟨hvP, ?_⟩
      rw [← seq.vertexDegree_states_eq i.castSucc v]
      classical
      obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hs
      rw [hR, vertexDegree_cons]
      simp only [hv, ↓reduceIte]
      omega
    have hm1' : s(p₁, p₃) ∈ seq.states i.castSucc := hs1 ▸ hm1
    have hm2' : s(p₂, p₄) ∈ seq.states i.castSucc := hs2 ▸ hm2
    exact ⟨p₁, hpos_of_mem hm1' (by simp) hp₁,
      p₂, hpos_of_mem hm2' (by simp) hp₂,
      p₃, hpos_of_mem hm1' (by simp) hp₃,
      p₄, hpos_of_mem hm2' (by simp) hp₄,
      hcr, hs1, hs2, hs1', hs2'⟩
  step_eq := seq.step_eq

@[simp]
theorem FlipSequence.restrictActive_states {P : Finset Plane} {m : ℕ}
    (seq : FlipSequence P m) :
    seq.restrictActive.states = seq.states := by rfl

@[simp]
theorem FlipSequence.restrictActive_flips {P : Finset Plane} {m : ℕ}
    (seq : FlipSequence P m) :
    seq.restrictActive.flips = seq.flips := by rfl

@[simp]
theorem FlipSequence.restrictActive_distinctFlipCount {P : Finset Plane} {m : ℕ}
    (seq : FlipSequence P m) :
    seq.restrictActive.distinctFlipCount = seq.distinctFlipCount := by rfl

/-- **Van Leeuwen's Cubic Bound (`main.tex:58, 74, 233`)**: every flip sequence on a planar
point set `P` in affine general position starting from `n` segments in `binom(P, 2)` has length
`m ≤ n ^ 3`. -/
theorem flipSequence_length_le_cube {P : Finset Plane} {m n : ℕ}
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    (seq : FlipSequence P m)
    (hcard : (seq.states 0).card = n)
    (hvalid : ∀ s ∈ seq.states 0, ValidSeg P s) :
    m ≤ n ^ 3 := by
  let P₀ := activeVertices P (seq.states 0)
  have hgp₀ : EuclideanSpace.InAffineGeneralPosition (P₀ : Set Plane) :=
    hgp.subset (Finset.coe_subset.mpr (activeVertices_subset P (seq.states 0)))
  have hP₀_card : P₀.card ≤ 2 * n := by
    rw [← hcard]
    exact card_activeVertices_le hvalid
  let seq₀ := seq.restrictActive
  let Φ : Fin (m + 1) → ℕ := fun k ↦ totalLinePotential (allPointLines P₀) (seq₀.states k)
  have hstep : ∀ i : Fin m, Φ i.succ + 2 ≤ Φ i.castSucc := fun i ↦ by
    dsimp [Φ]
    rw [seq₀.step_eq i]
    exact (seq₀.applicable i).totalLinePotential_allPointLines_drop hgp₀
  have hsum : 2 * m + Φ (Fin.last m) ≤ Φ 0 := by
    have haux : ∀ k : ℕ, (hk : k ≤ m) → 2 * k + Φ ⟨k, Nat.lt_succ_of_le hk⟩ ≤ Φ 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < m := Nat.lt_of_succ_le hk
        have ih' := ih hk_lt.le
        have hst := hstep ⟨k, hk_lt⟩
        change Φ ⟨k + 1, Nat.lt_succ_of_le hk⟩ + 2 ≤ Φ ⟨k, Nat.lt_succ_of_le hk_lt.le⟩ at hst
        omega
    exact haux m le_rfl
  have hΦ0 : Φ 0 ≤ 2 * n ^ 3 := by
    calc Φ 0 ≤ (allPointLines P₀).card * (seq₀.states 0).card :=
          totalLinePotential_le (allPointLines P₀) (seq₀.states 0)
      _ ≤ (2 * n ^ 2) * n := by
          rw [show seq₀.states 0 = seq.states 0 from rfl, hcard]
          exact Nat.mul_le_mul_right n (card_allPointLines_le_two_mul_sq hP₀_card)
      _ = 2 * n ^ 3 := by ring
  omega

/-! ### Crossing potential `Φ_X(M)` (`main.tex:177`) -/

/-- Number of segments in `M` crossed by a single segment `s`. -/
noncomputable def segCrossCount (s : Sym2 Plane) (M : Multiset (Sym2 Plane)) : ℕ := by
  classical
  exact (M.filter fun s' ↦ SegmentsCross s s').card

@[simp]
theorem segCrossCount_zero (s : Sym2 Plane) : segCrossCount s 0 = 0 := by
  classical
  simp [segCrossCount]

theorem segCrossCount_cons (s t : Sym2 Plane) (M : Multiset (Sym2 Plane))
    [Decidable (SegmentsCross s t)] :
    segCrossCount s (t ::ₘ M) =
      (if SegmentsCross s t then 1 else 0) + segCrossCount s M := by
  classical
  unfold segCrossCount
  rw [Multiset.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

/-- Number of crossing unordered pairs `Φ_X(M)` in a multiset `M` of segments (`main.tex:177`),
defined so that `2 * crossingPotential M = ∑_{s ∈ M} segCrossCount s M`. -/
noncomputable def crossingPotential (M : Multiset (Sym2 Plane)) : ℕ :=
  (M.map fun s ↦ segCrossCount s M).sum / 2

@[simp]
theorem crossingPotential_zero : crossingPotential 0 = 0 := by
  simp [crossingPotential]

/-- Cons formula for the ordered crossing sum `(M.map fun s ↦ segCrossCount s M).sum`. -/
theorem sum_segCrossCount_cons (t : Sym2 Plane) (M : Multiset (Sym2 Plane)) :
    ((t ::ₘ M).map fun s ↦ segCrossCount s (t ::ₘ M)).sum =
      2 * segCrossCount t M + (M.map fun s ↦ segCrossCount s M).sum := by
  classical
  have hcnt : (M.map fun s ↦ if SegmentsCross t s then 1 else 0).sum = segCrossCount t M := by
    unfold segCrossCount
    induction M using Multiset.induction_on with
    | empty => simp
    | @cons u N ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, ih]
      split_ifs <;> simp [Nat.add_comm]
  rw [Multiset.map_cons, Multiset.sum_cons]
  have htt : segCrossCount t (t ::ₘ M) = segCrossCount t M := by
    simp [segCrossCount_cons, not_segmentsCross_self]
  have hrest : (M.map fun s ↦ segCrossCount s (t ::ₘ M)).sum =
      segCrossCount t M + (M.map fun s ↦ segCrossCount s M).sum := by
    have hmap : M.map (fun s ↦ segCrossCount s (t ::ₘ M)) =
        M.map (fun s ↦ (if SegmentsCross t s then 1 else 0) + segCrossCount s M) := by
      refine Multiset.map_congr rfl fun s _ ↦ ?_
      rw [segCrossCount_cons]
      by_cases h : SegmentsCross s t
      · simp [h, h.symm]
      · have h' : ¬ SegmentsCross t s := fun ht ↦ h ht.symm
        simp [h, h']
    rw [hmap, Multiset.sum_map_add, hcnt]
  rw [htt, hrest]
  ring

/-- Exact parity of the ordered crossing sum: `2 * crossingPotential M` equals the ordered sum. -/
theorem two_mul_crossingPotential_eq (M : Multiset (Sym2 Plane)) :
    2 * crossingPotential M = (M.map fun s ↦ segCrossCount s M).sum := by
  have hdvd : 2 ∣ (M.map fun s ↦ segCrossCount s M).sum := by
    induction M using Multiset.induction_on with
    | empty => simp
    | @cons t N ih =>
      rw [sum_segCrossCount_cons]
      exact dvd_add (dvd_mul_right 2 _) ih
  unfold crossingPotential
  exact Nat.mul_div_cancel' hdvd

/-- Cons recursion `crossingPotential (t ::ₘ M) = segCrossCount t M + crossingPotential M`. -/
theorem crossingPotential_cons (t : Sym2 Plane) (M : Multiset (Sym2 Plane)) :
    crossingPotential (t ::ₘ M) = segCrossCount t M + crossingPotential M := by
  have h := two_mul_crossingPotential_eq (t ::ₘ M)
  rw [sum_segCrossCount_cons, ← two_mul_crossingPotential_eq M] at h
  omega

/-- Upper bound `crossingPotential M ≤ M.card.choose 2` (`main.tex:177`: `Φ_X(M) ≤ binom(n, 2)`). -/
theorem crossingPotential_le_choose_two (M : Multiset (Sym2 Plane)) :
    crossingPotential M ≤ M.card.choose 2 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons t N ih =>
    rw [crossingPotential_cons, Multiset.card_cons, Nat.choose_succ_succ, Nat.choose_one_right]
    have hcnt : segCrossCount t N ≤ N.card := by
      classical
      exact Multiset.card_le_card (Multiset.filter_le _ N)
    exact Nat.add_le_add hcnt ih

/-! ### The four problem versions and extremal lengths `D_Π(n)` (`main.tex:108`) -/

/-- **Multigraph property (`G`)**: `M` is a multiset of `n` valid segments on `P`
(`main.tex:103, 108`). -/
def IsMultigraphOn (P : Finset Plane) (n : ℕ) (M : Multiset (Sym2 Plane)) : Prop :=
  M.card = n ∧ ∀ s ∈ M, ValidSeg P s

/-- Characterization of `IsMultigraphOn P n M`. -/
theorem isMultigraphOn_iff {P : Finset Plane} {n : ℕ} {M : Multiset (Sym2 Plane)} :
    IsMultigraphOn P n M ↔ M.card = n ∧ ∀ s ∈ M, ValidSeg P s := Iff.rfl

/-- **Monochromatic matching property (`MM`)**: `P` has `2 * n` points and `M` is a multiset of
`n` valid segments on `P` in which every point of `P` has degree `1` (`main.tex:63, 108`). -/
def IsMonochromaticMatchingOn (P : Finset Plane) (n : ℕ) (M : Multiset (Sym2 Plane)) : Prop :=
  IsMultigraphOn P n M ∧ P.card = 2 * n ∧ ∀ v ∈ P, vertexDegree M v = 1

/-- Characterization of `IsMonochromaticMatchingOn P n M`. -/
theorem isMonochromaticMatchingOn_iff {P : Finset Plane} {n : ℕ} {M : Multiset (Sym2 Plane)} :
    IsMonochromaticMatchingOn P n M ↔
      IsMultigraphOn P n M ∧ P.card = 2 * n ∧ ∀ v ∈ P, vertexDegree M v = 1 := Iff.rfl

/-- **Red-blue matching property (`RB`)**: `P = R ∪ B` is partitioned into `n` red points `R` and
`n` blue points `B` (`Disjoint R B`), and `M` is a matching of `n` segments each connecting a red
point in `R` to a blue point in `B` (`main.tex:67, 108`). -/
def IsRedBlueMatchingOn (R B : Finset Plane) (n : ℕ) (M : Multiset (Sym2 Plane)) : Prop :=
  Disjoint R B ∧ R.card = n ∧ B.card = n ∧
    IsMonochromaticMatchingOn (R ∪ B) n M ∧
    ∀ s ∈ M, ∃ r ∈ R, ∃ b ∈ B, s = s(r, b)

/-- Characterization of `IsRedBlueMatchingOn R B n M`. -/
theorem isRedBlueMatchingOn_iff {R B : Finset Plane} {n : ℕ} {M : Multiset (Sym2 Plane)} :
    IsRedBlueMatchingOn R B n M ↔
      Disjoint R B ∧ R.card = n ∧ B.card = n ∧
        IsMonochromaticMatchingOn (R ∪ B) n M ∧
        ∀ s ∈ M, ∃ r ∈ R, ∃ b ∈ B, s = s(r, b) := Iff.rfl

/-- **TSP tour / Hamiltonian cycle property (`TSP`)**: `P` has `n ≥ 3` points and `M` is the
multiset of `n` consecutive segments of a cyclic ordering of `P` (`main.tex:58, 108`). -/
def IsTSPTourOn (P : Finset Plane) (n : ℕ) (M : Multiset (Sym2 Plane)) : Prop :=
  P.card = n ∧ 3 ≤ n ∧
    ∃ cyc : Fin n → Plane,
      Function.Injective cyc ∧
      (∀ k : Fin n, cyc k ∈ P) ∧
      M = (Finset.univ : Finset (Fin n)).val.map fun k : Fin n ↦
        s(cyc k, cyc ⟨(k.1 + 1) % n, Nat.mod_lt _ k.pos⟩)

/-- Characterization of `IsTSPTourOn P n M`. -/
theorem isTSPTourOn_iff {P : Finset Plane} {n : ℕ} {M : Multiset (Sym2 Plane)} :
    IsTSPTourOn P n M ↔
      P.card = n ∧ 3 ≤ n ∧
        ∃ cyc : Fin n → Plane,
          Function.Injective cyc ∧
          (∀ k : Fin n, cyc k ∈ P) ∧
          M = (Finset.univ : Finset (Fin n)).val.map fun k : Fin n ↦
            s(cyc k, cyc ⟨(k.1 + 1) % n, Nat.mod_lt _ k.pos⟩) := Iff.rfl

/-- Every `IsTSPTourOn P n M` is a multigraph `IsMultigraphOn P n M`. -/
theorem IsTSPTourOn.isMultigraphOn {P : Finset Plane} {n : ℕ} {M : Multiset (Sym2 Plane)}
    (h : IsTSPTourOn P n M) : IsMultigraphOn P n M := by
  rcases h with ⟨_, hn3, cyc, hinj, hmemP, rfl⟩
  refine ⟨by simp, fun s hs ↦ ?_⟩
  rcases Multiset.mem_map.mp hs with ⟨k, _, rfl⟩
  let k' : Fin n := ⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hkk' : k ≠ k' := by
    intro heq
    have hval : k.1 = (k.1 + 1) % n := congrArg Fin.val heq
    by_cases hlt : k.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hk_eq : k.1 + 1 = n := by omega
      rw [hk_eq, Nat.mod_self] at hval; omega
  exact validSeg_mk_iff.mpr ⟨hinj.ne hkk', hmemP k, hmemP k'⟩

/-- A **segment reconfiguration version** at size `n`: a collection of admissible pairs `(P, S)`
where `S : Set (Multiset (Sym2 Plane))` is a set of admissible `n`-segment multigraphs on `P`. -/
structure SegmentVersion (n : ℕ) where
  /-- Set of admissible `(P, S)` instances of the version. -/
  instances : Set (Finset Plane × Set (Multiset (Sym2 Plane)))
  /-- Soundness: every admissible set `S` on `P` consists of valid `n`-segment multigraphs. -/
  to_multigraph : ∀ {P S M}, (P, S) ∈ instances → M ∈ S → IsMultigraphOn P n M

/-- A flip sequence `seq : FlipSequence P m` is valid for `V : SegmentVersion n` if `P` is in
affine general position and there is an admissible state set `S` for `V` containing every state
`M₀, ..., M_m` of `seq` (`main.tex:106-108`). -/
def ValidVersionSeq {n : ℕ} (V : SegmentVersion n) {P : Finset Plane} {m : ℕ}
    (seq : FlipSequence P m) : Prop :=
  EuclideanSpace.InAffineGeneralPosition (P : Set Plane) ∧
    ∃ S : Set (Multiset (Sym2 Plane)),
      (P, S) ∈ V.instances ∧ ∀ k : Fin (m + 1), seq.states k ∈ S

/-- Characterization of `ValidVersionSeq V seq`. -/
theorem validVersionSeq_iff {n : ℕ} {V : SegmentVersion n} {P : Finset Plane} {m : ℕ}
    {seq : FlipSequence P m} :
    ValidVersionSeq V seq ↔
      EuclideanSpace.InAffineGeneralPosition (P : Set Plane) ∧
        ∃ S : Set (Multiset (Sym2 Plane)),
          (P, S) ∈ V.instances ∧ ∀ k : Fin (m + 1), seq.states k ∈ S := Iff.rfl

/-- Set of achievable flip-sequence lengths for `V : SegmentVersion n`. -/
def achievableLengths {n : ℕ} (V : SegmentVersion n) : Set ℕ :=
  { m : ℕ | ∃ (P : Finset Plane) (seq : FlipSequence P m), ValidVersionSeq V seq }

/-- Every achievable flip-sequence length under any `V : SegmentVersion n` is bounded above by
`n ^ 3`. -/
theorem bddAbove_achievableLengths {n : ℕ} (V : SegmentVersion n) :
    BddAbove (achievableLengths V) := by
  refine ⟨n ^ 3, ?_⟩
  rintro m ⟨P, seq, hgp, S, hadm, hstates⟩
  have hmg : IsMultigraphOn P n (seq.states 0) := V.to_multigraph hadm (hstates 0)
  exact flipSequence_length_le_cube hgp seq hmg.1 hmg.2

/-- Maximum flip-sequence length `D_Π(n)` (`main.tex:108`) for a version `V : SegmentVersion n`. -/
noncomputable def maxFlipLength {n : ℕ} (V : SegmentVersion n) : ℕ :=
  sSup (achievableLengths V)

/-- Every valid flip sequence for `V` has length `m ≤ maxFlipLength V`. -/
theorem le_maxFlipLength {n : ℕ} {V : SegmentVersion n} {P : Finset Plane} {m : ℕ}
    {seq : FlipSequence P m} (h : ValidVersionSeq V seq) :
    m ≤ maxFlipLength V :=
  le_csSup (bddAbove_achievableLengths V) ⟨P, seq, h⟩

/-- Upper-bound elimination principle for `maxFlipLength V`. -/
theorem maxFlipLength_le_of_forall {n : ℕ} {V : SegmentVersion n} {B : ℕ}
    (h : ∀ {P : Finset Plane} {m : ℕ} (seq : FlipSequence P m), ValidVersionSeq V seq → m ≤ B) :
    maxFlipLength V ≤ B := by
  unfold maxFlipLength
  rcases (achievableLengths V).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty]; exact Nat.zero_le B
  · exact csSup_le hne fun m ⟨P, seq, hv⟩ ↦ h seq hv

/-- **Property Monotonicity (`main.tex:108`)**: if version `V₁` is stronger than `V₂` (every
admissible state set of `V₁` is contained in an admissible state set of `V₂` on the same point
set `P`), then `maxFlipLength V₁ ≤ maxFlipLength V₂`. -/
theorem maxFlipLength_mono {n : ℕ} {V₁ V₂ : SegmentVersion n}
    (hstronger : ∀ {P S₁}, (P, S₁) ∈ V₁.instances →
      ∃ S₂, (P, S₂) ∈ V₂.instances ∧ S₁ ⊆ S₂) :
    maxFlipLength V₁ ≤ maxFlipLength V₂ := by
  refine maxFlipLength_le_of_forall fun seq ⟨hgp, S₁, hadm₁, hst⟩ ↦ ?_
  obtain ⟨S₂, hadm₂, hsub⟩ := hstronger hadm₁
  exact le_maxFlipLength ⟨hgp, S₂, hadm₂, fun k ↦ hsub (hst k)⟩

/-- Multigraph version `G` at `n` segments (`main.tex:108`). -/
def multigraphVersion (n : ℕ) : SegmentVersion n where
  instances := { ps | ps.2 = { M | IsMultigraphOn ps.1 n M } }
  to_multigraph := by
    intro P S M hadm hM
    change S = { M | IsMultigraphOn P n M } at hadm
    subst hadm
    exact hM

/-- Monochromatic matching version `MM` at `n` segments (`main.tex:64, 108`). -/
def monochromaticMatchingVersion (n : ℕ) : SegmentVersion n where
  instances := { ps | ps.2 = { M | IsMonochromaticMatchingOn ps.1 n M } }
  to_multigraph := by
    intro P S M hadm hM
    change S = { M | IsMonochromaticMatchingOn P n M } at hadm
    subst hadm
    exact hM.1

/-- Red-blue matching version `RB` at `n` segments (`main.tex:67, 108`). -/
def redBlueMatchingVersion (n : ℕ) : SegmentVersion n where
  instances := { ps | ∃ R B : Finset Plane, R ∪ B = ps.1 ∧
    ps.2 = { M | IsRedBlueMatchingOn R B n M } }
  to_multigraph := by
    intro P S M hadm hM
    rcases hadm with ⟨R, B, hRB, hS⟩
    dsimp only at hRB hS
    subst hRB; subst hS
    exact hM.2.2.2.1.1

/-- Euclidean TSP / Hamiltonian cycle version `TSP` at `n` segments (`main.tex:58, 108`). -/
def tspVersion (n : ℕ) : SegmentVersion n where
  instances := { ps | ps.2 = { M | IsTSPTourOn ps.1 n M } }
  to_multigraph := by
    intro P S M hadm hM
    change S = { M | IsTSPTourOn P n M } at hadm
    subst hadm
    exact hM.isMultigraphOn

/-- Maximum flip-sequence length `D_G(n)` in the multigraph version (`main.tex:27, 108`). -/
noncomputable def dG (n : ℕ) : ℕ := maxFlipLength (multigraphVersion n)

/-- Maximum flip-sequence length `D_MM(n)` in the monochromatic matching version
(`main.tex:26, 64`). -/
noncomputable def dMM (n : ℕ) : ℕ := maxFlipLength (monochromaticMatchingVersion n)

/-- Maximum flip-sequence length `D_RB(n)` in the red-blue matching version (`main.tex:25, 67`). -/
noncomputable def dRB (n : ℕ) : ℕ := maxFlipLength (redBlueMatchingVersion n)

/-- Maximum flip-sequence length `D_TSP(n)` in the TSP tour version (`main.tex:24, 58`). -/
noncomputable def dTSP (n : ℕ) : ℕ := maxFlipLength (tspVersion n)

/-- Every valid flip sequence for any `V : SegmentVersion n` yields general-position `P` and
`IsMultigraphOn P n` at every step. -/
theorem ValidVersionSeq.to_multigraph_states {n : ℕ} {V : SegmentVersion n}
    {P : Finset Plane} {m : ℕ} {seq : FlipSequence P m} (h : ValidVersionSeq V seq) :
    EuclideanSpace.InAffineGeneralPosition (P : Set Plane) ∧
      ∀ k : Fin (m + 1), IsMultigraphOn P n (seq.states k) := by
  rcases h with ⟨hgp, S, hadm, hst⟩
  exact ⟨hgp, fun k ↦ V.to_multigraph hadm (hst k)⟩

/-- Lower bound witness rule for `dG n`. -/
theorem le_D_G {n m : ℕ} {P : Finset Plane} (seq : FlipSequence P m)
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    (hst : ∀ k : Fin (m + 1), IsMultigraphOn P n (seq.states k)) :
    m ≤ dG n :=
  le_maxFlipLength ⟨hgp, { M | IsMultigraphOn P n M }, rfl, hst⟩

/-- Upper-bound elimination rule for `dG n`. -/
theorem D_G_le_of_forall {n B : ℕ}
    (h : ∀ {P : Finset Plane} {m : ℕ} (seq : FlipSequence P m),
      EuclideanSpace.InAffineGeneralPosition (P : Set Plane) →
      (∀ k : Fin (m + 1), IsMultigraphOn P n (seq.states k)) → m ≤ B) :
    dG n ≤ B := by
  refine maxFlipLength_le_of_forall fun {P m} seq ⟨hgp, S, hadm, hst⟩ ↦ ?_
  change S = { M | IsMultigraphOn P n M } at hadm
  subst hadm
  exact h seq hgp hst

/-- Lower bound witness rule for `dMM n`. -/
theorem le_D_MM {n m : ℕ} {P : Finset Plane} (seq : FlipSequence P m)
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    (hst : ∀ k : Fin (m + 1), IsMonochromaticMatchingOn P n (seq.states k)) :
    m ≤ dMM n :=
  le_maxFlipLength ⟨hgp, { M | IsMonochromaticMatchingOn P n M }, rfl, hst⟩

/-- Upper-bound elimination rule for `dMM n`. -/
theorem D_MM_le_of_forall {n B : ℕ}
    (h : ∀ {P : Finset Plane} {m : ℕ} (seq : FlipSequence P m),
      EuclideanSpace.InAffineGeneralPosition (P : Set Plane) →
      (∀ k : Fin (m + 1), IsMonochromaticMatchingOn P n (seq.states k)) → m ≤ B) :
    dMM n ≤ B := by
  refine maxFlipLength_le_of_forall fun {P m} seq ⟨hgp, S, hadm, hst⟩ ↦ ?_
  change S = { M | IsMonochromaticMatchingOn P n M } at hadm
  subst hadm
  exact h seq hgp hst

/-- Canonical membership witness for `(multigraphVersion n).instances`. -/
theorem mem_multigraphVersion_instances (P : Finset Plane) (n : ℕ) :
    (P, { M | IsMultigraphOn P n M }) ∈ (multigraphVersion n).instances := by rfl

/-- Canonical membership witness for `(monochromaticMatchingVersion n).instances`. -/
theorem mem_monochromaticMatchingVersion_instances (P : Finset Plane) (n : ℕ) :
    (P, { M | IsMonochromaticMatchingOn P n M }) ∈ (monochromaticMatchingVersion n).instances := by
  rfl

/-- Canonical membership witness for `(tspVersion n).instances`. -/
theorem mem_tspVersion_instances (P : Finset Plane) (n : ℕ) :
    (P, { M | IsTSPTourOn P n M }) ∈ (tspVersion n).instances := by rfl

/-- Canonical membership witness for `(redBlueMatchingVersion n).instances`. -/
theorem mem_redBlueMatchingVersion_instances (R B : Finset Plane) (n : ℕ) [DecidableEq Plane] :
    (R ∪ B, { M | IsRedBlueMatchingOn R B n M }) ∈ (redBlueMatchingVersion n).instances := by
  dsimp [redBlueMatchingVersion]
  exact ⟨R, B, by ext x; simp, rfl⟩

/-- Lower bound witness rule for `dRB n`. -/
theorem le_D_RB {n m : ℕ} {R B : Finset Plane} [DecidableEq Plane]
    (seq : FlipSequence (R ∪ B) m)
    (hgp : EuclideanSpace.InAffineGeneralPosition ((R ∪ B : Finset Plane) : Set Plane))
    (hst : ∀ k : Fin (m + 1), IsRedBlueMatchingOn R B n (seq.states k)) :
    m ≤ dRB n :=
  le_maxFlipLength
    ⟨hgp, { M | IsRedBlueMatchingOn R B n M }, mem_redBlueMatchingVersion_instances R B n, hst⟩

/-- Upper-bound elimination rule for `dRB n`. -/
theorem D_RB_le_of_forall {n K : ℕ}
    (h : ∀ {P R B : Finset Plane} {m : ℕ} (seq : FlipSequence P m),
      R ∪ B = P →
      EuclideanSpace.InAffineGeneralPosition (P : Set Plane) →
      (∀ k : Fin (m + 1), IsRedBlueMatchingOn R B n (seq.states k)) → m ≤ K) :
    dRB n ≤ K := by
  refine maxFlipLength_le_of_forall fun {P m} seq ⟨hgp, S, hadm, hst⟩ ↦ ?_
  rcases hadm with ⟨R, B, hRB, hS⟩
  dsimp only at hRB hS
  subst hS
  exact h seq hRB hgp hst

/-- Lower bound witness rule for `dTSP n`. -/
theorem le_D_TSP {n m : ℕ} {P : Finset Plane} (seq : FlipSequence P m)
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    (hst : ∀ k : Fin (m + 1), IsTSPTourOn P n (seq.states k)) :
    m ≤ dTSP n :=
  le_maxFlipLength ⟨hgp, { M | IsTSPTourOn P n M }, rfl, hst⟩

/-- Upper-bound elimination rule for `dTSP n`. -/
theorem D_TSP_le_of_forall {n B : ℕ}
    (h : ∀ {P : Finset Plane} {m : ℕ} (seq : FlipSequence P m),
      EuclideanSpace.InAffineGeneralPosition (P : Set Plane) →
      (∀ k : Fin (m + 1), IsTSPTourOn P n (seq.states k)) → m ≤ B) :
    dTSP n ≤ B := by
  refine maxFlipLength_le_of_forall fun {P m} seq ⟨hgp, S, hadm, hst⟩ ↦ ?_
  change S = { M | IsTSPTourOn P n M } at hadm
  subst hadm
  exact h seq hgp hst

/-- Right-side inclusion inequality `dMM n ≤ dG n` (`main.tex:127`). -/
theorem D_MM_le_D_G (n : ℕ) : dMM n ≤ dG n := by
  unfold dMM dG
  refine maxFlipLength_mono fun {P S₁} h₁ ↦ ?_
  change S₁ = { M | IsMonochromaticMatchingOn P n M } at h₁
  subst h₁
  exact ⟨{ M | IsMultigraphOn P n M }, rfl, fun _ hM ↦ hM.1⟩

/-- Right-side inclusion inequality `dRB n ≤ dMM n` (`main.tex:121, 127`). -/
theorem D_RB_le_D_MM (n : ℕ) : dRB n ≤ dMM n := by
  unfold dRB dMM
  refine maxFlipLength_mono fun {P S₁} ⟨R, B, hRB, hS₁⟩ ↦ ?_
  dsimp only at hRB hS₁
  subst hS₁
  subst hRB
  exact ⟨{ M | IsMonochromaticMatchingOn (R ∪ B) n M }, rfl, fun _ hM ↦ hM.2.2.2.1⟩

/-- Right-side inclusion inequality `dTSP n ≤ dG n` (`main.tex:127`). -/
theorem D_TSP_le_D_G (n : ℕ) : dTSP n ≤ dG n := by
  unfold dTSP dG
  refine maxFlipLength_mono fun {P S₁} h₁ ↦ ?_
  change S₁ = { M | IsTSPTourOn P n M } at h₁
  subst h₁
  exact ⟨{ M | IsMultigraphOn P n M }, rfl, fun _ hM ↦ hM.isMultigraphOn⟩

/-- Nonemptiness of achievable lengths for `MM` for every `n : ℕ`. -/
theorem achievableLengths_monochromaticMatching_nonempty (n : ℕ) :
    (achievableLengths (monochromaticMatchingVersion n)).Nonempty := by
  classical
  obtain ⟨P, hPcard, _, hgp⟩ := exists_finset_card_isInConvexPosition (2 * n)
  let e : Fin (2 * n) ≃ P := (Fintype.equivFinOfCardEq (by simpa using hPcard)).symm
  let pt : Fin (2 * n) → Plane := fun i ↦ (e i).1
  have hpt_inj : Function.Injective pt := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hpt_mem : ∀ i, pt i ∈ P := fun i ↦ (e i).2
  let M₀ : Multiset (Sym2 Plane) :=
    (Finset.univ : Finset (Fin n)).val.map fun k : Fin n ↦
      s(pt ⟨2 * k.1, by omega⟩, pt ⟨2 * k.1 + 1, by omega⟩)
  have hmg : IsMultigraphOn P n M₀ := by
    refine ⟨by simp [M₀], fun s hs ↦ ?_⟩
    rcases Multiset.mem_map.mp hs with ⟨k, _, rfl⟩
    have hne : (⟨2 * k.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * k.1 + 1, by omega⟩ := by simp
    exact validSeg_mk_iff.mpr ⟨hpt_inj.ne hne, hpt_mem _, hpt_mem _⟩
  have hdeg : ∀ v ∈ P, vertexDegree M₀ v = 1 := by
    intro v hvP
    obtain ⟨idx, rfl⟩ : ∃ idx : Fin (2 * n), pt idx = v := ⟨e.symm ⟨v, hvP⟩, by simp [pt]⟩
    let k₀ : Fin n := ⟨idx.1 / 2, by omega⟩
    have hmem_iff : ∀ k : Fin n,
        pt idx ∈ s(pt ⟨2 * k.1, by omega⟩, pt ⟨2 * k.1 + 1, by omega⟩) ↔ k = k₀ := by
      intro k
      simp only [Sym2.mem_iff, hpt_inj.eq_iff, Fin.ext_iff, k₀]
      omega
    unfold vertexDegree
    have hflt : (M₀.filter fun s ↦ pt idx ∈ s) =
        {s(pt ⟨2 * k₀.1, by omega⟩, pt ⟨2 * k₀.1 + 1, by omega⟩)} := by
      dsimp [M₀]
      rw [Multiset.filter_map]
      have h1 : (Finset.univ.filter fun k : Fin n ↦
          pt idx ∈ s(pt ⟨2 * k.1, by omega⟩, pt ⟨2 * k.1 + 1, by omega⟩)) = {k₀} := by
        ext k
        simp [hmem_iff]
      have hflt_univ : ((Finset.univ : Finset (Fin n)).val.filter
          ((fun s ↦ pt idx ∈ s) ∘ fun k : Fin n ↦
            s(pt ⟨2 * k.1, by omega⟩, pt ⟨2 * k.1 + 1, by omega⟩))) = {k₀} :=
        congrArg Finset.val h1
      rw [hflt_univ, Multiset.map_singleton]
    rw [hflt, Multiset.card_singleton]
  refine ⟨0, P, FlipSequence.nil P M₀, hgp, { M | IsMonochromaticMatchingOn P n M }, rfl,
    fun t ↦ ?_⟩
  simp only [FlipSequence.nil_states]
  exact ⟨hmg, hPcard, hdeg⟩

end Papers.arxiv_2210_12036

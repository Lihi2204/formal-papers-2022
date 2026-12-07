module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaffey, Alberto Padoan, "Circuit
   Model Reduction with Scaled Relative Graphs", arXiv:2204.01434 (v2),
   https://arxiv.org/abs/2204.01434. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ScaledRelativeGraph.Basic
public import PaperLib.Optimization.ScaledRelativeGraph.Classes

/-!
# Scaled Relative Graphs, Geometric Regions, Inversion, and Chord Property

Formalization of Section IV-A and the geometric preliminaries of
Section IV-B of Thomas Chaffey and Alberto Padoan, *"Circuit Model Reduction with Scaled Relative
Graphs"* (`arXiv:2204.01434v2`), built on top of
`PaperLib.Optimization.ScaledRelativeGraph.Basic` and
`PaperLib.Optimization.ScaledRelativeGraph.Classes`:

- Pairwise Scaled Relative Graph sets $z_R(u_1, u_2)$ (`srgPair`) and the union decomposition
  $\mathrm{SRG}(R) = \bigcup_{u_1, u_2} z_R(u_1, u_2)$ (`iUnion_srgPair_eq_srg`).
- Geometric SRG regions (`gainDiskRegion`, `secantDiskRegion`, `coerciveHalfPlaneRegion`) and the
  three input/output property equivalences of Proposition 2 (`srg_subset_gainDiskRegion_iff`,
  `srg_subset_secantDiskRegion_iff`, `srg_subset_coerciveHalfPlaneRegion_iff`).
- Conjugate-free polar complex inversion $r e^{j \omega} \mapsto (1/r) e^{j \omega}$
  (`polarInvComplex`, `polarInv`, `polarInvSet`) and its agreement with standard complex inversion
  on conjugate-symmetric SRGs (`polarInvSet_srg_eq_invSet_srg`, `polarInvComplex_image_finiteSRG`).
- Complex line segments $[z_1, z_2]$ (`complexSegment`), vertical conjugate chords, the chord
  property (`HasChordProperty`), and the minimal chord closure (`chordClosure`).

## Main declarations

- `Papers.arxiv_2204_01434.srgPair`, `Papers.arxiv_2204_01434.iUnion_srgPair_eq_srg`
- `Papers.arxiv_2204_01434.gainDiskRegion`, `Papers.arxiv_2204_01434.secantDiskRegion`,
  `Papers.arxiv_2204_01434.coerciveHalfPlaneRegion`,
  `Papers.arxiv_2204_01434.srg_subset_gainDiskRegion_iff`,
  `Papers.arxiv_2204_01434.srg_subset_secantDiskRegion_iff`,
  `Papers.arxiv_2204_01434.srg_subset_coerciveHalfPlaneRegion_iff`
- `Papers.arxiv_2204_01434.polarInvComplex`, `Papers.arxiv_2204_01434.polarInv`,
  `Papers.arxiv_2204_01434.polarInvSet`, `Papers.arxiv_2204_01434.polarInvSet_srg_eq_invSet_srg`
- `Papers.arxiv_2204_01434.complexSegment`, `Papers.arxiv_2204_01434.HasChordProperty`,
  `Papers.arxiv_2204_01434.chordClosure`

## Source correspondence

- Section IV-A (lines 397–417): `srgPair`, `srgPair_of_ne`, `srgPair_self_eq_singleton_infty`,
  `srgPair_self_eq_empty`, `iUnion_srgPair_eq_srg`.
- Section IV-A, Proposition 2 (, lines 419–428):
  `gainDiskRegion`, `secantDiskRegion`, `coerciveHalfPlaneRegion`,
  `srg_subset_gainDiskRegion_iff`, `srg_subset_gainDiskRegion_iff_isSetLipschitz`,
  `srg_subset_secantDiskRegion_iff`, `srg_subset_secantDiskRegion_iff_isSetCocoercive`,
  `srg_subset_coerciveHalfPlaneRegion_iff`,
  `srg_subset_coerciveHalfPlaneRegion_iff_isSetStronglyMonotone`, `finiteSRG_subset_halfPlane_iff`.
- Section IV-B (lines 437–456): `polarInvComplex`, `polarInv`, `polarInvSet`,
  `polarInvSet_srg_eq_invSet_srg`, `polarInvComplex_image_finiteSRG`, `complexSegment`,
  `mem_verticalChord_iff`, `HasChordProperty`, `chordClosure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_01434

open ComplexConjugate Set
open scoped InnerProductSpace Pointwise Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Pairwise Scaled Relative Graph Sets and Union Decomposition -/

/-- Pairwise Scaled Relative Graph set $z_R(u_1, u_2) \subseteq \mathbb{C} \cup \{\infty\}$ of a
set-valued relation `R : H → Set H` at inputs `u₁, u₂ : H`. -/
noncomputable def srgPair (R : H → Set H) (u₁ u₂ : H) : Set (OnePoint ℂ) := by
  classical
  exact if u₁ ≠ u₂ then
    {z | ∃ (y₁ y₂ : H) (sgn : Bool), y₁ ∈ R u₁ ∧ y₂ ∈ R u₂ ∧
      z = ((MonotoneOperator.srgPoint y₁ y₂ u₁ u₂ sgn : ℂ) : OnePoint ℂ)}
  else if ∃ y₁ ∈ R u₁, ∃ y₂ ∈ R u₂, y₁ ≠ y₂ then {OnePoint.infty} else ∅
/-- Definitional expansion of `srgPair`. -/
theorem srgPair_def (R : H → Set H) (u₁ u₂ : H) :
    srgPair R u₁ u₂ = by
      classical
      exact if u₁ ≠ u₂ then
        {z | ∃ (y₁ y₂ : H) (sgn : Bool), y₁ ∈ R u₁ ∧ y₂ ∈ R u₂ ∧
          z = ((MonotoneOperator.srgPoint y₁ y₂ u₁ u₂ sgn : ℂ) : OnePoint ℂ)}
      else if ∃ y₁ ∈ R u₁, ∃ y₂ ∈ R u₂, y₁ ≠ y₂ then {OnePoint.infty} else ∅ := rfl
/-- Evaluation of `srgPair R u₁ u₂` at distinct inputs `u₁ ≠ u₂`. -/
theorem srgPair_of_ne {R : H → Set H} {u₁ u₂ : H} (h : u₁ ≠ u₂) :
    srgPair R u₁ u₂ = {z | ∃ (y₁ y₂ : H) (sgn : Bool), y₁ ∈ R u₁ ∧ y₂ ∈ R u₂ ∧
      z = ((MonotoneOperator.srgPoint y₁ y₂ u₁ u₂ sgn : ℂ) : OnePoint ℂ)} := by
  simp [srgPair_def, h]
/-- At identical inputs `u₁ = u₂ = u`, `srgPair R u u = {∞}` when `R u` has two distinct outputs. -/
theorem srgPair_self_eq_singleton_infty {R : H → Set H} {u : H}
    (h : ∃ y₁ ∈ R u, ∃ y₂ ∈ R u, y₁ ≠ y₂) : srgPair R u u = {OnePoint.infty} := by
  simp [srgPair_def, h]
/-- At identical inputs `u₁ = u₂ = u`, `srgPair R u u = ∅` whenever `R u` is subsingleton. -/
theorem srgPair_self_eq_empty {R : H → Set H} {u : H} (h : (R u).Subsingleton) :
    srgPair R u u = ∅ := by
  have hnot : ¬ ∃ y₁ ∈ R u, ∃ y₂ ∈ R u, y₁ ≠ y₂ := fun ⟨y₁, hy₁, y₂, hy₂, hne⟩ ↦ hne (h hy₁ hy₂)
  simp [srgPair_def, hnot]
/-- Characterization of `∞ ∈ srgPair R u₁ u₂`. -/
@[simp, grind =] theorem infty_mem_srgPair_iff {R : H → Set H} {u₁ u₂ : H} :
    OnePoint.infty ∈ srgPair R u₁ u₂ ↔ u₁ = u₂ ∧ ∃ y₁ ∈ R u₁, ∃ y₂ ∈ R u₂, y₁ ≠ y₂ := by
  classical
  by_cases h : u₁ ≠ u₂
  · simp [srgPair_of_ne h, h]
  · push Not at h; subst h
    by_cases hex : ∃ y₁ ∈ R u₁, ∃ y₂ ∈ R u₁, y₁ ≠ y₂ <;> simp [srgPair_def, hex]
/-- Characterization of finite complex points `(w : OnePoint ℂ) ∈ srgPair R u₁ u₂`. -/
@[simp, grind =] theorem coe_mem_srgPair_iff {R : H → Set H} {u₁ u₂ : H} {w : ℂ} :
    (w : OnePoint ℂ) ∈ srgPair R u₁ u₂ ↔
      u₁ ≠ u₂ ∧ ∃ (y₁ y₂ : H) (sgn : Bool), y₁ ∈ R u₁ ∧ y₂ ∈ R u₂ ∧
        w = MonotoneOperator.srgPoint y₁ y₂ u₁ u₂ sgn := by
  classical
  by_cases h : u₁ ≠ u₂
  · simp [srgPair_of_ne h, h]
  · push Not at h; subst h
    by_cases hex : ∃ y₁ ∈ R u₁, ∃ y₂ ∈ R u₁, y₁ ≠ y₂ <;> simp [srgPair_def, hex]
/-- Symmetry of the pairwise SRG set: $z_R(u_1, u_2) = z_R(u_2, u_1)$. -/
theorem srgPair_comm (R : H → Set H) (u₁ u₂ : H) : srgPair R u₁ u₂ = srgPair R u₂ u₁ := by
  ext z; induction z using OnePoint.rec with
  | infty =>
    simp only [infty_mem_srgPair_iff]
    exact ⟨fun ⟨h, y₁, hy₁, y₂, hy₂, hne⟩ ↦ ⟨h.symm, y₁, h ▸ hy₁, y₂, h ▸ hy₂, hne⟩,
      fun ⟨h, y₁, hy₁, y₂, hy₂, hne⟩ ↦ ⟨h.symm, y₁, h ▸ hy₁, y₂, h ▸ hy₂, hne⟩⟩
  | coe w =>
    simp only [coe_mem_srgPair_iff]
    refine ⟨fun ⟨hne, y₁, y₂, sgn, hy₁, hy₂, hw⟩ ↦ ⟨hne.symm, y₂, y₁, sgn, hy₂, hy₁,
        hw.trans (MonotoneOperator.srgPoint_symm y₁ y₂ u₁ u₂ sgn).symm⟩,
      fun ⟨hne, y₂, y₁, sgn, hy₂, hy₁, hw⟩ ↦ ⟨hne.symm, y₁, y₂, sgn, hy₁, hy₂,
        hw.trans (MonotoneOperator.srgPoint_symm y₂ y₁ u₂ u₁ sgn).symm⟩⟩
/-- The Scaled Relative Graph of `R` is the union of `srgPair R u₁ u₂` over all input pairs
`u₁, u₂ : H`: $\mathrm{SRG}(R) = \bigcup_{u_1, u_2 \in H} z_R(u_1, u_2)$. -/
theorem iUnion_srgPair_eq_srg (R : H → Set H) :
    (⋃ u₁, ⋃ u₂, srgPair R u₁ u₂) = MonotoneOperator.srg R := by
  ext z; induction z using OnePoint.rec with
  | infty =>
    simp only [Set.mem_iUnion, infty_mem_srgPair_iff, MonotoneOperator.infty_mem_srg_iff,
      MonotoneOperator.isAtMostSingleValued_iff, Set.Subsingleton]
    push Not
    exact ⟨fun ⟨u₁, u₂, h, y₁, hy₁, y₂, hy₂, hne⟩ ↦ ⟨u₁, y₁, hy₁, y₂, h ▸ hy₂, hne⟩,
      fun ⟨u, y₁, hy₁, y₂, hy₂, hne⟩ ↦ ⟨u, u, rfl, y₁, hy₁, y₂, hy₂, hne⟩⟩
  | coe w =>
    simp only [Set.mem_iUnion, coe_mem_srgPair_iff, MonotoneOperator.coe_mem_srg_iff]
    exact ⟨fun ⟨u₁, u₂, hne, y₁, y₂, sgn, hy₁, hy₂, h⟩ ↦ ⟨u₁, u₂, y₁, y₂, sgn, hy₁, hy₂, hne, h⟩,
      fun ⟨u₁, u₂, y₁, y₂, sgn, hy₁, hy₂, hne, h⟩ ↦ ⟨u₁, u₂, hne, y₁, y₂, sgn, hy₁, hy₂, h⟩⟩

/-! ### Geometric Regions and Input/Output Property Characterizations -/

/-- Closed disk region $\{z \in \mathbb{C} \mid |z| \le \lambda\}$ embedded in `OnePoint ℂ`. -/
noncomputable def gainDiskRegion (lam : ℝ) : Set (OnePoint ℂ) :=
  ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) lam
/-- Definitional expansion of `gainDiskRegion`. -/
theorem gainDiskRegion_def (lam : ℝ) :
    gainDiskRegion lam = ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) lam := rfl
/-- The point at infinity never belongs to `gainDiskRegion lam`. -/
@[simp] theorem infty_notMem_gainDiskRegion (lam : ℝ) :
    OnePoint.infty ∉ gainDiskRegion lam := by simp [gainDiskRegion_def]
/-- Membership of a finite complex point in `gainDiskRegion lam`. -/
@[simp, grind =] theorem coe_mem_gainDiskRegion_iff {lam : ℝ} {z : ℂ} :
    (z : OnePoint ℂ) ∈ gainDiskRegion lam ↔ ‖z‖ ≤ lam := by
  simp [gainDiskRegion_def, Metric.mem_closedBall, dist_zero_right]
/-- Finite part of `gainDiskRegion lam`. -/
@[simp] theorem finitePart_gainDiskRegion (lam : ℝ) :
    OnePoint.finitePart (gainDiskRegion lam) = Metric.closedBall (0 : ℂ) lam := by
  ext z; simp [OnePoint.mem_finitePart_iff, Metric.mem_closedBall, dist_zero_right]

/-- Closed secant-gain disk $\{z \in \mathbb{C} \mid |z - \gamma / 2| \le \gamma / 2\}$ embedded in
`OnePoint ℂ`, characterizing $1/\gamma$-output strict incremental positivity. -/
noncomputable def secantDiskRegion (γ : ℝ) : Set (OnePoint ℂ) :=
  ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2)
/-- Definitional expansion of `secantDiskRegion`. -/
theorem secantDiskRegion_def (γ : ℝ) :
    secantDiskRegion γ = ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2) :=
  rfl
/-- The point at infinity never belongs to `secantDiskRegion γ`. -/
@[simp] theorem infty_notMem_secantDiskRegion (γ : ℝ) :
    OnePoint.infty ∉ secantDiskRegion γ := by simp [secantDiskRegion_def]
/-- Membership of a finite complex point in `secantDiskRegion γ`. -/
@[simp, grind =] theorem coe_mem_secantDiskRegion_iff {γ : ℝ} {z : ℂ} :
    (z : OnePoint ℂ) ∈ secantDiskRegion γ ↔ z ∈ Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2) := by
  simp [secantDiskRegion_def]
/-- Finite part of `secantDiskRegion γ`. -/
@[simp] theorem finitePart_secantDiskRegion (γ : ℝ) :
    OnePoint.finitePart (secantDiskRegion γ) = Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2) := by
  ext z; simp [OnePoint.mem_finitePart_iff]

/-- Extended right half-plane $\{z \in \mathbb{C} \mid \mathrm{Re}\, z \ge \mu\} \cup \{\infty\}$
in `OnePoint ℂ`, characterizing $\mu$-input strict incremental positivity. -/
def coerciveHalfPlaneRegion (μ : ℝ) : Set (OnePoint ℂ) :=
  (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | μ ≤ z.re}) ∪ {OnePoint.infty}
/-- Definitional expansion of `coerciveHalfPlaneRegion`. -/
theorem coerciveHalfPlaneRegion_def (μ : ℝ) :
    coerciveHalfPlaneRegion μ =
      (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | μ ≤ z.re}) ∪ {OnePoint.infty} := rfl
/-- The point at infinity always belongs to `coerciveHalfPlaneRegion μ`. -/
@[simp] theorem infty_mem_coerciveHalfPlaneRegion (μ : ℝ) :
    OnePoint.infty ∈ coerciveHalfPlaneRegion μ := by simp [coerciveHalfPlaneRegion_def]
/-- Membership of a finite complex point in `coerciveHalfPlaneRegion μ`. -/
@[simp, grind =] theorem coe_mem_coerciveHalfPlaneRegion_iff {μ : ℝ} {z : ℂ} :
    (z : OnePoint ℂ) ∈ coerciveHalfPlaneRegion μ ↔ μ ≤ z.re := by simp [coerciveHalfPlaneRegion_def]
/-- Finite part of `coerciveHalfPlaneRegion μ`. -/
@[simp] theorem finitePart_coerciveHalfPlaneRegion (μ : ℝ) :
    OnePoint.finitePart (coerciveHalfPlaneRegion μ) = {z : ℂ | μ ≤ z.re} := by
  ext z; simp [OnePoint.mem_finitePart_iff]

/-- For `0 ≤ γ`, `w ∈ Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2)` iff `‖w‖ ^ 2 ≤ γ * w.re`. -/
theorem mem_closedBall_half_iff {γ : ℝ} (hγ : 0 ≤ γ) {w : ℂ} :
    w ∈ Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2) ↔ ‖w‖ ^ 2 ≤ γ * w.re := by
  have hr : 0 ≤ γ / 2 := by positivity
  rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  constructor <;> intro h <;> linarith

/-- The secant disk of diameter `γ ≥ 0` is contained in the origin-centered gain disk of radius `γ`,
reflecting that an incremental secant gain `γ` is also an incremental gain bound. -/
theorem secantDiskRegion_subset_gainDiskRegion {γ : ℝ} (hγ : 0 ≤ γ) :
    secantDiskRegion γ ⊆ gainDiskRegion γ := by
  rintro _ ⟨z, hz, rfl⟩; rw [coe_mem_gainDiskRegion_iff]
  have hdist : ‖z - ((γ / 2 : ℝ) : ℂ)‖ ≤ γ / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hnorm : ‖((γ / 2 : ℝ) : ℂ)‖ = γ / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖z‖ = ‖z - ((γ / 2 : ℝ) : ℂ) + ((γ / 2 : ℝ) : ℂ)‖ := by ring_nf
    _ ≤ ‖z - ((γ / 2 : ℝ) : ℂ)‖ + ‖((γ / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ γ / 2 + γ / 2 := by linarith
    _ = γ := add_halves γ

/-- Finite incremental gain characterization: for `0 ≤ lam`, `srg R ⊆ gainDiskRegion lam` iff
`‖y₁ - y₂‖ ≤ lam * ‖u₁ - u₂‖` for all `y₁ ∈ R u₁` and `y₂ ∈ R u₂`. -/
theorem srg_subset_gainDiskRegion_iff {lam : ℝ} (hlam : 0 ≤ lam) {R : H → Set H} :
    MonotoneOperator.srg R ⊆ gainDiskRegion lam ↔
      ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ → ‖y₁ - y₂‖ ≤ lam * ‖u₁ - u₂‖ := by
  refine ⟨fun hsub u₁ u₂ y₁ y₂ hy₁ hy₂ ↦ ?_, fun hlip z hz ↦ ?_⟩
  · rcases eq_or_ne u₁ u₂ with h_eq | hne
    · have hsv : MonotoneOperator.IsAtMostSingleValued R := by
        by_contra hnot
        exact infty_notMem_gainDiskRegion lam (hsub (MonotoneOperator.infty_mem_srg_iff.mpr hnot))
      have hy : y₁ = y₂ := MonotoneOperator.isAtMostSingleValued_iff.mp hsv u₁ hy₁ (h_eq ▸ hy₂)
      rw [hy, sub_self, norm_zero]; exact mul_nonneg hlam (norm_nonneg _)
    · have hmem := hsub
        (MonotoneOperator.coe_mem_srg_iff.mpr ⟨u₁, u₂, y₁, y₂, true, hy₁, hy₂, hne, rfl⟩)
      rw [coe_mem_gainDiskRegion_iff, MonotoneOperator.norm_srgPoint] at hmem
      exact (div_le_iff₀ (norm_sub_pos_iff.mpr hne)).mp hmem
  · induction z using OnePoint.rec with
    | infty =>
      exact False.elim ((MonotoneOperator.infty_mem_srg_iff.mp hz)
        (MonotoneOperator.isSetLipschitz_iff.mpr hlip).isAtMostSingleValued)
    | coe w =>
      obtain ⟨u₁, u₂, y₁, y₂, sgn, hy₁, hy₂, hne, rfl⟩ := MonotoneOperator.coe_mem_srg_iff.mp hz
      rw [coe_mem_gainDiskRegion_iff, MonotoneOperator.norm_srgPoint]
      exact (div_le_iff₀ (norm_sub_pos_iff.mpr hne)).mpr (hlip hy₁ hy₂)

/-- Equivalence between `srg R ⊆ gainDiskRegion lam` and `MonotoneOperator.IsSetLipschitz lam R`
for `0 ≤ lam`. -/
theorem srg_subset_gainDiskRegion_iff_isSetLipschitz {lam : ℝ} (hlam : 0 ≤ lam) {R : H → Set H} :
    MonotoneOperator.srg R ⊆ gainDiskRegion lam ↔ MonotoneOperator.IsSetLipschitz lam R :=
  srg_subset_gainDiskRegion_iff hlam

/-- Secant-disk SRG characterization for `0 ≤ γ`: `srg R ⊆ secantDiskRegion γ` iff
`‖y₁ - y₂‖ ^ 2 ≤ γ * ⟪u₁ - u₂, y₁ - y₂⟫_ℝ` for all `y₁ ∈ R u₁` and `y₂ ∈ R u₂`. -/
theorem srg_subset_secantDiskRegion_iff_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) {R : H → Set H} :
    MonotoneOperator.srg R ⊆ secantDiskRegion γ ↔
      ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ →
        ‖y₁ - y₂‖ ^ 2 ≤ γ * ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := by
  refine ⟨fun hsub u₁ u₂ y₁ y₂ hy₁ hy₂ ↦ ?_, fun hsec z hz ↦ ?_⟩
  · rcases eq_or_ne u₁ u₂ with rfl | hne
    · have hsv : MonotoneOperator.IsAtMostSingleValued R := by
        by_contra hnot
        exact infty_notMem_secantDiskRegion γ (hsub (MonotoneOperator.infty_mem_srg_iff.mpr hnot))
      rw [MonotoneOperator.isAtMostSingleValued_iff.mp hsv u₁ hy₁ hy₂]; simp
    · have hmem := hsub
        (MonotoneOperator.coe_mem_srg_iff.mpr ⟨u₁, u₂, y₁, y₂, true, hy₁, hy₂, hne, rfl⟩)
      rw [coe_mem_secantDiskRegion_iff, mem_closedBall_half_iff hγ,
        MonotoneOperator.norm_srgPoint, MonotoneOperator.srgPoint_re y₁ y₂ hne true,
        div_pow, ← mul_div_assoc,
        div_le_div_iff_of_pos_right (sq_pos_of_pos (norm_sub_pos_iff.mpr hne)),
        real_inner_comm] at hmem
      exact hmem
  · induction z using OnePoint.rec with
    | infty =>
      have hsv : MonotoneOperator.IsAtMostSingleValued R := by
        refine MonotoneOperator.isAtMostSingleValued_iff.mpr fun u y₁ hy₁ y₂ hy₂ ↦ ?_
        have h0 : ‖y₁ - y₂‖ ^ 2 ≤ 0 := by simpa using hsec hy₁ hy₂
        exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (y₁ - y₂)]))
      exact False.elim ((MonotoneOperator.infty_mem_srg_iff.mp hz) hsv)
    | coe w =>
      obtain ⟨u₁, u₂, y₁, y₂, sgn, hy₁, hy₂, hne, rfl⟩ := MonotoneOperator.coe_mem_srg_iff.mp hz
      rw [coe_mem_secantDiskRegion_iff, mem_closedBall_half_iff hγ,
        MonotoneOperator.norm_srgPoint, MonotoneOperator.srgPoint_re y₁ y₂ hne sgn,
        div_pow, ← mul_div_assoc,
        div_le_div_iff_of_pos_right (sq_pos_of_pos (norm_sub_pos_iff.mpr hne)), real_inner_comm]
      exact hsec hy₁ hy₂

/-- Output strict incremental positivity (incremental secant gain) characterization: for `0 < γ`,
`srg R ⊆ secantDiskRegion γ` iff `‖y₁ - y₂‖ ^ 2 ≤ γ * ⟪u₁ - u₂, y₁ - y₂⟫_ℝ` for all `y₁ ∈ R u₁` and
`y₂ ∈ R u₂`. -/
theorem srg_subset_secantDiskRegion_iff {γ : ℝ} (hγ : 0 < γ) {R : H → Set H} :
    MonotoneOperator.srg R ⊆ secantDiskRegion γ ↔
      ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ →
        ‖y₁ - y₂‖ ^ 2 ≤ γ * ⟪u₁ - u₂, y₁ - y₂⟫_ℝ :=
  srg_subset_secantDiskRegion_iff_of_nonneg hγ.le
/-- For `0 < γ`, `srg R ⊆ secantDiskRegion γ` iff `R` is `γ⁻¹`-cocoercive. -/
theorem srg_subset_secantDiskRegion_iff_isSetCocoercive {γ : ℝ} (hγ : 0 < γ) {R : H → Set H} :
    MonotoneOperator.srg R ⊆ secantDiskRegion γ ↔ MonotoneOperator.IsSetCocoercive γ⁻¹ R := by
  rw [srg_subset_secantDiskRegion_iff hγ, MonotoneOperator.isSetCocoercive_iff]
  exact ⟨fun h u₁ u₂ y₁ y₂ hy₁ hy₂ ↦ (inv_mul_le_iff₀ hγ).mpr (h hy₁ hy₂),
    fun h u₁ u₂ y₁ y₂ hy₁ hy₂ ↦ (inv_mul_le_iff₀ hγ).mp (h hy₁ hy₂)⟩

/-- Input strict incremental positivity ($\mu$-strong monotonicity) characterization:
`srg R ⊆ coerciveHalfPlaneRegion μ` iff `μ * ‖u₁ - u₂‖ ^ 2 ≤ ⟪u₁ - u₂, y₁ - y₂⟫_ℝ` for all
`y₁ ∈ R u₁` and `y₂ ∈ R u₂`. -/
theorem srg_subset_coerciveHalfPlaneRegion_iff (μ : ℝ) {R : H → Set H} :
    MonotoneOperator.srg R ⊆ coerciveHalfPlaneRegion μ ↔
      ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ →
        μ * ‖u₁ - u₂‖ ^ 2 ≤ ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := by
  refine ⟨fun hsub u₁ u₂ y₁ y₂ hy₁ hy₂ ↦ ?_, fun hcoer z hz ↦ ?_⟩
  · rcases eq_or_ne u₁ u₂ with rfl | hne
    · simp
    · have hmem := hsub
        (MonotoneOperator.coe_mem_srg_iff.mpr ⟨u₁, u₂, y₁, y₂, true, hy₁, hy₂, hne, rfl⟩)
      rw [coe_mem_coerciveHalfPlaneRegion_iff, MonotoneOperator.srgPoint_re y₁ y₂ hne true,
        le_div_iff₀ (sq_pos_of_pos (norm_sub_pos_iff.mpr hne)), real_inner_comm] at hmem
      exact hmem
  · induction z using OnePoint.rec with
    | infty => exact infty_mem_coerciveHalfPlaneRegion μ
    | coe w =>
      obtain ⟨u₁, u₂, y₁, y₂, sgn, hy₁, hy₂, hne, rfl⟩ := MonotoneOperator.coe_mem_srg_iff.mp hz
      rw [coe_mem_coerciveHalfPlaneRegion_iff, MonotoneOperator.srgPoint_re y₁ y₂ hne sgn,
        le_div_iff₀ (sq_pos_of_pos (norm_sub_pos_iff.mpr hne)), real_inner_comm]
      exact hcoer hy₁ hy₂
/-- Equivalence between `srg R ⊆ coerciveHalfPlaneRegion μ` and `IsSetStronglyMonotone μ R`. -/
theorem srg_subset_coerciveHalfPlaneRegion_iff_isSetStronglyMonotone (μ : ℝ) {R : H → Set H} :
    MonotoneOperator.srg R ⊆ coerciveHalfPlaneRegion μ ↔
      MonotoneOperator.IsSetStronglyMonotone μ R :=
  (srg_subset_coerciveHalfPlaneRegion_iff μ).trans MonotoneOperator.isSetStronglyMonotone_iff.symm
/-- Equivalence between `finiteSRG R ⊆ {z : ℂ | μ ≤ z.re}` and `IsSetStronglyMonotone μ R`. -/
theorem finiteSRG_subset_halfPlane_iff (μ : ℝ) {R : H → Set H} :
    MonotoneOperator.finiteSRG R ⊆ {z : ℂ | μ ≤ z.re} ↔
      MonotoneOperator.IsSetStronglyMonotone μ R := by
  rw [← srg_subset_coerciveHalfPlaneRegion_iff_isSetStronglyMonotone]
  refine ⟨fun h z hz ↦ ?_, fun h w hw ↦ coe_mem_coerciveHalfPlaneRegion_iff.mp (h hw)⟩
  induction z using OnePoint.rec with
  | infty => exact infty_mem_coerciveHalfPlaneRegion μ
  | coe w => exact coe_mem_coerciveHalfPlaneRegion_iff.mpr (h hz)
/-- At `μ = 0`, `srg R ⊆ coerciveHalfPlaneRegion 0` iff `R` is incrementally positive. -/
theorem srg_subset_coerciveHalfPlaneRegion_zero_iff_isSetMonotone {R : H → Set H} :
    MonotoneOperator.srg R ⊆ coerciveHalfPlaneRegion 0 ↔ MonotoneOperator.IsSetMonotone R := by
  rw [srg_subset_coerciveHalfPlaneRegion_iff_isSetStronglyMonotone,
    MonotoneOperator.isSetStronglyMonotone_zero_iff]

/-! ### Conjugate-Free Polar Inversion in the Extended Complex Plane -/

/-- Conjugate-free complex inversion $z \mapsto (\bar{z})^{-1}$, mapping
$r e^{j \omega} \mapsto (1/r) e^{j \omega}$ and $0 \mapsto 0$. -/
noncomputable def polarInvComplex (z : ℂ) : ℂ := (conj z)⁻¹
/-- Definitional expansion of `polarInvComplex`. -/
theorem polarInvComplex_def (z : ℂ) : polarInvComplex z = (conj z)⁻¹ := rfl
/-- `polarInvComplex` maps `0` to `0`. -/
@[simp, grind =] theorem polarInvComplex_zero : polarInvComplex 0 = 0 := by
  simp [polarInvComplex_def]
/-- `polarInvComplex` is an involution on `ℂ`. -/
@[simp, grind =] theorem polarInvComplex_polarInvComplex (z : ℂ) :
    polarInvComplex (polarInvComplex z) = z := by simp [polarInvComplex_def]
/-- Norm of `polarInvComplex z`. -/
@[simp] theorem norm_polarInvComplex (z : ℂ) : ‖polarInvComplex z‖ = ‖z‖⁻¹ := by
  simp [polarInvComplex_def]
/-- Action of `polarInvComplex` on polar coordinates $r e^{j \omega} \mapsto (1/r) e^{j \omega}$. -/
theorem polarInvComplex_mul_exp_I (r ω : ℝ) :
    polarInvComplex ((r : ℂ) * Complex.exp ((ω : ℂ) * Complex.I)) =
      ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((ω : ℂ) * Complex.I) := by
  rw [polarInvComplex_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_inv,
    Complex.ofReal_inv]
  congr 1; rw [← Complex.exp_neg]; congr 1; simp

/-- Conjugate-free inversion on `OnePoint ℂ`, exchanging `0` and `∞` and mapping nonzero finite
points `w : ℂ` to `polarInvComplex w = (conj w)⁻¹`. -/
noncomputable def polarInv (z : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec ((0 : ℂ) : OnePoint ℂ)
    (fun w : ℂ ↦ if w = 0 then OnePoint.infty else ((polarInvComplex w : ℂ) : OnePoint ℂ)) z
/-- Definitional expansion of `polarInv`. -/
theorem polarInv_def (z : OnePoint ℂ) :
    polarInv z = OnePoint.rec ((0 : ℂ) : OnePoint ℂ)
      (fun w : ℂ ↦ if w = 0 then OnePoint.infty else ((polarInvComplex w : ℂ) : OnePoint ℂ)) z :=
  rfl
/-- `polarInv` sends `∞` to `0`. -/
@[simp, grind =] theorem polarInv_infty : polarInv OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := rfl
/-- `polarInv` sends `0` to `∞`. -/
@[simp, grind =] theorem polarInv_zero : polarInv ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  change (if (0 : ℂ) = 0 then OnePoint.infty else ((polarInvComplex 0 : ℂ) : OnePoint ℂ)) =
    OnePoint.infty; simp
/-- Evaluation of `polarInv` at a nonzero finite complex number `w`. -/
theorem polarInv_coe_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    polarInv (w : OnePoint ℂ) = ((polarInvComplex w : ℂ) : OnePoint ℂ) := by
  change (if w = 0 then OnePoint.infty else ((polarInvComplex w : ℂ) : OnePoint ℂ)) =
    ((polarInvComplex w : ℂ) : OnePoint ℂ); simp [hw]
/-- `polarInv` is an involution on `OnePoint ℂ`. -/
@[simp, grind =] theorem polarInv_polarInv (z : OnePoint ℂ) : polarInv (polarInv z) = z := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe w =>
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have hpw : polarInvComplex w ≠ 0 := by simp [polarInvComplex_def, hw]
      rw [polarInv_coe_of_ne_zero hw, polarInv_coe_of_ne_zero hpw, polarInvComplex_polarInvComplex]

/-- Setwise conjugate-free extended complex inversion `polarInv '' S` on `OnePoint ℂ`. -/
noncomputable def polarInvSet (S : Set (OnePoint ℂ)) : Set (OnePoint ℂ) := polarInv '' S
/-- Definitional expansion of `polarInvSet`. -/
theorem polarInvSet_def (S : Set (OnePoint ℂ)) : polarInvSet S = polarInv '' S := rfl
/-- Membership in `polarInvSet S`. -/
@[simp, grind =] theorem mem_polarInvSet_iff {S : Set (OnePoint ℂ)} {z : OnePoint ℂ} :
    z ∈ polarInvSet S ↔ polarInv z ∈ S :=
  ⟨fun ⟨w, hw, heq⟩ ↦ by simpa [← heq] using hw, fun hz ↦ ⟨polarInv z, hz, polarInv_polarInv z⟩⟩
/-- Setwise conjugate-free extended complex inversion is an involution. -/
@[simp, grind =] theorem polarInvSet_polarInvSet (S : Set (OnePoint ℂ)) :
    polarInvSet (polarInvSet S) = S := by ext z; simp
/-- Because `finiteSRG A` is symmetric about the real axis, its image under `polarInvComplex`
coincides with its image under standard complex inversion `Inv.inv`. -/
theorem polarInvComplex_image_finiteSRG (A : H → Set H) :
    polarInvComplex '' MonotoneOperator.finiteSRG A = Inv.inv '' MonotoneOperator.finiteSRG A := by
  ext w; simp only [Set.mem_image, polarInvComplex_def]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨conj z, MonotoneOperator.conj_mem_finiteSRG_iff.mpr hz, h⟩,
    fun ⟨z, hz, h⟩ ↦ ⟨conj z, MonotoneOperator.conj_mem_finiteSRG_iff.mpr hz, by simpa using h⟩⟩
/-- Because `srg A` is symmetric about the real axis, `polarInvSet` and `OnePoint.invSet` agree on
`srg A`. -/
theorem polarInvSet_srg_eq_invSet_srg (A : H → Set H) :
    polarInvSet (MonotoneOperator.srg A) = OnePoint.invSet (MonotoneOperator.srg A) := by
  ext z; rw [mem_polarInvSet_iff, OnePoint.mem_invSet_iff]
  induction z using OnePoint.rec with
  | infty => simp
  | coe w =>
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · rw [polarInv_coe_of_ne_zero hw, OnePoint.extInv_coe_of_ne_zero hw, polarInvComplex_def,
        ← map_inv₀]
      exact MonotoneOperator.conj_mem_finiteSRG_iff

/-! ### Complex Line Segments, the Chord Property, and Minimal Chord Closure -/

/-- Closed line segment $[z_1, z_2] = \{\alpha z_1 + (1 - \alpha) z_2 \mid \alpha \in [0, 1]\}$ in
the complex plane. -/
def complexSegment (z₁ z₂ : ℂ) : Set ℂ :=
  {w | ∃ α ∈ Set.Icc (0 : ℝ) 1, w = (α : ℂ) * z₁ + ((1 - α : ℝ) : ℂ) * z₂}
/-- Definitional expansion of `complexSegment`. -/
theorem complexSegment_def (z₁ z₂ : ℂ) :
    complexSegment z₁ z₂ =
      {w | ∃ α ∈ Set.Icc (0 : ℝ) 1, w = (α : ℂ) * z₁ + ((1 - α : ℝ) : ℂ) * z₂} := rfl
/-- Membership characterization for `complexSegment z₁ z₂`. -/
@[simp, grind =] theorem mem_complexSegment_iff {z₁ z₂ w : ℂ} :
    w ∈ complexSegment z₁ z₂ ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, w = (α : ℂ) * z₁ + ((1 - α : ℝ) : ℂ) * z₂ := Iff.rfl
/-- The left endpoint `z₁` belongs to `complexSegment z₁ z₂`. -/
theorem left_mem_complexSegment (z₁ z₂ : ℂ) : z₁ ∈ complexSegment z₁ z₂ :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
/-- The right endpoint `z₂` belongs to `complexSegment z₁ z₂`. -/
theorem right_mem_complexSegment (z₁ z₂ : ℂ) : z₂ ∈ complexSegment z₁ z₂ :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
/-- Symmetry of the complex line segment: $[z_1, z_2] = [z_2, z_1]$. -/
theorem complexSegment_comm (z₁ z₂ : ℂ) : complexSegment z₁ z₂ = complexSegment z₂ z₁ := by
  ext w; simp only [mem_complexSegment_iff, Set.mem_Icc]
  refine ⟨?_, ?_⟩ <;>
    (rintro ⟨α, ⟨h0, h1⟩, rfl⟩; refine ⟨1 - α, ⟨sub_nonneg.mpr h1, sub_le_self 1 h0⟩, ?_⟩;
      push_cast; ring)

/-- Coordinate characterization of the vertical chord $[z, \bar{z}]$ connecting a complex number `z`
to its conjugate: $w \in [z, \bar{z}]$ iff $\mathrm{Re}\, w = \mathrm{Re}\, z$ and
$\mathrm{Im}\, w \in [-|\mathrm{Im}\, z|, |\mathrm{Im}\, z|]$. -/
theorem mem_verticalChord_iff {z w : ℂ} :
    w ∈ complexSegment z (conj z) ↔ w.re = z.re ∧ w.im ∈ Set.Icc (-|z.im|) |z.im| := by
  rw [mem_complexSegment_iff, Set.mem_Icc, ← abs_le]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, ⟨hα0, hα1⟩, rfl⟩
    have hre : ((α : ℂ) * z + ((1 - α : ℝ) : ℂ) * conj z).re = z.re := by simp; ring
    have him : ((α : ℂ) * z + ((1 - α : ℝ) : ℂ) * conj z).im = (2 * α - 1) * z.im := by simp; ring
    refine ⟨hre, ?_⟩; rw [him, abs_mul]
    have habs : |2 * α - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |2 * α - 1| * |z.im| ≤ 1 * |z.im| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = |z.im| := one_mul _
  · rintro ⟨hre, him⟩
    rcases eq_or_ne z.im 0 with hzim0 | hzim
    · have hwim0 : w.im = 0 := abs_nonpos_iff.mp (by simpa [hzim0] using him)
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩; apply Complex.ext <;> simp [hre, hwim0, hzim0]
    · have hdiv : |w.im / z.im| ≤ 1 := by
        rw [abs_div]; exact (div_le_one (abs_pos.mpr hzim)).mpr him
      obtain ⟨hlow, hhigh⟩ := abs_le.mp hdiv
      refine ⟨(w.im / z.im + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Complex.ext
      · simp [hre]; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.conj_im]
        exact (div_mul_cancel₀ w.im hzim).symm.trans (by ring)

/-- A subset $G \subseteq \mathbb{C}$ satisfies the *chord property* if $z \in G$ implies
$[z, \bar{z}] \subseteq G$. -/
def HasChordProperty (G : Set ℂ) : Prop := ∀ z ∈ G, complexSegment z (conj z) ⊆ G
/-- Definitional expansion of `HasChordProperty`. -/
theorem hasChordProperty_def (G : Set ℂ) :
    HasChordProperty G = ∀ z ∈ G, complexSegment z (conj z) ⊆ G := rfl
/-- Characterization of `HasChordProperty G`. -/
@[simp, grind =] theorem hasChordProperty_iff {G : Set ℂ} :
    HasChordProperty G ↔ ∀ z ∈ G, complexSegment z (conj z) ⊆ G := Iff.rfl
/-- Every set satisfying the chord property is closed under complex conjugation. -/
theorem HasChordProperty.conj_mem {G : Set ℂ} (hG : HasChordProperty G) {z : ℂ} (hz : z ∈ G) :
    conj z ∈ G := hG z hz (right_mem_complexSegment z (conj z))

/-- Minimal chord closure $\bigcup_{z \in S} [z, \bar{z}]$ of a complex set
$S \subseteq \mathbb{C}$. -/
def chordClosure (S : Set ℂ) : Set ℂ := ⋃ z ∈ S, complexSegment z (conj z)
/-- Definitional expansion of `chordClosure`. -/
theorem chordClosure_def (S : Set ℂ) : chordClosure S = ⋃ z ∈ S, complexSegment z (conj z) := rfl
/-- Membership characterization for `chordClosure S`. -/
@[simp, grind =] theorem mem_chordClosure_iff {S : Set ℂ} {w : ℂ} :
    w ∈ chordClosure S ↔ ∃ z ∈ S, w ∈ complexSegment z (conj z) := by simp [chordClosure_def]
/-- Every set $S \subseteq \mathbb{C}$ is contained in its chord closure `chordClosure S`. -/
theorem self_subset_chordClosure (S : Set ℂ) : S ⊆ chordClosure S :=
  fun z hz ↦ mem_chordClosure_iff.mpr ⟨z, hz, left_mem_complexSegment z (conj z)⟩
/-- Monotonicity of `chordClosure`. -/
theorem chordClosure_mono {S T : Set ℂ} (h : S ⊆ T) : chordClosure S ⊆ chordClosure T :=
  fun _ hw ↦ let ⟨z, hz, hwz⟩ := mem_chordClosure_iff.mp hw
    mem_chordClosure_iff.mpr ⟨z, h hz, hwz⟩
/-- The chord closure `chordClosure S` always satisfies the chord property. -/
theorem hasChordProperty_chordClosure (S : Set ℂ) : HasChordProperty (chordClosure S) := by
  intro w hw u hu; obtain ⟨z, hz, hwz⟩ := mem_chordClosure_iff.mp hw
  rw [mem_verticalChord_iff, Set.mem_Icc, ← abs_le] at hwz hu
  refine mem_chordClosure_iff.mpr ⟨z, hz, ?_⟩
  rw [mem_verticalChord_iff, Set.mem_Icc, ← abs_le]
  exact ⟨hu.1.trans hwz.1, hu.2.trans hwz.2⟩
/-- `chordClosure S` is the smallest set containing `S` that satisfies the chord property. -/
theorem chordClosure_minimal {S G : Set ℂ} (hSG : S ⊆ G) (hG : HasChordProperty G) :
    chordClosure S ⊆ G :=
  fun _ hw ↦ let ⟨z, hz, hwz⟩ := mem_chordClosure_iff.mp hw; hG z (hSG hz) hwz
/-- `chordClosure G = G` iff `G` satisfies the chord property. -/
@[simp] theorem chordClosure_eq_self_iff {G : Set ℂ} :
    chordClosure G = G ↔ HasChordProperty G :=
  ⟨fun h ↦ h ▸ hasChordProperty_chordClosure G,
    fun hG ↦ Set.Subset.antisymm (chordClosure_minimal Subset.rfl hG) (self_subset_chordClosure G)⟩

/-- Every closed disk in `ℂ` centered on the real axis satisfies the chord property. -/
theorem hasChordProperty_closedBall_ofReal (c r : ℝ) :
    HasChordProperty (Metric.closedBall (c : ℂ) r) := by
  intro z hz w hw
  rw [mem_verticalChord_iff, Set.mem_Icc, ← abs_le] at hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  have him_sq : w.im ^ 2 ≤ z.im ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg w.im) hw.2 2
  have hnorm_sq : ‖w - (c : ℂ)‖ ^ 2 ≤ ‖z - (c : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero, hw.1]
    nlinarith
  have habs := sq_le_sq.mp hnorm_sq
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  exact habs.trans hz
/-- Every right half-plane $\{z \in \mathbb{C} \mid \mu \le \mathrm{Re}\, z\}$ satisfies the
chord property. -/
theorem hasChordProperty_halfPlane_ge (μ : ℝ) : HasChordProperty {z : ℂ | μ ≤ z.re} := by
  intro z hz w hw; rw [mem_verticalChord_iff] at hw; change μ ≤ w.re; rwa [hw.1]
/-- Every left half-plane $\{z \in \mathbb{C} \mid \mathrm{Re}\, z \le \mu\}$ satisfies the
chord property. -/
theorem hasChordProperty_halfPlane_le (μ : ℝ) : HasChordProperty {z : ℂ | z.re ≤ μ} := by
  intro z hz w hw; rw [mem_verticalChord_iff] at hw; change w.re ≤ μ; rwa [hw.1]
/-- Every closed vertical strip $\{z \in \mathbb{C} \mid a \le \mathrm{Re}\, z \le b\}$
satisfies the chord property. -/
theorem hasChordProperty_verticalStrip (a b : ℝ) :
    HasChordProperty {z : ℂ | a ≤ z.re ∧ z.re ≤ b} := by
  intro z hz w hw; rw [mem_verticalChord_iff] at hw; change a ≤ w.re ∧ w.re ≤ b; rwa [hw.1]
/-- Every vertical line $\{z \in \mathbb{C} \mid \mathrm{Re}\, z = a\}$ satisfies the chord
property. -/
theorem hasChordProperty_verticalLine (a : ℝ) : HasChordProperty {z : ℂ | z.re = a} := by
  intro z hz w hw; rw [mem_verticalChord_iff] at hw; exact hw.1.trans hz

end Papers.arxiv_2204_01434

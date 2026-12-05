module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.Sets.VietorisTopology
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Separable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Wasserstein Hyperspace, Enclosure Preorder, and Weighted Minkowski Sums

This module develops the optimal-transport hyperspace infrastructure for ambiguity tube model
predictive control on genuine `Mathlib` and `TauCeti` carriers:

1. **Euclidean compact domains, additive product metric, and Hölder $q$-distances**:
   `EuclideanDomain n` (`TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin n))`),
   additive product metric on `WithLp 1 (R₁ × R₂)`, and `holderDist` with attainment,
   zero-distance characterization, Lipschitz bounds, and Euclidean `Metric.infDist` bridge.
2. **Wasserstein-1 space $\mathcal{P}(X)$**:
   `ProbSpace X := TauCeti.WassersteinSpace 1 X` over compact metric Borel spaces, with
   compactness (`compactSpace_probSpace`), Polish/Borel structure, Kantorovich–Rubinstein duality
   (`dist_probSpace_eq_kantorovich`, `dist_probSpace_eq_iSup_sub`), the isometric Dirac embedding
   (`diracProb`), and jointly continuous convex combinations (`convexCombProb`).
3. **Ambiguity hyperspace $\mathcal{K}(X)$ and Hausdorff–Wasserstein metric**:
   `AmbiguitySet X := TopologicalSpace.NonemptyCompacts (ProbSpace X)`, the max–min formula
   (`dist_ambiguitySet_eq_max_sup_inf`, `dist_ambiguitySet_eq_max_sSup_sInf`) with attainment, and
   singleton/Dirac embeddings (`singletonAmbiguity`, `diracAmbiguity`).
4. **Weighted Minkowski sum**:
   `weightedMinkowski` for $\theta P \oplus (1 - \theta) Q$ with boundary identities, singleton
   reduction, and Hausdorff–Wasserstein Lipschitz continuity.
5. **Support function, enclosure preorder, and compactness**:
   `ambiguitySupport` ($d_P(\varphi)$), `AmbiguityEnclosed` ($P \preceq Q$), `AmbiguityEquiv`
   ($P \simeq Q$), support-function characterizations, preorder and compactness properties, and the
   two-point vs. midpoint interval witness showing $Q \preceq P$ while $Q \nsubseteq P$.

## Main declarations

- `Papers.«arxiv-2206.09085».EuclideanDomain`, `Papers.«arxiv-2206.09085».dist_toLp_one_prod`,
  `Papers.«arxiv-2206.09085».holderDist`, `Papers.«arxiv-2206.09085».holderDist_two_eq_infDist`.
- `Papers.«arxiv-2206.09085».ProbSpace`, `Papers.«arxiv-2206.09085».compactSpace_probSpace`,
  `Papers.«arxiv-2206.09085».dist_probSpace_eq_kantorovich`,
  `Papers.«arxiv-2206.09085».diracProb`, `Papers.«arxiv-2206.09085».convexCombProb`.
- `Papers.«arxiv-2206.09085».AmbiguitySet`,
  `Papers.«arxiv-2206.09085».dist_ambiguitySet_eq_max_sup_inf`,
  `Papers.«arxiv-2206.09085».singletonAmbiguity`, `Papers.«arxiv-2206.09085».diracAmbiguity`.
- `Papers.«arxiv-2206.09085».weightedMinkowski`,
  `Papers.«arxiv-2206.09085».dist_weightedMinkowski_le`.
- `Papers.«arxiv-2206.09085».ambiguitySupport`,
  `Papers.«arxiv-2206.09085».AmbiguityEnclosed`, `Papers.«arxiv-2206.09085».AmbiguityEquiv`,
  `Papers.«arxiv-2206.09085».isCompact_enclosureSet`,
  `Papers.«arxiv-2206.09085».exampleQ_ambiguityEquiv_exampleP`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`):
  - Notation (lines 76–83): `EuclideanDomain`, `dist_toLp_one_prod`, `holderDist`.
  - Wasserstein space, Kantorovich–Rubinstein duality, Dirac embedding, hyperspace (lines 92–120):
    `ProbSpace`, `dist_probSpace_eq_kantorovich`, `diracProb`, `diracProb_apply`, `AmbiguitySet`,
    `dist_ambiguitySet_eq_max_sup_inf`.
  - Enclosure definition, interval example, preorder & compactness (`Proposition 1`, lines 306–375):
    `ambiguityEnclosedGap`, `AmbiguityEnclosed`, `AmbiguityEquiv`, `ambiguityEnclosed_refl`,
    `ambiguityEquiv_of_ambiguityEnclosed_antisymm`, `AmbiguityEnclosed.trans`, `ambiguitySetoid`,
    `instPartialOrderQuotientAmbiguity`, `isClosed_enclosureSet`, `isCompact_enclosureSet`,
    `exampleP`, `exampleQ`, `exampleP_ambiguitySupport`, `exampleQ_ambiguitySupport`,
    `exampleP_sInf_integral`, `exampleQ_sInf_integral`, `exampleQ_ambiguityEquiv_exampleP`,
    `not_exampleQ_subset_exampleP`.
  - Support-function remark and weighted Minkowski sum (lines 391–398, 412–416, 640, 691):
    `ambiguitySupport`, `ambiguityEnclosed_iff_forall_lip1`,
    `ambiguityEquiv_iff_ambiguitySupport_eq`, `weightedMinkowski`, `weightedMinkowski_singleton`,
    `ambiguityEnclosed_singleton_of_mem`.

## Formalization notes

None for the foundations in this module; see `README.md#formalization-notes` for paper-wide
notes.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_09085

/-! ### 1. Euclidean domains, additive product metric, and Hölder distances -/

section EuclideanAndHolder

/-- A nonempty compact domain in Euclidean space $\mathbb{R}^n$. -/
abbrev EuclideanDomain (n : ℕ) :=
  TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin n))

/-- The additive product metric on `WithLp 1 (R₁ × R₂)`:
`dist (a, b) (c, d) = dist a c + dist b d`. -/
@[simp]
theorem dist_toLp_one_prod {R₁ R₂ : Type*} [PseudoMetricSpace R₁] [PseudoMetricSpace R₂]
    (a c : R₁) (b d : R₂) :
    dist (WithLp.toLp 1 (a, b)) (WithLp.toLp 1 (c, d)) = dist a c + dist b d := by
  simpa using WithLp.prod_dist_eq_add (p := 1) (α := R₁) (β := R₂) zero_lt_one
    (WithLp.toLp 1 (a, b)) (WithLp.toLp 1 (c, d))

/-- The additive extended product metric on `WithLp 1 (R₁ × R₂)`. -/
@[simp]
theorem edist_toLp_one_prod {R₁ R₂ : Type*} [PseudoEMetricSpace R₁] [PseudoEMetricSpace R₂]
    (a c : R₁) (b d : R₂) :
    edist (WithLp.toLp 1 (a, b)) (WithLp.toLp 1 (c, d)) = edist a c + edist b d := by
  simpa using WithLp.prod_edist_eq_add (p := 1) (α := R₁) (β := R₂) zero_lt_one
    (WithLp.toLp 1 (a, b)) (WithLp.toLp 1 (c, d))

private theorem piLp_norm_nonneg {n : ℕ} (q : ℝ≥0∞) (v : PiLp q (fun _ : Fin n ↦ ℝ)) :
    0 ≤ ‖v‖ := by
  rcases q.trichotomy with rfl | rfl | hq
  · rw [PiLp.norm_eq_card]; positivity
  · rw [PiLp.norm_eq_ciSup]; exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
  · rw [PiLp.norm_eq_sum hq]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- The Hölder $q$-distance from `a : Fin n → ℝ` to a nonempty compact Euclidean domain `B`. -/
@[expose] def holderDist {n : ℕ} (q : ℝ≥0∞) (a : Fin n → ℝ) (B : EuclideanDomain n) : ℝ :=
  ⨅ b : (B : Set (EuclideanSpace ℝ (Fin n))), ‖WithLp.toLp q (a - b.1.ofLp)‖

/-- Definitional equation for `holderDist`. -/
theorem holderDist_def {n : ℕ} (q : ℝ≥0∞) (a : Fin n → ℝ) (B : EuclideanDomain n) :
    holderDist q a B =
      ⨅ b : (B : Set (EuclideanSpace ℝ (Fin n))), ‖WithLp.toLp q (a - b.1.ofLp)‖ :=
  rfl

/-- Set-image `sInf` expression for `holderDist`. -/
theorem holderDist_eq_sInf {n : ℕ} (q : ℝ≥0∞) (a : Fin n → ℝ) (B : EuclideanDomain n) :
    holderDist q a B =
      sInf ((fun b : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp q (a - b.ofLp)‖) ''
        (B : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [holderDist_def, sInf_image']

/-- `holderDist` is always nonnegative. -/
theorem holderDist_nonneg {n : ℕ} (q : ℝ≥0∞) (a : Fin n → ℝ) (B : EuclideanDomain n) :
    0 ≤ holderDist q a B := by
  rw [holderDist_eq_sInf]
  exact Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ piLp_norm_nonneg q _

/-- `holderDist` is bounded above by the $q$-norm distance to any point in `B`. -/
theorem holderDist_le_norm_of_mem {n : ℕ} (q : ℝ≥0∞) (a : Fin n → ℝ) {B : EuclideanDomain n}
    {b : EuclideanSpace ℝ (Fin n)} (hb : b ∈ (B : Set (EuclideanSpace ℝ (Fin n)))) :
    holderDist q a B ≤ ‖WithLp.toLp q (a - b.ofLp)‖ := by
  rw [holderDist_eq_sInf]
  exact csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ piLp_norm_nonneg q _⟩ ⟨b, hb, rfl⟩

/-- Greatest lower bound property of `holderDist`. -/
theorem isGLB_holderDist {n : ℕ} (q : ℝ≥0∞) (a : Fin n → ℝ) (B : EuclideanDomain n) :
    IsGLB ((fun b : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp q (a - b.ofLp)‖) ''
      (B : Set (EuclideanSpace ℝ (Fin n)))) (holderDist q a B) := by
  rw [holderDist_eq_sInf]
  exact isGLB_csInf (B.nonempty.image _) ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ piLp_norm_nonneg q _⟩

/-- Characterization of lower bounds on `holderDist`. -/
theorem le_holderDist_iff {n : ℕ} (q : ℝ≥0∞) (a : Fin n → ℝ) (B : EuclideanDomain n) (r : ℝ) :
    r ≤ holderDist q a B ↔
      ∀ b ∈ (B : Set (EuclideanSpace ℝ (Fin n))), r ≤ ‖WithLp.toLp q (a - b.ofLp)‖ := by
  rw [holderDist_eq_sInf]
  exact ⟨fun h b hb ↦ h.trans (csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦
      hy ▸ piLp_norm_nonneg q _⟩ ⟨b, hb, rfl⟩),
    fun h ↦ le_csInf (B.nonempty.image _) (by rintro _ ⟨b, hb, rfl⟩; exact h b hb)⟩

/-- Attainment of the minimum in `holderDist` on a nonempty compact domain for `1 ≤ q`. -/
theorem exists_mem_holderDist_eq {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (a : Fin n → ℝ)
    (B : EuclideanDomain n) :
    ∃ b ∈ (B : Set (EuclideanSpace ℝ (Fin n))),
      holderDist q a B = ‖WithLp.toLp q (a - b.ofLp)‖ := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hcont : Continuous fun b : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp q (a - b.ofLp)‖ :=
    (PiLp.continuous_toLp q _ |>.comp (continuous_const.sub (PiLp.continuous_ofLp 2 _))).norm
  obtain ⟨b, hb, hmin⟩ := B.isCompact.exists_isMinOn B.nonempty hcont.continuousOn
  exact ⟨b, hb, le_antisymm (holderDist_le_norm_of_mem q a hb)
    ((le_holderDist_iff q a B _).2 fun c hc ↦ hmin hc)⟩

/-- `holderDist q a B` vanishes if and only if `a` belongs to `B` (for `1 ≤ q`). -/
theorem holderDist_eq_zero_iff {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (a : Fin n → ℝ)
    (B : EuclideanDomain n) :
    holderDist q a B = 0 ↔ WithLp.toLp 2 a ∈ (B : Set (EuclideanSpace ℝ (Fin n))) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  refine ⟨fun h0 ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨b, hb, hEq⟩ := exists_mem_holderDist_eq hq a B
    rw [h0, eq_comm, norm_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero] at hEq
    exact (show WithLp.toLp 2 a = b from by ext i; exact congrFun hEq i) ▸ hb
  · have hle := holderDist_le_norm_of_mem q a (b := WithLp.toLp 2 a) ha
    simp only [sub_self, WithLp.toLp_zero, norm_zero] at hle
    exact le_antisymm hle (holderDist_nonneg q a B)

/-- `holderDist q x.ofLp B = 0 ↔ x ∈ B` for `x : EuclideanSpace ℝ (Fin n)` and `1 ≤ q`. -/
theorem holderDist_eq_zero_iff_mem {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (x : EuclideanSpace ℝ (Fin n)) (B : EuclideanDomain n) :
    holderDist q x.ofLp B = 0 ↔ x ∈ (B : Set (EuclideanSpace ℝ (Fin n))) := by
  simpa using holderDist_eq_zero_iff hq x.ofLp B

/-- Bridge between `holderDist 2` and `Metric.infDist`. -/
theorem holderDist_two_eq_infDist {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (B : EuclideanDomain n) :
    holderDist 2 x.ofLp B = Metric.infDist x (B : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [holderDist_def, Metric.infDist_eq_iInf]
  refine iInf_congr fun b ↦ ?_
  rw [dist_eq_norm, show WithLp.toLp 2 (x.ofLp - b.1.ofLp) = x - b.1 from by ext i; rfl]

/-- Explicit sum representation of `holderDist 1`. -/
theorem holderDist_one_eq_iInf_sum {n : ℕ} (a : Fin n → ℝ) (B : EuclideanDomain n) :
    holderDist 1 a B =
      ⨅ b : (B : Set (EuclideanSpace ℝ (Fin n))), ∑ i, |a i - b.1 i| := by
  rw [holderDist_def]
  exact iInf_congr fun b ↦ by rw [PiLp.norm_eq_of_L1]; rfl

/-- Triangle-inequality Lipschitz bound for `holderDist q` in `PiLp q`. -/
theorem abs_holderDist_sub_le {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (B : EuclideanDomain n)
    (a c : PiLp q (fun _ : Fin n ↦ ℝ)) :
    |holderDist q a.ofLp B - holderDist q c.ofLp B| ≤ dist a c := by
  have hle : ∀ u v : PiLp q (fun _ : Fin n ↦ ℝ),
      holderDist q u.ofLp B - holderDist q v.ofLp B ≤ dist u v := fun u v ↦ by
    obtain ⟨b, hb, hvb⟩ := exists_mem_holderDist_eq (Fact.out (p := 1 ≤ q)) v.ofLp B
    have hub := holderDist_le_norm_of_mem q u.ofLp hb
    have hsplit : WithLp.toLp q (u.ofLp - b.ofLp) =
        (u - v) + WithLp.toLp q (v.ofLp - b.ofLp) := by ext i; simp [sub_add_sub_cancel]
    have htri : ‖WithLp.toLp q (u.ofLp - b.ofLp)‖ ≤
        ‖u - v‖ + ‖WithLp.toLp q (v.ofLp - b.ofLp)‖ := hsplit ▸ norm_add_le _ _
    rw [← dist_eq_norm, ← hvb] at htri
    linarith
  exact abs_sub_le_iff.2 ⟨hle a c, by rw [dist_comm]; exact hle c a⟩

/-- `a ↦ holderDist q a.ofLp B` is `1`-Lipschitz on `PiLp q`. -/
theorem lipschitzWith_holderDist_piLp {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (B : EuclideanDomain n) :
    LipschitzWith 1 (fun a : PiLp q (fun _ : Fin n ↦ ℝ) ↦ holderDist q a.ofLp B) :=
  LipschitzWith.of_dist_le_mul fun a c ↦ by simpa [Real.dist_eq] using abs_holderDist_sub_le B a c

/-- `x ↦ holderDist q x.ofLp B` is `n ^ (1 / q).toReal`-Lipschitz on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_holderDist_euclidean {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (B : EuclideanDomain n) :
    LipschitzWith ((n : ℝ≥0) ^ (1 / q).toReal)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ holderDist q x.ofLp B) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hcomp : (fun x : EuclideanSpace ℝ (Fin n) ↦ holderDist q x.ofLp B) =
      (fun a : PiLp q (fun _ : Fin n ↦ ℝ) ↦ holderDist q a.ofLp B) ∘
        WithLp.toLp q ∘ WithLp.ofLp := rfl
  rw [hcomp]
  simpa using (lipschitzWith_holderDist_piLp (q := q) B).comp
    ((PiLp.lipschitzWith_toLp q (fun _ : Fin n ↦ ℝ)).comp
      (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin n ↦ ℝ)))

/-- `x ↦ holderDist 2 x.ofLp B` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_one_holderDist_two {n : ℕ} (B : EuclideanDomain n) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ holderDist 2 x.ofLp B) := by
  simpa [holderDist_two_eq_infDist] using
    Metric.lipschitz_infDist_pt (B : Set (EuclideanSpace ℝ (Fin n)))

/-- `x ↦ holderDist 1 x.ofLp B` is `√n`-Lipschitz on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_holderDist_one {n : ℕ} (B : EuclideanDomain n) :
    LipschitzWith (Real.sqrt n).toNNReal
      (fun x : EuclideanSpace ℝ (Fin n) ↦ holderDist 1 x.ofLp B) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  refine (abs_holderDist_sub_le (q := 1) B (WithLp.toLp 1 x.ofLp) (WithLp.toLp 1 y.ofLp)).trans ?_
  rw [dist_eq_norm, ← WithLp.toLp_sub, PiLp.norm_eq_of_L1]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i - y i|)
  have hsq : ∑ i : Fin n, |x i - y i| ^ 2 = dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.dist_eq, sq_abs]
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] at hcs
  rw [hsq, Real.sqrt_sq dist_nonneg] at hcs
  simpa [PiLp.sub_apply] using hcs

end EuclideanAndHolder

/-! ### 2. Wasserstein-1 space, Kantorovich–Rubinstein duality, Dirac embedding, mixtures -/

section WassersteinSpaceOne

/-- Type of `1`-Lipschitz real functions on an extended pseudometric space `X`. -/
abbrev Lip1 (X : Type*) [PseudoEMetricSpace X] :=
  {φ : X → ℝ // LipschitzWith 1 φ}

/-- The zero `1`-Lipschitz function on `X`. -/
@[expose] def Lip1.zero (X : Type*) [PseudoEMetricSpace X] : Lip1 X :=
  ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one⟩

/-- `Lip1 X` is nonempty. -/
theorem nonempty_lip1 (X : Type*) [PseudoEMetricSpace X] : Nonempty (Lip1 X) :=
  ⟨Lip1.zero X⟩

/-- Negation of a `1`-Lipschitz function. -/
@[expose] def Lip1.neg {X : Type*} [PseudoEMetricSpace X] (φ : Lip1 X) : Lip1 X :=
  ⟨-φ.1, φ.2.neg⟩

/-- A constant function is `1`-Lipschitz. -/
@[expose] def Lip1.const {X : Type*} [PseudoEMetricSpace X] (c : ℝ) : Lip1 X :=
  ⟨fun _ ↦ c, (LipschitzWith.const c).weaken zero_le_one⟩

private theorem lipschitzWith_inv_mul {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0}
    (hK : (0 : ℝ) < K) {f : X → ℝ} (hf : LipschitzWith K f) :
    LipschitzWith 1 (fun x ↦ (K : ℝ)⁻¹ * f x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq,
    show (K : ℝ)⁻¹ * f x - (K : ℝ)⁻¹ * f y = (K : ℝ)⁻¹ * (f x - f y) by ring, abs_mul,
    abs_of_pos (inv_pos.2 hK), ← Real.dist_eq]
  exact (mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (inv_nonneg.2 hK.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul])

/-- The Wasserstein-1 space $\mathcal{P}(X)$ of finite-first-moment Borel probability measures. -/
abbrev ProbSpace (X : Type*) [MeasurableSpace X] [PseudoEMetricSpace X] :=
  TauCeti.WassersteinSpace 1 X

section CompactGround

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- `ProbSpace X` is compact when `X` is a compact metric Borel space. -/
theorem compactSpace_probSpace : CompactSpace (ProbSpace X) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : IsEmpty (ProbSpace X) := TauCeti.WassersteinSpace.isEmpty_of_isEmpty
    exact Finite.compactSpace
  · refine ⟨?_⟩
    open TauCeti.WassersteinSpace in
    rw [isCompact_iff_isClosed_isTightMeasureSet_and_exists_setLIntegral_edist_rpow_le
        (S := (Set.univ : Set (ProbSpace X))) ENNReal.one_ne_top x₀]
    refine ⟨isClosed_univ, MeasureTheory.IsTightMeasureSet.of_compactSpace, fun ε _ ↦ ?_⟩
    refine ⟨(Metric.diam (Set.univ : Set X)).toNNReal + 1, fun μ _ ↦ ?_⟩
    have hempty :
        {y : X | (Metric.diam (Set.univ : Set X)).toNNReal + 1 ≤ nndist x₀ y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [← NNReal.coe_lt_coe, coe_nndist]
      have hd := Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x₀)
        (Set.mem_univ y)
      have hto :
          Metric.diam (Set.univ : Set X) ≤ ((Metric.diam (Set.univ : Set X)).toNNReal : ℝ) :=
        Real.le_coe_toNNReal _
      push_cast; linarith
    simp [hempty]

/-- Scoped `CompactSpace` instance for `ProbSpace X` inside `Papers.«arxiv-2206.09085»`. -/
scoped instance instCompactSpaceProbSpace : CompactSpace (ProbSpace X) := compactSpace_probSpace

/-- `ProbSpace X` is separable when `X` is a compact metric Borel space. -/
theorem separableSpace_probSpace : TopologicalSpace.SeparableSpace (ProbSpace X) :=
  TauCeti.WassersteinSpace.separableSpace ENNReal.one_ne_top

/-- Scoped `SeparableSpace` instance for `ProbSpace X` inside `Papers.«arxiv-2206.09085»`. -/
scoped instance instSeparableSpaceProbSpace : TopologicalSpace.SeparableSpace (ProbSpace X) :=
  separableSpace_probSpace

/-- `ProbSpace X` is Polish when `X` is a compact metric Borel space. -/
theorem polishSpace_probSpace : PolishSpace (ProbSpace X) :=
  have := separableSpace_probSpace (X := X)
  inferInstance

/-- `ProbSpace X` is a Borel space when `X` is a compact metric Borel space. -/
theorem borelSpace_probSpace : BorelSpace (ProbSpace X) :=
  TauCeti.WassersteinSpace.borelSpace ENNReal.one_ne_top

/-- Scoped `BorelSpace` instance for `ProbSpace X` inside `Papers.«arxiv-2206.09085»`. -/
scoped instance instBorelSpaceProbSpace : BorelSpace (ProbSpace X) := borelSpace_probSpace

/-- Every continuous real function on compact `X` is integrable against every `p : ProbSpace X`. -/
theorem integrable_of_continuous_probSpace {f : X → ℝ} (hf : Continuous f) (p : ProbSpace X) :
    Integrable f ((p : ProbabilityMeasure X) : Measure X) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Every Lipschitz real function on compact `X` is integrable against every `p : ProbSpace X`. -/
theorem integrable_of_lipschitzWith_probSpace {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f)
    (p : ProbSpace X) :
    Integrable f ((p : ProbabilityMeasure X) : Measure X) :=
  integrable_of_continuous_probSpace hf.continuous p

/-- Continuity of `p ↦ ∫ x, φ x ∂p` on `ProbSpace X` for any continuous `φ : X → ℝ`. -/
theorem continuous_integral_probSpace {φ : X → ℝ} (hφ : Continuous φ) :
    Continuous fun p : ProbSpace X ↦
      ∫ x, φ x ∂((p : ProbabilityMeasure X) : Measure X) :=
  (MeasureTheory.ProbabilityMeasure.continuous_integral_continuousMap (⟨φ, hφ⟩ : C(X, ℝ))).comp
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure

omit [CompactSpace X] [BorelSpace X] in
private theorem nonempty_of_probSpace (p : ProbSpace X) : Nonempty X := by
  have h1 : ((p : ProbabilityMeasure X) : Measure X) Set.univ = 1 := measure_univ
  obtain ⟨x, _⟩ : (Set.univ : Set X).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h0 ↦ by simp [h0] at h1
  exact ⟨x⟩

/-- Weak Kantorovich–Rubinstein duality on `ProbSpace X` for any `K`-Lipschitz `f : X → ℝ`. -/
theorem abs_integral_sub_integral_le_mul_dist {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f)
    (p q : ProbSpace X) :
    |∫ x, f x ∂((p : ProbabilityMeasure X) : Measure X) -
      ∫ x, f x ∂((q : ProbabilityMeasure X) : Measure X)| ≤ (K : ℝ) * dist p q := by
  set μ : Measure X := ((p : ProbabilityMeasure X) : Measure X)
  set ν : Measure X := ((q : ProbabilityMeasure X) : Measure X)
  have hdiff : ∀ {g : X → ℝ}, LipschitzWith 1 g →
      ∫ x, g x ∂μ - ∫ x, g x ∂ν ≤ dist p q := fun {g} hg ↦ by
    have hW := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one (μ := μ) (ν := ν) hg
      (integrable_of_lipschitzWith_probSpace hg p) (integrable_of_lipschitzWith_probSpace hg q)
    rw [← TauCeti.WassersteinSpace.edist_def p q, edist_dist] at hW
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 hW
  rcases eq_or_ne K 0 with rfl | hK_ne
  · obtain ⟨x⟩ := nonempty_of_probSpace p
    have hc : ∀ y, f y = f x := fun y ↦ dist_le_zero.1 (by simpa using hf.dist_le_mul y x)
    simp [hc, integral_const]
  · have hK : (0 : ℝ) < K := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK_ne)
    let g : X → ℝ := fun x ↦ (K : ℝ)⁻¹ * f x
    have hg : LipschitzWith 1 g := lipschitzWith_inv_mul hK hf
    have hgneg : LipschitzWith 1 (-g) := hg.neg
    have hpos := hdiff hg
    have hneg := hdiff hgneg
    simp only [Pi.neg_apply, integral_neg, integral_const_mul, g] at hpos hneg
    have habs : |∫ x, f x ∂μ - ∫ x, f x ∂ν| =
        (K : ℝ) * |(K : ℝ)⁻¹ * ∫ x, f x ∂μ - (K : ℝ)⁻¹ * ∫ x, f x ∂ν| := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hK), ← mul_assoc,
        mul_inv_cancel₀ hK.ne', one_mul]
    rw [habs]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, hpos⟩) hK.le

/-- Expectation of a `K`-Lipschitz function is `K`-Lipschitz on `ProbSpace X`. -/
theorem lipschitzWith_integral_probSpace {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) :
    LipschitzWith K (fun p : ProbSpace X ↦
      ∫ x, f x ∂((p : ProbabilityMeasure X) : Measure X)) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    simpa [Real.dist_eq] using abs_integral_sub_integral_le_mul_dist hf p q

/-- Unsigned Kantorovich–Rubinstein duality on `ProbSpace X`. -/
theorem dist_probSpace_eq_iSup_sub (p q : ProbSpace X) :
    dist p q = ⨆ φ : Lip1 X,
      (∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) -
        ∫ x, φ.1 x ∂((q : ProbabilityMeasure X) : Measure X)) := by
  have : Nonempty (Lip1 X) := nonempty_lip1 X
  have hbdd : BddAbove (Set.range fun φ : Lip1 X ↦
      ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) -
        ∫ x, φ.1 x ∂((q : ProbabilityMeasure X) : Measure X)) :=
    ⟨dist p q, by
      rintro _ ⟨φ, rfl⟩
      have h := abs_integral_sub_integral_le_mul_dist φ.2 p q
      rw [NNReal.coe_one, one_mul] at h
      exact (le_abs_self _).trans h⟩
  have hS0 : 0 ≤ ⨆ φ : Lip1 X,
      (∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) -
        ∫ x, φ.1 x ∂((q : ProbabilityMeasure X) : Measure X)) := by
    have h0 := le_ciSup hbdd (Lip1.zero X)
    simpa [Lip1.zero] using h0
  refine le_antisymm ?_ (ciSup_le fun φ ↦ ?_)
  · rw [← ENNReal.ofReal_le_ofReal_iff hS0, ← edist_dist,
      TauCeti.WassersteinSpace.edist_def p q, TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
    exact iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd ⟨f, hf⟩)
  · have h := abs_integral_sub_integral_le_mul_dist φ.2 p q
    rw [NNReal.coe_one, one_mul] at h
    exact (le_abs_self _).trans h

/-- Symmetric Kantorovich–Rubinstein duality on `ProbSpace X`:
$d_{\mathrm{W}}(p, q) = \sup_{\varphi \in \mathcal{L}_1(X, \mathbb{R})}
|\int \varphi\,\mathrm{d}p - \int \varphi\,\mathrm{d}q|$. -/
theorem dist_probSpace_eq_kantorovich (p q : ProbSpace X) :
    dist p q = ⨆ φ : Lip1 X,
      |∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) -
        ∫ x, φ.1 x ∂((q : ProbabilityMeasure X) : Measure X)| := by
  have : Nonempty (Lip1 X) := nonempty_lip1 X
  have hbdd : BddAbove (Set.range fun φ : Lip1 X ↦
      |∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) -
        ∫ x, φ.1 x ∂((q : ProbabilityMeasure X) : Measure X)|) :=
    ⟨dist p q, by rintro _ ⟨φ, rfl⟩; simpa using abs_integral_sub_integral_le_mul_dist φ.2 p q⟩
  refine le_antisymm ?_
    (ciSup_le fun φ ↦ by simpa using abs_integral_sub_integral_le_mul_dist φ.2 p q)
  rw [dist_probSpace_eq_iSup_sub p q]
  exact ciSup_mono hbdd fun φ ↦ le_abs_self _

end CompactGround

section DiracAndConvex

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The Dirac measure at `y : X` as an element of `ProbSpace X`. -/
def diracProb (y : X) : ProbSpace X :=
  TauCeti.WassersteinSpace.mk ⟨Measure.dirac y, Measure.dirac.isProbabilityMeasure⟩
    (by simpa using TauCeti.hasFiniteMoment_dirac (1 : ℝ≥0∞) y)

/-- Underlying `Measure` of `diracProb y`. -/
@[simp]
theorem toMeasure_diracProb (y : X) :
    ((diracProb y : ProbabilityMeasure X) : Measure X) = Measure.dirac y :=
  (congrArg ProbabilityMeasure.toMeasure
    (TauCeti.WassersteinSpace.coe_mk ⟨Measure.dirac y, Measure.dirac.isProbabilityMeasure⟩ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

/-- Evaluation of `diracProb y` on any measurable set `A`. -/
theorem diracProb_apply (y : X) {A : Set X} (hA : MeasurableSet A) :
    ((diracProb y : ProbabilityMeasure X) : Measure X) A =
      by classical exact if y ∈ A then 1 else 0 := by
  classical
  rw [toMeasure_diracProb, Measure.dirac_apply' y hA]
  simp [Set.indicator]

/-- Expectation of any real function against `diracProb y`. -/
theorem integral_diracProb (y : X) (φ : X → ℝ) :
    ∫ x, φ x ∂((diracProb y : ProbabilityMeasure X) : Measure X) = φ y := by
  rw [toMeasure_diracProb, integral_dirac]

/-- Extended Wasserstein-1 distance between two Dirac laws equals `edist x y`. -/
theorem edist_diracProb [SecondCountableTopology X] [CompleteSpace X] (x y : X) :
    edist (diracProb x) (diracProb y) = edist x y := by
  rw [TauCeti.WassersteinSpace.edist_def, toMeasure_diracProb, toMeasure_diracProb]
  exact TauCeti.wassersteinEDist_dirac_dirac one_ne_zero x y

/-- Wasserstein-1 distance between two Dirac laws equals `dist x y`. -/
theorem dist_diracProb [SecondCountableTopology X] [CompleteSpace X] (x y : X) :
    dist (diracProb x) (diracProb y) = dist x y := by
  rw [dist_edist, dist_edist, edist_diracProb]

/-- The Dirac embedding `y ↦ δ_y` is an isometry `X → ProbSpace X`. -/
theorem isometry_diracProb [SecondCountableTopology X] [CompleteSpace X] :
    Isometry (diracProb (X := X)) :=
  fun x y ↦ edist_diracProb x y

/-- The Dirac embedding `y ↦ δ_y` is continuous `X → ProbSpace X`. -/
@[continuity, fun_prop]
theorem continuous_diracProb [SecondCountableTopology X] [CompleteSpace X] :
    Continuous (diracProb (X := X)) :=
  isometry_diracProb.continuous

/-- The Dirac embedding `y ↦ δ_y` is injective. -/
theorem diracProb_injective [SecondCountableTopology X] [CompleteSpace X] :
    Function.Injective (diracProb (X := X)) :=
  isometry_diracProb.injective

/-- Convex combination $\theta p + (1 - \theta) q$ in `ProbSpace X` for $\theta \in [0, 1]$. -/
def convexCombProb (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p q : ProbSpace X) : ProbSpace X :=
  TauCeti.WassersteinSpace.mk
    (MeasureTheory.ProbabilityMeasure.convexComb
      (by rw [← ENNReal.ofReal_add hθ0 (sub_nonneg.2 hθ1), add_sub_cancel, ENNReal.ofReal_one])
      (p : ProbabilityMeasure X) (q : ProbabilityMeasure X))
    (by
      rw [MeasureTheory.ProbabilityMeasure.toMeasure_convexComb]
      have hfin : IsFiniteMeasure
          (ENNReal.ofReal (1 - θ) • ((q : ProbabilityMeasure X) : Measure X)) :=
        Measure.smul_finite _ ENNReal.ofReal_ne_top
      exact (p.hasFiniteMoment.smul_measure ENNReal.ofReal_ne_top).add_measure
        (q.hasFiniteMoment.smul_measure ENNReal.ofReal_ne_top))

/-- Underlying `Measure` of `convexCombProb`. -/
@[simp]
theorem toMeasure_convexCombProb (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p q : ProbSpace X) :
    ((convexCombProb θ hθ0 hθ1 p q : ProbabilityMeasure X) : Measure X) =
      ENNReal.ofReal θ • ((p : ProbabilityMeasure X) : Measure X) +
        ENNReal.ofReal (1 - θ) • ((q : ProbabilityMeasure X) : Measure X) :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (MeasureTheory.ProbabilityMeasure.toMeasure_convexComb _ _ _)

/-- `convexCombProb` at `θ = 0` equals `q`. -/
@[simp]
theorem convexCombProb_zero (p q : ProbSpace X) : convexCombProb 0 le_rfl zero_le_one p q = q := by
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective; simp

/-- `convexCombProb` at `θ = 1` equals `p`. -/
@[simp]
theorem convexCombProb_one (p q : ProbSpace X) : convexCombProb 1 zero_le_one le_rfl p q = p := by
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective; simp

/-- `convexCombProb` of a law with itself is that law. -/
@[simp]
theorem convexCombProb_self (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p : ProbSpace X) :
    convexCombProb θ hθ0 hθ1 p p = p := by
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_convexCombProb, ← add_smul,
    ← ENNReal.ofReal_add hθ0 (sub_nonneg.2 hθ1), add_sub_cancel, ENNReal.ofReal_one, one_smul]

/-- Commutativity of `convexCombProb` upon swapping weights $\theta \leftrightarrow 1 - \theta$. -/
theorem convexCombProb_comm (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p q : ProbSpace X) :
    convexCombProb θ hθ0 hθ1 p q =
      convexCombProb (1 - θ) (sub_nonneg.2 hθ1) (sub_le_self 1 hθ0) q p := by
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  simp [add_comm]

/-- Linearity of integration against `convexCombProb`. -/
theorem integral_convexCombProb (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p q : ProbSpace X)
    {φ : X → ℝ} (hp : Integrable φ ((p : ProbabilityMeasure X) : Measure X))
    (hq : Integrable φ ((q : ProbabilityMeasure X) : Measure X)) :
    ∫ x, φ x ∂((convexCombProb θ hθ0 hθ1 p q : ProbabilityMeasure X) : Measure X) =
      θ * ∫ x, φ x ∂((p : ProbabilityMeasure X) : Measure X) +
        (1 - θ) * ∫ x, φ x ∂((q : ProbabilityMeasure X) : Measure X) := by
  rw [toMeasure_convexCombProb, integral_add_measure
      (hp.smul_measure ENNReal.ofReal_ne_top) (hq.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hθ0, ENNReal.toReal_ofReal (sub_nonneg.2 hθ1)]

/-- Joint Wasserstein-1 Lipschitz estimate for `convexCombProb` in `(p, q)`. -/
theorem dist_convexCombProb_le [SecondCountableTopology X] [CompleteSpace X]
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p₁ p₂ q₁ q₂ : ProbSpace X) :
    dist (convexCombProb θ hθ0 hθ1 p₁ q₁) (convexCombProb θ hθ0 hθ1 p₂ q₂) ≤
      θ * dist p₁ p₂ + (1 - θ) * dist q₁ q₂ := by
  have hW := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (X := X) (p := 1)
    measurable_edist one_ne_zero ENNReal.one_ne_top (Finset.univ : Finset Bool)
    (a := fun b ↦ if b then ENNReal.ofReal θ else ENNReal.ofReal (1 - θ))
    (fun b _ ↦ by cases b <;> exact ENNReal.ofReal_ne_top)
    (fun b ↦ if b then ((p₁ : ProbabilityMeasure X) : Measure X)
      else ((q₁ : ProbabilityMeasure X) : Measure X))
    (fun b ↦ if b then ((p₂ : ProbabilityMeasure X) : Measure X)
      else ((q₂ : ProbabilityMeasure X) : Measure X))
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true] at hW
  have hLHS : TauCeti.wassersteinEDist 1
      ((convexCombProb θ hθ0 hθ1 p₁ q₁ : ProbabilityMeasure X) : Measure X)
      ((convexCombProb θ hθ0 hθ1 p₂ q₂ : ProbabilityMeasure X) : Measure X) =
      ENNReal.ofReal (dist (convexCombProb θ hθ0 hθ1 p₁ q₁) (convexCombProb θ hθ0 hθ1 p₂ q₂)) := by
    rw [← TauCeti.WassersteinSpace.edist_def, edist_dist]
  have hRHS : ENNReal.ofReal θ *
        TauCeti.wassersteinEDist 1 ((p₁ : ProbabilityMeasure X) : Measure X)
          ((p₂ : ProbabilityMeasure X) : Measure X) +
      ENNReal.ofReal (1 - θ) *
        TauCeti.wassersteinEDist 1 ((q₁ : ProbabilityMeasure X) : Measure X)
          ((q₂ : ProbabilityMeasure X) : Measure X) =
      ENNReal.ofReal (θ * dist p₁ p₂ + (1 - θ) * dist q₁ q₂) := by
    rw [← TauCeti.WassersteinSpace.edist_def p₁ p₂, ← TauCeti.WassersteinSpace.edist_def q₁ q₂,
      edist_dist, edist_dist, ← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_mul (sub_nonneg.2 hθ1),
      ← ENNReal.ofReal_add (mul_nonneg hθ0 dist_nonneg)
        (mul_nonneg (sub_nonneg.2 hθ1) dist_nonneg)]
  rw [toMeasure_convexCombProb, toMeasure_convexCombProb] at hLHS
  rwa [hLHS, hRHS, ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (mul_nonneg hθ0 dist_nonneg) (mul_nonneg (sub_nonneg.2 hθ1) dist_nonneg))] at hW

/-- Joint continuity of `(p, q) ↦ convexCombProb θ hθ0 hθ1 p q` on `ProbSpace X × ProbSpace X`. -/
@[continuity, fun_prop]
theorem continuous_convexCombProb [SecondCountableTopology X] [CompleteSpace X]
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Continuous fun pq : ProbSpace X × ProbSpace X ↦ convexCombProb θ hθ0 hθ1 pq.1 pq.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul]
  calc
    dist (convexCombProb θ hθ0 hθ1 p₁ q₁) (convexCombProb θ hθ0 hθ1 p₂ q₂)
        ≤ θ * dist p₁ p₂ + (1 - θ) * dist q₁ q₂ := dist_convexCombProb_le θ hθ0 hθ1 p₁ p₂ q₁ q₂
    _ ≤ θ * dist (p₁, q₁) (p₂, q₂) + (1 - θ) * dist (p₁, q₁) (p₂, q₂) := by
        gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
    _ = dist (p₁, q₁) (p₂, q₂) := by ring

end DiracAndConvex

end WassersteinSpaceOne

/-! ### 3. Ambiguity hyperspace and Hausdorff–Wasserstein metric -/

section AmbiguityHyperspace

/-- The ambiguity hyperspace $\mathcal{K}(X)$ of nonempty compact subsets of `ProbSpace X`,
equipped with the Hausdorff–Wasserstein metric $d_{\mathrm{H}}$. -/
abbrev AmbiguitySet (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] :=
  TopologicalSpace.NonemptyCompacts (ProbSpace X)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- `AmbiguitySet X` is nonempty whenever `X` is nonempty. -/
theorem nonempty_ambiguitySet [Nonempty X] : Nonempty (AmbiguitySet X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨{diracProb x}⟩

/-- Distance on `AmbiguitySet X` is `Metric.hausdorffDist` on `ProbSpace X`. -/
theorem dist_ambiguitySet_eq_hausdorffDist (P Q : AmbiguitySet X) :
    dist P Q = Metric.hausdorffDist (P : Set (ProbSpace X)) (Q : Set (ProbSpace X)) :=
  rfl

/-- Every `p : ProbSpace X` attains its minimal Wasserstein-1 distance to `Q : AmbiguitySet X`. -/
theorem exists_mem_infDist_eq_dist (p : ProbSpace X) (Q : AmbiguitySet X) :
    ∃ q ∈ (Q : Set (ProbSpace X)), Metric.infDist p (Q : Set (ProbSpace X)) = dist p q :=
  Q.isCompact.exists_infDist_eq_dist Q.nonempty p

/-- `p ↦ Metric.infDist p Q` attains its maximum on `P : AmbiguitySet X`. -/
theorem exists_isMaxOn_infDist (P Q : AmbiguitySet X) :
    ∃ p ∈ (P : Set (ProbSpace X)),
      IsMaxOn (fun p ↦ Metric.infDist p (Q : Set (ProbSpace X))) (P : Set (ProbSpace X)) p :=
  P.isCompact.exists_isMaxOn P.nonempty
    (Metric.continuous_infDist_pt (Q : Set (ProbSpace X))).continuousOn

private theorem bddAbove_range_infDist (P Q : AmbiguitySet X) :
    BddAbove (Set.range fun p : (P : Set (ProbSpace X)) ↦
      Metric.infDist p.1 (Q : Set (ProbSpace X))) := by
  rw [← Set.image_eq_range (fun p : ProbSpace X ↦ Metric.infDist p (Q : Set (ProbSpace X)))
    (P : Set (ProbSpace X))]
  exact (P.isCompact.image (Metric.continuous_infDist_pt _)).bddAbove

private theorem iSup_infEDist_eq_ofReal_iSup_iInf (P Q : AmbiguitySet X) :
    (⨆ p ∈ (P : Set (ProbSpace X)), Metric.infEDist p (Q : Set (ProbSpace X))) =
      ENNReal.ofReal
        (⨆ p : (P : Set (ProbSpace X)), ⨅ q : (Q : Set (ProbSpace X)), dist p.1 q.1) := by
  have : Nonempty (P : Set (ProbSpace X)) := P.nonempty.to_subtype
  obtain ⟨p₀, hp₀, hmax⟩ := exists_isMaxOn_infDist P Q
  have hsup : (⨆ p : (P : Set (ProbSpace X)), ⨅ q : (Q : Set (ProbSpace X)), dist p.1 q.1) =
      Metric.infDist p₀ (Q : Set (ProbSpace X)) := by
    simp_rw [← Metric.infDist_eq_iInf]
    exact le_antisymm (ciSup_le fun p ↦ hmax p.2) (le_ciSup (bddAbove_range_infDist P Q) ⟨p₀, hp₀⟩)
  rw [hsup]
  have hof : ENNReal.ofReal (Metric.infDist p₀ (Q : Set (ProbSpace X))) =
      Metric.infEDist p₀ (Q : Set (ProbSpace X)) :=
    ENNReal.ofReal_toReal (Metric.infEDist_ne_top Q.nonempty)
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_) (hof ▸ le_iSup₂ (f := fun p
      (_ : p ∈ (P : Set (ProbSpace X))) ↦ Metric.infEDist p (Q : Set (ProbSpace X))) p₀ hp₀)
  rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top Q.nonempty)]
  exact ENNReal.ofReal_le_ofReal (hmax hp)

/-- Exact max–min formula for the Hausdorff–Wasserstein distance `dist P Q`, using subtype
`⨆` / `⨅` over `P` and `Q`. -/
theorem dist_ambiguitySet_eq_max_sup_inf (P Q : AmbiguitySet X) :
    dist P Q = max
      (⨆ p : (P : Set (ProbSpace X)), ⨅ q : (Q : Set (ProbSpace X)), dist p.1 q.1)
      (⨆ q : (Q : Set (ProbSpace X)), ⨅ p : (P : Set (ProbSpace X)), dist p.1 q.1) := by
  have : Nonempty (P : Set (ProbSpace X)) := P.nonempty.to_subtype
  have hcomm : (⨆ q : (Q : Set (ProbSpace X)), ⨅ p : (P : Set (ProbSpace X)), dist p.1 q.1) =
      ⨆ q : (Q : Set (ProbSpace X)), ⨅ p : (P : Set (ProbSpace X)), dist q.1 p.1 :=
    iSup_congr fun q ↦ iInf_congr fun p ↦ dist_comm p.1 q.1
  rw [hcomm, dist_ambiguitySet_eq_hausdorffDist, Metric.hausdorffDist, Metric.hausdorffEDist_def,
    iSup_infEDist_eq_ofReal_iSup_iInf P Q, iSup_infEDist_eq_ofReal_iSup_iInf Q P,
    show ∀ a b : ℝ≥0∞, a ⊔ b = max a b from fun _ _ ↦ rfl, ← ENNReal.ofReal_max,
    ENNReal.toReal_ofReal]
  obtain ⟨p₀, hp₀⟩ := P.nonempty
  have h0 : 0 ≤ ⨅ q : (Q : Set (ProbSpace X)), dist p₀ q.1 := by
    rw [← Metric.infDist_eq_iInf]; exact Metric.infDist_nonneg
  have hbdd : BddAbove (Set.range fun p : (P : Set (ProbSpace X)) ↦
      ⨅ q : (Q : Set (ProbSpace X)), dist p.1 q.1) := by
    simp_rw [← Metric.infDist_eq_iInf]; exact bddAbove_range_infDist P Q
  exact le_max_of_le_left (h0.trans (le_ciSup hbdd ⟨p₀, hp₀⟩))

/-- `sSup` / `sInf` set-image form of the Hausdorff–Wasserstein max–min formula. -/
theorem dist_ambiguitySet_eq_max_sSup_sInf (P Q : AmbiguitySet X) :
    dist P Q = max
      (sSup ((fun p : ProbSpace X ↦
        sInf ((fun q : ProbSpace X ↦ dist p q) '' (Q : Set (ProbSpace X)))) ''
          (P : Set (ProbSpace X))))
      (sSup ((fun q : ProbSpace X ↦
        sInf ((fun p : ProbSpace X ↦ dist p q) '' (P : Set (ProbSpace X)))) ''
          (Q : Set (ProbSpace X)))) := by
  rw [dist_ambiguitySet_eq_max_sup_inf]
  congr 1
  · rw [sSup_image']
    exact iSup_congr fun p ↦ (sInf_image' (s := (Q : Set (ProbSpace X))) (f := dist p.1)).symm
  · rw [sSup_image']
    exact iSup_congr fun q ↦ (sInf_image' (s := (P : Set (ProbSpace X)))
      (f := fun p ↦ dist p q.1)).symm

/-- Attainment witness for the max–min Hausdorff–Wasserstein distance `dist P Q`. -/
theorem exists_isGreatest_dist_ambiguitySet (P Q : AmbiguitySet X) :
    ∃ p₁ ∈ (P : Set (ProbSpace X)), ∃ q₁ ∈ (Q : Set (ProbSpace X)),
    ∃ q₂ ∈ (Q : Set (ProbSpace X)), ∃ p₂ ∈ (P : Set (ProbSpace X)),
      IsLeast ((fun q ↦ dist p₁ q) '' (Q : Set (ProbSpace X))) (dist p₁ q₁) ∧
      IsLeast ((fun p ↦ dist q₂ p) '' (P : Set (ProbSpace X))) (dist q₂ p₂) ∧
      IsGreatest ((fun p ↦ Metric.infDist p (Q : Set (ProbSpace X))) ''
        (P : Set (ProbSpace X))) (dist p₁ q₁) ∧
      IsGreatest ((fun q ↦ Metric.infDist q (P : Set (ProbSpace X))) ''
        (Q : Set (ProbSpace X))) (dist q₂ p₂) ∧
      dist P Q = max (dist p₁ q₁) (dist q₂ p₂) := by
  have : Nonempty (P : Set (ProbSpace X)) := P.nonempty.to_subtype
  have : Nonempty (Q : Set (ProbSpace X)) := Q.nonempty.to_subtype
  obtain ⟨p₁, hp₁, hmax₁⟩ := exists_isMaxOn_infDist P Q
  obtain ⟨q₁, hq₁, hmin₁⟩ := exists_mem_infDist_eq_dist p₁ Q
  obtain ⟨q₂, hq₂, hmax₂⟩ := exists_isMaxOn_infDist Q P
  obtain ⟨p₂, hp₂, hmin₂⟩ := exists_mem_infDist_eq_dist q₂ P
  have hglb₁ := Metric.isGLB_infDist Q.nonempty (x := p₁)
  have hglb₂ := Metric.isGLB_infDist P.nonempty (x := q₂)
  rw [hmin₁] at hglb₁; rw [hmin₂] at hglb₂
  refine ⟨p₁, hp₁, q₁, hq₁, q₂, hq₂, p₂, hp₂,
    ⟨⟨q₁, hq₁, rfl⟩, hglb₁.1⟩, ⟨⟨p₂, hp₂, rfl⟩, hglb₂.1⟩,
    ⟨⟨p₁, hp₁, hmin₁⟩, fun _ ⟨p, hp, he⟩ ↦ he ▸ hmin₁ ▸ hmax₁ hp⟩,
    ⟨⟨q₂, hq₂, hmin₂⟩, fun _ ⟨q, hq, he⟩ ↦ he ▸ hmin₂ ▸ hmax₂ hq⟩, ?_⟩
  rw [dist_ambiguitySet_eq_max_sup_inf]
  have h1 : (⨆ p : (P : Set (ProbSpace X)), ⨅ q : (Q : Set (ProbSpace X)), dist p.1 q.1) =
      dist p₁ q₁ := by
    simp_rw [← Metric.infDist_eq_iInf]
    exact hmin₁ ▸ le_antisymm (ciSup_le fun p ↦ hmax₁ p.2)
      (le_ciSup (bddAbove_range_infDist P Q) ⟨p₁, hp₁⟩)
  have h2 : (⨆ q : (Q : Set (ProbSpace X)), ⨅ p : (P : Set (ProbSpace X)), dist p.1 q.1) =
      dist q₂ p₂ := by
    have hcomm : (⨆ q : (Q : Set (ProbSpace X)), ⨅ p : (P : Set (ProbSpace X)), dist p.1 q.1) =
        ⨆ q : (Q : Set (ProbSpace X)), Metric.infDist q.1 (P : Set (ProbSpace X)) :=
      iSup_congr fun q ↦ by rw [Metric.infDist_eq_iInf]; exact iInf_congr fun p ↦ dist_comm p.1 q.1
    rw [hcomm]
    exact hmin₂ ▸ le_antisymm (ciSup_le fun q ↦ hmax₂ q.2)
      (le_ciSup (bddAbove_range_infDist Q P) ⟨q₂, hq₂⟩)
  rw [h1, h2]

/-- Singleton ambiguity set `{p}` in `AmbiguitySet X`. -/
@[expose] def singletonAmbiguity (p : ProbSpace X) : AmbiguitySet X := {p}

/-- Definitional equation for `singletonAmbiguity`. -/
theorem singletonAmbiguity_def (p : ProbSpace X) :
    singletonAmbiguity p = ({p} : AmbiguitySet X) := rfl

/-- Carrier of `singletonAmbiguity p`. -/
@[simp] theorem coe_singletonAmbiguity (p : ProbSpace X) :
    (singletonAmbiguity p : Set (ProbSpace X)) = {p} := rfl

/-- Membership in `singletonAmbiguity p`. -/
@[simp] theorem mem_singletonAmbiguity (p q : ProbSpace X) :
    q ∈ singletonAmbiguity p ↔ q = p := Iff.rfl

/-- Hausdorff–Wasserstein distance between singleton ambiguity sets equals `dist p q`. -/
@[simp] theorem dist_singletonAmbiguity (p q : ProbSpace X) :
    dist (singletonAmbiguity p) (singletonAmbiguity q) = dist p q := by
  change Metric.hausdorffDist ({p} : Set (ProbSpace X)) {q} = dist p q
  exact Metric.hausdorffDist_singleton

/-- `singletonAmbiguity` is an isometry `ProbSpace X → AmbiguitySet X`. -/
theorem isometry_singletonAmbiguity : Isometry (singletonAmbiguity (X := X)) :=
  TopologicalSpace.NonemptyCompacts.isometry_singleton

/-- Dirac singleton ambiguity set `{δ_y}` for `y : X`. -/
@[expose] def diracAmbiguity (y : X) : AmbiguitySet X := singletonAmbiguity (diracProb y)

/-- Definitional equation for `diracAmbiguity`. -/
theorem diracAmbiguity_def (y : X) : diracAmbiguity y = singletonAmbiguity (diracProb y) := rfl

/-- Carrier of `diracAmbiguity y`. -/
@[simp] theorem coe_diracAmbiguity (y : X) :
    (diracAmbiguity y : Set (ProbSpace X)) = {diracProb y} := rfl

/-- Membership in `diracAmbiguity y`. -/
@[simp] theorem mem_diracAmbiguity (y : X) (p : ProbSpace X) :
    p ∈ diracAmbiguity y ↔ p = diracProb y := Iff.rfl

/-- Hausdorff–Wasserstein distance between Dirac ambiguity sets equals `dist x y`. -/
@[simp] theorem dist_diracAmbiguity (x y : X) :
    dist (diracAmbiguity x) (diracAmbiguity y) = dist x y := by
  rw [diracAmbiguity, diracAmbiguity, dist_singletonAmbiguity, dist_diracProb]

/-- `y ↦ {δ_y}` is an isometry `X → AmbiguitySet X`. -/
theorem isometry_diracAmbiguity : Isometry (diracAmbiguity (X := X)) :=
  isometry_singletonAmbiguity.comp isometry_diracProb

/-- `y ↦ {δ_y}` is continuous `X → AmbiguitySet X`. -/
@[continuity, fun_prop] theorem continuous_diracAmbiguity : Continuous (diracAmbiguity (X := X)) :=
  isometry_diracAmbiguity.continuous

end AmbiguityHyperspace

/-! ### 4. Weighted Minkowski sum $\theta P \oplus (1 - \theta) Q$ -/

section WeightedMinkowski

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Weighted Minkowski sum $\theta P \oplus (1 - \theta) Q$ in `AmbiguitySet X` for
$\theta \in [0, 1]$. -/
@[expose] def weightedMinkowski (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (P Q : AmbiguitySet X) : AmbiguitySet X :=
  (P ×ˢ Q).map (fun pq : ProbSpace X × ProbSpace X ↦ convexCombProb θ hθ0 hθ1 pq.1 pq.2)
    (continuous_convexCombProb θ hθ0 hθ1)

/-- Definitional equation for `weightedMinkowski`. -/
theorem weightedMinkowski_def (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (P Q : AmbiguitySet X) :
    weightedMinkowski θ hθ0 hθ1 P Q =
      (P ×ˢ Q).map (fun pq : ProbSpace X × ProbSpace X ↦ convexCombProb θ hθ0 hθ1 pq.1 pq.2)
        (continuous_convexCombProb θ hθ0 hθ1) := rfl

/-- Membership characterization for `weightedMinkowski`. -/
@[simp] theorem mem_weightedMinkowski_iff (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (P Q : AmbiguitySet X) (r : ProbSpace X) :
    r ∈ weightedMinkowski θ hθ0 hθ1 P Q ↔
      ∃ p ∈ (P : Set (ProbSpace X)), ∃ q ∈ (Q : Set (ProbSpace X)),
        convexCombProb θ hθ0 hθ1 p q = r := by
  change r ∈ (fun pq : ProbSpace X × ProbSpace X ↦ convexCombProb θ hθ0 hθ1 pq.1 pq.2) ''
      ((P : Set (ProbSpace X)) ×ˢ (Q : Set (ProbSpace X))) ↔ _; simp

/-- Weighted Minkowski sum at `θ = 0` equals `Q`. -/
@[simp] theorem weightedMinkowski_zero (P Q : AmbiguitySet X) :
    weightedMinkowski 0 le_rfl zero_le_one P Q = Q := by
  ext r; simp only [mem_weightedMinkowski_iff, convexCombProb_zero, SetLike.mem_coe]
  refine ⟨fun ⟨_, _, q, hq, hr⟩ ↦ hr ▸ hq, fun hr ↦ ?_⟩
  obtain ⟨p, hp⟩ := P.nonempty; exact ⟨p, hp, r, hr, rfl⟩

/-- Weighted Minkowski sum at `θ = 1` equals `P`. -/
@[simp] theorem weightedMinkowski_one (P Q : AmbiguitySet X) :
    weightedMinkowski 1 zero_le_one le_rfl P Q = P := by
  ext r; simp only [mem_weightedMinkowski_iff, convexCombProb_one, SetLike.mem_coe]
  refine ⟨fun ⟨p, hp, _, _, hr⟩ ↦ hr ▸ hp, fun hr ↦ ?_⟩
  obtain ⟨q, hq⟩ := Q.nonempty; exact ⟨r, hr, q, hq, rfl⟩

/-- Commutativity of `weightedMinkowski` upon swapping $\theta \leftrightarrow 1 - \theta$. -/
theorem weightedMinkowski_comm (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (P Q : AmbiguitySet X) :
    weightedMinkowski θ hθ0 hθ1 P Q =
      weightedMinkowski (1 - θ) (sub_nonneg.2 hθ1) (sub_le_self 1 hθ0) Q P := by
  ext r; simp only [mem_weightedMinkowski_iff, SetLike.mem_coe]
  exact ⟨fun ⟨p, hp, q, hq, h⟩ ↦ ⟨q, hq, p, hp, (convexCombProb_comm θ hθ0 hθ1 p q) ▸ h⟩,
    fun ⟨q, hq, p, hp, h⟩ ↦ ⟨p, hp, q, hq, (convexCombProb_comm θ hθ0 hθ1 p q).symm ▸ h⟩⟩

/-- Weighted Minkowski sum of two singletons. -/
@[simp]
theorem weightedMinkowski_singleton (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p q : ProbSpace X) :
    weightedMinkowski θ hθ0 hθ1 (singletonAmbiguity p) (singletonAmbiguity q) =
      singletonAmbiguity (convexCombProb θ hθ0 hθ1 p q) := by ext r; simp [eq_comm]

/-- Hausdorff–Wasserstein Lipschitz bound for `weightedMinkowski`. -/
theorem dist_weightedMinkowski_le (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (P₁ P₂ Q₁ Q₂ : AmbiguitySet X) :
    dist (weightedMinkowski θ hθ0 hθ1 P₁ Q₁) (weightedMinkowski θ hθ0 hθ1 P₂ Q₂) ≤
      θ * dist P₁ P₂ + (1 - θ) * dist Q₁ Q₂ := by
  have hdir : ∀ A₁ A₂ B₁ B₂ : AmbiguitySet X,
      ∀ r₁ ∈ (weightedMinkowski θ hθ0 hθ1 A₁ B₁ : Set (ProbSpace X)),
      ∃ r₂ ∈ (weightedMinkowski θ hθ0 hθ1 A₂ B₂ : Set (ProbSpace X)),
        dist r₁ r₂ ≤ θ * dist A₁ A₂ + (1 - θ) * dist B₁ B₂ := by
    intro A₁ A₂ B₁ B₂ r₁ hr₁
    rw [SetLike.mem_coe, mem_weightedMinkowski_iff] at hr₁
    obtain ⟨p₁, hp₁, q₁, hq₁, rfl⟩ := hr₁
    obtain ⟨p₂, hp₂, hp_min⟩ := exists_mem_infDist_eq_dist p₁ A₂
    obtain ⟨q₂, hq₂, hq_min⟩ := exists_mem_infDist_eq_dist q₁ B₂
    have hp_le : dist p₁ p₂ ≤ dist A₁ A₂ := by
      rw [← hp_min, dist_ambiguitySet_eq_hausdorffDist]
      exact Metric.infDist_le_hausdorffDist_of_mem hp₁ (edist_ne_top A₁ A₂)
    have hq_le : dist q₁ q₂ ≤ dist B₁ B₂ := by
      rw [← hq_min, dist_ambiguitySet_eq_hausdorffDist]
      exact Metric.infDist_le_hausdorffDist_of_mem hq₁ (edist_ne_top B₁ B₂)
    exact ⟨convexCombProb θ hθ0 hθ1 p₂ q₂,
      (mem_weightedMinkowski_iff θ hθ0 hθ1 A₂ B₂ _).2 ⟨p₂, hp₂, q₂, hq₂, rfl⟩,
      (dist_convexCombProb_le θ hθ0 hθ1 p₁ p₂ q₁ q₂).trans (by gcongr)⟩
  rw [dist_ambiguitySet_eq_hausdorffDist]
  have hr : 0 ≤ θ * dist P₁ P₂ + (1 - θ) * dist Q₁ Q₂ :=
    add_nonneg (mul_nonneg hθ0 dist_nonneg) (mul_nonneg (sub_nonneg.2 hθ1) dist_nonneg)
  refine Metric.hausdorffDist_le_of_mem_dist hr (hdir P₁ P₂ Q₁ Q₂) fun r₂ hr₂ ↦ ?_
  obtain ⟨r₁, hr₁, hle⟩ := hdir P₂ P₁ Q₂ Q₁ r₂ hr₂
  rw [dist_comm P₂ P₁, dist_comm Q₂ Q₁] at hle; exact ⟨r₁, hr₁, hle⟩

/-- `(P, Q) ↦ θ P ⊕ (1 - θ) Q` is `1`-Lipschitz on `AmbiguitySet X × AmbiguitySet X`. -/
theorem lipschitzWith_weightedMinkowski (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    LipschitzWith 1 (fun PQ : AmbiguitySet X × AmbiguitySet X ↦
      weightedMinkowski θ hθ0 hθ1 PQ.1 PQ.2) := by
  refine LipschitzWith.of_dist_le_mul fun ⟨P₁, Q₁⟩ ⟨P₂, Q₂⟩ ↦ ?_
  rw [NNReal.coe_one, one_mul]
  calc
    dist (weightedMinkowski θ hθ0 hθ1 P₁ Q₁) (weightedMinkowski θ hθ0 hθ1 P₂ Q₂)
        ≤ θ * dist P₁ P₂ + (1 - θ) * dist Q₁ Q₂ := dist_weightedMinkowski_le θ hθ0 hθ1 P₁ P₂ Q₁ Q₂
    _ ≤ θ * dist (P₁, Q₁) (P₂, Q₂) + (1 - θ) * dist (P₁, Q₁) (P₂, Q₂) := by
        gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
    _ = dist (P₁, Q₁) (P₂, Q₂) := by ring

/-- Joint continuity of `(P, Q) ↦ weightedMinkowski θ hθ0 hθ1 P Q`. -/
@[continuity, fun_prop]
theorem continuous_weightedMinkowski (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Continuous fun PQ : AmbiguitySet X × AmbiguitySet X ↦
      weightedMinkowski θ hθ0 hθ1 PQ.1 PQ.2 :=
  (lipschitzWith_weightedMinkowski θ hθ0 hθ1).continuous

end WeightedMinkowski

/-! ### 5. Support function, enclosure preorder, compactness, and interval example -/

section SupportAndEnclosure

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Support function $d_P(\varphi) = \max_{p \in P} \int \varphi \, \mathrm{d}p$ on `AmbiguitySet X`
at a `1`-Lipschitz test function `φ : Lip1 X`. -/
@[expose] def ambiguitySupport (P : AmbiguitySet X) (φ : Lip1 X) : ℝ :=
  sSup ((fun p : ProbSpace X ↦
    ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X)) '' (P : Set (ProbSpace X)))

/-- Definitional equation for `ambiguitySupport`. -/
theorem ambiguitySupport_def (P : AmbiguitySet X) (φ : Lip1 X) :
    ambiguitySupport P φ =
      sSup ((fun p : ProbSpace X ↦
        ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X)) '' (P : Set (ProbSpace X))) := rfl

/-- `ambiguitySupport P φ` is attained as the maximum over `P`. -/
theorem isGreatest_ambiguitySupport (P : AmbiguitySet X) (φ : Lip1 X) :
    IsGreatest ((fun p : ProbSpace X ↦
      ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X)) '' (P : Set (ProbSpace X)))
      (ambiguitySupport P φ) := by
  have hcont := continuous_integral_probSpace φ.2.continuous
  obtain ⟨p, hp, hmax⟩ := P.isCompact.exists_isMaxOn P.nonempty hcont.continuousOn
  have hbdd : BddAbove ((fun p : ProbSpace X ↦
      ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X)) '' (P : Set (ProbSpace X))) :=
    (P.isCompact.image hcont).bddAbove
  have heq : ambiguitySupport P φ = ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) :=
    le_antisymm (csSup_le (P.nonempty.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq))
      (le_csSup hbdd ⟨p, hp, rfl⟩)
  exact ⟨⟨p, hp, heq.symm⟩, by rintro _ ⟨q, hq, rfl⟩; exact heq ▸ hmax hq⟩

/-- Attainment witness for `ambiguitySupport P φ`. -/
theorem exists_mem_ambiguitySupport_eq (P : AmbiguitySet X) (φ : Lip1 X) :
    ∃ p ∈ (P : Set (ProbSpace X)),
      ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) = ambiguitySupport P φ := by
  obtain ⟨⟨p, hp, heq⟩, _⟩ := isGreatest_ambiguitySupport P φ; exact ⟨p, hp, heq⟩

/-- Every `p ∈ P` has expectation at most `ambiguitySupport P φ`. -/
theorem integral_le_ambiguitySupport {P : AmbiguitySet X} {p : ProbSpace X}
    (hp : p ∈ (P : Set (ProbSpace X))) (φ : Lip1 X) :
    ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) ≤ ambiguitySupport P φ :=
  (isGreatest_ambiguitySupport P φ).2 ⟨p, hp, rfl⟩

/-- Upper-bound characterization of `ambiguitySupport P φ`. -/
theorem ambiguitySupport_le_iff (P : AmbiguitySet X) (φ : Lip1 X) (r : ℝ) :
    ambiguitySupport P φ ≤ r ↔
      ∀ p ∈ (P : Set (ProbSpace X)),
        ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) ≤ r :=
  ⟨fun h p hp ↦ (integral_le_ambiguitySupport hp φ).trans h,
    fun h ↦ by obtain ⟨p, hp, heq⟩ := exists_mem_ambiguitySupport_eq P φ; exact heq ▸ h p hp⟩

/-- Support function of a singleton ambiguity set. -/
@[simp]
theorem ambiguitySupport_singleton (p : ProbSpace X) (φ : Lip1 X) :
    ambiguitySupport (singletonAmbiguity p) φ =
      ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) := by simp [ambiguitySupport_def]

/-- Support function of a Dirac singleton ambiguity set. -/
@[simp]
theorem ambiguitySupport_dirac (y : X) (φ : Lip1 X) :
    ambiguitySupport (diracAmbiguity y) φ = φ.1 y := by simp [diracAmbiguity]

/-- `1`-Lipschitz continuity of `P ↦ ambiguitySupport P φ` in the Hausdorff–Wasserstein metric. -/
theorem abs_ambiguitySupport_sub_le (P Q : AmbiguitySet X) (φ : Lip1 X) :
    |ambiguitySupport P φ - ambiguitySupport Q φ| ≤ dist P Q := by
  have hle : ∀ A B : AmbiguitySet X,
      ambiguitySupport A φ - ambiguitySupport B φ ≤ dist A B := fun A B ↦ by
    obtain ⟨p, hp, _⟩ := exists_mem_ambiguitySupport_eq A φ
    obtain ⟨q, hq, hqmin⟩ := exists_mem_infDist_eq_dist p B
    have hdist : dist p q ≤ dist A B := by
      rw [← hqmin, dist_ambiguitySet_eq_hausdorffDist]
      exact Metric.infDist_le_hausdorffDist_of_mem hp (edist_ne_top A B)
    have hKR := abs_integral_sub_integral_le_mul_dist φ.2 p q
    rw [NNReal.coe_one, one_mul] at hKR
    linarith [(le_abs_self _).trans hKR, integral_le_ambiguitySupport hq φ]
  exact abs_sub_le_iff.2 ⟨hle P Q, by rw [dist_comm]; exact hle Q P⟩

/-- `P ↦ ambiguitySupport P φ` is `1`-Lipschitz on `AmbiguitySet X`. -/
theorem lipschitzWith_ambiguitySupport (φ : Lip1 X) :
    LipschitzWith 1 (fun P : AmbiguitySet X ↦ ambiguitySupport P φ) :=
  LipschitzWith.of_dist_le_mul fun P Q ↦ by
    simpa [Real.dist_eq] using abs_ambiguitySupport_sub_le P Q φ

/-- Continuity of `P ↦ ambiguitySupport P φ`. -/
@[continuity, fun_prop]
theorem continuous_ambiguitySupport (φ : Lip1 X) :
    Continuous (fun P : AmbiguitySet X ↦ ambiguitySupport P φ) :=
  (lipschitzWith_ambiguitySupport φ).continuous

/-- Linearity of `ambiguitySupport` with respect to weighted Minkowski sums. -/
@[simp]
theorem ambiguitySupport_weightedMinkowski (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (P Q : AmbiguitySet X) (φ : Lip1 X) :
    ambiguitySupport (weightedMinkowski θ hθ0 hθ1 P Q) φ =
      θ * ambiguitySupport P φ + (1 - θ) * ambiguitySupport Q φ := by
  refine le_antisymm ?_ ?_
  · rw [ambiguitySupport_le_iff]
    intro r hr
    rw [SetLike.mem_coe, mem_weightedMinkowski_iff] at hr
    obtain ⟨p, hp, q, hq, rfl⟩ := hr
    rw [integral_convexCombProb θ hθ0 hθ1 p q (integrable_of_lipschitzWith_probSpace φ.2 p)
      (integrable_of_lipschitzWith_probSpace φ.2 q)]
    have := integral_le_ambiguitySupport hp φ; have := integral_le_ambiguitySupport hq φ
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ1; nlinarith
  · obtain ⟨p, hp, hpeq⟩ := exists_mem_ambiguitySupport_eq P φ
    obtain ⟨q, hq, hqeq⟩ := exists_mem_ambiguitySupport_eq Q φ
    have hmem : convexCombProb θ hθ0 hθ1 p q ∈
        (weightedMinkowski θ hθ0 hθ1 P Q : Set (ProbSpace X)) :=
      (mem_weightedMinkowski_iff θ hθ0 hθ1 P Q _).2 ⟨p, hp, q, hq, rfl⟩
    have hint := integral_convexCombProb θ hθ0 hθ1 p q
      (integrable_of_lipschitzWith_probSpace φ.2 p) (integrable_of_lipschitzWith_probSpace φ.2 q)
    rw [hpeq, hqeq] at hint
    exact hint ▸ integral_le_ambiguitySupport hmem φ

/-- Inner max–min gap in the ambiguity enclosure relation at a `1`-Lipschitz test function `φ`. -/
@[expose] def ambiguityEnclosedGap (P Q : AmbiguitySet X) (φ : Lip1 X) : ℝ :=
  sSup ((fun p : ProbSpace X ↦
    sInf ((fun q : ProbSpace X ↦
      ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) -
      ∫ x, φ.1 x ∂((q : ProbabilityMeasure X) : Measure X)) '' (Q : Set (ProbSpace X)))) ''
    (P : Set (ProbSpace X)))

/-- Definitional equation for `ambiguityEnclosedGap`. -/
theorem ambiguityEnclosedGap_def (P Q : AmbiguitySet X) (φ : Lip1 X) :
    ambiguityEnclosedGap P Q φ =
      sSup ((fun p : ProbSpace X ↦
        sInf ((fun q : ProbSpace X ↦
          ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) -
          ∫ x, φ.1 x ∂((q : ProbabilityMeasure X) : Measure X)) '' (Q : Set (ProbSpace X)))) ''
        (P : Set (ProbSpace X))) := rfl

/-- Exact identity
`ambiguityEnclosedGap P Q φ = ambiguitySupport P φ - ambiguitySupport Q φ`. -/
theorem ambiguityEnclosedGap_eq_sub (P Q : AmbiguitySet X) (φ : Lip1 X) :
    ambiguityEnclosedGap P Q φ = ambiguitySupport P φ - ambiguitySupport Q φ := by
  have hinner : ∀ p : ProbSpace X,
      sInf ((fun q : ProbSpace X ↦
        ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) -
        ∫ x, φ.1 x ∂((q : ProbabilityMeasure X) : Measure X)) '' (Q : Set (ProbSpace X))) =
      ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) - ambiguitySupport Q φ := fun p ↦ by
    refine le_antisymm ?_ (le_csInf (Q.nonempty.image _)
      (by rintro _ ⟨q, hq, rfl⟩; linarith [integral_le_ambiguitySupport hq φ]))
    obtain ⟨q, hq, hqeq⟩ := exists_mem_ambiguitySupport_eq Q φ
    exact hqeq ▸ csInf_le ⟨∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) -
        ambiguitySupport Q φ,
      by rintro _ ⟨q', hq', rfl⟩; linarith [integral_le_ambiguitySupport hq' φ]⟩ ⟨q, hq, rfl⟩
  rw [ambiguityEnclosedGap_def]
  have himg : ((fun p : ProbSpace X ↦
      sInf ((fun q : ProbSpace X ↦
        ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) -
        ∫ x, φ.1 x ∂((q : ProbabilityMeasure X) : Measure X)) '' (Q : Set (ProbSpace X)))) ''
      (P : Set (ProbSpace X))) =
      ((fun p : ProbSpace X ↦
        ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) - ambiguitySupport Q φ) ''
      (P : Set (ProbSpace X))) := by ext r; simp [hinner]
  rw [himg]
  obtain ⟨p₀, hp₀, hp₀eq⟩ := exists_mem_ambiguitySupport_eq P φ
  refine le_antisymm (csSup_le (P.nonempty.image _)
    (by rintro _ ⟨p, hp, rfl⟩; linarith [integral_le_ambiguitySupport hp φ])) ?_
  have hPbdd : BddAbove ((fun p : ProbSpace X ↦
      ∫ x, φ.1 x ∂((p : ProbabilityMeasure X) : Measure X) - ambiguitySupport Q φ) ''
      (P : Set (ProbSpace X))) :=
    ⟨ambiguitySupport P φ - ambiguitySupport Q φ,
      by rintro _ ⟨p, hp, rfl⟩; linarith [integral_le_ambiguitySupport hp φ]⟩
  exact hp₀eq ▸ le_csSup hPbdd ⟨p₀, hp₀, rfl⟩

/-- The enclosure gap `φ ↦ ambiguityEnclosedGap P Q φ` is bounded above by `dist P Q`. -/
theorem bddAbove_ambiguityEnclosedGap (P Q : AmbiguitySet X) :
    BddAbove (Set.range (ambiguityEnclosedGap P Q)) :=
  ⟨dist P Q, fun _ ⟨φ, hφ⟩ ↦
    hφ ▸ (ambiguityEnclosedGap_eq_sub P Q φ).symm ▸
      (le_abs_self _).trans (abs_ambiguitySupport_sub_le P Q φ)⟩

/-- The ambiguity enclosure preorder $P \preceq Q$ on `AmbiguitySet X`. -/
@[expose] def AmbiguityEnclosed (P Q : AmbiguitySet X) : Prop :=
  ⨆ φ : Lip1 X, ambiguityEnclosedGap P Q φ ≤ 0

/-- Definitional equation for `AmbiguityEnclosed`. -/
theorem ambiguityEnclosed_def (P Q : AmbiguitySet X) :
    AmbiguityEnclosed P Q ↔ ⨆ φ : Lip1 X, ambiguityEnclosedGap P Q φ ≤ 0 := Iff.rfl

/-- `P ⪯ Q` iff the supremum enclosure gap vanishes. -/
theorem ambiguityEnclosed_iff_iSup_eq_zero (P Q : AmbiguitySet X) :
    AmbiguityEnclosed P Q ↔ ⨆ φ : Lip1 X, ambiguityEnclosedGap P Q φ = 0 := by
  have h0 : 0 ≤ ⨆ φ : Lip1 X, ambiguityEnclosedGap P Q φ := by
    obtain ⟨p, _, hpeq⟩ := exists_mem_ambiguitySupport_eq P (Lip1.zero X)
    obtain ⟨q, _, hqeq⟩ := exists_mem_ambiguitySupport_eq Q (Lip1.zero X)
    have hp0 : ambiguitySupport P (Lip1.zero X) = 0 := by rw [← hpeq]; simp [Lip1.zero]
    have hq0 : ambiguitySupport Q (Lip1.zero X) = 0 := by rw [← hqeq]; simp [Lip1.zero]
    have hzero : ambiguityEnclosedGap P Q (Lip1.zero X) = 0 := by
      rw [ambiguityEnclosedGap_eq_sub, hp0, hq0, sub_self]
    exact hzero ▸ le_ciSup (bddAbove_ambiguityEnclosedGap P Q) (Lip1.zero X)
  exact ⟨fun h ↦ le_antisymm h h0, fun h ↦ h.le⟩

/-- Support-function characterization of enclosure:
$P \preceq Q \iff \forall \varphi \in \mathcal{L}_1(X, \mathbb{R}),\;
d_P(\varphi) \le d_Q(\varphi)$. -/
theorem ambiguityEnclosed_iff_forall_lip1 (P Q : AmbiguitySet X) :
    AmbiguityEnclosed P Q ↔ ∀ φ : Lip1 X, ambiguitySupport P φ ≤ ambiguitySupport Q φ := by
  have : Nonempty (Lip1 X) := nonempty_lip1 X
  rw [ambiguityEnclosed_def]
  refine ⟨fun h φ ↦ ?_, fun h ↦ ciSup_le fun φ ↦ ?_⟩
  · have hgap := (le_ciSup (bddAbove_ambiguityEnclosedGap P Q) φ).trans h
    rw [ambiguityEnclosedGap_eq_sub] at hgap; linarith
  · rw [ambiguityEnclosedGap_eq_sub]; linarith [h φ]

/-- Characterization of enclosure over all `K`-Lipschitz test functions `f : X → ℝ`. -/
theorem ambiguityEnclosed_iff_forall_lipschitz (P Q : AmbiguitySet X) :
    AmbiguityEnclosed P Q ↔
      ∀ (K : ℝ≥0) (f : X → ℝ), LipschitzWith K f →
        sSup ((fun p : ProbSpace X ↦
          ∫ x, f x ∂((p : ProbabilityMeasure X) : Measure X)) '' (P : Set (ProbSpace X))) ≤
        sSup ((fun q : ProbSpace X ↦
          ∫ x, f x ∂((q : ProbabilityMeasure X) : Measure X)) '' (Q : Set (ProbSpace X))) := by
  rw [ambiguityEnclosed_iff_forall_lip1]
  refine ⟨fun h K f hf ↦ ?_, fun h φ ↦ h 1 φ.1 φ.2⟩
  rcases eq_or_ne K 0 with rfl | hK_ne
  · obtain ⟨p₀, hp₀⟩ := P.nonempty; obtain ⟨q₀, hq₀⟩ := Q.nonempty
    obtain ⟨x₀⟩ := nonempty_of_probSpace p₀
    have hc : ∀ x, f x = f x₀ := fun x ↦ dist_le_zero.1 (by simpa using hf.dist_le_mul x x₀)
    have hint : ∀ r : ProbSpace X,
        ∫ x, f x ∂((r : ProbabilityMeasure X) : Measure X) = f x₀ := fun r ↦ by
      simp [hc, integral_const]
    have hP : sSup ((fun p : ProbSpace X ↦
        ∫ x, f x ∂((p : ProbabilityMeasure X) : Measure X)) '' (P : Set (ProbSpace X))) = f x₀ :=
      csSup_eq_of_forall_le_of_forall_lt_exists_gt (P.nonempty.image _)
        (by rintro _ ⟨p, _, rfl⟩; exact (hint p).le) fun w hw ↦ ⟨f x₀, ⟨p₀, hp₀, hint p₀⟩, hw⟩
    have hQ : sSup ((fun q : ProbSpace X ↦
        ∫ x, f x ∂((q : ProbabilityMeasure X) : Measure X)) '' (Q : Set (ProbSpace X))) = f x₀ :=
      csSup_eq_of_forall_le_of_forall_lt_exists_gt (Q.nonempty.image _)
        (by rintro _ ⟨q, _, rfl⟩; exact (hint q).le) fun w hw ↦ ⟨f x₀, ⟨q₀, hq₀, hint q₀⟩, hw⟩
    rw [hP, hQ]
  · have hK : (0 : ℝ) < K := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK_ne)
    let g : X → ℝ := fun x ↦ (K : ℝ)⁻¹ * f x
    have hg : LipschitzWith 1 g := lipschitzWith_inv_mul hK hf
    obtain ⟨q₀, hq₀, hq₀eq⟩ := exists_mem_ambiguitySupport_eq Q ⟨g, hg⟩
    have hP_le : ∀ p ∈ (P : Set (ProbSpace X)),
        ∫ x, f x ∂((p : ProbabilityMeasure X) : Measure X) ≤
          (K : ℝ) * ambiguitySupport Q ⟨g, hg⟩ := fun p hp ↦ by
      have hp_le := (integral_le_ambiguitySupport hp ⟨g, hg⟩).trans (h ⟨g, hg⟩)
      simp only [g, integral_const_mul] at hp_le
      have hmul := mul_le_mul_of_nonneg_left hp_le hK.le
      rwa [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at hmul
    have hQbdd : BddAbove ((fun q : ProbSpace X ↦
        ∫ x, f x ∂((q : ProbabilityMeasure X) : Measure X)) '' (Q : Set (ProbSpace X))) :=
      (Q.isCompact.image (continuous_integral_probSpace hf.continuous)).bddAbove
    have hQ_ge : (K : ℝ) * ambiguitySupport Q ⟨g, hg⟩ ≤
        sSup ((fun q : ProbSpace X ↦
          ∫ x, f x ∂((q : ProbabilityMeasure X) : Measure X)) '' (Q : Set (ProbSpace X))) := by
      have hmul : (K : ℝ) * ambiguitySupport Q ⟨g, hg⟩ =
          ∫ x, f x ∂((q₀ : ProbabilityMeasure X) : Measure X) := by
        rw [← hq₀eq]; simp [g, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hK.ne']
      exact hmul ▸ le_csSup hQbdd ⟨q₀, hq₀, rfl⟩
    exact (csSup_le (P.nonempty.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hP_le p hp)).trans hQ_ge

/-- Mutual ambiguity equivalence $P \simeq Q$. -/
@[expose] def AmbiguityEquiv (P Q : AmbiguitySet X) : Prop :=
  AmbiguityEnclosed P Q ∧ AmbiguityEnclosed Q P

/-- Definitional equation for `AmbiguityEquiv`. -/
theorem ambiguityEquiv_def (P Q : AmbiguitySet X) :
    AmbiguityEquiv P Q ↔ AmbiguityEnclosed P Q ∧ AmbiguityEnclosed Q P := Iff.rfl

/-- Support-function characterization of ambiguity equivalence: $P \simeq Q \iff d_P = d_Q$. -/
theorem ambiguityEquiv_iff_ambiguitySupport_eq (P Q : AmbiguitySet X) :
    AmbiguityEquiv P Q ↔ ambiguitySupport P = ambiguitySupport Q := by
  rw [ambiguityEquiv_def, ambiguityEnclosed_iff_forall_lip1, ambiguityEnclosed_iff_forall_lip1,
    funext_iff]
  exact ⟨fun ⟨h1, h2⟩ φ ↦ le_antisymm (h1 φ) (h2 φ), fun h ↦ ⟨fun φ ↦ (h φ).le, fun φ ↦ (h φ).ge⟩⟩

/-- Set inclusion implies ambiguity enclosure: $P \subseteq Q \implies P \preceq Q$. -/
theorem ambiguityEnclosed_of_subset {P Q : AmbiguitySet X}
    (hPQ : (P : Set (ProbSpace X)) ⊆ (Q : Set (ProbSpace X))) :
    AmbiguityEnclosed P Q := by
  rw [ambiguityEnclosed_iff_forall_lip1]
  exact fun φ ↦ (ambiguitySupport_le_iff P φ _).2 fun p hp ↦
    integral_le_ambiguitySupport (hPQ hp) φ

/-- Membership implies singleton enclosure: $p \in P \implies \{p\} \preceq P$. -/
theorem ambiguityEnclosed_singleton_of_mem {p : ProbSpace X} {P : AmbiguitySet X}
    (hp : p ∈ (P : Set (ProbSpace X))) : AmbiguityEnclosed (singletonAmbiguity p) P :=
  ambiguityEnclosed_of_subset (Set.singleton_subset_iff.2 hp)

/-- Monotonicity of `weightedMinkowski` with respect to `AmbiguityEnclosed`. -/
theorem AmbiguityEnclosed.weightedMinkowski (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {P₁ P₂ Q₁ Q₂ : AmbiguitySet X} (hP : AmbiguityEnclosed P₁ P₂) (hQ : AmbiguityEnclosed Q₁ Q₂) :
    AmbiguityEnclosed (weightedMinkowski θ hθ0 hθ1 P₁ Q₁)
      (weightedMinkowski θ hθ0 hθ1 P₂ Q₂) := by
  rw [ambiguityEnclosed_iff_forall_lip1] at hP hQ ⊢
  intro φ; simp only [ambiguitySupport_weightedMinkowski]
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
  gcongr <;> [exact hP φ; exact hQ φ]

/-- Reflexivity of `AmbiguityEnclosed`: $P \preceq P$. -/
theorem ambiguityEnclosed_refl (P : AmbiguitySet X) : AmbiguityEnclosed P P := by
  rw [ambiguityEnclosed_iff_forall_lip1]; exact fun _ ↦ le_rfl

/-- Antisymmetry of `AmbiguityEnclosed` up to `AmbiguityEquiv`:
$P \preceq Q \land Q \preceq P \implies P \simeq Q$. -/
theorem ambiguityEquiv_of_ambiguityEnclosed_antisymm {P Q : AmbiguitySet X}
    (hPQ : AmbiguityEnclosed P Q) (hQP : AmbiguityEnclosed Q P) : AmbiguityEquiv P Q := ⟨hPQ, hQP⟩

/-- Transitivity of `AmbiguityEnclosed`: $P \preceq Q \land Q \preceq T \implies P \preceq T$. -/
theorem AmbiguityEnclosed.trans {P Q T : AmbiguitySet X}
    (hPQ : AmbiguityEnclosed P Q) (hQT : AmbiguityEnclosed Q T) : AmbiguityEnclosed P T := by
  rw [ambiguityEnclosed_iff_forall_lip1] at hPQ hQT ⊢
  exact fun φ ↦ (hPQ φ).trans (hQT φ)

/-- `AmbiguityEquiv` is an equivalence relation on `AmbiguitySet X`. -/
theorem equivalence_ambiguityEquiv : Equivalence (AmbiguityEquiv (X := X)) where
  refl P := ⟨ambiguityEnclosed_refl P, ambiguityEnclosed_refl P⟩
  symm h := ⟨h.2, h.1⟩
  trans h1 h2 := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- Closedness of the enclosure graph $\mathcal{S} = \{(P, Q) \mid P \preceq Q\}$ in
`AmbiguitySet X × AmbiguitySet X`. -/
theorem isClosed_enclosureSet :
    IsClosed {pq : AmbiguitySet X × AmbiguitySet X | AmbiguityEnclosed pq.1 pq.2} := by
  have heq : {pq : AmbiguitySet X × AmbiguitySet X | AmbiguityEnclosed pq.1 pq.2} =
      ⋂ φ : Lip1 X, {pq : AmbiguitySet X × AmbiguitySet X |
        ambiguitySupport pq.1 φ ≤ ambiguitySupport pq.2 φ} := by
    ext ⟨P, Q⟩; simp [ambiguityEnclosed_iff_forall_lip1]
  rw [heq]
  exact isClosed_iInter fun φ ↦ isClosed_le
    ((continuous_ambiguitySupport φ).comp continuous_fst)
    ((continuous_ambiguitySupport φ).comp continuous_snd)

/-- Compactness of the enclosure graph $\mathcal{S} = \{(P, Q) \mid P \preceq Q\}$. -/
theorem isCompact_enclosureSet :
    IsCompact {pq : AmbiguitySet X × AmbiguitySet X | AmbiguityEnclosed pq.1 pq.2} :=
  isClosed_enclosureSet.isCompact

/-- Bundled `NonemptyCompacts` form of the enclosure graph $\mathcal{S}$ when `[Nonempty X]`. -/
def enclosureSetNonemptyCompacts [Nonempty X] :
    TopologicalSpace.NonemptyCompacts (AmbiguitySet X × AmbiguitySet X) where
  carrier := {pq : AmbiguitySet X × AmbiguitySet X | AmbiguityEnclosed pq.1 pq.2}
  isCompact' := isCompact_enclosureSet
  nonempty' := by
    obtain ⟨P⟩ := nonempty_ambiguitySet (X := X)
    exact ⟨(P, P), ambiguityEnclosed_refl P⟩

end SupportAndEnclosure

section QuotientOrder

/-- `Setoid` on `AmbiguitySet X` induced by `AmbiguityEquiv`. -/
@[expose] def ambiguitySetoid (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] : Setoid (AmbiguitySet X) where
  r := AmbiguityEquiv
  iseqv := equivalence_ambiguityEquiv

/-- Partial order on the quotient `Quotient (ambiguitySetoid X)` induced by `AmbiguityEnclosed`. -/
scoped instance instPartialOrderQuotientAmbiguity {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] : PartialOrder (Quotient (ambiguitySetoid X)) where
  le := Quotient.lift₂ AmbiguityEnclosed fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
  le_refl := Quotient.ind ambiguityEnclosed_refl
  le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩

end QuotientOrder

/-! ### Non-inclusion witness on $X = [0, 1]$ -/

section IntervalExample

/-- Compact interval domain $[0, 1] \subseteq \mathbb{R}$. -/
abbrev UnitIntervalDomain := Set.Icc (0 : ℝ) 1

/-- Left endpoint $0 \in [0, 1]$. -/
@[expose] def unitZero : UnitIntervalDomain := ⟨0, le_rfl, zero_le_one⟩

/-- Right endpoint $1 \in [0, 1]$. -/
@[expose] def unitOne : UnitIntervalDomain := ⟨1, zero_le_one, le_rfl⟩

theorem unitZero_ne_unitOne : unitZero ≠ unitOne := by
  intro h; have := congrArg Subtype.val h; norm_num [unitZero, unitOne] at this

/-- Midpoint law $0.5 \delta_0 + 0.5 \delta_1$ on $[0, 1]$. -/
@[expose] def unitHalfComb : ProbSpace UnitIntervalDomain :=
  convexCombProb (1 / 2) (by norm_num) (by norm_num) (diracProb unitZero) (diracProb unitOne)

/-- Two-point ambiguity set $P = \{\delta_0, \delta_1\}$ on $X = [0, 1]$. -/
@[expose] def exampleP : AmbiguitySet UnitIntervalDomain :=
  ({diracProb unitZero} : AmbiguitySet UnitIntervalDomain) ⊔ {diracProb unitOne}

/-- Augmented ambiguity set $Q = \{\delta_0, \delta_1, 0.5\delta_0 + 0.5\delta_1\}$ on
$X = [0, 1]$. -/
@[expose] def exampleQ : AmbiguitySet UnitIntervalDomain := exampleP ⊔ {unitHalfComb}

private theorem mem_exampleP_iff (p : ProbSpace UnitIntervalDomain) :
    p ∈ (exampleP : Set (ProbSpace UnitIntervalDomain)) ↔
      p = diracProb unitZero ∨ p = diracProb unitOne := by
  simp [exampleP, or_comm]

private theorem mem_exampleQ_iff (q : ProbSpace UnitIntervalDomain) :
    q ∈ (exampleQ : Set (ProbSpace UnitIntervalDomain)) ↔
      q = diracProb unitZero ∨ q = diracProb unitOne ∨ q = unitHalfComb := by
  simp only [exampleQ, exampleP, TopologicalSpace.NonemptyCompacts.coe_sup,
    TopologicalSpace.NonemptyCompacts.coe_singleton, Set.mem_union, Set.mem_singleton_iff]
  tauto

private theorem integral_unitHalfComb (φ : UnitIntervalDomain → ℝ) :
    ∫ x, φ x ∂((unitHalfComb : ProbabilityMeasure UnitIntervalDomain) :
      Measure UnitIntervalDomain) = (1 / 2 : ℝ) * φ unitZero + (1 / 2 : ℝ) * φ unitOne := by
  have hi0 : Integrable φ ((diracProb unitZero : ProbabilityMeasure UnitIntervalDomain) :
      Measure UnitIntervalDomain) := by rw [toMeasure_diracProb]; exact integrable_dirac (by simp)
  have hi1 : Integrable φ ((diracProb unitOne : ProbabilityMeasure UnitIntervalDomain) :
      Measure UnitIntervalDomain) := by rw [toMeasure_diracProb]; exact integrable_dirac (by simp)
  have h := integral_convexCombProb (1 / 2) (by norm_num) (by norm_num)
    (diracProb unitZero) (diracProb unitOne) hi0 hi1
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12] at h
  simpa [unitHalfComb] using h

/-- Maximum expectation over `exampleP` equals `max (φ.1 0) (φ.1 1)`. -/
theorem exampleP_ambiguitySupport (φ : Lip1 UnitIntervalDomain) :
    ambiguitySupport exampleP φ = max (φ.1 unitZero) (φ.1 unitOne) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [ambiguitySupport_le_iff]
    intro p hp
    rw [mem_exampleP_iff] at hp
    rcases hp with rfl | rfl <;> simp
  · simpa using integral_le_ambiguitySupport ((mem_exampleP_iff _).2 (Or.inl rfl)) φ
  · simpa using integral_le_ambiguitySupport ((mem_exampleP_iff _).2 (Or.inr rfl)) φ

/-- Maximum expectation over `exampleQ` equals `max (φ.1 0) (φ.1 1)`. -/
theorem exampleQ_ambiguitySupport (φ : Lip1 UnitIntervalDomain) :
    ambiguitySupport exampleQ φ = max (φ.1 unitZero) (φ.1 unitOne) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [ambiguitySupport_le_iff]
    intro q hq
    rw [mem_exampleQ_iff] at hq
    rcases hq with rfl | rfl | rfl
    · simp
    · simp
    · rw [integral_unitHalfComb]
      have h0 : φ.1 unitZero ≤ max (φ.1 unitZero) (φ.1 unitOne) := le_max_left _ _
      have h1 : φ.1 unitOne ≤ max (φ.1 unitZero) (φ.1 unitOne) := le_max_right _ _
      linarith
  · simpa using integral_le_ambiguitySupport ((mem_exampleQ_iff _).2 (Or.inl rfl)) φ
  · simpa using integral_le_ambiguitySupport ((mem_exampleQ_iff _).2 (Or.inr (Or.inl rfl))) φ

/-- Minimum expectation over `exampleP` equals `min (φ 0) (φ 1)`. -/
theorem exampleP_sInf_integral (φ : UnitIntervalDomain → ℝ) :
    sInf ((fun p : ProbSpace UnitIntervalDomain ↦
      ∫ x, φ x ∂((p : ProbabilityMeasure UnitIntervalDomain) :
        Measure UnitIntervalDomain)) '' (exampleP : Set (ProbSpace UnitIntervalDomain))) =
      min (φ unitZero) (φ unitOne) := by
  have himg : ((fun p : ProbSpace UnitIntervalDomain ↦
      ∫ x, φ x ∂((p : ProbabilityMeasure UnitIntervalDomain) :
        Measure UnitIntervalDomain)) '' (exampleP : Set (ProbSpace UnitIntervalDomain))) =
      {φ unitZero, φ unitOne} := by
    ext r
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ?_⟩
    · rintro ⟨p, hp, rfl⟩
      change p ∈ (exampleP : Set (ProbSpace UnitIntervalDomain)) at hp
      rw [mem_exampleP_iff] at hp; rcases hp with rfl | rfl <;> simp
    · rcases hr with rfl | rfl
      · exact ⟨diracProb unitZero, (mem_exampleP_iff _).2 (Or.inl rfl), by simp⟩
      · exact ⟨diracProb unitOne, (mem_exampleP_iff _).2 (Or.inr rfl), by simp⟩
  rw [himg, csInf_pair]

/-- Minimum expectation over `exampleQ` equals `min (φ 0) (φ 1)`. -/
theorem exampleQ_sInf_integral (φ : UnitIntervalDomain → ℝ) :
    sInf ((fun q : ProbSpace UnitIntervalDomain ↦
      ∫ x, φ x ∂((q : ProbabilityMeasure UnitIntervalDomain) :
        Measure UnitIntervalDomain)) '' (exampleQ : Set (ProbSpace UnitIntervalDomain))) =
      min (φ unitZero) (φ unitOne) := by
  have hne : ((fun q : ProbSpace UnitIntervalDomain ↦
      ∫ x, φ x ∂((q : ProbabilityMeasure UnitIntervalDomain) :
        Measure UnitIntervalDomain)) '' (exampleQ : Set (ProbSpace UnitIntervalDomain))).Nonempty :=
    exampleQ.nonempty.image _
  have hlb : min (φ unitZero) (φ unitOne) ∈ lowerBounds ((fun q : ProbSpace UnitIntervalDomain ↦
      ∫ x, φ x ∂((q : ProbabilityMeasure UnitIntervalDomain) :
        Measure UnitIntervalDomain)) '' (exampleQ : Set (ProbSpace UnitIntervalDomain))) := by
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_exampleQ_iff] at hq
    rcases hq with rfl | rfl | rfl
    · simp
    · simp
    · dsimp only; rw [integral_unitHalfComb]
      have h0 : min (φ unitZero) (φ unitOne) ≤ φ unitZero := min_le_left _ _
      have h1 : min (φ unitZero) (φ unitOne) ≤ φ unitOne := min_le_right _ _
      linarith
  refine le_antisymm ?_ (le_csInf hne hlb)
  rw [le_min_iff]
  exact ⟨csInf_le ⟨_, hlb⟩ ⟨diracProb unitZero, (mem_exampleQ_iff _).2 (Or.inl rfl), by simp⟩,
    csInf_le ⟨_, hlb⟩ ⟨diracProb unitOne, (mem_exampleQ_iff _).2 (Or.inr (Or.inl rfl)), by simp⟩⟩

/-- Ambiguity equivalence $Q \simeq P$ for the interval ambiguity sets. -/
theorem exampleQ_ambiguityEquiv_exampleP : AmbiguityEquiv exampleQ exampleP := by
  rw [ambiguityEquiv_iff_ambiguitySupport_eq]; ext φ
  rw [exampleQ_ambiguitySupport, exampleP_ambiguitySupport]

/-- Ambiguity enclosure $Q \preceq P$ for the interval ambiguity sets. -/
theorem exampleQ_ambiguityEnclosed_exampleP : AmbiguityEnclosed exampleQ exampleP :=
  exampleQ_ambiguityEquiv_exampleP.1

/-- Non-inclusion $Q \nsubseteq P$: enclosure $\preceq$ differs strictly from set inclusion. -/
theorem not_exampleQ_subset_exampleP :
    ¬ ((exampleQ : Set (ProbSpace UnitIntervalDomain)) ⊆
      (exampleP : Set (ProbSpace UnitIntervalDomain))) := by
  intro hsub
  have hmem : unitHalfComb ∈ (exampleP : Set (ProbSpace UnitIntervalDomain)) :=
    hsub ((mem_exampleQ_iff unitHalfComb).2 (Or.inr (Or.inr rfl)))
  rw [mem_exampleP_iff] at hmem
  rcases hmem with h0 | h1
  · have hm := congrArg (fun p : ProbSpace UnitIntervalDomain ↦
      ((p : ProbabilityMeasure UnitIntervalDomain) : Measure UnitIntervalDomain) {unitZero}) h0
    simp [unitHalfComb, toMeasure_diracProb, unitZero_ne_unitOne] at hm
  · have hm := congrArg (fun p : ProbSpace UnitIntervalDomain ↦
      ((p : ProbabilityMeasure UnitIntervalDomain) : Measure UnitIntervalDomain) {unitZero}) h1
    simp [unitHalfComb, toMeasure_diracProb, unitZero_ne_unitOne] at hm

end IntervalExample

end Papers.arxiv_2206_09085

end

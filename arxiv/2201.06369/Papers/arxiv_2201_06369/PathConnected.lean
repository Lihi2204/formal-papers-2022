module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryant Rosado Silva, Rodney Josué Biezuner,
   "Path-Connectedness of the Hyperspace of Compact Subsets of $\mathbb{R}^n$",
   arXiv:2201.06369v1, https://arxiv.org/abs/2201.06369v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06369.Rectangles
public import Mathlib.Topology.Connected.PathConnected

/-!
# Path-Connectedness of the Hyperspace of Compact Subsets of $\mathbb{R}^n$

Lean 4 formalization of Lemmas 2.3.3–2.3.4 and the main theorem of Bryant Rosado Silva and
Rodney Josué Biezuner, *Path-Connectedness of the Hyperspace of Compact Subsets of $\mathbb{R}^n$*
(`arXiv:2201.06369v1`), under standard Lean axioms. This module constructs the affine expansion
path from a singleton `{a}` to a rectangle `rect m M`, the compact union expansion path from any
nonempty compact subset `A` to a containing rectangle, the explicit three-piece path concatenation,
and `PathConnectedSpace (NonemptyCompacts (EuclideanSpace ℝ (Fin n)))`.

## Main declarations

- `Papers.arxiv_2201_06369.growPointFun`, `Papers.arxiv_2201_06369.growPointPath`: the
  affine point-to-rectangle map $t \mapsto \mathrm{rect}\,((m - a) t + a)\,((M - a) t + a)$ from
  `unitInterval` into `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`, with `growPointFun_def`,
  `mem_growPointFun_iff`, `mem_growPointFun_iff_of_le`, `growPointFun_zero`, `growPointFun_one`,
  `self_mem_growPointFun`, `growPointFun_subset_of_le`, `growPointFun_subset_rect`,
  `growPointFun_translate`, `hausdorffMetric_growPointFun_base_le`,
  `hausdorffMetric_growPointFun_eq_of_mem_rect`, `hausdorffMetric_growPointFun_le`,
  `hausdorffMetric_growPointFun_le_sqrt_mul`, `lipschitzWith_growPointFun`,
  `uniformContinuous_growPointFun`, `growPointPath`, and `growPointPath'`.
- `Papers.arxiv_2201_06369.growCompactSet`, `Papers.arxiv_2201_06369.growCompactFun`,
  `Papers.arxiv_2201_06369.growCompactPath`: the union $t \mapsto \bigcup_{a \in A} f_{a,m,M}(t)$
  and its compactness, endpoint, monotonicity, and Lipschitz properties, together with
  `ctr_proof_wn_empty_witness` and `ctr_proof_wn_empty_ball_witness`.
- `Papers.arxiv_2201_06369.threePathConcat`,
  `Papers.arxiv_2201_06369.joined_nonemptyCompacts_euclideanSpace`,
  `Papers.arxiv_2201_06369.instPathConnectedSpace_nonemptyCompacts_euclideanSpace`:
  three-piece path concatenation on `[0, 1/3]`, `(1/3, 2/3]`, `(2/3, 1]` and the main theorem
  that `NonemptyCompacts (EuclideanSpace ℝ (Fin n))` is path-connected for every `n : ℕ`.

## Source correspondence

- `main.tex` Section 2.3 (Proof, lines 662–937):
  - Lemma 2.3.3 (`\label{dtr}`, lines 662–712): `growPointFun`, `growPointFun_subset_of_le`,
    `hausdorffMetric_growPointFun_eq_of_mem_rect`, `hausdorffMetric_growPointFun_le`,
    `hausdorffMetric_growPointFun_le_sqrt_mul`, `lipschitzWith_growPointFun`,
    `uniformContinuous_growPointFun`, `growPointPath`, and `growPointPath'`. Note that the
    source's hypothesis $m \ne M$ is unnecessary and omitted (generalizing Lemma 2.3.3 to
    arbitrary, possibly degenerate, rectangles).
  - Lemma 2.3.4 (`\label{ctr}`, lines 716–908): `growCompactSet`, `growCompactSet_eq_image`,
    `isCompact_growCompactSet`, `growCompactFun`, `hausdorffMetric_growPointFun_base_le`,
    `hausdorffMetric_growCompactFun_le_of_subset`, `hausdorffMetric_growCompactFun_le_sqrt_mul`,
    `hausdorffMetric_growCompactFun_le`, `lipschitzWith_growCompactFun`,
    `uniformContinuous_growCompactFun`, `growCompactPath`, `growCompactPath'`, and the
    witnesses `ctr_proof_wn_empty_witness`, `ctr_proof_wn_empty_ball_witness`. Note that $m \ne M$
    is likewise unnecessary and omitted.
  - Theorem 2.3.5 (lines 911–937): `threePathConcat`,
    `joined_nonemptyCompacts_euclideanSpace`, and
    `instPathConnectedSpace_nonemptyCompacts_euclideanSpace` (scoped to
    `Papers.arxiv_2201_06369`).

## Formalization notes

- In Step 1 of the proof of Lemma 2.3.4 (`\label{ctr}`, `main.tex` lines 840–885), after
  choosing $N$ so that $d(a_n, a) < \varepsilon = \delta / (2(1 - t))$ for $n \ge N$, the proof
  defines $w_n = \prod_{i=1}^n [q_n^i, r_n^i]$ with
  $q_n^i = \max\{(m^i - a_n^i)t + a_n^i, (m^i - a^i)t + a^i\}$ and
  $r_n^i = \min\{(M^i - a_n^i)t + a_n^i, (M^i - a^i)t + a^i\}$, and claims
  $w_n \subset f_a(t) \cap f_{a_n}(t)$ and $h(f_a(t), f_{a_n}(t)) \le h(w_n, W_n)$.
  When $f_a(t)$ and $f_{a_n}(t)$ are disjoint (which can occur even with $m \ne M$, $t \in (0, 1)$,
  $a, a_n \in A \subseteq \mathrm{rect}\,m\,M$, and $d(a, a_n) < \delta / (2(1 - t))$), there is a
  coordinate $i$ with $q_n^i > r_n^i$, so $\prod_{i=1}^n [q_n^i, r_n^i] = \emptyset$, and even if
  $w_n$ is read as the unordered rectangle spanned by $q_n$ and $r_n$, the inclusion
  $w_n \subseteq f_a(t) \cap f_{a_n}(t)$ and the bound $h(f_a(t), f_{a_n}(t)) \le h(w_n, W_n)$
  both fail (witnessed by `ctr_proof_wn_empty_witness` and `ctr_proof_wn_empty_ball_witness`).
  The target estimate $h(f_a(t), f_{a'}(t)) \le (1 - t) d(a, a')$ and Lemma 2.3.4 itself remain
  true; here the estimate is proved directly by translation
  (`hausdorffMetric_growPointFun_base_le`).
- Additionally, in Step 1 (`main.tex` line 800), the proof remarks that $f_A(0)$ is compact
  "since it is a rectangle", whereas $f_A(0) = A$ is compact by assumption on $A$ rather than
  necessarily a rectangle.
-/

@[expose] public section

open Set TopologicalSpace unitInterval
open scoped NNReal

namespace Papers.arxiv_2201_06369

/-! ### Growing a Singleton to a Rectangle -/

section GrowPoint

variable {n : ℕ}

private lemma min_mul_add_right_nonneg (x y c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    min (x * t + c) (y * t + c) = min x y * t + c := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add_left (mul_le_mul_of_nonneg_right h ht) c)]
  · rw [min_eq_right h, min_eq_right (add_le_add_left (mul_le_mul_of_nonneg_right h ht) c)]

private lemma max_mul_add_right_nonneg (x y c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    max (x * t + c) (y * t + c) = max x y * t + c := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (add_le_add_left (mul_le_mul_of_nonneg_right h ht) c)]
  · rw [max_eq_left h, max_eq_left (add_le_add_left (mul_le_mul_of_nonneg_right h ht) c)]

private lemma abs_sub_clamp_le' {a b a' b' x : ℝ} (hx : a ≤ x ∧ x ≤ b) (ha' : a' ≤ b') :
    |x - max a' (min b' x)| ≤ max |a - a'| |b - b'| := by
  rcases le_total x a' with hxa' | ha'x
  · rw [min_eq_right (hxa'.trans ha'), max_eq_left hxa', abs_of_nonpos (sub_nonpos.mpr hxa')]
    have h1 : -(x - a') ≤ a' - a := by linarith [hx.1]
    have h2 : a' - a ≤ |a - a'| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact le_max_of_le_left (h1.trans h2)
  · rcases le_total x b' with hxb' | hb'x
    · rw [min_eq_right hxb', max_eq_right ha'x, sub_self, abs_zero]
      exact le_max_of_le_left (abs_nonneg _)
    · rw [min_eq_left hb'x, max_eq_right ha', abs_of_nonneg (sub_nonneg.mpr hb'x)]
      have hle : x - b' ≤ b - b' := sub_le_sub_right hx.2 b'
      exact le_max_of_le_right (hle.trans (le_abs_self _))

private lemma directedHausdorffDist_rect_le (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin n)) :
    directedHausdorffDist (rect x₁ y₁) (rect x₂ y₂) ≤
      √(∑ i : Fin n,
        (max |min (x₁ i) (y₁ i) - min (x₂ i) (y₂ i)|
          |max (x₁ i) (y₁ i) - max (x₂ i) (y₂ i)|) ^ 2) := by
  rw [directedHausdorffDist_le_iff]
  intro z hz
  rw [mem_rect_iff] at hz
  let w : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ max (min (x₂ i) (y₂ i)) (min (max (x₂ i) (y₂ i)) (z i))
  have hw : w ∈ rect x₂ y₂ := by
    rw [mem_rect_iff]
    intro i
    exact ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
  refine (pointSetDist_le_dist hw).trans ?_
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.dist_eq]
  have hle := abs_sub_clamp_le' (hz i) (min_le_max (a := x₂ i) (b := y₂ i))
  have hnonneg : 0 ≤ max |min (x₁ i) (y₁ i) - min (x₂ i) (y₂ i)|
      |max (x₁ i) (y₁ i) - max (x₂ i) (y₂ i)| := le_max_of_le_left (abs_nonneg _)
  exact (sq_le_sq₀ (abs_nonneg _) hnonneg).mpr hle

private lemma hausdorffMetric_rect_le (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin n)) :
    hausdorffMetric (rect x₁ y₁) (rect x₂ y₂) ≤
      √(∑ i : Fin n,
        (max |min (x₁ i) (y₁ i) - min (x₂ i) (y₂ i)|
          |max (x₁ i) (y₁ i) - max (x₂ i) (y₂ i)|) ^ 2) := by
  rw [hausdorffMetric_def]
  refine max_le (directedHausdorffDist_rect_le x₁ y₁ x₂ y₂) ?_
  refine (directedHausdorffDist_rect_le x₂ y₂ x₁ y₁).trans_eq ?_
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [abs_sub_comm (min (x₂ i) (y₂ i)), abs_sub_comm (max (x₂ i) (y₂ i))]

/-- The affine expansion map from `unitInterval` into `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`
sending `t` to the rectangle spanned by `(m i - a i) * t + a i` and `(M i - a i) * t + a i`. -/
noncomputable def growPointFun (a m M : EuclideanSpace ℝ (Fin n)) (t : I) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  rect (WithLp.toLp 2 fun i ↦ (m i - a i) * (t : ℝ) + a i)
    (WithLp.toLp 2 fun i ↦ (M i - a i) * (t : ℝ) + a i)

/-- Unfolding identity for `growPointFun`. -/
theorem growPointFun_def (a m M : EuclideanSpace ℝ (Fin n)) (t : I) :
    growPointFun a m M t =
      rect (WithLp.toLp 2 fun i ↦ (m i - a i) * (t : ℝ) + a i)
        (WithLp.toLp 2 fun i ↦ (M i - a i) * (t : ℝ) + a i) :=
  rfl

/-- Membership characterization for `growPointFun`. -/
@[simp, grind =]
theorem mem_growPointFun_iff {a m M z : EuclideanSpace ℝ (Fin n)} {t : I} :
    z ∈ growPointFun a m M t ↔
      ∀ i, min ((m i - a i) * (t : ℝ) + a i) ((M i - a i) * (t : ℝ) + a i) ≤ z i ∧
        z i ≤ max ((m i - a i) * (t : ℝ) + a i) ((M i - a i) * (t : ℝ) + a i) :=
  mem_rect_iff

/-- Membership characterization for `growPointFun` in terms of `min (m i) (M i)` and
`max (m i) (M i)`. -/
theorem mem_growPointFun_iff_min_max {a m M z : EuclideanSpace ℝ (Fin n)} {t : I} :
    z ∈ growPointFun a m M t ↔
      ∀ i, (min (m i) (M i) - a i) * (t : ℝ) + a i ≤ z i ∧
        z i ≤ (max (m i) (M i) - a i) * (t : ℝ) + a i := by
  rw [mem_growPointFun_iff]
  refine forall_congr' fun i ↦ ?_
  rw [min_mul_add_right_nonneg _ _ _ t.2.1, max_mul_add_right_nonneg _ _ _ t.2.1,
    min_sub_sub_right, max_sub_sub_right]

/-- Simplified membership characterization for `growPointFun` when `m i ≤ M i` for all `i`. -/
theorem mem_growPointFun_iff_of_le {a m M z : EuclideanSpace ℝ (Fin n)} {t : I}
    (hmM : ∀ i, m i ≤ M i) :
    z ∈ growPointFun a m M t ↔
      ∀ i, (m i - a i) * (t : ℝ) + a i ≤ z i ∧ z i ≤ (M i - a i) * (t : ℝ) + a i := by
  rw [mem_growPointFun_iff_min_max]
  refine forall_congr' fun i ↦ ?_
  rw [min_eq_left (hmM i), max_eq_right (hmM i)]

/-- At `t = 0`, `growPointFun a m M 0` equals the singleton `{a}`. -/
@[simp]
theorem growPointFun_zero (a m M : EuclideanSpace ℝ (Fin n)) :
    growPointFun a m M 0 = ({a} : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) := by
  ext z
  rw [SetLike.mem_coe, mem_growPointFun_iff_min_max, SetLike.mem_coe,
    NonemptyCompacts.mem_singleton]
  have hz : ((0 : I) : ℝ) = 0 := rfl
  simp only [hz, mul_zero, zero_add]
  exact ⟨fun h ↦ by ext i; exact le_antisymm (h i).2 (h i).1,
    fun h i ↦ by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩

/-- At `t = 1`, `growPointFun a m M 1` equals `rect m M`. -/
@[simp]
theorem growPointFun_one (a m M : EuclideanSpace ℝ (Fin n)) :
    growPointFun a m M 1 = rect m M := by
  ext z
  rw [SetLike.mem_coe, mem_growPointFun_iff_min_max, SetLike.mem_coe, mem_rect_iff]
  have ho : ((1 : I) : ℝ) = 1 := rfl
  simp only [ho, mul_one, sub_add_cancel]

/-- If `a ∈ rect m M`, then `a ∈ growPointFun a m M t` for all `t : unitInterval`. -/
theorem self_mem_growPointFun {a m M : EuclideanSpace ℝ (Fin n)} (ha : a ∈ rect m M) (t : I) :
    a ∈ growPointFun a m M t := by
  rw [mem_rect_iff] at ha
  rw [mem_growPointFun_iff_min_max]
  intro i
  obtain ⟨hmin, hmax⟩ := ha i
  constructor
  · nlinarith [t.2.1]
  · nlinarith [t.2.1]

/-- Monotonicity of `growPointFun a m M` in `t` when `a ∈ rect m M`. -/
theorem growPointFun_subset_of_le {a m M : EuclideanSpace ℝ (Fin n)} (ha : a ∈ rect m M)
    {t₁ t₂ : I} (ht : t₁ ≤ t₂) :
    (growPointFun a m M t₁ : Set (EuclideanSpace ℝ (Fin n))) ⊆ growPointFun a m M t₂ := by
  intro z hz
  rw [SetLike.mem_coe, mem_growPointFun_iff_min_max] at hz ⊢
  rw [mem_rect_iff] at ha
  intro i
  obtain ⟨hmin, hmax⟩ := ha i
  obtain ⟨hz1, hz2⟩ := hz i
  have ht' : (t₁ : ℝ) ≤ (t₂ : ℝ) := ht
  constructor
  · nlinarith
  · nlinarith

/-- If `a ∈ rect m M`, then `growPointFun a m M t ⊆ rect m M` for every `t : unitInterval`. -/
theorem growPointFun_subset_rect {a m M : EuclideanSpace ℝ (Fin n)} (ha : a ∈ rect m M) (t : I) :
    (growPointFun a m M t : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect m M := by
  rw [← growPointFun_one a m M]
  exact growPointFun_subset_of_le ha t.2.2

/-- Changing the base point from `a` to `a'` translates `growPointFun a m M t` by
`(1 - (t : ℝ)) • (a' - a)`. -/
theorem growPointFun_translate (a a' m M : EuclideanSpace ℝ (Fin n)) (t : I) :
    growPointFun a' m M t = translate (growPointFun a m M t) ((1 - (t : ℝ)) • (a' - a)) := by
  rw [growPointFun_def, growPointFun_def, rect_translate]
  congr 1
  · ext i
    change (m i - a' i) * (t : ℝ) + a' i =
      ((m i - a i) * (t : ℝ) + a i) + (1 - (t : ℝ)) * (a' i - a i)
    ring
  · ext i
    change (M i - a' i) * (t : ℝ) + a' i =
      ((M i - a i) * (t : ℝ) + a i) + (1 - (t : ℝ)) * (a' i - a i)
    ring

/-- Hausdorff distance between `growPointFun a m M t` and `growPointFun a' m M t` is at most
`(1 - (t : ℝ)) * dist a a'`. -/
theorem hausdorffMetric_growPointFun_base_le (a a' m M : EuclideanSpace ℝ (Fin n)) (t : I) :
    hausdorffMetric (growPointFun a m M t) (growPointFun a' m M t) ≤
      (1 - (t : ℝ)) * dist a a' := by
  have h0 : growPointFun a m M t = translate (growPointFun a m M t) 0 := (translate_zero _).symm
  have h1 := growPointFun_translate a a' m M t
  calc
    hausdorffMetric (growPointFun a m M t) (growPointFun a' m M t)
        = hausdorffMetric (translate (growPointFun a m M t) 0)
            (translate (growPointFun a m M t) ((1 - (t : ℝ)) • (a' - a))) := by
          nth_rw 1 [h0]
          rw [h1]
    _ ≤ dist 0 ((1 - (t : ℝ)) • (a' - a)) := hausdorffMetric_translate_le _ _ _
    _ = (1 - (t : ℝ)) * dist a a' := by
      rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.2),
        ← dist_eq_norm, dist_comm]

private lemma max_abs_min_max_sub (a m M : ℝ) :
    max |min m M - a| |max m M - a| = max |m - a| |M - a| := by
  rcases le_total m M with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, max_comm]

/-- Exact Hausdorff distance formula for `growPointFun a m M` when `a ∈ rect m M`. -/
theorem hausdorffMetric_growPointFun_eq_of_mem_rect {a m M : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ rect m M) (t₁ t₂ : I) :
    hausdorffMetric (growPointFun a m M t₁) (growPointFun a m M t₂) =
      |((t₁ : ℝ) - t₂)| * √(∑ i : Fin n, (max |m i - a i| |M i - a i|) ^ 2) := by
  have h_ordered : ∀ s₁ s₂ : I, s₁ ≤ s₂ →
      hausdorffMetric (growPointFun a m M s₁) (growPointFun a m M s₂) =
        ((s₂ : ℝ) - s₁) * √(∑ i : Fin n, (max |m i - a i| |M i - a i|) ^ 2) := by
    intro s₁ s₂ hs
    have hsub : (growPointFun a m M s₁ : Set (EuclideanSpace ℝ (Fin n))) ⊆
        growPointFun a m M s₂ :=
      growPointFun_subset_of_le ha hs
    rw [growPointFun_def, growPointFun_def] at hsub ⊢
    rw [hausdorffMetric_rect_of_subset hsub]
    have hsum : ∑ i : Fin n,
        (max
          (min ((m i - a i) * (s₁ : ℝ) + a i) ((M i - a i) * (s₁ : ℝ) + a i) -
            min ((m i - a i) * (s₂ : ℝ) + a i) ((M i - a i) * (s₂ : ℝ) + a i))
          (max ((m i - a i) * (s₂ : ℝ) + a i) ((M i - a i) * (s₂ : ℝ) + a i) -
            max ((m i - a i) * (s₁ : ℝ) + a i) ((M i - a i) * (s₁ : ℝ) + a i))) ^ 2 =
        ((s₂ : ℝ) - s₁) ^ 2 * ∑ i : Fin n, (max |m i - a i| |M i - a i|) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [min_mul_add_right_nonneg _ _ _ s₁.2.1, min_mul_add_right_nonneg _ _ _ s₂.2.1,
        max_mul_add_right_nonneg _ _ _ s₁.2.1, max_mul_add_right_nonneg _ _ _ s₂.2.1,
        min_sub_sub_right, max_sub_sub_right]
      have hai := mem_rect_iff.mp ha i
      have hmin_eq : (min (m i) (M i) - a i) * (s₁ : ℝ) + a i -
          ((min (m i) (M i) - a i) * (s₂ : ℝ) + a i) =
          ((s₂ : ℝ) - s₁) * |min (m i) (M i) - a i| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hai.1)]
        ring
      have hmax_eq : (max (m i) (M i) - a i) * (s₂ : ℝ) + a i -
          ((max (m i) (M i) - a i) * (s₁ : ℝ) + a i) =
          ((s₂ : ℝ) - s₁) * |max (m i) (M i) - a i| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hai.2)]
        ring
      have hs' : (s₁ : ℝ) ≤ (s₂ : ℝ) := hs
      rw [hmin_eq, hmax_eq, ← mul_max_of_nonneg _ _ (sub_nonneg.mpr hs'),
        max_abs_min_max_sub, mul_pow]
    have hs' : (s₁ : ℝ) ≤ (s₂ : ℝ) := hs
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hs')]
  rcases le_total t₁ t₂ with h | h
  · have h' : (t₁ : ℝ) ≤ (t₂ : ℝ) := h
    rw [h_ordered t₁ t₂ h, abs_of_nonpos (sub_nonpos.mpr h'), neg_sub]
  · have h' : (t₂ : ℝ) ≤ (t₁ : ℝ) := h
    rw [hausdorffMetric_comm, h_ordered t₂ t₁ h, abs_of_nonneg (sub_nonneg.mpr h')]

/-- Unconditional Hausdorff distance bound for `growPointFun a m M`. -/
theorem hausdorffMetric_growPointFun_le (a m M : EuclideanSpace ℝ (Fin n)) (t₁ t₂ : I) :
    hausdorffMetric (growPointFun a m M t₁) (growPointFun a m M t₂) ≤
      |((t₁ : ℝ) - t₂)| * √(∑ i : Fin n, (max |m i - a i| |M i - a i|) ^ 2) := by
  rw [growPointFun_def, growPointFun_def]
  refine (hausdorffMetric_rect_le _ _ _ _).trans_eq ?_
  have hsum : ∑ i : Fin n,
      (max
        |min ((m i - a i) * (t₁ : ℝ) + a i) ((M i - a i) * (t₁ : ℝ) + a i) -
          min ((m i - a i) * (t₂ : ℝ) + a i) ((M i - a i) * (t₂ : ℝ) + a i)|
        |max ((m i - a i) * (t₁ : ℝ) + a i) ((M i - a i) * (t₁ : ℝ) + a i) -
          max ((m i - a i) * (t₂ : ℝ) + a i) ((M i - a i) * (t₂ : ℝ) + a i)|) ^ 2 =
      |((t₁ : ℝ) - t₂)| ^ 2 * ∑ i : Fin n, (max |m i - a i| |M i - a i|) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [min_mul_add_right_nonneg _ _ _ t₁.2.1, min_mul_add_right_nonneg _ _ _ t₂.2.1,
      max_mul_add_right_nonneg _ _ _ t₁.2.1, max_mul_add_right_nonneg _ _ _ t₂.2.1,
      min_sub_sub_right, max_sub_sub_right]
    have hmin_abs : |(min (m i) (M i) - a i) * (t₁ : ℝ) + a i -
        ((min (m i) (M i) - a i) * (t₂ : ℝ) + a i)| =
        |((t₁ : ℝ) - t₂)| * |min (m i) (M i) - a i| := by
      rw [show (min (m i) (M i) - a i) * (t₁ : ℝ) + a i -
          ((min (m i) (M i) - a i) * (t₂ : ℝ) + a i) =
          ((t₁ : ℝ) - t₂) * (min (m i) (M i) - a i) by ring, abs_mul]
    have hmax_abs : |(max (m i) (M i) - a i) * (t₁ : ℝ) + a i -
        ((max (m i) (M i) - a i) * (t₂ : ℝ) + a i)| =
        |((t₁ : ℝ) - t₂)| * |max (m i) (M i) - a i| := by
      rw [show (max (m i) (M i) - a i) * (t₁ : ℝ) + a i -
          ((max (m i) (M i) - a i) * (t₂ : ℝ) + a i) =
          ((t₁ : ℝ) - t₂) * (max (m i) (M i) - a i) by ring, abs_mul]
    rw [hmin_abs, hmax_abs, ← mul_max_of_nonneg _ _ (abs_nonneg _),
      max_abs_min_max_sub, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

/-- Dimension-and-supremum form of the Hausdorff distance bound for `growPointFun`. -/
theorem hausdorffMetric_growPointFun_le_sqrt_mul (a m M : EuclideanSpace ℝ (Fin n))
    (t₁ t₂ : I) :
    hausdorffMetric (growPointFun a m M t₁) (growPointFun a m M t₂) ≤
      √(n : ℝ) * ((Finset.univ.sup fun i : Fin n ↦ max ‖m i - a i‖₊ ‖M i - a i‖₊ : ℝ≥0) : ℝ) *
        |((t₁ : ℝ) - t₂)| := by
  let S : ℝ≥0 := Finset.univ.sup fun i : Fin n ↦ max ‖m i - a i‖₊ ‖M i - a i‖₊
  have hle_S : ∀ i : Fin n, max |m i - a i| |M i - a i| ≤ (S : ℝ) := by
    intro i
    have h1 : (max ‖m i - a i‖₊ ‖M i - a i‖₊ : ℝ≥0) ≤ S :=
      Finset.le_sup (f := fun i : Fin n ↦ max ‖m i - a i‖₊ ‖M i - a i‖₊) (Finset.mem_univ i)
    exact_mod_cast h1
  have hsqrt : √(∑ i : Fin n, (max |m i - a i| |M i - a i|) ^ 2) ≤ √(n : ℝ) * (S : ℝ) := by
    have hsum : ∑ i : Fin n, (max |m i - a i| |M i - a i|) ^ 2 ≤ (n : ℝ) * (S : ℝ) ^ 2 := by
      calc
        ∑ i : Fin n, (max |m i - a i| |M i - a i|) ^ 2
            ≤ ∑ _i : Fin n, (S : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦
              (sq_le_sq₀ (le_max_of_le_left (abs_nonneg _)) (NNReal.coe_nonneg S)).mpr (hle_S i)
        _ = (n : ℝ) * (S : ℝ) ^ 2 := by simp
    calc
      √(∑ i : Fin n, (max |m i - a i| |M i - a i|) ^ 2)
          ≤ √((n : ℝ) * (S : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = √(n : ℝ) * (S : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (NNReal.coe_nonneg S)]
  calc
    hausdorffMetric (growPointFun a m M t₁) (growPointFun a m M t₂)
        ≤ |((t₁ : ℝ) - t₂)| * √(∑ i : Fin n, (max |m i - a i| |M i - a i|) ^ 2) :=
          hausdorffMetric_growPointFun_le a m M t₁ t₂
    _ ≤ |((t₁ : ℝ) - t₂)| * (√(n : ℝ) * (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt (abs_nonneg _)
    _ = √(n : ℝ) * (S : ℝ) * |((t₁ : ℝ) - t₂)| := by ring

/-- The map `growPointFun a m M` is Lipschitz continuous on `unitInterval`. -/
theorem lipschitzWith_growPointFun (a m M : EuclideanSpace ℝ (Fin n)) :
    LipschitzWith ⟨√(∑ i : Fin n, (max |m i - a i| |M i - a i|) ^ 2), Real.sqrt_nonneg _⟩
      (growPointFun a m M) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [← hausdorffMetric_eq_dist, Subtype.dist_eq, Real.dist_eq, mul_comm]
  exact hausdorffMetric_growPointFun_le a m M t₁ t₂

/-- Lipschitz continuity of `growPointFun a m M` derived directly when `a ∈ rect m M`. -/
theorem lipschitzWith_growPointFun_of_mem_rect {a m M : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ rect m M) :
    LipschitzWith ⟨√(∑ i : Fin n, (max |m i - a i| |M i - a i|) ^ 2), Real.sqrt_nonneg _⟩
      (growPointFun a m M) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [← hausdorffMetric_eq_dist, Subtype.dist_eq, Real.dist_eq, mul_comm]
  exact (hausdorffMetric_growPointFun_eq_of_mem_rect ha t₁ t₂).le

/-- The map `growPointFun a m M` is uniformly continuous on `unitInterval`. -/
theorem uniformContinuous_growPointFun (a m M : EuclideanSpace ℝ (Fin n)) :
    UniformContinuous (growPointFun a m M) :=
  (lipschitzWith_growPointFun a m M).uniformContinuous

/-- Continuous path in `NonemptyCompacts (EuclideanSpace ℝ (Fin n))` from `{a}` to `rect m M`
for a point `a ∈ rect m M`. -/
noncomputable def growPointPath {a m M : EuclideanSpace ℝ (Fin n)} (ha : a ∈ rect m M) :
    Path ({a} : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) (rect m M) where
  toFun := growPointFun a m M
  continuous_toFun := (lipschitzWith_growPointFun_of_mem_rect ha).continuous
  source' := growPointFun_zero a m M
  target' := growPointFun_one a m M

/-- Evaluation formula for `growPointPath`. -/
@[simp]
theorem growPointPath_apply {a m M : EuclideanSpace ℝ (Fin n)} (ha : a ∈ rect m M) (t : I) :
    growPointPath ha t = growPointFun a m M t :=
  rfl

/-- Unconditional continuous path from `{a}` to `rect m M` for arbitrary `a, m, M`. -/
noncomputable def growPointPath' (a m M : EuclideanSpace ℝ (Fin n)) :
    Path ({a} : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) (rect m M) where
  toFun := growPointFun a m M
  continuous_toFun := (uniformContinuous_growPointFun a m M).continuous
  source' := growPointFun_zero a m M
  target' := growPointFun_one a m M

/-- Evaluation formula for `growPointPath'`. -/
@[simp]
theorem growPointPath'_apply (a m M : EuclideanSpace ℝ (Fin n)) (t : I) :
    growPointPath' a m M t = growPointFun a m M t :=
  rfl

end GrowPoint

/-! ### Growing a Compact Set to a Rectangle -/

section GrowCompact

variable {n : ℕ}

/-- The union `⋃ a ∈ A, (growPointFun a m M t : Set _)` at time `t : unitInterval`. -/
noncomputable def growCompactSet (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (m M : EuclideanSpace ℝ (Fin n)) (t : I) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ a ∈ (A : Set (EuclideanSpace ℝ (Fin n))),
    (growPointFun a m M t : Set (EuclideanSpace ℝ (Fin n)))

/-- Unfolding identity for `growCompactSet`. -/
theorem growCompactSet_def (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (m M : EuclideanSpace ℝ (Fin n)) (t : I) :
    growCompactSet A m M t =
      ⋃ a ∈ (A : Set (EuclideanSpace ℝ (Fin n))),
        (growPointFun a m M t : Set (EuclideanSpace ℝ (Fin n))) :=
  rfl

/-- Membership characterization for `growCompactSet`. -/
@[simp, grind =]
theorem mem_growCompactSet_iff {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))}
    {m M z : EuclideanSpace ℝ (Fin n)} {t : I} :
    z ∈ growCompactSet A m M t ↔ ∃ a ∈ A, z ∈ growPointFun a m M t := by
  simp only [growCompactSet_def, mem_iUnion, SetLike.mem_coe, exists_prop]

private lemma growPointFun_eq_image (a m M : EuclideanSpace ℝ (Fin n)) (t : I) :
    (growPointFun a m M t : Set (EuclideanSpace ℝ (Fin n))) =
      (fun r ↦ (1 - (t : ℝ)) • a + (t : ℝ) • r) '' (rect m M : Set (EuclideanSpace ℝ (Fin n))) := by
  ext z
  rw [SetLike.mem_coe, mem_growPointFun_iff_min_max, mem_image]
  constructor
  · intro hz
    rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
    · have ht0' : (t : ℝ) = 0 := ht0.symm
      refine ⟨m, left_mem_rect m M, ?_⟩
      ext i
      have hzi := hz i
      simp only [ht0', mul_zero, zero_add] at hzi
      simp [ht0', le_antisymm hzi.2 hzi.1]
    · let r : EuclideanSpace ℝ (Fin n) := (t : ℝ)⁻¹ • (z - (1 - (t : ℝ)) • a)
      refine ⟨r, ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_rect_iff]
        intro i
        have hzi := hz i
        have hri : r i = (z i - (1 - (t : ℝ)) * a i) / (t : ℝ) := by
          simp [r, div_eq_inv_mul]
        rw [hri, le_div_iff₀ htpos, div_le_iff₀ htpos]
        constructor <;> linarith [hzi.1, hzi.2]
      · simp [r, smul_smul, mul_inv_cancel₀ htpos.ne']
  · rintro ⟨r, hr, rfl⟩ i
    rw [SetLike.mem_coe, mem_rect_iff] at hr
    obtain ⟨hr1, hr2⟩ := hr i
    change (min (m i) (M i) - a i) * (t : ℝ) + a i ≤ (1 - (t : ℝ)) * a i + (t : ℝ) * r i ∧
      (1 - (t : ℝ)) * a i + (t : ℝ) * r i ≤ (max (m i) (M i) - a i) * (t : ℝ) + a i
    constructor <;> nlinarith [t.2.1]

/-- Image representation of `growCompactSet A m M t` as the affine combination of `A` and
`rect m M`. -/
theorem growCompactSet_eq_image (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (m M : EuclideanSpace ℝ (Fin n)) (t : I) :
    growCompactSet A m M t =
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (1 - (t : ℝ)) • p.1 + (t : ℝ) • p.2) ''
        ((A : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (rect m M : Set (EuclideanSpace ℝ (Fin n)))) := by
  ext z
  rw [mem_growCompactSet_iff, mem_image]
  constructor
  · rintro ⟨a, ha, hz⟩
    have hz' : z ∈ (growPointFun a m M t : Set (EuclideanSpace ℝ (Fin n))) := hz
    rw [growPointFun_eq_image] at hz'
    obtain ⟨r, hr, rfl⟩ := hz'
    exact ⟨(a, r), ⟨ha, hr⟩, rfl⟩
  · rintro ⟨⟨a, r⟩, ⟨ha, hr⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    change (1 - (t : ℝ)) • a + (t : ℝ) • r ∈
      (growPointFun a m M t : Set (EuclideanSpace ℝ (Fin n)))
    rw [growPointFun_eq_image]
    exact ⟨r, hr, rfl⟩

/-- `growCompactSet A m M t` is compact for every `A`, `m`, `M`, and `t`. -/
theorem isCompact_growCompactSet (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (m M : EuclideanSpace ℝ (Fin n)) (t : I) : IsCompact (growCompactSet A m M t) := by
  rw [growCompactSet_eq_image]
  exact (A.isCompact.prod (rect m M).isCompact).image (by fun_prop)

/-- `growCompactSet A m M t` is nonempty for every `A`, `m`, `M`, and `t`. -/
theorem nonempty_growCompactSet (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (m M : EuclideanSpace ℝ (Fin n)) (t : I) : (growCompactSet A m M t).Nonempty := by
  obtain ⟨a, ha⟩ := A.nonempty
  obtain ⟨z, hz⟩ := (growPointFun a m M t).nonempty
  exact ⟨z, mem_growCompactSet_iff.mpr ⟨a, ha, hz⟩⟩

/-- The compact-set growth map `t ↦ ⋃ a ∈ A, growPointFun a m M t` into
`NonemptyCompacts (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def growCompactFun (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (m M : EuclideanSpace ℝ (Fin n)) (t : I) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) where
  carrier := growCompactSet A m M t
  isCompact' := isCompact_growCompactSet A m M t
  nonempty' := nonempty_growCompactSet A m M t

/-- Carrier-set unfolding identity for `growCompactFun`. -/
theorem coe_growCompactFun (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (m M : EuclideanSpace ℝ (Fin n)) (t : I) :
    (growCompactFun A m M t : Set (EuclideanSpace ℝ (Fin n))) = growCompactSet A m M t :=
  rfl

/-- Membership characterization for `growCompactFun`. -/
@[simp, grind =]
theorem mem_growCompactFun_iff {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))}
    {m M z : EuclideanSpace ℝ (Fin n)} {t : I} :
    z ∈ growCompactFun A m M t ↔ ∃ a ∈ A, z ∈ growPointFun a m M t :=
  mem_growCompactSet_iff

/-- At `t = 0`, `growCompactFun A m M 0` equals `A`. -/
@[simp]
theorem growCompactFun_zero (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (m M : EuclideanSpace ℝ (Fin n)) :
    growCompactFun A m M 0 = A := by
  ext z
  simp only [SetLike.mem_coe, mem_growCompactFun_iff, growPointFun_zero,
    NonemptyCompacts.mem_singleton]
  exact ⟨fun ⟨a, ha, hza⟩ ↦ hza ▸ ha, fun hz ↦ ⟨z, hz, rfl⟩⟩

/-- At `t = 1`, `growCompactFun A m M 1` equals `rect m M`. -/
@[simp]
theorem growCompactFun_one (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (m M : EuclideanSpace ℝ (Fin n)) :
    growCompactFun A m M 1 = rect m M := by
  ext z
  simp only [SetLike.mem_coe, mem_growCompactFun_iff, growPointFun_one]
  exact ⟨fun ⟨_, _, hz⟩ ↦ hz, fun hz ↦ let ⟨a, ha⟩ := A.nonempty; ⟨a, ha, hz⟩⟩

/-- Monotonicity of `growCompactFun A m M` in `t` when `A ⊆ rect m M`. -/
theorem growCompactFun_subset_of_le {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))}
    {m M : EuclideanSpace ℝ (Fin n)} (hA : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect m M)
    {t₁ t₂ : I} (ht : t₁ ≤ t₂) :
    (growCompactFun A m M t₁ : Set (EuclideanSpace ℝ (Fin n))) ⊆ growCompactFun A m M t₂ := by
  intro z hz
  rw [SetLike.mem_coe, mem_growCompactFun_iff] at hz ⊢
  obtain ⟨a, ha, hza⟩ := hz
  exact ⟨a, ha, growPointFun_subset_of_le (hA ha) ht hza⟩

/-- If `A ⊆ rect m M`, then `growCompactFun A m M t ⊆ rect m M` for every `t : unitInterval`. -/
theorem growCompactFun_subset_rect {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))}
    {m M : EuclideanSpace ℝ (Fin n)} (hA : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect m M)
    (t : I) :
    (growCompactFun A m M t : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect m M := by
  rw [← growCompactFun_one A m M]
  exact growCompactFun_subset_of_le hA t.2.2

private lemma dist_le_dist_of_mem_rect {m M a r : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ rect m M) (hr : r ∈ rect m M) : dist a r ≤ dist m M := by
  rw [mem_rect_iff] at ha hr
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.dist_eq, Real.dist_eq]
  obtain ⟨ha1, ha2⟩ := ha i
  obtain ⟨hr1, hr2⟩ := hr i
  have hdiff : |a i - r i| ≤ |m i - M i| := by
    rw [abs_le]
    rcases le_total (m i) (M i) with h | h
    · rw [min_eq_left h] at ha1 hr1
      rw [max_eq_right h] at ha2 hr2
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      constructor <;> linarith
    · rw [min_eq_right h] at ha1 hr1
      rw [max_eq_left h] at ha2 hr2
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      constructor <;> linarith
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hdiff

private lemma directedHausdorffDist_growCompactFun_le_of_subset
    {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))} {m M : EuclideanSpace ℝ (Fin n)}
    (hA : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect m M) (s₁ s₂ : I) :
    directedHausdorffDist (growCompactFun A m M s₁) (growCompactFun A m M s₂) ≤
      |((s₁ : ℝ) - s₂)| * dist m M := by
  rw [directedHausdorffDist_le_iff]
  intro x hx
  have hx' : x ∈ growCompactSet A m M s₁ := hx
  rw [growCompactSet_eq_image] at hx'
  obtain ⟨⟨a, r⟩, ⟨ha, hr⟩, rfl⟩ := hx'
  let y : EuclideanSpace ℝ (Fin n) := (1 - (s₂ : ℝ)) • a + (s₂ : ℝ) • r
  have hy : y ∈ growCompactFun A m M s₂ := by
    change y ∈ growCompactSet A m M s₂
    rw [growCompactSet_eq_image]
    exact ⟨(a, r), ⟨ha, hr⟩, rfl⟩
  refine (pointSetDist_le_dist hy).trans ?_
  have hxy : (1 - (s₁ : ℝ)) • a + (s₁ : ℝ) • r - y = ((s₁ : ℝ) - s₂) • (r - a) := by
    dsimp [y]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [dist_eq_norm, hxy, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm r a]
  exact mul_le_mul_of_nonneg_left (dist_le_dist_of_mem_rect (hA ha) hr) (abs_nonneg _)

/-- Hausdorff distance bound for `growCompactFun A m M` when `A ⊆ rect m M`. -/
theorem hausdorffMetric_growCompactFun_le_of_subset
    {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))} {m M : EuclideanSpace ℝ (Fin n)}
    (hA : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect m M) (t₁ t₂ : I) :
    hausdorffMetric (growCompactFun A m M t₁) (growCompactFun A m M t₂) ≤
      |((t₁ : ℝ) - t₂)| * dist m M := by
  rw [hausdorffMetric_def]
  exact max_le (directedHausdorffDist_growCompactFun_le_of_subset hA t₁ t₂)
    ((directedHausdorffDist_growCompactFun_le_of_subset hA t₂ t₁).trans_eq
      (by rw [abs_sub_comm]))

/-- Dimension-and-supremum form of the Hausdorff distance bound for `growCompactFun` when
`A ⊆ rect m M`. -/
theorem hausdorffMetric_growCompactFun_le_sqrt_mul
    {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))} {m M : EuclideanSpace ℝ (Fin n)}
    (hA : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect m M) (t₁ t₂ : I) :
    hausdorffMetric (growCompactFun A m M t₁) (growCompactFun A m M t₂) ≤
      √(n : ℝ) * ((Finset.univ.sup fun i : Fin n ↦ ‖M i - m i‖₊ : ℝ≥0) : ℝ) *
        |((t₁ : ℝ) - t₂)| := by
  let S : ℝ≥0 := Finset.univ.sup fun i : Fin n ↦ ‖M i - m i‖₊
  have hle_S : ∀ i : Fin n, |m i - M i| ≤ (S : ℝ) := by
    intro i
    have h1 : ‖M i - m i‖₊ ≤ S :=
      Finset.le_sup (f := fun i : Fin n ↦ ‖M i - m i‖₊) (Finset.mem_univ i)
    rw [abs_sub_comm]
    exact_mod_cast h1
  have hdist : dist m M ≤ √(n : ℝ) * (S : ℝ) := by
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin n, (dist (m i) (M i)) ^ 2 ≤ (n : ℝ) * (S : ℝ) ^ 2 := by
      calc
        ∑ i : Fin n, (dist (m i) (M i)) ^ 2
            ≤ ∑ _i : Fin n, (S : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.dist_eq]
              exact (sq_le_sq₀ (abs_nonneg _) (NNReal.coe_nonneg S)).mpr (hle_S i)
        _ = (n : ℝ) * (S : ℝ) ^ 2 := by simp
    calc
      √(∑ i : Fin n, (dist (m i) (M i)) ^ 2) ≤ √((n : ℝ) * (S : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = √(n : ℝ) * (S : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (NNReal.coe_nonneg S)]
  calc
    hausdorffMetric (growCompactFun A m M t₁) (growCompactFun A m M t₂)
        ≤ |((t₁ : ℝ) - t₂)| * dist m M :=
          hausdorffMetric_growCompactFun_le_of_subset hA t₁ t₂
    _ ≤ |((t₁ : ℝ) - t₂)| * (√(n : ℝ) * (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hdist (abs_nonneg _)
    _ = √(n : ℝ) * (S : ℝ) * |((t₁ : ℝ) - t₂)| := by ring

private lemma directedHausdorffDist_growCompactFun_le
    (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) (m M : EuclideanSpace ℝ (Fin n)) (s₁ s₂ : I) :
    directedHausdorffDist (growCompactFun A m M s₁) (growCompactFun A m M s₂) ≤
      |((s₁ : ℝ) - s₂)| *
        Metric.diam ((A : Set (EuclideanSpace ℝ (Fin n))) ∪ (rect m M : Set _)) := by
  rw [directedHausdorffDist_le_iff]
  intro x hx
  have hx' : x ∈ growCompactSet A m M s₁ := hx
  rw [growCompactSet_eq_image] at hx'
  obtain ⟨⟨a, r⟩, ⟨ha, hr⟩, rfl⟩ := hx'
  let y : EuclideanSpace ℝ (Fin n) := (1 - (s₂ : ℝ)) • a + (s₂ : ℝ) • r
  have hy : y ∈ growCompactFun A m M s₂ := by
    change y ∈ growCompactSet A m M s₂
    rw [growCompactSet_eq_image]
    exact ⟨(a, r), ⟨ha, hr⟩, rfl⟩
  refine (pointSetDist_le_dist hy).trans ?_
  have hxy : (1 - (s₁ : ℝ)) • a + (s₁ : ℝ) • r - y = ((s₁ : ℝ) - s₂) • (r - a) := by
    dsimp [y]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [dist_eq_norm, hxy, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm r a]
  have hbd : Bornology.IsBounded
      ((A : Set (EuclideanSpace ℝ (Fin n))) ∪ (rect m M : Set _)) :=
    (A.isCompact.union (rect m M).isCompact).isBounded
  exact mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem hbd (Or.inl ha) (Or.inr hr)) (abs_nonneg _)

/-- Unconditional Hausdorff distance bound for `growCompactFun A m M`. -/
theorem hausdorffMetric_growCompactFun_le
    (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) (m M : EuclideanSpace ℝ (Fin n))
    (t₁ t₂ : I) :
    hausdorffMetric (growCompactFun A m M t₁) (growCompactFun A m M t₂) ≤
      |((t₁ : ℝ) - t₂)| *
        Metric.diam ((A : Set (EuclideanSpace ℝ (Fin n))) ∪ (rect m M : Set _)) := by
  rw [hausdorffMetric_def]
  exact max_le (directedHausdorffDist_growCompactFun_le A m M t₁ t₂)
    ((directedHausdorffDist_growCompactFun_le A m M t₂ t₁).trans_eq (by rw [abs_sub_comm]))

/-- Lipschitz continuity of `growCompactFun A m M` with constant `‖m - M‖₊` when `A ⊆ rect m M`. -/
theorem lipschitzWith_growCompactFun_of_subset
    {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))} {m M : EuclideanSpace ℝ (Fin n)}
    (hA : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect m M) :
    LipschitzWith ‖m - M‖₊ (growCompactFun A m M) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [← hausdorffMetric_eq_dist, Subtype.dist_eq, Real.dist_eq, coe_nnNorm, ← dist_eq_norm,
    mul_comm]
  exact hausdorffMetric_growCompactFun_le_of_subset hA t₁ t₂

/-- Unconditional Lipschitz continuity of `growCompactFun A m M` on `unitInterval`. -/
theorem lipschitzWith_growCompactFun (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (m M : EuclideanSpace ℝ (Fin n)) :
    LipschitzWith ⟨Metric.diam ((A : Set (EuclideanSpace ℝ (Fin n))) ∪ (rect m M : Set _)),
        Metric.diam_nonneg⟩ (growCompactFun A m M) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [← hausdorffMetric_eq_dist, Subtype.dist_eq, Real.dist_eq, mul_comm]
  exact hausdorffMetric_growCompactFun_le A m M t₁ t₂

/-- The map `growCompactFun A m M` is uniformly continuous on `unitInterval`. -/
theorem uniformContinuous_growCompactFun (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (m M : EuclideanSpace ℝ (Fin n)) :
    UniformContinuous (growCompactFun A m M) :=
  (lipschitzWith_growCompactFun A m M).uniformContinuous

/-- Continuous path in `NonemptyCompacts (EuclideanSpace ℝ (Fin n))` from `A` to `rect m M` for a
nonempty compact subset `A ⊆ rect m M`. -/
noncomputable def growCompactPath {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))}
    {m M : EuclideanSpace ℝ (Fin n)} (hA : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect m M) :
    Path A (rect m M) where
  toFun := growCompactFun A m M
  continuous_toFun := (lipschitzWith_growCompactFun_of_subset hA).continuous
  source' := growCompactFun_zero A m M
  target' := growCompactFun_one A m M

/-- Evaluation formula for `growCompactPath`. -/
@[simp]
theorem growCompactPath_apply {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))}
    {m M : EuclideanSpace ℝ (Fin n)} (hA : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ rect m M)
    (t : I) :
    growCompactPath hA t = growCompactFun A m M t :=
  rfl

/-- Unconditional continuous path from `A` to `rect m M` for arbitrary `A`, `m`, and `M`. -/
noncomputable def growCompactPath' (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (m M : EuclideanSpace ℝ (Fin n)) :
    Path A (rect m M) where
  toFun := growCompactFun A m M
  continuous_toFun := (uniformContinuous_growCompactFun A m M).continuous
  source' := growCompactFun_zero A m M
  target' := growCompactFun_one A m M

/-- Evaluation formula for `growCompactPath'`. -/
@[simp]
theorem growCompactPath'_apply (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)))
    (m M : EuclideanSpace ℝ (Fin n)) (t : I) :
    growCompactPath' A m M t = growCompactFun A m M t :=
  rfl

/-- Witness for the disjoint-interval gap in the compactness proof for `growCompactSet`:
for `A = {0, 1/10} ⊆ rect 0 1` in `ℝ¹`, `t = 1/100`, `a = 1/10`, `a_n = 0`, and `δ = 1/2`, all
local hypotheses `m ≠ M`, `a, a_n ∈ A ⊆ rect m M`, `t ∈ (0, 1)`, and
`dist a a_n < δ / (2 * (1 - t))` hold, yet `r_n 0 < q_n 0` (so the coordinate-interval product
defining `w_n` is empty), `growPointFun a m M t` and `growPointFun a_n m M t` are disjoint, and
even replacing `w_n` by `rect q_n r_n` reverses the claimed Hausdorff inequality against `W_n`,
while `hausdorffMetric (growPointFun a m M t) (growPointFun a_n m M t) ≤ (1 - t) * dist a a_n`
still holds. -/
theorem ctr_proof_wn_empty_witness :
    let m : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let M : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 10]
    let a_n : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let t : I := ⟨1 / 100, by norm_num, by norm_num⟩
    let A : NonemptyCompacts (EuclideanSpace ℝ (Fin 1)) :=
      ⟨⟨{a_n, a}, isCompact_singleton.insert a_n⟩, insert_nonempty a_n {a}⟩
    let δ : ℝ := 1 / 2
    let ε : ℝ := δ / (2 * (1 - (t : ℝ)))
    let R_n : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 fun i ↦ max ((M i - a_n i) * (t : ℝ) + a_n i) ((M i - a i) * (t : ℝ) + a i)
    let Q_n : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 fun i ↦ min ((m i - a_n i) * (t : ℝ) + a_n i) ((m i - a i) * (t : ℝ) + a i)
    let r_n : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 fun i ↦ min ((M i - a_n i) * (t : ℝ) + a_n i) ((M i - a i) * (t : ℝ) + a i)
    let q_n : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 fun i ↦ max ((m i - a_n i) * (t : ℝ) + a_n i) ((m i - a i) * (t : ℝ) + a i)
    m ≠ M ∧ (A : Set (EuclideanSpace ℝ (Fin 1))) ⊆ rect m M ∧
      a ∈ A ∧ a_n ∈ A ∧ 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ 0 < δ ∧ dist a a_n < ε ∧
      (∀ i, r_n i < q_n i) ∧
      {z : EuclideanSpace ℝ (Fin 1) | ∀ i, q_n i ≤ z i ∧ z i ≤ r_n i} = ∅ ∧
      (growPointFun a m M t : Set (EuclideanSpace ℝ (Fin 1))) ∩
        (growPointFun a_n m M t : Set (EuclideanSpace ℝ (Fin 1))) = ∅ ∧
      hausdorffMetric (rect q_n r_n) (rect Q_n R_n) <
        hausdorffMetric (growPointFun a m M t) (growPointFun a_n m M t) ∧
      hausdorffMetric (growPointFun a m M t) (growPointFun a_n m M t) ≤
        (1 - (t : ℝ)) * dist a a_n := by
  intro m M a a_n t A δ ε R_n Q_n r_n q_n
  have hmM : m ≠ M := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) h
    norm_num [m, M] at h0
  have ha_mem : a ∈ A := Set.mem_insert_of_mem a_n rfl
  have han_mem : a_n ∈ A := Set.mem_insert a_n {a}
  have hA_sub : (A : Set (EuclideanSpace ℝ (Fin 1))) ⊆ rect m M := by
    intro z hz
    rw [SetLike.mem_coe, mem_rect_iff]
    rcases hz with rfl | rfl <;> intro i <;> fin_cases i <;> norm_num [m, M, a, a_n]
  have hdist_aa : dist a a_n = 1 / 10 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]
    norm_num [a, a_n]
  have hrq : ∀ i, r_n i < q_n i := by
    intro i
    fin_cases i
    norm_num [r_n, q_n, m, M, a, a_n, t]
  have hwn_empty : {z : EuclideanSpace ℝ (Fin 1) | ∀ i, q_n i ≤ z i ∧ z i ≤ r_n i} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hz
    have h0 := hz 0
    have hr0 := hrq 0
    linarith
  have hinter_empty : (growPointFun a m M t : Set (EuclideanSpace ℝ (Fin 1))) ∩
      (growPointFun a_n m M t : Set (EuclideanSpace ℝ (Fin 1))) = ∅ := by
    ext z
    simp only [mem_inter_iff, SetLike.mem_coe, mem_growPointFun_iff, mem_empty_iff_false,
      iff_false]
    rintro ⟨hza, hzan⟩
    have h1 := hza 0
    have h2 := hzan 0
    norm_num [m, M, a, a_n, t] at h1 h2
    linarith
  have h_rect_w : hausdorffMetric (rect q_n r_n) (rect Q_n R_n) = 1 / 100 := by
    have hord : ∀ i, Q_n i ≤ r_n i ∧ r_n i ≤ q_n i ∧ q_n i ≤ R_n i := by
      intro i
      fin_cases i
      norm_num [Q_n, R_n, r_n, q_n, m, M, a, a_n, t]
    rw [rect_comm q_n r_n, hausdorffMetric_rect_subset_eq hord, Fin.sum_univ_one]
    have hval : (max (r_n 0 - Q_n 0) (R_n 0 - q_n 0)) ^ 2 = (1 / 100 : ℝ) ^ 2 := by
      norm_num [Q_n, R_n, r_n, q_n, m, M, a, a_n, t]
    rw [hval, Real.sqrt_sq (by norm_num)]
  have h_pts : (1 / 100 : ℝ) <
      hausdorffMetric (growPointFun a m M t) (growPointFun a_n m M t) := by
    have ha_in : a ∈ growPointFun a m M t := self_mem_growPointFun (hA_sub ha_mem) t
    have hpt : (1 / 100 : ℝ) < pointSetDist a (growPointFun a_n m M t) := by
      refine lt_of_lt_of_le (by norm_num : (1 / 100 : ℝ) < 9 / 100) ?_
      rw [le_pointSetDist]
      intro b hb
      rw [mem_growPointFun_iff] at hb
      have hb0 := hb 0
      norm_num [m, M, a_n, t] at hb0
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq,
        show a 0 = 1 / 10 by norm_num [a], abs_of_nonneg (by linarith),
        Real.sqrt_sq (by linarith)]
      linarith
    have hle : pointSetDist a (growPointFun a_n m M t) ≤
        hausdorffMetric (growPointFun a m M t) (growPointFun a_n m M t) := by
      rw [hausdorffMetric_def]
      exact le_max_of_le_left (pointSetDist_le_directedHausdorffDist ha_in)
    exact hpt.trans_le hle
  refine ⟨hmM, hA_sub, ha_mem, han_mem, by norm_num [t], by norm_num [t], by norm_num [δ],
    ?_, hrq, hwn_empty, hinter_empty, h_rect_w.symm ▸ h_pts,
    hausdorffMetric_growPointFun_base_le a a_n m M t⟩
  rw [hdist_aa]
  norm_num [ε, δ, t]

/-- Strengthened disjoint-interval witness including `x ∈ closure (growCompactSet A m M t)` and
an open ball `Metric.ball x δ` disjoint from `growPointFun a m M t`. -/
theorem ctr_proof_wn_empty_ball_witness :
    let m : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let M : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let A : NonemptyCompacts (EuclideanSpace ℝ (Fin 1)) := rect m M
    let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 10]
    let a_n : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![11 / 200]
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let t : I := ⟨1 / 100, by norm_num, by norm_num⟩
    let δ : ℝ := 99 / 1000
    let ε : ℝ := δ / (2 * (1 - (t : ℝ)))
    let r_n : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 fun i ↦ min ((M i - a_n i) * (t : ℝ) + a_n i) ((M i - a i) * (t : ℝ) + a i)
    let q_n : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 fun i ↦ max ((m i - a_n i) * (t : ℝ) + a_n i) ((m i - a i) * (t : ℝ) + a i)
    m ≠ M ∧ (A : Set (EuclideanSpace ℝ (Fin 1))) ⊆ rect m M ∧
      a ∈ A ∧ a_n ∈ A ∧ 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧
      x ∈ closure (growCompactSet A m M t) \ (growPointFun a m M t : Set _) ∧
      0 < δ ∧ Metric.ball x δ ⊆ (growPointFun a m M t : Set _)ᶜ ∧ dist a a_n < ε ∧
      (∀ i, r_n i < q_n i) ∧
      (growPointFun a m M t : Set (EuclideanSpace ℝ (Fin 1))) ∩
        (growPointFun a_n m M t : Set (EuclideanSpace ℝ (Fin 1))) = ∅ := by
  intro m M A a a_n x t δ ε r_n q_n
  have hmM : m ≠ M := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) h
    norm_num [m, M] at h0
  have ha_mem : a ∈ A := by
    rw [mem_rect_iff]
    intro i; fin_cases i; norm_num [m, M, a]
  have han_mem : a_n ∈ A := by
    rw [mem_rect_iff]
    intro i; fin_cases i; norm_num [m, M, a_n]
  have hx_mem : x ∈ A := by
    rw [mem_rect_iff]
    intro i; fin_cases i; norm_num [m, M, x]
  have hx_grow : x ∈ growCompactSet A m M t :=
    mem_growCompactSet_iff.mpr ⟨x, hx_mem, self_mem_growPointFun hx_mem t⟩
  have hx_not : x ∉ (growPointFun a m M t : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [SetLike.mem_coe, mem_growPointFun_iff]
    intro hx0
    have h0 := hx0 0
    norm_num [m, M, a, x, t] at h0
  have hball : Metric.ball x δ ⊆ (growPointFun a m M t : Set (EuclideanSpace ℝ (Fin 1)))ᶜ := by
    intro z hz hza
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq,
      Real.sqrt_sq_eq_abs] at hz
    rw [SetLike.mem_coe, mem_growPointFun_iff] at hza
    have hza0 := hza 0
    norm_num [m, M, a, x, t] at hza0 hz
    rw [abs_lt] at hz
    linarith
  have hdist_aa : dist a a_n = 9 / 200 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]
    norm_num [a, a_n]
  have hrq : ∀ i, r_n i < q_n i := by
    intro i
    fin_cases i
    norm_num [r_n, q_n, m, M, a, a_n, t]
  have hinter_empty : (growPointFun a m M t : Set (EuclideanSpace ℝ (Fin 1))) ∩
      (growPointFun a_n m M t : Set (EuclideanSpace ℝ (Fin 1))) = ∅ := by
    ext z
    simp only [mem_inter_iff, SetLike.mem_coe, mem_growPointFun_iff, mem_empty_iff_false,
      iff_false]
    rintro ⟨hza, hzan⟩
    have h1 := hza 0
    have h2 := hzan 0
    norm_num [m, M, a, a_n, t] at h1 h2
    linarith
  refine ⟨hmM, subset_rfl, ha_mem, han_mem, by norm_num [t], by norm_num [t],
    ⟨subset_closure hx_grow, hx_not⟩, by norm_num [δ], hball, ?_, hrq, hinter_empty⟩
  rw [hdist_aa]
  norm_num [ε, δ, t]

end GrowCompact

/-! ### Path-Connectedness of `NonemptyCompacts (EuclideanSpace ℝ (Fin n))` -/

section PathConnected

/-- Explicit three-piece concatenation of paths `f : Path a aR`, `g : Path aR bR`, and
`h : Path b bR` (traversed backwards on `(2/3, 1]`) yielding a path from `a` to `b`. -/
noncomputable def threePathConcat {X : Type*} [TopologicalSpace X] {a aR bR b : X}
    (f : Path a aR) (g : Path aR bR) (h : Path b bR) : Path a b where
  toFun :=
    (fun t : ℝ ↦
      if t ≤ 1 / 3 then f.extend (3 * t)
      else if t ≤ 2 / 3 then g.extend (3 * t - 1)
      else h.extend (3 - 3 * t)) ∘ (↑)
  continuous_toFun := by
    refine (Continuous.if_le ?_ ?_ continuous_id continuous_const ?_).comp continuous_subtype_val
    · fun_prop
    · refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
      · fun_prop
      · fun_prop
      · intro t ht
        have ht' : t = 2 / 3 := ht
        rw [ht']
        norm_num
    · intro t ht
      have ht' : t = 1 / 3 := ht
      rw [ht']
      norm_num [ite_eq_left_iff]
  source' := by simp
  target' := by norm_num

/-- Piecewise evaluation formula for `threePathConcat`. -/
@[simp, grind =]
theorem threePathConcat_apply {X : Type*} [TopologicalSpace X] {a aR bR b : X}
    (f : Path a aR) (g : Path aR bR) (h : Path b bR) (t : I) :
    threePathConcat f g h t =
      if h1 : (t : ℝ) ≤ 1 / 3 then
        f ⟨3 * (t : ℝ), mul_nonneg (by norm_num) t.2.1, by linarith⟩
      else if h2 : (t : ℝ) ≤ 2 / 3 then
        g ⟨3 * (t : ℝ) - 1, by linarith, by linarith⟩
      else
        h ⟨3 - 3 * (t : ℝ), by linarith [t.2.2], by linarith⟩ := by
  change (if (t : ℝ) ≤ 1 / 3 then f.extend (3 * (t : ℝ))
      else if (t : ℝ) ≤ 2 / 3 then g.extend (3 * (t : ℝ) - 1)
      else h.extend (3 - 3 * (t : ℝ))) = _
  split_ifs with h1 h2
  · rw [Path.extend_apply _ ⟨mul_nonneg (by norm_num) t.2.1, by linarith⟩]
  · rw [Path.extend_apply _ ⟨by linarith, by linarith⟩]
  · rw [Path.extend_apply _ ⟨by linarith [t.2.2], by linarith⟩]

/-- Evaluation of `threePathConcat` at `t = 1/3`. -/
theorem threePathConcat_one_third {X : Type*} [TopologicalSpace X] {a aR bR b : X}
    (f : Path a aR) (g : Path aR bR) (h : Path b bR) :
    threePathConcat f g h ⟨1 / 3, by norm_num, by norm_num⟩ = aR := by
  rw [threePathConcat_apply,
    dite_eq_left_of_eq_true (eq_true (by norm_num : (1 / 3 : ℝ) ≤ 1 / 3))]
  convert f.target
  norm_num

/-- Evaluation of `threePathConcat` at `t = 2/3`. -/
theorem threePathConcat_two_thirds {X : Type*} [TopologicalSpace X] {a aR bR b : X}
    (f : Path a aR) (g : Path aR bR) (h : Path b bR) :
    threePathConcat f g h ⟨2 / 3, by norm_num, by norm_num⟩ = bR := by
  rw [threePathConcat_apply,
    dite_eq_right_of_eq_false (eq_false (by norm_num : ¬((2 / 3 : ℝ) ≤ 1 / 3))),
    dite_eq_left_of_eq_true (eq_true (by norm_num : (2 / 3 : ℝ) ≤ 2 / 3))]
  convert g.target
  norm_num

/-- Evaluation of `threePathConcat` on the first third `[0, 1/3]`. -/
theorem threePathConcat_of_le_one_third {X : Type*} [TopologicalSpace X] {a aR bR b : X}
    (f : Path a aR) (g : Path aR bR) (h : Path b bR) {t : I} (ht : (t : ℝ) ≤ 1 / 3) :
    threePathConcat f g h t = f ⟨3 * (t : ℝ), mul_nonneg (by norm_num) t.2.1, by linarith⟩ := by
  rw [threePathConcat_apply, dite_eq_left_of_eq_true (eq_true ht)]

/-- Evaluation of `threePathConcat` on the middle third `(1/3, 2/3]`. -/
theorem threePathConcat_of_one_third_lt_le_two_thirds {X : Type*} [TopologicalSpace X]
    {a aR bR b : X} (f : Path a aR) (g : Path aR bR) (h : Path b bR) {t : I}
    (ht1 : 1 / 3 < (t : ℝ)) (ht2 : (t : ℝ) ≤ 2 / 3) :
    threePathConcat f g h t = g ⟨3 * (t : ℝ) - 1, by linarith, by linarith⟩ := by
  rw [threePathConcat_apply, dite_eq_right_of_eq_false (eq_false (not_le_of_gt ht1)),
    dite_eq_left_of_eq_true (eq_true ht2)]

/-- Evaluation of `threePathConcat` on the final third `(2/3, 1]`. -/
theorem threePathConcat_of_two_thirds_lt {X : Type*} [TopologicalSpace X] {a aR bR b : X}
    (f : Path a aR) (g : Path aR bR) (h : Path b bR) {t : I} (ht : 2 / 3 < (t : ℝ)) :
    threePathConcat f g h t = h ⟨3 - 3 * (t : ℝ), by linarith [t.2.2], by linarith⟩ := by
  rw [threePathConcat_apply, dite_eq_right_of_eq_false (eq_false (by linarith)),
    dite_eq_right_of_eq_false (eq_false (not_le_of_gt ht))]

/-- Any two nonempty compact subsets `A` and `B` of `EuclideanSpace ℝ (Fin n)` are joined by a
continuous path in `NonemptyCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem joined_nonemptyCompacts_euclideanSpace {n : ℕ}
    (A B : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) : Joined A B := by
  obtain ⟨mA, MA, mB, MB, v, _, _, hA, hB, htrans⟩ := exists_translated_rect_supersets A B
  let f : Path A (rect mA MA) := growCompactPath hA
  let g : Path (rect mA MA) (rect mB MB) := (translationPath (rect mA MA) v).cast rfl htrans
  let h : Path B (rect mB MB) := growCompactPath hB
  exact ⟨threePathConcat f g h⟩

/-- The hyperspace `NonemptyCompacts (EuclideanSpace ℝ (Fin n))` is path-connected for every
`n : ℕ`. Scoped to `Papers.arxiv_2201_06369` so it does not register a global orphan instance. -/
scoped instance instPathConnectedSpace_nonemptyCompacts_euclideanSpace (n : ℕ) :
    PathConnectedSpace (NonemptyCompacts (EuclideanSpace ℝ (Fin n))) :=
  { nonempty := ⟨{0}⟩
    joined := joined_nonemptyCompacts_euclideanSpace }

end PathConnected

end Papers.arxiv_2201_06369

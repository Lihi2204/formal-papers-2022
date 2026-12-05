module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aman Deep, Rakesh Batra, "Common best
   proximity point theorems under proximal $F$-weak dominance in complete metric spaces",
   arXiv:2204.07831, https://arxiv.org/abs/2204.07831. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07831.Examples

/-!
# Separation Example and Non-Vacuity Witnesses for Proximal $F$-Weak Dominance

This module formalizes Example 6 and the converse failure of Proposition 1 from Aman Deep and
Rakesh Batra, *"Common best proximity point theorems under proximal $F$-weak dominance in complete
metric spaces"* (`arXiv:2204.07831`), together with intended-domain non-vacuity instantiations of
Theorems 4 and 5 and Corollary 1.

## Main declarations

- `ex6Set`, `ex6PhiBase`, `ex6PsiBase`, `ex6Phi`, `ex6Psi`: the disconnected base set
  $M = (-\infty, -1] \cup [1, \infty)$, base mappings $\phi', \psi' : M \to M$, and their
  $\ell^2$-product lifts $\phi, \psi : S_1 \to S_2$.
- `ex6_proximalSubset_left_eq`, `ex6_proximalSubset_right_eq`, `ex6_proximallyCommuting`,
  `ex6_continuous_phi`, `ex6_continuous_psi`, `ex6_image_subsets`,
  `ex6_proximallyFWeaklyDominates`: verification of all hypotheses of Theorem 3 on Example 6 with
  $F = \ln$ and $\tau = \ln 2$.
- `ex6_unique_commonBestProximityPt`, `ex6_isCommonBestProximityPt_witness`,
  `ex6_commonBestProximityPt_eq`: existence, uniqueness, and exact identification of the common
  best proximity point $(-1, 5)$.
- `ex6_not_proximallyFDominates`, `exists_proximallyFWeaklyDominates_not_proximallyFDominates`:
  failure of proximal $F$-dominance for all $F : \mathbb{R} \to \mathbb{R}$ and refutation of the
  converse of Proposition 1.
- `ex6_unique_commonBestProximityPt_of_injective_of_closed`, `existsUnique_commonFixedPt_half_id`,
  `existsUnique_commonBestProximityPt_cartesian_half_id`: non-vacuity witnesses for Theorem 4,
  Theorem 5, and Corollary 1.

## Source correspondence

- Specification file: `main.tex`
- Section 3 (`main.tex:171`) and `\label{ex22}` (Example 6, `main.tex:546-598`): `ex6Set`,
  `ex6PhiBase`, `ex6PsiBase`, `ex6Phi`, `ex6Psi`, `ex6_proximalSubset_left_eq`,
  `ex6_proximalSubset_right_eq`, `ex6_proximallyCommuting`, `ex6_continuous_phi`,
  `ex6_continuous_psi`, `ex6_image_subsets`, `ex6_proximallyFWeaklyDominates`,
  `ex6_unique_commonBestProximityPt`, `ex6_isCommonBestProximityPt_witness`,
  `ex6_commonBestProximityPt_eq`, `ex6_not_proximallyFDominates`,
  `exists_proximallyFWeaklyDominates_not_proximallyFDominates`.
- Non-vacuity instantiations of Section 3 Theorems 4 and 5 and Corollary 1:
  `ex6_unique_commonBestProximityPt_of_injective_of_closed`, `existsUnique_commonFixedPt_half_id`,
  `existsUnique_commonBestProximityPt_cartesian_half_id`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07831

private lemma continuous_cartesianLiftLeft {M : Type*} [TopologicalSpace M] {φ' : M → M}
    (hφ' : Continuous φ') : Continuous (cartesianLiftLeft φ') := by
  refine Continuous.subtype_mk ?_ _
  have hpair : Continuous fun p : cartesianLeft M ↦ ((1 : ℝ), φ' p.1.snd) :=
    continuous_const.prodMk (hφ'.comp ((WithLp.continuous_snd 2 ℝ M).comp continuous_subtype_val))
  have hlift : Continuous fun p : cartesianLeft M ↦ WithLp.toLp 2 ((1 : ℝ), φ' p.1.snd) :=
    (WithLp.prod_continuous_toLp 2 ℝ M).comp hpair
  simpa only [cartesianLiftLeft_apply] using hlift

private lemma cartesianLeft_dist_eq {M : Type*} [MetricSpace M] (p q : cartesianLeft M) :
    dist (p : WithLp 2 (ℝ × M)) q = dist p.1.snd q.1.snd := by
  rw [withLp2_prod_dist_eq, mem_cartesianLeft_iff.mp p.2, mem_cartesianLeft_iff.mp q.2]
  simp [Real.sqrt_sq dist_nonneg]

section Example6

/-- Underlying base set $M = \{x \in \mathbb{R} : x \le -1 \text{ or } 1 \le x\}$ of Example 6. -/
def ex6Set : Set ℝ :=
  {x : ℝ | x ≤ -1 ∨ 1 ≤ x}

/-- Definitional unfolding of `ex6Set`. -/
lemma ex6Set_def : ex6Set = {x : ℝ | x ≤ -1 ∨ 1 ≤ x} := by rfl

/-- Membership characterization for `ex6Set`. -/
@[simp, grind =]
lemma mem_ex6Set_iff {x : ℝ} : x ∈ ex6Set ↔ x ≤ -1 ∨ 1 ≤ x :=
  Iff.rfl

/-- `ex6Set` is nonempty (witnessed by $-1$). -/
theorem nonempty_ex6Set : ex6Set.Nonempty :=
  ⟨-1, mem_ex6Set_iff.mpr (Or.inl le_rfl)⟩

/-- `ex6Set` is closed in $\mathbb{R}$. -/
theorem isClosed_ex6Set : IsClosed ex6Set := by
  have heq : ex6Set = Set.Iic (-1 : ℝ) ∪ Set.Ici 1 := by
    ext x
    rfl
  rw [heq]
  exact isClosed_Iic.union isClosed_Ici

/-- Base map $\phi' : M \to M$ sending $x \le -1$ to $3$ and $x \ge 1$ to $5$. -/
noncomputable def ex6PhiBase (x : ex6Set) : ex6Set :=
  ⟨if (x : ℝ) ≤ -1 then 3 else 5, mem_ex6Set_iff.mpr (Or.inr (by split_ifs <;> norm_num))⟩

/-- Definitional unfolding of `ex6PhiBase`. -/
lemma ex6PhiBase_def :
    ex6PhiBase = fun x : ex6Set ↦
      ⟨if (x : ℝ) ≤ -1 then 3 else 5,
        mem_ex6Set_iff.mpr (Or.inr (by split_ifs <;> norm_num))⟩ := by rfl

/-- Evaluation formula for `ex6PhiBase` in $\mathbb{R}$. -/
@[simp, grind =]
lemma ex6PhiBase_apply (x : ex6Set) :
    (ex6PhiBase x : ℝ) = if (x : ℝ) ≤ -1 then 3 else 5 := by rfl

private lemma continuous_ex6PhiBase : Continuous ex6PhiBase := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
  have heq : ex6PhiBase y = ex6PhiBase x := by
    apply Subtype.ext
    rw [ex6PhiBase_apply, ex6PhiBase_apply]
    have hdist : |(y : ℝ) - (x : ℝ)| < 1 := by simpa only [Subtype.dist_eq, Real.dist_eq] using hy
    rcases x.2 with hx | hx <;> rcases y.2 with hy' | hy'
    · simp only [hx, hy', ↓reduceIte]
    · exfalso; linarith [abs_lt.mp hdist]
    · exfalso; linarith [abs_lt.mp hdist]
    · have hnx : ¬ ((x : ℝ) ≤ -1) := by linarith
      have hny : ¬ ((y : ℝ) ≤ -1) := by linarith
      simp only [hnx, hny, ↓reduceIte]
  simpa only [heq, dist_self] using hε

/-- Base map $\psi' : M \to M$ given by the identity $\psi'(x) = x$. -/
def ex6PsiBase : ex6Set → ex6Set := id

/-- Definitional unfolding of `ex6PsiBase`. -/
lemma ex6PsiBase_def : ex6PsiBase = (id : ex6Set → ex6Set) := by rfl

/-- Evaluation formula for `ex6PsiBase`. -/
@[simp, grind =]
lemma ex6PsiBase_apply (x : ex6Set) : ex6PsiBase x = x := by rfl

/-- Lifted mapping $\phi : S_1 \to S_2$ on `cartesianLeft ex6Set` induced by `ex6PhiBase`. -/
noncomputable def ex6Phi : cartesianLeft ex6Set → cartesianRight ex6Set :=
  cartesianLiftLeft ex6PhiBase

/-- Definitional unfolding of `ex6Phi`. -/
lemma ex6Phi_def : ex6Phi = cartesianLiftLeft ex6PhiBase := by rfl

/-- Evaluation formula for `ex6Phi` in `WithLp 2 (ℝ × ex6Set)`. -/
@[simp, grind =]
lemma ex6Phi_apply (p : cartesianLeft ex6Set) :
    (ex6Phi p : WithLp 2 (ℝ × ex6Set)) = WithLp.toLp 2 (1, ex6PhiBase p.1.snd) :=
  cartesianLiftLeft_apply ex6PhiBase p

/-- Lifted mapping $\psi : S_1 \to S_2$ on `cartesianLeft ex6Set` induced by `ex6PsiBase`. -/
def ex6Psi : cartesianLeft ex6Set → cartesianRight ex6Set :=
  cartesianLiftLeft ex6PsiBase

/-- Definitional unfolding of `ex6Psi`. -/
lemma ex6Psi_def : ex6Psi = cartesianLiftLeft ex6PsiBase := by rfl

/-- Evaluation formula for `ex6Psi` in `WithLp 2 (ℝ × ex6Set)`. -/
@[simp, grind =]
lemma ex6Psi_apply (p : cartesianLeft ex6Set) :
    (ex6Psi p : WithLp 2 (ℝ × ex6Set)) = WithLp.toLp 2 (1, p.1.snd) := by
  rw [ex6Psi_def, cartesianLiftLeft_apply, ex6PsiBase_apply]

/-- For Example 6, the left proximal subset $S_1^0$ equals $S_1$. -/
theorem ex6_proximalSubset_left_eq :
    Metric.proximalSubset (cartesianLeft ex6Set) (cartesianRight ex6Set) =
      cartesianLeft ex6Set := by
  have : Nonempty ex6Set := nonempty_ex6Set.to_subtype
  exact cartesian_proximalSubset_left_eq ex6Set

/-- For Example 6, the right proximal subset $S_2^0$ equals $S_2$. -/
theorem ex6_proximalSubset_right_eq :
    Metric.proximalSubset (cartesianRight ex6Set) (cartesianLeft ex6Set) =
      cartesianRight ex6Set := by
  have : Nonempty ex6Set := nonempty_ex6Set.to_subtype
  exact cartesian_proximalSubset_right_eq ex6Set

/-- The Example 6 mappings `ex6Phi` and `ex6Psi` commute proximally. -/
theorem ex6_proximallyCommuting : ProximallyCommuting ex6Phi ex6Psi := by
  rw [ex6Phi_def, ex6Psi_def, cartesian_proximallyCommuting_iff]
  intro x
  rfl

/-- The Example 6 mapping `ex6Phi` is continuous on $S_1 = S_1^0$. -/
theorem ex6_continuous_phi : Continuous ex6Phi :=
  continuous_cartesianLiftLeft continuous_ex6PhiBase

/-- The Example 6 mapping `ex6Psi` is continuous on $S_1 = S_1^0$. -/
theorem ex6_continuous_psi : Continuous ex6Psi :=
  continuous_cartesianLiftLeft continuous_id

/-- Image inclusions $\phi(S_1^0) \subseteq S_2^0$ and $\phi(S_1^0) \subseteq \psi(S_1^0)$ for
Example 6. -/
theorem ex6_image_subsets :
    imageOn ex6Phi
        (Metric.proximalSubset (cartesianLeft ex6Set) (cartesianRight ex6Set))
        (Metric.proximalSubset_subset _ _) ⊆
      Metric.proximalSubset (cartesianRight ex6Set) (cartesianLeft ex6Set) ∧
    imageOn ex6Phi
        (Metric.proximalSubset (cartesianLeft ex6Set) (cartesianRight ex6Set))
        (Metric.proximalSubset_subset _ _) ⊆
      imageOn ex6Psi
        (Metric.proximalSubset (cartesianLeft ex6Set) (cartesianRight ex6Set))
        (Metric.proximalSubset_subset _ _) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (mem_imageOn_iff _ _ _ _).mp hy
    rw [ex6_proximalSubset_right_eq, ← hx]
    exact (ex6Phi _).2
  · obtain ⟨x, hx⟩ := (mem_imageOn_iff _ _ _ _).mp hy
    have hy_mem : WithLp.toLp 2 (-1, ex6PhiBase x.1.snd) ∈
        Metric.proximalSubset (cartesianLeft ex6Set) (cartesianRight ex6Set) :=
      (Set.ext_iff.mp ex6_proximalSubset_left_eq _).mpr (mem_cartesianLeft_iff.mpr rfl)
    refine (mem_imageOn_iff _ _ _ _).mpr ⟨⟨WithLp.toLp 2 (-1, ex6PhiBase x.1.snd), hy_mem⟩, ?_⟩
    rw [← hx]
    simp only [ex6Phi_apply, ex6Psi_apply, WithLp.toLp_snd]

/-- In Example 6, `ex6Psi` $\ln$-weakly dominates `ex6Phi` proximally with shift $\tau = \ln 2$.
-/
theorem ex6_proximallyFWeaklyDominates :
    ProximallyFWeaklyDominates Real.log ex6Psi ex6Phi := by
  have : Nonempty ex6Set := nonempty_ex6Set.to_subtype
  rw [proximallyFWeaklyDominates_iff]
  refine ⟨isWardowskiFunction_real_log, Real.log 2, Real.log_pos one_lt_two, ?_⟩
  intro a₁ a₂ b₁ b₂ x₁ x₂ ha₁ ha₂ hb₁ hb₂ hne
  rw [cartesian_setInfDist_eq] at ha₁ ha₂ hb₁ hb₂
  have ha₁' : a₁.1.snd = ex6PhiBase x₁.1.snd := by
    have h := (cartesian_dist_eq_two_iff a₁ (ex6Phi x₁)).mp ha₁
    simpa only [ex6Phi_apply, WithLp.toLp_snd] using h
  have ha₂' : a₂.1.snd = ex6PhiBase x₂.1.snd := by
    have h := (cartesian_dist_eq_two_iff a₂ (ex6Phi x₂)).mp ha₂
    simpa only [ex6Phi_apply, WithLp.toLp_snd] using h
  have hb₁' : b₁.1.snd = x₁.1.snd := by
    have h := (cartesian_dist_eq_two_iff b₁ (ex6Psi x₁)).mp hb₁
    simpa only [ex6Psi_apply, WithLp.toLp_snd] using h
  have hb₂' : b₂.1.snd = x₂.1.snd := by
    have h := (cartesian_dist_eq_two_iff b₂ (ex6Psi x₂)).mp hb₂
    simpa only [ex6Psi_apply, WithLp.toLp_snd] using h
  have hsnd_ne : a₁.1.snd ≠ a₂.1.snd := fun heq ↦ hne (by
    apply Subtype.ext
    rw [WithLp.ext_iff]
    exact Prod.ext
      ((mem_cartesianLeft_iff.mp a₁.2).trans (mem_cartesianLeft_iff.mp a₂.2).symm) heq)
  have hda_hquad :
      dist (a₁ : WithLp 2 (ℝ × ex6Set)) a₂ = 2 ∧
        4 ≤ ciricQuadMax (a₁ : WithLp 2 (ℝ × ex6Set)) a₂ b₁ b₂ := by
    have ha₁_val : (a₁.1.snd : ℝ) = if (b₁.1.snd : ℝ) ≤ -1 then 3 else 5 := by
      rw [ha₁', ← hb₁', ex6PhiBase_apply]
    have ha₂_val : (a₂.1.snd : ℝ) = if (b₂.1.snd : ℝ) ≤ -1 then 3 else 5 := by
      rw [ha₂', ← hb₂', ex6PhiBase_apply]
    have hval_ne : (a₁.1.snd : ℝ) ≠ (a₂.1.snd : ℝ) := fun heq ↦ hsnd_ne (Subtype.ext heq)
    rcases b₁.1.snd.2 with hb₁_le | hb₁_ge <;> rcases b₂.1.snd.2 with hb₂_le | hb₂_ge
    · exfalso
      simp only [hb₁_le, hb₂_le, ↓reduceIte] at ha₁_val ha₂_val
      exact hval_ne (ha₁_val.trans ha₂_val.symm)
    · have hnb₂ : ¬ ((b₂.1.snd : ℝ) ≤ -1) := by linarith
      simp only [hb₁_le, hnb₂, ↓reduceIte] at ha₁_val ha₂_val
      refine ⟨?_, ?_⟩
      · rw [cartesianLeft_dist_eq, Subtype.dist_eq, Real.dist_eq, ha₁_val, ha₂_val]
        norm_num
      · have hle1 : (4 : ℝ) ≤ dist (a₁ : WithLp 2 (ℝ × ex6Set)) b₁ := by
          rw [cartesianLeft_dist_eq, Subtype.dist_eq, Real.dist_eq, ha₁_val]
          rw [abs_of_nonneg (by linarith)]
          linarith
        exact hle1.trans (dist_fst_le_ciricQuadMax (a₁ : WithLp 2 (ℝ × ex6Set)) a₂ b₁ b₂)
    · have hnb₁ : ¬ ((b₁.1.snd : ℝ) ≤ -1) := by linarith
      simp only [hnb₁, hb₂_le, ↓reduceIte] at ha₁_val ha₂_val
      refine ⟨?_, ?_⟩
      · rw [cartesianLeft_dist_eq, Subtype.dist_eq, Real.dist_eq, ha₁_val, ha₂_val]
        norm_num
      · have hle2 : (4 : ℝ) ≤ dist (a₂ : WithLp 2 (ℝ × ex6Set)) b₂ := by
          rw [cartesianLeft_dist_eq, Subtype.dist_eq, Real.dist_eq, ha₂_val]
          rw [abs_of_nonneg (by linarith)]
          linarith
        exact hle2.trans (dist_snd_le_ciricQuadMax (a₁ : WithLp 2 (ℝ × ex6Set)) a₂ b₁ b₂)
    · exfalso
      have hnb₁ : ¬ ((b₁.1.snd : ℝ) ≤ -1) := by linarith
      have hnb₂ : ¬ ((b₂.1.snd : ℝ) ≤ -1) := by linarith
      simp only [hnb₁, hnb₂, ↓reduceIte] at ha₁_val ha₂_val
      exact hval_ne (ha₁_val.trans ha₂_val.symm)
  rcases hda_hquad with ⟨hda, hquad⟩
  refine ⟨by linarith, ?_⟩
  rw [hda, ← Real.log_mul two_ne_zero two_ne_zero, show (2 : ℝ) * 2 = 4 by norm_num]
  exact Real.log_le_log (by norm_num) hquad

/-- Theorem 3 guarantees a unique common best proximity point for `ex6Phi` and `ex6Psi`. -/
theorem ex6_unique_commonBestProximityPt :
    ∃! xStar : cartesianLeft ex6Set, IsCommonBestProximityPt ex6Phi ex6Psi xStar := by
  have : Nonempty ex6Set := nonempty_ex6Set.to_subtype
  have : CompleteSpace ex6Set := isClosed_ex6Set.completeSpace_coe
  have hne : (Metric.proximalSubset (cartesianLeft ex6Set) (cartesianRight ex6Set)).Nonempty := by
    rw [ex6_proximalSubset_left_eq]
    exact ⟨WithLp.toLp 2 (-1, ⟨-1, mem_ex6Set_iff.mpr (Or.inl le_rfl)⟩),
      mem_cartesianLeft_iff.mpr rfl⟩
  have hclosed :
      IsClosed (Metric.proximalSubset (cartesianLeft ex6Set) (cartesianRight ex6Set)) := by
    rw [ex6_proximalSubset_left_eq]
    exact isClosed_cartesianLeft ex6Set
  exact existsUnique_commonBestProximityPt_of_continuous_of_closed hne hclosed
    ex6_proximallyCommuting ex6_proximallyFWeaklyDominates
    (continuous_restrictToImage ex6_continuous_phi _ _)
    (Continuous.hasSeqClosedGraph (continuous_restrictToImage ex6_continuous_psi _ _))
    ex6_image_subsets.1 ex6_image_subsets.2

/-- The explicit point $(-1, 5) \in S_1$ is a common best proximity point of `ex6Phi` and
`ex6Psi`. -/
theorem ex6_isCommonBestProximityPt_witness :
    IsCommonBestProximityPt ex6Phi ex6Psi
      ⟨WithLp.toLp 2 (-1, ⟨5, mem_ex6Set_iff.mpr (Or.inr (by norm_num))⟩),
        mem_cartesianLeft_iff.mpr rfl⟩ := by
  have : Nonempty ex6Set := nonempty_ex6Set.to_subtype
  rw [isCommonBestProximityPt_dist_iff, cartesian_setInfDist_eq]
  constructor
  · refine (cartesian_dist_eq_two_iff _ _).mpr ?_
    apply Subtype.ext
    simp only [ex6Phi_apply, WithLp.toLp_snd, ex6PhiBase_apply]
    norm_num
  · refine (cartesian_dist_eq_two_iff _ _).mpr ?_
    simp only [ex6Psi_apply, WithLp.toLp_snd]

/-- Any common best proximity point of `ex6Phi` and `ex6Psi` equals $(-1, 5)$. -/
theorem ex6_commonBestProximityPt_eq {xStar : cartesianLeft ex6Set}
    (hx : IsCommonBestProximityPt ex6Phi ex6Psi xStar) :
    xStar = ⟨WithLp.toLp 2 (-1, ⟨5, mem_ex6Set_iff.mpr (Or.inr (by norm_num))⟩),
      mem_cartesianLeft_iff.mpr rfl⟩ := by
  obtain ⟨_, -, hy_uniq⟩ := ex6_unique_commonBestProximityPt
  exact (hy_uniq xStar hx).trans (hy_uniq _ ex6_isCommonBestProximityPt_witness).symm

/-- In Example 6, `ex6Psi` does not $F$-dominate `ex6Phi` proximally for any
$F : \mathbb{R} \to \mathbb{R}$. -/
theorem ex6_not_proximallyFDominates (F : ℝ → ℝ) :
    ¬ ProximallyFDominates F ex6Psi ex6Phi := by
  intro hdom
  rw [proximallyFDominates_iff] at hdom
  rcases hdom with ⟨-, τ, hτ, hbound⟩
  have : Nonempty ex6Set := nonempty_ex6Set.to_subtype
  let x₁ : cartesianLeft ex6Set :=
    ⟨WithLp.toLp 2 (-1, ⟨-1, mem_ex6Set_iff.mpr (Or.inl le_rfl)⟩),
      mem_cartesianLeft_iff.mpr rfl⟩
  let x₂ : cartesianLeft ex6Set :=
    ⟨WithLp.toLp 2 (-1, ⟨1, mem_ex6Set_iff.mpr (Or.inr le_rfl)⟩),
      mem_cartesianLeft_iff.mpr rfl⟩
  let a₁ : cartesianLeft ex6Set :=
    ⟨WithLp.toLp 2 (-1, ⟨3, mem_ex6Set_iff.mpr (Or.inr (by norm_num))⟩),
      mem_cartesianLeft_iff.mpr rfl⟩
  let a₂ : cartesianLeft ex6Set :=
    ⟨WithLp.toLp 2 (-1, ⟨5, mem_ex6Set_iff.mpr (Or.inr (by norm_num))⟩),
      mem_cartesianLeft_iff.mpr rfl⟩
  have ha₁ : dist (a₁ : WithLp 2 (ℝ × ex6Set)) (ex6Phi x₁) =
      Metric.setInfDist (cartesianLeft ex6Set) (cartesianRight ex6Set) := by
    rw [cartesian_setInfDist_eq]
    refine (cartesian_dist_eq_two_iff _ _).mpr ?_
    apply Subtype.ext
    simp only [a₁, x₁, ex6Phi_apply, WithLp.toLp_snd, ex6PhiBase_apply]
    norm_num
  have ha₂ : dist (a₂ : WithLp 2 (ℝ × ex6Set)) (ex6Phi x₂) =
      Metric.setInfDist (cartesianLeft ex6Set) (cartesianRight ex6Set) := by
    rw [cartesian_setInfDist_eq]
    refine (cartesian_dist_eq_two_iff _ _).mpr ?_
    apply Subtype.ext
    simp only [a₂, x₂, ex6Phi_apply, WithLp.toLp_snd, ex6PhiBase_apply]
    norm_num
  have hb₁ : dist (x₁ : WithLp 2 (ℝ × ex6Set)) (ex6Psi x₁) =
      Metric.setInfDist (cartesianLeft ex6Set) (cartesianRight ex6Set) := by
    rw [cartesian_setInfDist_eq]
    exact (cartesian_dist_eq_two_iff _ _).mpr (by simp only [ex6Psi_apply, WithLp.toLp_snd])
  have hb₂ : dist (x₂ : WithLp 2 (ℝ × ex6Set)) (ex6Psi x₂) =
      Metric.setInfDist (cartesianLeft ex6Set) (cartesianRight ex6Set) := by
    rw [cartesian_setInfDist_eq]
    exact (cartesian_dist_eq_two_iff _ _).mpr (by simp only [ex6Psi_apply, WithLp.toLp_snd])
  have hne : a₁ ≠ a₂ := fun heq ↦ by
    have h := congrArg (fun p : cartesianLeft ex6Set ↦ (p.1.snd : ℝ)) heq
    norm_num [a₁, a₂] at h
  obtain ⟨-, hle⟩ := hbound a₁ a₂ x₁ x₂ x₁ x₂ ha₁ ha₂ hb₁ hb₂ hne
  have hda : dist (a₁ : WithLp 2 (ℝ × ex6Set)) a₂ = 2 := by
    rw [cartesianLeft_dist_eq, Subtype.dist_eq, Real.dist_eq]
    norm_num [a₁, a₂]
  have hdb : dist (x₁ : WithLp 2 (ℝ × ex6Set)) x₂ = 2 := by
    rw [cartesianLeft_dist_eq, Subtype.dist_eq, Real.dist_eq]
    norm_num [x₁, x₂]
  rw [hda, hdb] at hle
  linarith

/-- Converse failure of Proposition 1: there exists a pair of mappings on nonempty subsets of a
complete metric space where $\psi$ $F$-weakly dominates $\phi$ proximally for $F = \ln$, yet $\psi$
never $F$-dominates $\phi$ proximally for any $F : \mathbb{R} \to \mathbb{R}$. -/
theorem exists_proximallyFWeaklyDominates_not_proximallyFDominates :
    ∃ (M : Type) (_ : MetricSpace M) (_ : CompleteSpace M)
      (S₁ S₂ : Set M) (_ : S₁.Nonempty) (_ : S₂.Nonempty) (φ ψ : S₁ → S₂),
      (∃ F : ℝ → ℝ, ProximallyFWeaklyDominates F ψ φ) ∧
        ∀ F : ℝ → ℝ, ¬ ProximallyFDominates F ψ φ := by
  have : Nonempty ex6Set := nonempty_ex6Set.to_subtype
  have : CompleteSpace ex6Set := isClosed_ex6Set.completeSpace_coe
  have hS₁ : (cartesianLeft ex6Set).Nonempty :=
    ⟨WithLp.toLp 2 (-1, ⟨-1, mem_ex6Set_iff.mpr (Or.inl le_rfl)⟩),
      mem_cartesianLeft_iff.mpr rfl⟩
  have hS₂ : (cartesianRight ex6Set).Nonempty :=
    ⟨WithLp.toLp 2 (1, ⟨-1, mem_ex6Set_iff.mpr (Or.inl le_rfl)⟩),
      mem_cartesianRight_iff.mpr rfl⟩
  exact ⟨WithLp 2 (ℝ × ex6Set), inferInstance, inferInstance,
    cartesianLeft ex6Set, cartesianRight ex6Set, hS₁, hS₂, ex6Phi, ex6Psi,
    ⟨Real.log, ex6_proximallyFWeaklyDominates⟩, ex6_not_proximallyFDominates⟩

end Example6

section NonVacuityWitnesses

/-- Non-vacuity witness for Theorem 4 (`existsUnique_commonBestProximityPt_of_injective_of_closed`):
in Example 6, `restrictToImage ex6Psi ...` is injective, the pullback `proximalPullback` has a
sequentially closed graph, and Theorem 4 yields the unique common best proximity point. -/
theorem ex6_unique_commonBestProximityPt_of_injective_of_closed :
    ∃! xStar : cartesianLeft ex6Set, IsCommonBestProximityPt ex6Phi ex6Psi xStar := by
  have : Nonempty ex6Set := nonempty_ex6Set.to_subtype
  have : CompleteSpace ex6Set := isClosed_ex6Set.completeSpace_coe
  have hne : (Metric.proximalSubset (cartesianLeft ex6Set) (cartesianRight ex6Set)).Nonempty := by
    rw [ex6_proximalSubset_left_eq]
    exact ⟨WithLp.toLp 2 (-1, ⟨-1, mem_ex6Set_iff.mpr (Or.inl le_rfl)⟩),
      mem_cartesianLeft_iff.mpr rfl⟩
  have hclosed :
      IsClosed (Metric.proximalSubset (cartesianLeft ex6Set) (cartesianRight ex6Set)) := by
    rw [ex6_proximalSubset_left_eq]
    exact isClosed_cartesianLeft ex6Set
  have hψ_inj :
      Function.Injective
        (restrictToImage ex6Psi
          (Metric.proximalSubset (cartesianLeft ex6Set) (cartesianRight ex6Set))
          (Metric.proximalSubset_subset _ _)) := by
    rw [restrictToImage_injective_iff]
    intro x₁ x₂ heq
    have hsnd := congrArg (fun q : cartesianRight ex6Set ↦ q.1.snd) heq
    simp only [ex6Psi_apply, WithLp.toLp_snd] at hsnd
    apply Subtype.ext
    rw [WithLp.ext_iff]
    exact Prod.ext
      ((mem_cartesianLeft_iff.mp (Metric.proximalSubset_subset _ _ x₁.2)).trans
        (mem_cartesianLeft_iff.mp (Metric.proximalSubset_subset _ _ x₂.2)).symm)
      hsnd
  have hξ_closed :
      HasSeqClosedGraph
        (proximalPullback ex6Phi ex6Psi
          (Metric.proximalSubset (cartesianLeft ex6Set) (cartesianRight ex6Set))
          (Metric.proximalSubset_subset _ _) ex6_image_subsets.2) := by
    let S₁0 : Set (WithLp 2 (ℝ × ex6Set)) :=
      Metric.proximalSubset (cartesianLeft ex6Set) (cartesianRight ex6Set)
    let f : S₁0 → S₁0 := fun x ↦ ⟨WithLp.toLp 2 (-1, ex6PhiBase x.1.snd),
      (Set.ext_iff.mp ex6_proximalSubset_left_eq _).mpr (mem_cartesianLeft_iff.mpr rfl)⟩
    have hpull_eq :
        proximalPullback ex6Phi ex6Psi S₁0 (Metric.proximalSubset_subset _ _)
          ex6_image_subsets.2 = f := by
      ext1 x
      refine proximalPullback_eq_of_eq ex6_image_subsets.2 hψ_inj ?_
      apply Subtype.ext
      simp only [ex6Phi_apply, ex6Psi_apply, f, WithLp.toLp_snd]
    have hf_cont : Continuous f := by
      refine Continuous.subtype_mk ?_ _
      have hpair : Continuous fun x : S₁0 ↦ ((-1 : ℝ), ex6PhiBase x.1.snd) :=
        continuous_const.prodMk
          (continuous_ex6PhiBase.comp
            ((WithLp.continuous_snd 2 ℝ ex6Set).comp continuous_subtype_val))
      exact (WithLp.prod_continuous_toLp 2 ℝ ex6Set).comp hpair
    rw [hpull_eq]
    exact Continuous.hasSeqClosedGraph hf_cont
  exact existsUnique_commonBestProximityPt_of_injective_of_closed hne hclosed
    ex6_proximallyCommuting ex6_proximallyFWeaklyDominates hψ_inj
    ex6_image_subsets.1 ex6_image_subsets.2 hξ_closed

/-- Non-vacuity witness for Theorem 5 (`existsUnique_commonFixedPt_of_continuous_of_closed`):
the halving map $x \mapsto x / 2$ and the identity `id` on $\mathbb{R}$ admit a unique common
fixed point ($0$) with $F = \ln$. -/
theorem existsUnique_commonFixedPt_half_id :
    ∃! xStar : ℝ,
      Function.IsFixedPt (fun x : ℝ ↦ x / 2) xStar ∧ Function.IsFixedPt id xStar := by
  refine existsUnique_commonFixedPt_of_continuous_of_closed (fun _ ↦ rfl)
    (fWeaklyDominates_id_iff_isFWeakContraction.mpr isFWeakContraction_half)
    (continuous_id.div_const 2) (Continuous.hasSeqClosedGraph continuous_id) ?_
  rw [Set.range_id]
  exact Set.subset_univ _

/-- Non-vacuity witness for Corollary 1
(`existsUnique_commonBestProximityPt_of_proximallyFDominates`): on `WithLp 2 (ℝ × ℝ)`, the lifted
halving map and lifted identity between the disjoint slices `cartesianLeft ℝ` and
`cartesianRight ℝ` (at distance $2 > 0$) satisfy proximal $\ln$-dominance with $\tau = \ln 2$ and
admit a unique common best proximity point. -/
theorem existsUnique_commonBestProximityPt_cartesian_half_id :
    ∃! xStar : cartesianLeft ℝ,
      IsCommonBestProximityPt
        (cartesianLiftLeft (fun x : ℝ ↦ x / 2)) (cartesianLiftLeft (id : ℝ → ℝ)) xStar := by
  have hne : (Metric.proximalSubset (cartesianLeft ℝ) (cartesianRight ℝ)).Nonempty := by
    rw [cartesian_proximalSubset_left_eq]
    exact ⟨WithLp.toLp 2 (-1, 0), mem_cartesianLeft_iff.mpr rfl⟩
  have hclosed : IsClosed (Metric.proximalSubset (cartesianLeft ℝ) (cartesianRight ℝ)) := by
    rw [cartesian_proximalSubset_left_eq]
    exact isClosed_cartesianLeft ℝ
  have hcomm : ProximallyCommuting
      (cartesianLiftLeft (fun x : ℝ ↦ x / 2)) (cartesianLiftLeft (id : ℝ → ℝ)) :=
    (cartesian_proximallyCommuting_iff _ _).mpr fun _ ↦ rfl
  have hdom : ProximallyFDominates Real.log
      (cartesianLiftLeft (id : ℝ → ℝ)) (cartesianLiftLeft (fun x : ℝ ↦ x / 2)) := by
    rw [proximallyFDominates_iff]
    refine ⟨isWardowskiFunction_real_log, Real.log 2, Real.log_pos one_lt_two, ?_⟩
    intro a₁ a₂ b₁ b₂ x₁ x₂ ha₁ ha₂ hb₁ hb₂ hne_a
    rw [cartesian_setInfDist_eq] at ha₁ ha₂ hb₁ hb₂
    have ha₁' : a₁.1.snd = x₁.1.snd / 2 := by
      have h := (cartesian_dist_eq_two_iff a₁ _).mp ha₁
      simpa only [cartesianLiftLeft_apply, WithLp.toLp_snd] using h
    have ha₂' : a₂.1.snd = x₂.1.snd / 2 := by
      have h := (cartesian_dist_eq_two_iff a₂ _).mp ha₂
      simpa only [cartesianLiftLeft_apply, WithLp.toLp_snd] using h
    have hb₁' : b₁.1.snd = x₁.1.snd := by
      have h := (cartesian_dist_eq_two_iff b₁ _).mp hb₁
      simpa only [cartesianLiftLeft_apply, WithLp.toLp_snd, id_eq] using h
    have hb₂' : b₂.1.snd = x₂.1.snd := by
      have h := (cartesian_dist_eq_two_iff b₂ _).mp hb₂
      simpa only [cartesianLiftLeft_apply, WithLp.toLp_snd, id_eq] using h
    have hda_pos : 0 < dist (a₁ : WithLp 2 (ℝ × ℝ)) a₂ :=
      dist_pos.mpr (Subtype.coe_ne_coe.mpr hne_a)
    have hdb_eq : dist (b₁ : WithLp 2 (ℝ × ℝ)) b₂ = 2 * dist (a₁ : WithLp 2 (ℝ × ℝ)) a₂ := by
      rw [cartesianLeft_dist_eq, cartesianLeft_dist_eq, Real.dist_eq, Real.dist_eq,
        ha₁', ha₂', hb₁', hb₂']
      rw [show x₁.1.snd / 2 - x₂.1.snd / 2 = (x₁.1.snd - x₂.1.snd) / 2 by ring,
        abs_div, abs_two]
      ring
    have hdb_pos : 0 < dist (b₁ : WithLp 2 (ℝ × ℝ)) b₂ := by linarith
    have hb_ne : b₁ ≠ b₂ := fun heq ↦ by
      rw [heq, dist_self] at hdb_pos
      exact lt_irrefl 0 hdb_pos
    refine ⟨hb_ne, ?_⟩
    rw [hdb_eq, Real.log_mul two_ne_zero hda_pos.ne']
  have hφ_cont : Continuous (cartesianLiftLeft (fun x : ℝ ↦ x / 2)) :=
    continuous_cartesianLiftLeft (continuous_id.div_const 2)
  have hψ_cont : Continuous (cartesianLiftLeft (id : ℝ → ℝ)) :=
    continuous_cartesianLiftLeft continuous_id
  have hφ_right : imageOn (cartesianLiftLeft (fun x : ℝ ↦ x / 2))
        (Metric.proximalSubset (cartesianLeft ℝ) (cartesianRight ℝ))
        (Metric.proximalSubset_subset _ _) ⊆
      Metric.proximalSubset (cartesianRight ℝ) (cartesianLeft ℝ) := by
    intro y hy
    obtain ⟨x, hx⟩ := (mem_imageOn_iff _ _ _ _).mp hy
    rw [cartesian_proximalSubset_right_eq, ← hx]
    exact (cartesianLiftLeft (fun x : ℝ ↦ x / 2) _).2
  have hφ_ψ : imageOn (cartesianLiftLeft (fun x : ℝ ↦ x / 2))
        (Metric.proximalSubset (cartesianLeft ℝ) (cartesianRight ℝ))
        (Metric.proximalSubset_subset _ _) ⊆
      imageOn (cartesianLiftLeft (id : ℝ → ℝ))
        (Metric.proximalSubset (cartesianLeft ℝ) (cartesianRight ℝ))
        (Metric.proximalSubset_subset _ _) := by
    intro y hy
    obtain ⟨x, hx⟩ := (mem_imageOn_iff _ _ _ _).mp hy
    have hy_mem : WithLp.toLp 2 (-1, x.1.snd / 2) ∈
        Metric.proximalSubset (cartesianLeft ℝ) (cartesianRight ℝ) :=
      (Set.ext_iff.mp (cartesian_proximalSubset_left_eq ℝ) _).mpr (mem_cartesianLeft_iff.mpr rfl)
    refine (mem_imageOn_iff _ _ _ _).mpr ⟨⟨WithLp.toLp 2 (-1, x.1.snd / 2), hy_mem⟩, ?_⟩
    rw [← hx]
    simp only [cartesianLiftLeft_apply, WithLp.toLp_snd, id_eq]
  exact existsUnique_commonBestProximityPt_of_proximallyFDominates hne hclosed hcomm hdom
    hφ_cont hψ_cont hφ_right hφ_ψ

end NonVacuityWitnesses

end Papers.arxiv_2204_07831

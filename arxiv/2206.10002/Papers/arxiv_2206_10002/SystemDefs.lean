module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Aydin and Nazim I. Mahmudov, "The $\mu$-neutral fractional multi-delayed
   differential equations", arXiv:2206.10002v1 (2022-06-20), https://arxiv.org/abs/2206.10002.
   Copyright (c) 2022 Mustafa Aydin and Nazim I. Mahmudov, licensed under Creative Commons
   Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.FractionalCalculus.PsiVolterra

/-!
# $\mu$-Neutral Fractional Multi-Delayed Differential Systems and Solution Predicates

Defines the delay radius, neutral difference operator, linear and semilinear right-hand sides,
regularized $\psi$-Riemann–Liouville solution predicates, Ulam–Hyers residual and stability
predicates, Volterra integral equivalences, $C^1$ Caputo bridges, Ulam–Hyers perturbation
extraction, and linear superposition for $\mu$-neutral fractional multi-delayed differential
equations on a real Banach space $E$.

## Main declarations

- `Papers.arxiv_2206_10002.delayRadius`, `Papers.arxiv_2206_10002.delayRadius_nonneg`,
  `Papers.arxiv_2206_10002.le_delayRadius`, `Papers.arxiv_2206_10002.delayRadius_pos`,
  `Papers.arxiv_2206_10002.delayRadius_eq_zero_of_isEmpty`.
- `Papers.arxiv_2206_10002.neutralDiff`, `Papers.arxiv_2206_10002.neutralLinearRhs`,
  `Papers.arxiv_2206_10002.neutralSemilinearRhs`,
  `Papers.arxiv_2206_10002.continuousOn_neutralDiff`,
  `Papers.arxiv_2206_10002.continuousOn_neutralLinearRhs`,
  `Papers.arxiv_2206_10002.continuousOn_neutralSemilinearRhs`,
  `Papers.arxiv_2206_10002.neutralDiff_add`, `Papers.arxiv_2206_10002.neutralDiff_sub`,
  `Papers.arxiv_2206_10002.neutralDiff_smul`, `Papers.arxiv_2206_10002.neutralDiff_congr_on`.
- `Papers.arxiv_2206_10002.IsLinearNeutralSol`,
  `Papers.arxiv_2206_10002.IsSemilinearNeutralSol`,
  `Papers.arxiv_2206_10002.IsUlamHyersResidual`, `Papers.arxiv_2206_10002.IsUlamHyersStable`,
  `Papers.arxiv_2206_10002.isUlamHyersStable_weak`.
- `Papers.arxiv_2206_10002.isLinearNeutralSol_of_contDiffOn`,
  `Papers.arxiv_2206_10002.isLinearNeutralSol_iff_volterra`,
  `Papers.arxiv_2206_10002.isSemilinearNeutralSol_iff_volterra`,
- `Papers.arxiv_2206_10002.isUlamHyersResidual_of_contDiffOn`,
  `Papers.arxiv_2206_10002.isUlamHyersResidual_exists_perturbation`,
  `Papers.arxiv_2206_10002.isUlamHyersResidual_iff_exists_perturbation`,
  `Papers.arxiv_2206_10002.isLinearNeutralSol_add_of_zero`.

## Source correspondence

* `main.tex` (`arXiv:2206.10002v1`, Section 1–2):
  - Eq. (4): `IsLinearNeutralSol`, `isLinearNeutralSol_iff_volterra`,
    `isLinearNeutralSol_of_contDiffOn`, `isLinearNeutralSol_add_of_zero`.
  - Eq. (5): `IsSemilinearNeutralSol`, `isSemilinearNeutralSol_iff_volterra`.
  - Definition 13 & Eq. (12): `IsUlamHyersResidual`, `IsUlamHyersStable`,
    `isUlamHyersStable_weak`.
  - Remark 14: `isUlamHyersResidual_of_contDiffOn`,
    `isUlamHyersResidual_exists_perturbation`, `isUlamHyersResidual_iff_exists_perturbation`.

## Formalization notes

- In Definition 13 (`main.tex`), the stability constant $\eta > 0$ is placed existentially after
  $(\varepsilon, w)$ and continuity is written on $[0, T]$ rather than $[-r, T]$. Here
  `IsUlamHyersStable` uses the uniform $(\exists \eta > 0, \forall \varepsilon > 0, \forall w)$
  quantifier order established in the main stability proof, and `isUlamHyersStable_weak` derives the
  per-$(\varepsilon, w)$ quantifier order.
- In Remark 14 (`main.tex`), the residual perturbation $z$ is asserted to satisfy
  $z \in C^1([0, T], \mathbb{R}^n)$ and $\|z(t)\| < \varepsilon$; when the residual inequality
  holds with equality $\| \dots \| = \varepsilon$ or $w$ is merely $C^1$, the perturbation only
  satisfies $z \in C([0, T], E)$ and $\|z(t)\| \le \varepsilon$, as formalized in
  `isUlamHyersResidual_exists_perturbation` and the full biconditional
  `isUlamHyersResidual_iff_exists_perturbation`.
-/

namespace Papers.arxiv_2206_10002

public section

open Filter FractionalCalculus MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Delay Radius -/

section DelayRadius

/-- Delay radius $r = \max(\{0\} \cup \{r_m : m \in \mathrm{Fin}\, d\})$ for a delay tuple
`r : Fin d → ℝ`. -/
@[expose] def delayRadius {d : ℕ} (r : Fin d → ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin d)).sup fun m ↦ Real.toNNReal (r m) : NNReal) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2206_10002.delayRadius`. -/
lemma delayRadius_def {d : ℕ} (r : Fin d → ℝ) :
    delayRadius r =
      (((Finset.univ : Finset (Fin d)).sup fun m ↦ Real.toNNReal (r m) : NNReal) : ℝ) := rfl

/-- The delay radius is always nonnegative. -/
theorem delayRadius_nonneg {d : ℕ} (r : Fin d → ℝ) : 0 ≤ delayRadius r := by
  rw [delayRadius_def]
  exact NNReal.coe_nonneg _

/-- Every delay `r m` is bounded above by `delayRadius r`. -/
theorem le_delayRadius {d : ℕ} (r : Fin d → ℝ) (m : Fin d) : r m ≤ delayRadius r := by
  have hle : (Real.toNNReal (r m) : ℝ) ≤ delayRadius r := by
    rw [delayRadius_def, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun k ↦ Real.toNNReal (r k)) (Finset.mem_univ m)
  exact (le_max_left (r m) 0).trans (by simpa [Real.coe_toNNReal'] using hle)

/-- Characterization of upper bounds `delayRadius r ≤ c` for `0 ≤ c`. -/
theorem delayRadius_le_iff {d : ℕ} {r : Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    delayRadius r ≤ c ↔ ∀ m : Fin d, r m ≤ c := by
  rw [delayRadius_def]
  constructor
  · intro h m
    exact (le_delayRadius r m).trans h
  · intro hm
    rw [← Real.coe_toNNReal c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro m _
    exact Real.toNNReal_le_toNNReal (hm m)

/-- If at least one delay `r m` is strictly positive, then `0 < delayRadius r`. -/
theorem delayRadius_pos {d : ℕ} {r : Fin d → ℝ} (h : ∃ m : Fin d, 0 < r m) :
    0 < delayRadius r := by
  obtain ⟨m, hm⟩ := h
  exact hm.trans_le (le_delayRadius r m)

/-- If `d ≠ 0` and all delays are strictly positive, then `0 < delayRadius r`. -/
theorem delayRadius_pos_of_forall {d : ℕ} [NeZero d] {r : Fin d → ℝ}
    (hr : ∀ m : Fin d, 0 < r m) : 0 < delayRadius r :=
  delayRadius_pos ⟨0, hr 0⟩

/-- When `Fin d` is empty (`d = 0`), the delay radius equals `0`. -/
@[simp, grind =] theorem delayRadius_eq_zero_of_isEmpty {d : ℕ} [IsEmpty (Fin d)]
    (r : Fin d → ℝ) : delayRadius r = 0 := by
  rw [delayRadius_def, Finset.univ_eq_empty, Finset.sup_empty]; rfl

end DelayRadius

/-! ### 2. Neutral Difference and Right-Hand-Side Operators -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Neutral difference operator $w(t) - \sum_{m=0}^{d-1} A_m w(t - r_m)$. -/
@[expose] def neutralDiff {d : ℕ} (r : Fin d → ℝ) (A : Fin d → (E →L[ℝ] E)) (w : ℝ → E)
    (t : ℝ) : E :=
  w t - ∑ m : Fin d, A m (w (t - r m))

/-- Definitional unfolding of `Papers.arxiv_2206_10002.neutralDiff`. -/
lemma neutralDiff_def {d : ℕ} (r : Fin d → ℝ) (A : Fin d → (E →L[ℝ] E)) (w : ℝ → E)
    (t : ℝ) : neutralDiff r A w t = w t - ∑ m : Fin d, A m (w (t - r m)) := rfl

/-- Linear right-hand side operator $B w(t) + \sum_{m=0}^{d-1} F_m w(t - r_m) + g(t)$. -/
@[expose] def neutralLinearRhs {d : ℕ} (r : Fin d → ℝ) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (g : ℝ → E) (w : ℝ → E) (t : ℝ) : E :=
  B (w t) + ∑ m : Fin d, F m (w (t - r m)) + g t

/-- Definitional unfolding of `Papers.arxiv_2206_10002.neutralLinearRhs`. -/
lemma neutralLinearRhs_def {d : ℕ} (r : Fin d → ℝ) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (g : ℝ → E) (w : ℝ → E) (t : ℝ) :
    neutralLinearRhs r B F g w t = B (w t) + ∑ m : Fin d, F m (w (t - r m)) + g t := rfl

/-- Semilinear right-hand side operator
$B w(t) + \sum_{m=0}^{d-1} F_m w(t - r_m) + g(t, w(t))$. -/
@[expose] def neutralSemilinearRhs {d : ℕ} (r : Fin d → ℝ) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (g : ℝ → E → E) (w : ℝ → E) (t : ℝ) : E :=
  B (w t) + ∑ m : Fin d, F m (w (t - r m)) + g t (w t)

/-- Definitional unfolding of `Papers.arxiv_2206_10002.neutralSemilinearRhs`. -/
lemma neutralSemilinearRhs_def {d : ℕ} (r : Fin d → ℝ) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (g : ℝ → E → E) (w : ℝ → E) (t : ℝ) :
    neutralSemilinearRhs r B F g w t =
      B (w t) + ∑ m : Fin d, F m (w (t - r m)) + g t (w t) := rfl

private lemma continuousOn_delay_sum {d : ℕ} {T : ℝ} {r : Fin d → ℝ}
    (M : Fin d → (E →L[ℝ] E)) {w : ℝ → E}
    (hw : ContinuousOn w (Icc (-delayRadius r) T)) (hr : ∀ m : Fin d, 0 ≤ r m) :
    ContinuousOn (fun t ↦ ∑ m : Fin d, M m (w (t - r m))) (Icc 0 T) := by
  refine continuousOn_finsetSum Finset.univ fun m _ ↦ ?_
  refine (M m).continuous.comp_continuousOn ?_
  refine hw.comp (continuousOn_id.sub continuousOn_const) fun t ht ↦ ?_
  exact ⟨by linarith [ht.1, le_delayRadius r m], by linarith [ht.2, hr m]⟩

omit [NormedSpace ℝ E] in
private lemma continuousOn_Icc_mono_delay {d : ℕ} {T : ℝ} {r : Fin d → ℝ} {w : ℝ → E}
    (hw : ContinuousOn w (Icc (-delayRadius r) T)) : ContinuousOn w (Icc 0 T) :=
  hw.mono (Icc_subset_Icc_left (neg_nonpos.mpr (delayRadius_nonneg r)))

/-- Continuity of `neutralDiff r A w` on `[0, T]` when `w` is continuous on `[-r, T]` and all
delays are nonnegative. -/
theorem continuousOn_neutralDiff {d : ℕ} {T : ℝ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) {w : ℝ → E}
    (hw : ContinuousOn w (Icc (-delayRadius r) T)) (hr : ∀ m : Fin d, 0 ≤ r m) :
    ContinuousOn (neutralDiff r A w) (Icc 0 T) := by
  rw [show neutralDiff r A w = fun t ↦ w t - ∑ m : Fin d, A m (w (t - r m)) from
    funext (neutralDiff_def r A w)]
  exact (continuousOn_Icc_mono_delay hw).sub (continuousOn_delay_sum A hw hr)

/-- Continuity of `neutralLinearRhs r B F g w` on `[0, T]` when `w` is continuous on `[-r, T]`,
all delays are nonnegative, and `g` is continuous on `[0, T]`. -/
theorem continuousOn_neutralLinearRhs {d : ℕ} {T : ℝ} {r : Fin d → ℝ}
    (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {g w : ℝ → E}
    (hw : ContinuousOn w (Icc (-delayRadius r) T)) (hr : ∀ m : Fin d, 0 ≤ r m)
    (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (neutralLinearRhs r B F g w) (Icc 0 T) := by
  rw [show neutralLinearRhs r B F g w = fun t ↦ B (w t) + ∑ m : Fin d, F m (w (t - r m)) + g t
    from funext (neutralLinearRhs_def r B F g w)]
  exact ((B.continuous.comp_continuousOn (continuousOn_Icc_mono_delay hw)).add
    (continuousOn_delay_sum F hw hr)).add hg

/-- Continuity of `neutralSemilinearRhs r B F g w` on `[0, T]` when `w` is continuous on
`[-r, T]`, all delays are nonnegative, and `t ↦ g t (w t)` is continuous on `[0, T]`. -/
theorem continuousOn_neutralSemilinearRhs {d : ℕ} {T : ℝ} {r : Fin d → ℝ}
    (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {g : ℝ → E → E} {w : ℝ → E}
    (hw : ContinuousOn w (Icc (-delayRadius r) T)) (hr : ∀ m : Fin d, 0 ≤ r m)
    (hg : ContinuousOn (fun t ↦ g t (w t)) (Icc 0 T)) :
    ContinuousOn (neutralSemilinearRhs r B F g w) (Icc 0 T) := by
  rw [show neutralSemilinearRhs r B F g w =
      fun t ↦ B (w t) + ∑ m : Fin d, F m (w (t - r m)) + g t (w t)
    from funext (neutralSemilinearRhs_def r B F g w)]
  exact ((B.continuous.comp_continuousOn (continuousOn_Icc_mono_delay hw)).add
    (continuousOn_delay_sum F hw hr)).add hg

/-- Continuity of `neutralSemilinearRhs r B F g w` on `[0, T]` from joint continuity of `g` on
`[0, T] × E`. -/
theorem continuousOn_neutralSemilinearRhs_prod {d : ℕ} {T : ℝ} {r : Fin d → ℝ}
    (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {g : ℝ → E → E} {w : ℝ → E}
    (hw : ContinuousOn w (Icc (-delayRadius r) T)) (hr : ∀ m : Fin d, 0 ≤ r m)
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (neutralSemilinearRhs r B F g w) (Icc 0 T) :=
  continuousOn_neutralSemilinearRhs B F hw hr
    (hg.comp (continuousOn_id.prodMk (continuousOn_Icc_mono_delay hw))
      fun _ ht ↦ ⟨ht, mem_univ _⟩)

@[simp, grind =] theorem neutralDiff_zero {d : ℕ} (r : Fin d → ℝ) (A : Fin d → (E →L[ℝ] E)) :
    neutralDiff r A (0 : ℝ → E) = 0 := by
  ext t; simp [neutralDiff_def]

@[simp, grind =] theorem neutralDiff_neg {d : ℕ} (r : Fin d → ℝ) (A : Fin d → (E →L[ℝ] E))
    (w : ℝ → E) : neutralDiff r A (-w) = -neutralDiff r A w := by
  ext t; simp [neutralDiff_def, map_neg, Finset.sum_neg_distrib]; abel

/-- Additivity of `neutralDiff r A` in the state trajectory `w`. -/
theorem neutralDiff_add {d : ℕ} (r : Fin d → ℝ) (A : Fin d → (E →L[ℝ] E))
    (w₁ w₂ : ℝ → E) :
    neutralDiff r A (w₁ + w₂) = neutralDiff r A w₁ + neutralDiff r A w₂ := by
  ext t
  simp only [neutralDiff_def, Pi.add_apply, map_add, Finset.sum_add_distrib]
  abel

/-- Subtraction compatibility of `neutralDiff r A` in the state trajectory `w`. -/
theorem neutralDiff_sub {d : ℕ} (r : Fin d → ℝ) (A : Fin d → (E →L[ℝ] E))
    (w₁ w₂ : ℝ → E) :
    neutralDiff r A (w₁ - w₂) = neutralDiff r A w₁ - neutralDiff r A w₂ := by
  ext t
  simp only [neutralDiff_def, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
  abel

/-- Scalar homogeneity of `neutralDiff r A` in the state trajectory `w`. -/
theorem neutralDiff_smul {d : ℕ} (r : Fin d → ℝ) (A : Fin d → (E →L[ℝ] E))
    (c : ℝ) (w : ℝ → E) :
    neutralDiff r A (c • w) = c • neutralDiff r A w := by
  ext t
  simp only [neutralDiff_def, Pi.smul_apply, map_smul, ← Finset.smul_sum, smul_sub]

/-- Congruence of `neutralDiff r A` on `[0, T]` from agreement on `[-r, T]` when all delays are
nonnegative. -/
theorem neutralDiff_congr_on {d : ℕ} {T : ℝ} {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E))
    {w₁ w₂ : ℝ → E} (hr : ∀ m : Fin d, 0 ≤ r m)
    (hw : EqOn w₁ w₂ (Icc (-delayRadius r) T)) :
    EqOn (neutralDiff r A w₁) (neutralDiff r A w₂) (Icc 0 T) := by
  intro t ht
  simp only [neutralDiff_def]
  have ht_mem : t ∈ Icc (-delayRadius r) T := ⟨by linarith [ht.1, delayRadius_nonneg r], ht.2⟩
  rw [hw ht_mem]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have htm : t - r m ∈ Icc (-delayRadius r) T :=
    ⟨by linarith [ht.1, le_delayRadius r m], by linarith [ht.2, hr m]⟩
  rw [hw htm]

/-- Additivity of `neutralLinearRhs r B F` in `(g, w)`. -/
theorem neutralLinearRhs_add {d : ℕ} (r : Fin d → ℝ) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (g₁ g₂ w₁ w₂ : ℝ → E) :
    neutralLinearRhs r B F (g₁ + g₂) (w₁ + w₂) =
      neutralLinearRhs r B F g₁ w₁ + neutralLinearRhs r B F g₂ w₂ := by
  ext t
  simp only [neutralLinearRhs_def, Pi.add_apply, map_add, Finset.sum_add_distrib]
  abel

end Operators

/-! ### 3. Solution and Ulam–Hyers Stability Predicates -/

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solution predicate for the linear $\mu$-neutral fractional multi-delayed system with history
$\varphi$ on $[-r, 0]$ and forcing $g$ on $(0, T)$, expressed via the regularized
$\psi$-Riemann–Liouville derivative. -/
@[expose] def IsLinearNeutralSol (α T : ℝ) (μ : ℝ → ℝ) {d : ℕ} (r : Fin d → ℝ)
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (φ g w : ℝ → E) : Prop :=
  ContinuousOn w (Icc (-delayRadius r) T) ∧
    EqOn w φ (Icc (-delayRadius r) 0) ∧
    ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ
        (psiRiemannLiouvilleIntegral (1 - α) 0 μ
          (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0)) t ∧
      psiRiemannLiouvilleDeriv α 0 μ
        (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0) t =
        neutralLinearRhs r B F g w t

/-- Unfolding equivalence for `Papers.arxiv_2206_10002.IsLinearNeutralSol`. -/
lemma isLinearNeutralSol_iff {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ g w : ℝ → E} :
    IsLinearNeutralSol α T μ r A B F φ g w ↔
      ContinuousOn w (Icc (-delayRadius r) T) ∧
        EqOn w φ (Icc (-delayRadius r) 0) ∧
        ∀ t ∈ Ioo 0 T,
          DifferentiableAt ℝ
            (psiRiemannLiouvilleIntegral (1 - α) 0 μ
              (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0)) t ∧
          psiRiemannLiouvilleDeriv α 0 μ
            (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0) t =
            neutralLinearRhs r B F g w t := Iff.rfl

/-- Solution predicate for the semilinear $\mu$-neutral fractional multi-delayed system with
history $\varphi$ on $[-r, 0]$ and nonlinearity $g(t, w(t))$ on $(0, T)$. -/
@[expose] def IsSemilinearNeutralSol (α T : ℝ) (μ : ℝ → ℝ) {d : ℕ} (r : Fin d → ℝ)
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (φ : ℝ → E) (g : ℝ → E → E) (w : ℝ → E) : Prop :=
  ContinuousOn w (Icc (-delayRadius r) T) ∧
    EqOn w φ (Icc (-delayRadius r) 0) ∧
    ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ
        (psiRiemannLiouvilleIntegral (1 - α) 0 μ
          (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0)) t ∧
      psiRiemannLiouvilleDeriv α 0 μ
        (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0) t =
        neutralSemilinearRhs r B F g w t

/-- Unfolding equivalence for `Papers.arxiv_2206_10002.IsSemilinearNeutralSol`. -/
lemma isSemilinearNeutralSol_iff {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ : ℝ → E} {g : ℝ → E → E} {w : ℝ → E} :
    IsSemilinearNeutralSol α T μ r A B F φ g w ↔
      ContinuousOn w (Icc (-delayRadius r) T) ∧
        EqOn w φ (Icc (-delayRadius r) 0) ∧
        ∀ t ∈ Ioo 0 T,
          DifferentiableAt ℝ
            (psiRiemannLiouvilleIntegral (1 - α) 0 μ
              (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0)) t ∧
          psiRiemannLiouvilleDeriv α 0 μ
            (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0) t =
            neutralSemilinearRhs r B F g w t := Iff.rfl

/-- Residual predicate for Ulam–Hyers stability: $w$ is continuous on $[-r, T]$, the regularized
$\psi$-Riemann–Liouville derivative of $w(t) - \sum_m A_m w(t - r_m)$ admits a continuous
extension from $(0, T)$ to $[0, T]$, and the residual norm on $(0, T)$ is at most $\varepsilon$. -/
@[expose] def IsUlamHyersResidual (α T ε : ℝ) (μ : ℝ → ℝ) {d : ℕ} (r : Fin d → ℝ)
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (g : ℝ → E → E) (w : ℝ → E) : Prop :=
  ContinuousOn w (Icc (-delayRadius r) T) ∧
    (∃ D : ℝ → E, ContinuousOn D (Icc 0 T) ∧
      EqOn D (psiRiemannLiouvilleDeriv α 0 μ
        (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0)) (Ioo 0 T)) ∧
    ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ
        (psiRiemannLiouvilleIntegral (1 - α) 0 μ
          (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0)) t ∧
      ‖psiRiemannLiouvilleDeriv α 0 μ
          (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0) t -
        neutralSemilinearRhs r B F g w t‖ ≤ ε

/-- Unfolding equivalence for `Papers.arxiv_2206_10002.IsUlamHyersResidual`. -/
lemma isUlamHyersResidual_iff {α T ε : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {g : ℝ → E → E} {w : ℝ → E} :
    IsUlamHyersResidual α T ε μ r A B F g w ↔
      ContinuousOn w (Icc (-delayRadius r) T) ∧
        (∃ D : ℝ → E, ContinuousOn D (Icc 0 T) ∧
          EqOn D (psiRiemannLiouvilleDeriv α 0 μ
            (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0)) (Ioo 0 T)) ∧
        ∀ t ∈ Ioo 0 T,
          DifferentiableAt ℝ
            (psiRiemannLiouvilleIntegral (1 - α) 0 μ
              (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0)) t ∧
          ‖psiRiemannLiouvilleDeriv α 0 μ
              (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0) t -
            neutralSemilinearRhs r B F g w t‖ ≤ ε := Iff.rfl

/-- Constructor for `IsUlamHyersResidual` when `psiRiemannLiouvilleDeriv` itself is continuous on
`[0, T]`. -/
theorem isUlamHyersResidual_of_continuousOn {α T ε : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {g : ℝ → E → E} {w : ℝ → E}
    (hw : ContinuousOn w (Icc (-delayRadius r) T))
    (hD : ContinuousOn (fun t ↦ psiRiemannLiouvilleDeriv α 0 μ
      (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0) t) (Icc 0 T))
    (hres : ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ
        (psiRiemannLiouvilleIntegral (1 - α) 0 μ
          (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0)) t ∧
      ‖psiRiemannLiouvilleDeriv α 0 μ
          (fun s ↦ neutralDiff r A w s - neutralDiff r A w 0) t -
        neutralSemilinearRhs r B F g w t‖ ≤ ε) :
    IsUlamHyersResidual α T ε μ r A B F g w :=
  ⟨hw, ⟨_, hD, fun _ _ ↦ rfl⟩, hres⟩

/-- Uniform Ulam–Hyers stability predicate for the semilinear $\mu$-neutral fractional multi-delayed
system with history $\varphi$. -/
@[expose] def IsUlamHyersStable (α T : ℝ) (μ : ℝ → ℝ) {d : ℕ} (r : Fin d → ℝ)
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (φ : ℝ → E) (g : ℝ → E → E) : Prop :=
  ∃ η > 0, ∀ ε > 0, ∀ w : ℝ → E,
    EqOn w φ (Icc (-delayRadius r) 0) →
    IsUlamHyersResidual α T ε μ r A B F g w →
    ∃ w₀ : ℝ → E, IsSemilinearNeutralSol α T μ r A B F φ g w₀ ∧
      ∀ t ∈ Icc 0 T, ‖w t - w₀ t‖ ≤ η * ε

/-- Unfolding equivalence for `Papers.arxiv_2206_10002.IsUlamHyersStable`. -/
lemma isUlamHyersStable_iff {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ : ℝ → E} {g : ℝ → E → E} :
    IsUlamHyersStable α T μ r A B F φ g ↔
      ∃ η > 0, ∀ ε > 0, ∀ w : ℝ → E,
        EqOn w φ (Icc (-delayRadius r) 0) →
        IsUlamHyersResidual α T ε μ r A B F g w →
        ∃ w₀ : ℝ → E, IsSemilinearNeutralSol α T μ r A B F φ g w₀ ∧
          ∀ t ∈ Icc 0 T, ‖w t - w₀ t‖ ≤ η * ε := Iff.rfl

/-- Uniform `IsUlamHyersStable` implies the weaker per-`(ε, w)` quantifier order. -/
theorem isUlamHyersStable_weak {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ : ℝ → E} {g : ℝ → E → E}
    (h : IsUlamHyersStable α T μ r A B F φ g) :
    ∀ ε > 0, ∀ w : ℝ → E, EqOn w φ (Icc (-delayRadius r) 0) →
      IsUlamHyersResidual α T ε μ r A B F g w →
      ∃ w₀ : ℝ → E, IsSemilinearNeutralSol α T μ r A B F φ g w₀ ∧
        ∃ η > 0, ∀ t ∈ Icc 0 T, ‖w t - w₀ t‖ ≤ η * ε := by
  obtain ⟨η, hη, hstab⟩ := h
  intro ε hε w hwφ hres
  obtain ⟨w₀, hw₀, hbound⟩ := hstab ε hε w hwφ hres
  exact ⟨w₀, hw₀, η, hη, hbound⟩

end Predicates

/-! ### 4. Volterra Equivalences, $C^1$ Bridges, Perturbations, and Superposition -/

section Equivalences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma caputo_continuousOn_and_rlDeriv_sub_of_contDiffOn {α T : ℝ} {μ : ℝ → ℝ} {y : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : IsFractionalScale μ 0 T)
    (hy : ContDiffOn ℝ 1 y (Icc 0 T)) :
    ContinuousOn (psiCaputoDeriv α 0 μ y) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T,
        DifferentiableAt ℝ (psiRiemannLiouvilleIntegral (1 - α) 0 μ (fun s ↦ y s - y 0)) t ∧
        psiRiemannLiouvilleDeriv α 0 μ (fun s ↦ y s - y 0) t = psiCaputoDeriv α 0 μ y t := by
  rcases le_or_gt T 0 with hT | hT
  · rcases eq_or_lt_of_le hT with rfl | hlt
    · exact ⟨by simp [continuousOn_singleton],
        fun t ht ↦ False.elim (lt_irrefl 0 (ht.1.trans ht.2))⟩
    · refine ⟨fun t ht ↦ False.elim (hlt.not_ge (ht.1.trans ht.2)),
        fun t ht ↦ False.elim (hlt.not_ge (ht.1.le.trans ht.2.le))⟩
  · let h : ℝ → E := fun t ↦ (deriv μ t)⁻¹ • derivWithin y (Icc 0 T) t
    have hh_cont : ContinuousOn h (Icc 0 T) :=
      (hμ.continuousOn_deriv.inv₀ fun _ ht ↦ hμ.deriv_ne_zero ht).smul
        (hy.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl)
    have hcap_eq : EqOn (psiCaputoDeriv α 0 μ y)
        (psiRiemannLiouvilleIntegral (1 - α) 0 μ h) (Icc 0 T) := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · simp
      · rw [psiCaputoDeriv_def]
        refine psiRiemannLiouvilleIntegral_congr fun s hs ↦ ?_
        dsimp only [h]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le hx.2))]
    have hcap_cont : ContinuousOn (psiCaputoDeriv α 0 μ y) (Icc 0 T) :=
      (continuousOn_psiRiemannLiouvilleIntegral (sub_pos.mpr hα1) hT.le hμ hh_cont).congr
        hcap_eq
    have hvol : ∀ x ∈ Icc 0 T,
        y x = y 0 + psiRiemannLiouvilleIntegral α 0 μ (psiCaputoDeriv α 0 μ y) x := fun x hx ↦ by
      rw [psiRiemannLiouvilleIntegral_psiCaputoDeriv hα0 hα1 hμ hy hx, add_sub_cancel]
    exact ⟨hcap_cont,
      (psiRiemannLiouvilleDeriv_sub_eqOn_iff_eq_add_psiIntegral hα0 hα1 hμ hy.continuousOn
        hcap_cont).mpr hvol⟩

/-- Bridge from a $C^1([0, T]; E)$ neutral difference to `IsLinearNeutralSol`. -/
theorem isLinearNeutralSol_of_contDiffOn {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ g w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : IsFractionalScale μ 0 T)
    (hw : ContinuousOn w (Icc (-delayRadius r) T))
    (hφ : EqOn w φ (Icc (-delayRadius r) 0))
    (hdiff : ContDiffOn ℝ 1 (neutralDiff r A w) (Icc 0 T))
    (heq : ∀ t ∈ Ioo 0 T,
      psiCaputoDeriv α 0 μ (neutralDiff r A w) t = neutralLinearRhs r B F g w t) :
    IsLinearNeutralSol α T μ r A B F φ g w := by
  have hbridge :=
    (caputo_continuousOn_and_rlDeriv_sub_of_contDiffOn hα0 hα1 hμ hdiff).2
  refine ⟨hw, hφ, fun t ht ↦ ?_⟩
  obtain ⟨hd, hrl⟩ := hbridge t ht
  exact ⟨hd, hrl.trans (heq t ht)⟩

/-- Equivalence between `IsLinearNeutralSol` and the $\psi$-Caputo equation on `(0, T)` whenever
`neutralDiff r A w` is $C^1$ on `[0, T]`. -/
theorem isLinearNeutralSol_iff_caputo_of_contDiffOn {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ g w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : IsFractionalScale μ 0 T)
    (hdiff : ContDiffOn ℝ 1 (neutralDiff r A w) (Icc 0 T)) :
    IsLinearNeutralSol α T μ r A B F φ g w ↔
      ContinuousOn w (Icc (-delayRadius r) T) ∧
        EqOn w φ (Icc (-delayRadius r) 0) ∧
        ∀ t ∈ Ioo 0 T,
          psiCaputoDeriv α 0 μ (neutralDiff r A w) t = neutralLinearRhs r B F g w t := by
  constructor
  · rintro ⟨hw, hφ, hsol⟩
    refine ⟨hw, hφ, fun t ht ↦ ?_⟩
    rw [← psiRiemannLiouvilleDeriv_sub_eq_psiCaputoDeriv hα1 hμ hdiff ht]
    exact (hsol t ht).2
  · rintro ⟨hw, hφ, heq⟩
    exact isLinearNeutralSol_of_contDiffOn hα0 hα1 hμ hw hφ hdiff heq

/-- Volterra integral equivalence for the linear $\mu$-neutral fractional multi-delayed system. -/
theorem isLinearNeutralSol_iff_volterra {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ g w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 ≤ r m) (hg : ContinuousOn g (Icc 0 T)) :
    IsLinearNeutralSol α T μ r A B F φ g w ↔
      ContinuousOn w (Icc (-delayRadius r) T) ∧
        EqOn w φ (Icc (-delayRadius r) 0) ∧
        ∀ t ∈ Icc 0 T,
          neutralDiff r A w t =
            neutralDiff r A w 0 +
              psiRiemannLiouvilleIntegral α 0 μ (neutralLinearRhs r B F g w) t := by
  rw [isLinearNeutralSol_iff]
  refine and_congr_right fun hw ↦ and_congr_right fun _ ↦ ?_
  exact psiRiemannLiouvilleDeriv_sub_eqOn_iff_eq_add_psiIntegral hα0 hα1 hμ
    (continuousOn_neutralDiff A hw hr) (continuousOn_neutralLinearRhs B F hw hr hg)

/-- Volterra integral equivalence for the semilinear $\mu$-neutral fractional multi-delayed system
assuming `t ↦ g t (w t)` is continuous on `[0, T]`. -/
theorem isSemilinearNeutralSol_iff_volterra {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ : ℝ → E} {g : ℝ → E → E} {w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 ≤ r m) (hg : ContinuousOn (fun t ↦ g t (w t)) (Icc 0 T)) :
    IsSemilinearNeutralSol α T μ r A B F φ g w ↔
      ContinuousOn w (Icc (-delayRadius r) T) ∧
        EqOn w φ (Icc (-delayRadius r) 0) ∧
        ∀ t ∈ Icc 0 T,
          neutralDiff r A w t =
            neutralDiff r A w 0 +
              psiRiemannLiouvilleIntegral α 0 μ (neutralSemilinearRhs r B F g w) t := by
  rw [isSemilinearNeutralSol_iff]
  refine and_congr_right fun hw ↦ and_congr_right fun _ ↦ ?_
  exact psiRiemannLiouvilleDeriv_sub_eqOn_iff_eq_add_psiIntegral hα0 hα1 hμ
    (continuousOn_neutralDiff A hw hr) (continuousOn_neutralSemilinearRhs B F hw hr hg)

/-- Volterra integral equivalence for the semilinear $\mu$-neutral fractional multi-delayed system
under joint continuity of `g` on `[0, T] × E`. -/
theorem isSemilinearNeutralSol_iff_volterra_prod {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ : ℝ → E} {g : ℝ → E → E} {w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 ≤ r m)
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ)) :
    IsSemilinearNeutralSol α T μ r A B F φ g w ↔
      ContinuousOn w (Icc (-delayRadius r) T) ∧
        EqOn w φ (Icc (-delayRadius r) 0) ∧
        ∀ t ∈ Icc 0 T,
          neutralDiff r A w t =
            neutralDiff r A w 0 +
              psiRiemannLiouvilleIntegral α 0 μ (neutralSemilinearRhs r B F g w) t := by
  rw [isSemilinearNeutralSol_iff]
  refine and_congr_right fun hw ↦ and_congr_right fun _ ↦ ?_
  exact psiRiemannLiouvilleDeriv_sub_eqOn_iff_eq_add_psiIntegral hα0 hα1 hμ
    (continuousOn_neutralDiff A hw hr) (continuousOn_neutralSemilinearRhs_prod B F hw hr hg)

/-- Bridge from a $C^1([0, T]; E)$ neutral difference satisfying the $\psi$-Caputo residual
inequality to `IsUlamHyersResidual`. -/
theorem isUlamHyersResidual_of_contDiffOn {α T ε : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {g : ℝ → E → E} {w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : IsFractionalScale μ 0 T)
    (hw : ContinuousOn w (Icc (-delayRadius r) T))
    (hdiff : ContDiffOn ℝ 1 (neutralDiff r A w) (Icc 0 T))
    (hres : ∀ t ∈ Ioo 0 T,
      ‖psiCaputoDeriv α 0 μ (neutralDiff r A w) t - neutralSemilinearRhs r B F g w t‖ ≤ ε) :
    IsUlamHyersResidual α T ε μ r A B F g w := by
  obtain ⟨hcap_cont, hbridge⟩ :=
    caputo_continuousOn_and_rlDeriv_sub_of_contDiffOn hα0 hα1 hμ hdiff
  refine ⟨hw, ⟨psiCaputoDeriv α 0 μ (neutralDiff r A w), hcap_cont, fun t ht ↦ ?_⟩,
    fun t ht ↦ ?_⟩
  · exact (hbridge t ht).2.symm
  · obtain ⟨hd, hrl⟩ := hbridge t ht
    exact ⟨hd, by rw [hrl]; exact hres t ht⟩

/-- Continuous perturbation extraction from an Ulam–Hyers residual: given `IsUlamHyersResidual`,
there exists a continuous perturbation `z : ℝ → E` on `[0, T]` bounded by `ε` on `[0, T]` turning
`w` into an exact semilinear solution (both in regularized derivative and Volterra forms). -/
theorem isUlamHyersResidual_exists_perturbation {α T ε : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {g : ℝ → E → E} {w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 ≤ r m) (hε : 0 ≤ ε)
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hres : IsUlamHyersResidual α T ε μ r A B F g w) :
    ∃ z : ℝ → E, ContinuousOn z (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, ‖z t‖ ≤ ε) ∧
      IsSemilinearNeutralSol α T μ r A B F w (fun t x ↦ g t x + z t) w ∧
      ∀ t ∈ Icc 0 T,
        neutralDiff r A w t =
          neutralDiff r A w 0 +
            psiRiemannLiouvilleIntegral α 0 μ
              (fun s ↦ neutralSemilinearRhs r B F g w s + z s) t := by
  obtain ⟨hw, ⟨D, hD_cont, hD_eq⟩, hIoo⟩ := hres
  have hrhs_cont : ContinuousOn (neutralSemilinearRhs r B F g w) (Icc 0 T) :=
    continuousOn_neutralSemilinearRhs_prod B F hw hr hg
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨0, continuousOn_const, fun t _ ↦ by simpa using hε, ?_, ?_⟩
    · refine ⟨hw, fun _ _ ↦ rfl, fun t ht ↦ False.elim (hT.not_gt (ht.1.trans ht.2))⟩
    · intro t ht
      have ht0 : t = 0 := le_antisymm (ht.2.trans hT) ht.1
      subst ht0
      simp
  · let z : ℝ → E := fun t ↦ D t - neutralSemilinearRhs r B F g w t
    have hz_cont : ContinuousOn z (Icc 0 T) := hD_cont.sub hrhs_cont
    have hz_Ioo : ∀ t ∈ Ioo 0 T, ‖z t‖ ≤ ε := fun t ht ↦ by
      dsimp only [z]
      rw [hD_eq ht]
      exact (hIoo t ht).2
    have hz_Icc : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ ε := fun t ht ↦ by
      have hmem : t ∈ closure (Ioo 0 T) := (closure_Ioo hT.ne).symm ▸ ht
      have hne : (𝓝[Ioo 0 T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
      have htend : Tendsto (fun s ↦ ‖z s‖) (𝓝[Ioo 0 T] t) (𝓝 ‖z t‖) :=
        ((hz_cont t ht).mono Ioo_subset_Icc_self).norm
      exact le_of_tendsto htend (eventually_mem_nhdsWithin.mono hz_Ioo)
    have hsol : IsSemilinearNeutralSol α T μ r A B F w (fun t x ↦ g t x + z t) w := by
      refine ⟨hw, fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
      refine ⟨(hIoo t ht).1, ?_⟩
      have heq_rhs : neutralSemilinearRhs r B F (fun s x ↦ g s x + z s) w t = D t := by
        simp only [neutralSemilinearRhs_def, z]
        abel
      rw [heq_rhs, hD_eq ht]
    have hg_pert : ContinuousOn (fun t ↦ g t (w t) + z t) (Icc 0 T) :=
      (hg.comp (continuousOn_id.prodMk (continuousOn_Icc_mono_delay hw))
        fun _ ht ↦ ⟨ht, mem_univ _⟩).add hz_cont
    have hvol :=
      (isSemilinearNeutralSol_iff_volterra (g := fun t x ↦ g t x + z t)
        hα0 hα1 hμ hr hg_pert).mp hsol
    refine ⟨z, hz_cont, hz_Icc, hsol, fun t ht ↦ ?_⟩
    have hvol_t := hvol.2.2 t ht
    have heq_fun : neutralSemilinearRhs r B F (fun s x ↦ g s x + z s) w =
        fun s ↦ neutralSemilinearRhs r B F g w s + z s := by
      ext s; simp only [neutralSemilinearRhs_def]; abel
    rwa [heq_fun] at hvol_t

/-- Repaired **Remark 14** (`main.tex:541-543`): `w` satisfies the Ulam–Hyers
residual inequality `IsUlamHyersResidual α T ε μ r A B F g w` if and only if there exists a
continuous perturbation `z : ℝ → E` on `[0, T]` with `‖z t‖ ≤ ε` turning `w` into an exact
semilinear solution. -/
theorem isUlamHyersResidual_iff_exists_perturbation {α T ε : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {g : ℝ → E → E} {w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 ≤ r m) (hε : 0 ≤ ε)
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ)) :
    IsUlamHyersResidual α T ε μ r A B F g w ↔
      ∃ z : ℝ → E, ContinuousOn z (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, ‖z t‖ ≤ ε) ∧
        IsSemilinearNeutralSol α T μ r A B F w (fun t x ↦ g t x + z t) w := by
  constructor
  · intro hres
    obtain ⟨z, hz_cont, hz_Icc, hsol, _⟩ :=
      isUlamHyersResidual_exists_perturbation hα0 hα1 hμ hr hε hg hres
    exact ⟨z, hz_cont, hz_Icc, hsol⟩
  · rintro ⟨z, hz_cont, hz_Icc, ⟨hw, _, hIoo⟩⟩
    have hrhs_cont : ContinuousOn (neutralSemilinearRhs r B F g w) (Icc 0 T) :=
      continuousOn_neutralSemilinearRhs_prod B F hw hr hg
    refine ⟨hw, ⟨fun t ↦ neutralSemilinearRhs r B F g w t + z t, hrhs_cont.add hz_cont,
      fun t ht ↦ ?_⟩, fun t ht ↦ ⟨(hIoo t ht).1, ?_⟩⟩
    · rw [(hIoo t ht).2]
      simp only [neutralSemilinearRhs_def]
      abel
    · rw [(hIoo t ht).2]
      have hsub : neutralSemilinearRhs r B F (fun s x ↦ g s x + z s) w t -
          neutralSemilinearRhs r B F g w t = z t := by
        simp only [neutralSemilinearRhs_def]
        abel
      rw [hsub]
      exact hz_Icc t (Ioo_subset_Icc_self ht)

/-- Bridge from a $C^1([0, T]; E)$ neutral difference to `IsSemilinearNeutralSol`. -/
theorem isSemilinearNeutralSol_of_contDiffOn {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ : ℝ → E} {g : ℝ → E → E} {w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : IsFractionalScale μ 0 T)
    (hw : ContinuousOn w (Icc (-delayRadius r) T))
    (hφ : EqOn w φ (Icc (-delayRadius r) 0))
    (hdiff : ContDiffOn ℝ 1 (neutralDiff r A w) (Icc 0 T))
    (heq : ∀ t ∈ Ioo 0 T,
      psiCaputoDeriv α 0 μ (neutralDiff r A w) t = neutralSemilinearRhs r B F g w t) :
    IsSemilinearNeutralSol α T μ r A B F φ g w := by
  have hbridge :=
    (caputo_continuousOn_and_rlDeriv_sub_of_contDiffOn hα0 hα1 hμ hdiff).2
  refine ⟨hw, hφ, fun t ht ↦ ?_⟩
  obtain ⟨hd, hrl⟩ := hbridge t ht
  exact ⟨hd, hrl.trans (heq t ht)⟩

end Equivalences

/-! ### 5. Linear Superposition and Non-Vacuity Witnesses -/

section SuperpositionAndWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every exact semilinear solution with continuous forcing $t \mapsto g(t, w(t))$ satisfies
`IsUlamHyersResidual` for any tolerance $\varepsilon \ge 0$. -/
theorem IsSemilinearNeutralSol.isUlamHyersResidual {α T ε : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ : ℝ → E} {g : ℝ → E → E} {w : ℝ → E}
    (hr : ∀ m : Fin d, 0 ≤ r m) (hε : 0 ≤ ε)
    (hg : ContinuousOn (fun t ↦ g t (w t)) (Icc 0 T))
    (hsol : IsSemilinearNeutralSol α T μ r A B F φ g w) :
    IsUlamHyersResidual α T ε μ r A B F g w := by
  obtain ⟨hw, _, hIoo⟩ := hsol
  refine ⟨hw, ⟨neutralSemilinearRhs r B F g w,
    continuousOn_neutralSemilinearRhs B F hw hr hg, fun t ht ↦ (hIoo t ht).2.symm⟩,
    fun t ht ↦ ⟨(hIoo t ht).1, ?_⟩⟩
  rw [(hIoo t ht).2, sub_self, norm_zero]
  exact hε

/-- Superposition principle for linear solutions: if `w₁` solves the linear system with data
`(φ₁, g₁)` and `w₂` solves it with `(φ₂, g₂)`, then `w₁ + w₂` solves it with
`(φ₁ + φ₂, g₁ + g₂)`. -/
theorem isLinearNeutralSol_add_of_zero {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    {A : Fin d → (E →L[ℝ] E)} {B : E →L[ℝ] E} {F : Fin d → (E →L[ℝ] E)}
    {φ₁ φ₂ g₁ g₂ w₁ w₂ : ℝ → E}
    (hα1 : α < 1) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 ≤ r m)
    (hw₁ : IsLinearNeutralSol α T μ r A B F φ₁ g₁ w₁)
    (hw₂ : IsLinearNeutralSol α T μ r A B F φ₂ g₂ w₂) :
    IsLinearNeutralSol α T μ r A B F (φ₁ + φ₂) (g₁ + g₂) (w₁ + w₂) := by
  obtain ⟨hw₁_cont, hw₁_eq, hw₁_sol⟩ := hw₁
  obtain ⟨hw₂_cont, hw₂_eq, hw₂_sol⟩ := hw₂
  refine ⟨hw₁_cont.add hw₂_cont,
    fun t ht ↦ by simp [Pi.add_apply, hw₁_eq ht, hw₂_eq ht], fun t ht ↦ ?_⟩
  let f₁ : ℝ → E := fun s ↦ neutralDiff r A w₁ s - neutralDiff r A w₁ 0
  let f₂ : ℝ → E := fun s ↦ neutralDiff r A w₂ s - neutralDiff r A w₂ 0
  have hf₁_cont : ContinuousOn f₁ (Icc 0 T) :=
    (continuousOn_neutralDiff A hw₁_cont hr).sub continuousOn_const
  have hf₂_cont : ContinuousOn f₂ (Icc 0 T) :=
    (continuousOn_neutralDiff A hw₂_cont hr).sub continuousOn_const
  have hev : psiRiemannLiouvilleIntegral (1 - α) 0 μ
      (fun s ↦ neutralDiff r A (w₁ + w₂) s - neutralDiff r A (w₁ + w₂) 0) =ᶠ[𝓝 t]
      psiRiemannLiouvilleIntegral (1 - α) 0 μ f₁ +
        psiRiemannLiouvilleIntegral (1 - α) 0 μ f₂ := by
    refine eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun x hx ↦ ?_
    have hμ_x := hμ.mono (Icc_subset_Icc_right hx.2.le)
    have hf₁_int := psiRiemannLiouvilleIntegrable_of_continuousOn (sub_pos.mpr hα1) hμ_x
      (hf₁_cont.mono (Icc_subset_Icc_right hx.2.le))
    have hf₂_int := psiRiemannLiouvilleIntegrable_of_continuousOn (sub_pos.mpr hα1) hμ_x
      (hf₂_cont.mono (Icc_subset_Icc_right hx.2.le))
    have hcongr : psiRiemannLiouvilleIntegral (1 - α) 0 μ
        (fun s ↦ neutralDiff r A (w₁ + w₂) s - neutralDiff r A (w₁ + w₂) 0) x =
        psiRiemannLiouvilleIntegral (1 - α) 0 μ (f₁ + f₂) x := by
      refine psiRiemannLiouvilleIntegral_congr fun s _ ↦ ?_
      simp only [neutralDiff_add, Pi.add_apply, f₁, f₂]
      abel
    rw [hcongr, psiRiemannLiouvilleIntegral_add hf₁_int hf₂_int, Pi.add_apply]
  have hd₁ := (hw₁_sol t ht).1
  have hd₂ := (hw₂_sol t ht).1
  refine ⟨(hd₁.add hd₂).congr_of_eventuallyEq hev, ?_⟩
  rw [psiRiemannLiouvilleDeriv_def, hev.deriv_eq, deriv_add hd₁ hd₂, smul_add,
    ← psiRiemannLiouvilleDeriv_def, ← psiRiemannLiouvilleDeriv_def,
    (hw₁_sol t ht).2, (hw₂_sol t ht).2, neutralLinearRhs_add, Pi.add_apply]

/-- Constant-state witness: for any $v \in E$ and arbitrary operators $A_m, B, F_m$, the constant
trajectory $w \equiv v$ solves the linear system with constant history $v$ and compensating
constant forcing $-(B v + \sum_m F_m v)$. -/
theorem isLinearNeutralSol_const (α T : ℝ) (μ : ℝ → ℝ) {d : ℕ} (r : Fin d → ℝ)
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) (v : E) :
    IsLinearNeutralSol α T μ r A B F (fun _ ↦ v)
      (fun _ ↦ -(B v + ∑ m : Fin d, F m v)) (fun _ ↦ v) := by
  refine ⟨continuousOn_const, fun _ _ ↦ rfl, fun t _ ↦ ?_⟩
  have hfn : (fun s ↦ neutralDiff r A (fun _ ↦ v) s - neutralDiff r A (fun _ ↦ v) 0) = 0 := by
    ext s; simp [neutralDiff_def]
  refine ⟨?_, ?_⟩
  · rw [hfn]
    simpa only [show psiRiemannLiouvilleIntegral (1 - α) 0 μ (0 : ℝ → E) = 0 from
      funext (psiRiemannLiouvilleIntegral_zero (1 - α) 0 μ)] using
      (show DifferentiableAt ℝ (0 : ℝ → E) t from differentiableAt_const (0 : E))
  · rw [hfn, psiRiemannLiouvilleDeriv_zero]
    simp [neutralLinearRhs_def]

/-- Zero trajectory witness: `w = 0` is always a linear solution with zero history and zero
forcing. -/
theorem isLinearNeutralSol_zero (α T : ℝ) (μ : ℝ → ℝ) {d : ℕ} (r : Fin d → ℝ)
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) :
    IsLinearNeutralSol α T μ r A B F 0 0 0 := by
  simpa [Pi.zero_def] using isLinearNeutralSol_const α T μ r A B F 0

end SuperpositionAndWitnesses

end

end Papers.arxiv_2206_10002

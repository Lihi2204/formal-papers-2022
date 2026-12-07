module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piernicola Bettiol, Carlo Mariconda,
   "Uniform boundedness for the optimal controls of a discontinuous, non-convex Bolza problem",
   arXiv:2201.06158, https://arxiv.org/abs/2201.06158. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06158.GrowthDefs

/-!
# Effective-Domain Distance Geometry and Well-Inside Sets

Section 3.3 distance properties, characterizations of sets well-inside $\mathrm{Dom}(\Lambda)$,
inclusions $\mathcal{M}_e \subseteq \mathcal{M}_u \subseteq \mathcal{M}_\infty$, and the
autonomous example separating $\mathcal{M}_u$ from $\mathcal{M}_e$ for P. Bettiol and
C. Mariconda, *Uniform boundedness for the optimal controls of a discontinuous, non--convex Bolza
problem* (`arXiv:2201.06158v1`).

## Main declarations

* `Papers.arxiv_2201_06158.distChi_infty_eq_top`,
  `Papers.arxiv_2201_06158.distChi_eq_top_of_finite`: $+\infty$ values of $\mathrm{dist}_\chi$.
* `Papers.arxiv_2201_06158.distChiPair_euclid_triangle`,
  `Papers.arxiv_2201_06158.distChiPair_control_triangle`,
  `Papers.arxiv_2201_06158.distChi_le_add_distChiPair`: triangle and reverse-triangle
  inequalities for $\mathrm{dist}_e$ and $\mathrm{dist}_u$.
* `Papers.arxiv_2201_06158.le_distChi_euclid_iff`,
  `Papers.arxiv_2201_06158.le_distChi_control_iff`,
  `Papers.arxiv_2201_06158.mem_domLambda_of_pos_le_distChi`,
  `Papers.arxiv_2201_06158.distChi_half_of_perturbation`: neighborhood characterizations and
  control-perturbation stability in $\mathrm{Dom}(\Lambda)$.
* `Papers.arxiv_2201_06158.WellInsideDom.control_of_euclid`,
  `Papers.arxiv_2201_06158.WellInsideDom.infty_of_control`,
  `Papers.arxiv_2201_06158.wellInsideDom_infty_iff`: class inclusions
  $\mathcal{M}_e \subseteq \mathcal{M}_u \subseteq \mathcal{M}_\infty$.
* `Papers.arxiv_2201_06158.example_wellInside_control_not_euclid`: autonomous Lagrangian example
  in $\mathcal{M}_u \setminus \mathcal{M}_e$.

## Source correspondence

* Section 3.3, Definition 3.4: `distChi_infty_eq_top`, `distChi_eq_top_of_finite`.
* Section 3.3, Remark 3.5: `distChiPair_euclid_triangle`, `distChiPair_control_triangle`,
  `distChi_le_add_distChiPair`, `distChi_half_of_perturbation`.
* Section 3.3, Definition 3.6: `le_distChi_euclid_iff`, `le_distChi_control_iff`,
  `mem_domLambda_of_pos_le_distChi`, `wellInsideDom_infty_iff`.
* Section 3.3, Remark 3.7: `WellInsideDom.control_of_euclid`, `WellInsideDom.infty_of_control`.
* Section 3.3, Example 3.8: `example_wellInside_control_not_euclid`.

## Formalization notes

* Section 3.3, Definition 3.6 (second bullet): the prose writes $(s, y, u + r u) \in
  \mathrm{Dom}(\Lambda)$ for $0 < r < \rho$, whereas $\mathrm{dist}_u((s, y, u),
  \mathrm{Dom}(\Lambda)^c) \ge \rho$ characterizes arbitrary control perturbations
  $(s, y, u + v) \in \mathrm{Dom}(\Lambda)$ with $\|v\| < \rho$ (`le_distChi_control_iff`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology OptimalControl
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_06158

section DomainGeometry

variable {n m : ℕ}

private theorem distChiPair_self (χ : DistKind)
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    distChiPair χ ω ω = 0 := by
  cases χ <;> simp

/-- For every point in the effective domain $\mathrm{Dom}(\Lambda)$, the $\infty$-distance to
$\mathrm{Dom}(\Lambda)^c$ equals $+\infty$. -/
theorem distChi_infty_eq_top {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hω : ω ∈ domLambda t₀ T Λ) :
    distChi Λ t₀ T .infty ω = ⊤ := by
  rw [distChi_def, sInf_eq_top]
  rintro _ ⟨ω', _, hdom, rfl⟩
  rw [distChiPair_infty]
  split_ifs with heq
  · subst heq
    exact (hdom hω).elim
  · rfl

/-- When $\Lambda$ is finite everywhere on $[t_0, T] \times \mathbb{R}^n \times \mathbb{R}^m$,
the distance $\mathrm{dist}_\chi(\omega, \mathrm{Dom}(\Lambda)^c)$ equals $+\infty$ for every
$\chi$ and $\omega$. -/
theorem distChi_eq_top_of_finite {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    (hfin : ∀ s ∈ Icc t₀ T, ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
      Λ s y u < ⊤)
    (χ : DistKind) (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    distChi Λ t₀ T χ ω = ⊤ := by
  rw [distChi_def, sInf_eq_top]
  rintro _ ⟨⟨s', y', u'⟩, hs', hdom, rfl⟩
  rw [mem_domLambda_iff] at hdom
  exact (hdom ⟨hs', hfin s' hs' y' u'⟩).elim

/-- Triangle inequality for the Euclidean distance `distChiPair .euclid` on
$\mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^m$. -/
theorem distChiPair_euclid_triangle
    (ω₁ ω₂ ω₃ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    distChiPair .euclid ω₁ ω₃ ≤ distChiPair .euclid ω₁ ω₂ + distChiPair .euclid ω₂ ω₃ := by
  simp only [distChiPair_euclid]
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set x₁ : ℝ := ω₁.1 - ω₂.1
  set x₂ : ℝ := ω₂.1 - ω₃.1
  set y₁ : ℝ := ‖ω₁.2.1 - ω₂.2.1‖
  set y₂ : ℝ := ‖ω₂.2.1 - ω₃.2.1‖
  set z₁ : ℝ := ‖ω₁.2.2 - ω₂.2.2‖
  set z₂ : ℝ := ‖ω₂.2.2 - ω₃.2.2‖
  set A : ℝ := Real.sqrt (x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2)
  set B : ℝ := Real.sqrt (x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2)
  have hx : ω₁.1 - ω₃.1 = x₁ + x₂ := (sub_add_sub_cancel ω₁.1 ω₂.1 ω₃.1).symm
  have hy : ‖ω₁.2.1 - ω₃.2.1‖ ^ 2 ≤ (y₁ + y₂) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ _ _) 2
  have hz : ‖ω₁.2.2 - ω₃.2.2‖ ^ 2 ≤ (z₁ + z₂) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ _ _) 2
  have hcs : x₁ * x₂ + y₁ * y₂ + z₁ * z₂ ≤ A * B := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁), sq_nonneg (x₁ * z₂ - x₂ * z₁),
      sq_nonneg (y₁ * z₂ - y₂ * z₁)]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hA2 : A ^ 2 = x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hAB2 : (A + B) ^ 2 = A ^ 2 + B ^ 2 + 2 * (A * B) := by ring
  rw [hx]
  linarith [show (x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2 + (z₁ + z₂) ^ 2 =
    (x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2) + (x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2) +
      2 * (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) by ring]

/-- Triangle inequality for the control distance `distChiPair .control` among triples sharing the
same $(s, y)$ coordinates. -/
theorem distChiPair_control_triangle
    (s : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin m)) :
    distChiPair .control (s, y, u₁) (s, y, u₃) ≤
      distChiPair .control (s, y, u₁) (s, y, u₂) +
        distChiPair .control (s, y, u₂) (s, y, u₃) := by
  simp only [distChiPair_control, and_self, ↓reduceIte]
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub u₁ u₂ u₃)

/-- Reverse triangle inequality for `distChi`: for $\chi \in \{\mathrm{euclid},
\mathrm{control}\}$ and two points sharing $(s, y)$, changing the control coordinate from $u_2$ to
$u_1$ changes $\mathrm{dist}_\chi(\cdot, \mathrm{Dom}(\Lambda)^c)$ by at most
$\mathrm{dist}_\chi((s, y, u_1), (s, y, u_2))$. -/
theorem distChi_le_add_distChiPair {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {χ : DistKind} (hχ : χ = .euclid ∨ χ = .control)
    {s : ℝ} {y : EuclideanSpace ℝ (Fin n)} {u₁ u₂ : EuclideanSpace ℝ (Fin m)} :
    distChi Λ t₀ T χ (s, y, u₁) ≤
      distChiPair χ (s, y, u₁) (s, y, u₂) + distChi Λ t₀ T χ (s, y, u₂) := by
  rw [distChi_def, distChi_def, ENNReal.add_sInf]
  refine le_iInf₂ fun _ ⟨ω', hI, hdom, hr⟩ ↦ ?_
  subst hr
  have htri : distChiPair χ (s, y, u₁) ω' ≤
      distChiPair χ (s, y, u₁) (s, y, u₂) + distChiPair χ (s, y, u₂) ω' := by
    rcases hχ with rfl | rfl
    · exact distChiPair_euclid_triangle (s, y, u₁) (s, y, u₂) ω'
    · by_cases heq : s = ω'.1 ∧ y = ω'.2.1
      · rcases ω' with ⟨s', y', u'⟩
        dsimp only at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact distChiPair_control_triangle s y u₁ u₂ u'
      · simp [distChiPair_control, heq]
  exact le_trans (sInf_le ⟨ω', hI, hdom, rfl⟩) htri

/-- Characterization of $\mathrm{dist}_e(\omega, \mathrm{Dom}(\Lambda)^c) \ge \rho$: every point
$\omega' \in [t_0, T] \times \mathbb{R}^n \times \mathbb{R}^m$ at Euclidean distance strictly less
than $\rho$ from $\omega$ belongs to $\mathrm{Dom}(\Lambda)$. -/
theorem le_distChi_euclid_iff {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} {ρ : ℝ} :
    ENNReal.ofReal ρ ≤ distChi Λ t₀ T .euclid ω ↔
      ∀ ω' : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        ω'.1 ∈ Icc t₀ T →
        Real.sqrt ((ω.1 - ω'.1) ^ 2 + ‖ω.2.1 - ω'.2.1‖ ^ 2 + ‖ω.2.2 - ω'.2.2‖ ^ 2) < ρ →
        ω' ∈ domLambda t₀ T Λ := by
  constructor
  · intro hdist ω' hI hv
    by_contra hnot
    have hle : distChi Λ t₀ T .euclid ω ≤ distChiPair .euclid ω ω' := by
      rw [distChi_def]
      exact sInf_le ⟨ω', hI, hnot, rfl⟩
    rw [distChiPair_euclid] at hle
    have hρv := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp (hdist.trans hle)
    exact not_lt_of_ge hρv hv
  · intro hball
    rw [distChi_def]
    refine le_sInf ?_
    rintro _ ⟨ω', hI, hnot, rfl⟩
    rw [distChiPair_euclid]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    push Not at hlt
    exact hnot (hball ω' hI hlt)

/-- Characterization of $\mathrm{dist}_u((s, y, u), \mathrm{Dom}(\Lambda)^c) \ge \rho$ for
$s \in [t_0, T]$: every control perturbation $u + v$ with $\|v\| < \rho$ remains in
$\mathrm{Dom}(\Lambda)$. -/
theorem le_distChi_control_iff {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} {ρ : ℝ}
    (hs : s ∈ Icc t₀ T) :
    ENNReal.ofReal ρ ≤ distChi Λ t₀ T .control (s, y, u) ↔
      ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ < ρ → (s, y, u + v) ∈ domLambda t₀ T Λ := by
  constructor
  · intro hdist v hv
    by_contra hnot
    have hle : distChi Λ t₀ T .control (s, y, u) ≤
        distChiPair .control (s, y, u) (s, y, u + v) := by
      rw [distChi_def]
      exact sInf_le ⟨(s, y, u + v), hs, hnot, rfl⟩
    have hpair : distChiPair .control (s, y, u) (s, y, u + v) = ENNReal.ofReal ‖v‖ := by
      simp only [distChiPair_control, and_self, ↓reduceIte]
      rw [show u - (u + v) = -v by abel, norm_neg]
    rw [hpair] at hle
    have hρv : ρ ≤ ‖v‖ := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg v)).mp (hdist.trans hle)
    exact not_lt_of_ge hρv hv
  · intro hball
    rw [distChi_def]
    refine le_sInf ?_
    rintro _ ⟨⟨s', y', u'⟩, _, hnot, rfl⟩
    rw [distChiPair_control]
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl⟩
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt
      push Not at hlt
      rw [norm_sub_rev] at hlt
      have hmem := hball (u' - u) hlt
      rw [add_sub_cancel] at hmem
      exact hnot hmem
    · exact le_top

/-- If $\mathrm{dist}_\chi((s, y, u), \mathrm{Dom}(\Lambda)^c) \ge \rho > 0$ and
$s \in [t_0, T]$, then $(s, y, u) \in \mathrm{Dom}(\Lambda)$. -/
theorem mem_domLambda_of_pos_le_distChi {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {χ : DistKind} {s : ℝ} {y : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    {ρ : ℝ} (hs : s ∈ Icc t₀ T) (hρ : 0 < ρ)
    (hdist : ENNReal.ofReal ρ ≤ distChi Λ t₀ T χ (s, y, u)) :
    (s, y, u) ∈ domLambda t₀ T Λ := by
  by_contra hnot
  have hle : distChi Λ t₀ T χ (s, y, u) ≤ distChiPair χ (s, y, u) (s, y, u) := by
    rw [distChi_def]
    exact sInf_le ⟨(s, y, u), hs, hnot, rfl⟩
  rw [distChiPair_self] at hle
  exact not_lt_of_ge (hdist.trans hle) (ENNReal.ofReal_pos.mpr hρ)

/-- Perturbing $(s, y, u)$ in the control coordinate by $v$ with $\|v\| \le \rho / 2$ preserves
membership in $\mathrm{Dom}(\Lambda)$ with distance at least $\rho / 2$ when
$\chi \in \{\mathrm{euclid}, \mathrm{control}\}$. -/
theorem distChi_half_of_perturbation {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {χ : DistKind} (hχ : χ = .euclid ∨ χ = .control)
    {s : ℝ} {y : EuclideanSpace ℝ (Fin n)} {u v : EuclideanSpace ℝ (Fin m)}
    {ρ : ℝ} (hs : s ∈ Icc t₀ T) (hρ : 0 < ρ) (hv : ‖v‖ ≤ ρ / 2)
    (hdist : ENNReal.ofReal ρ ≤ distChi Λ t₀ T χ (s, y, u)) :
    ENNReal.ofReal (ρ / 2) ≤ distChi Λ t₀ T χ (s, y, u + v) ∧
      (s, y, u + v) ∈ domLambda t₀ T Λ := by
  have hpair : distChiPair χ (s, y, u) (s, y, u + v) ≤ ENNReal.ofReal (ρ / 2) := by
    rcases hχ with rfl | rfl
    · simp only [distChiPair_euclid, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, norm_zero, add_zero, zero_add]
      rw [show u - (u + v) = -v by abel, norm_neg, Real.sqrt_sq (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hv
    · simp only [distChiPair_control, and_self, ↓reduceIte]
      rw [show u - (u + v) = -v by abel, norm_neg]
      exact ENNReal.ofReal_le_ofReal hv
  have htri : distChi Λ t₀ T χ (s, y, u) ≤
      distChiPair χ (s, y, u) (s, y, u + v) + distChi Λ t₀ T χ (s, y, u + v) :=
    distChi_le_add_distChiPair hχ
  have hhalf : ENNReal.ofReal (ρ / 2) ≤ distChi Λ t₀ T χ (s, y, u + v) := by
    have hsplit : ENNReal.ofReal ρ = ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
    have hle1 : ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) ≤
        ENNReal.ofReal (ρ / 2) + distChi Λ t₀ T χ (s, y, u + v) :=
      hsplit ▸ hdist.trans (htri.trans (add_le_add hpair le_rfl))
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle1
  exact ⟨hhalf, mem_domLambda_of_pos_le_distChi hs (half_pos hρ) hhalf⟩

/-- Every set well-inside $\mathrm{Dom}(\Lambda)$ w.r.t. $\mathrm{dist}_e$ is also well-inside
$\mathrm{Dom}(\Lambda)$ w.r.t. $\mathrm{dist}_u$ ($\mathcal{M}_e \subseteq \mathcal{M}_u$). -/
theorem WellInsideDom.control_of_euclid {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {A : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (h : WellInsideDom t₀ T Λ .euclid A) :
    WellInsideDom t₀ T Λ .control A := by
  rw [wellInsideDom_iff] at h ⊢
  rcases h with ⟨hsub, ρ, hρ, hdist⟩
  exact ⟨hsub, ρ, hρ, fun ω hω ↦ (hdist ω hω).trans (distChi_euclid_le_control Λ t₀ T ω)⟩

/-- Every set well-inside $\mathrm{Dom}(\Lambda)$ w.r.t. $\mathrm{dist}_u$ is also well-inside
$\mathrm{Dom}(\Lambda)$ w.r.t. $\mathrm{dist}_\infty$
($\mathcal{M}_u \subseteq \mathcal{M}_\infty$). -/
theorem WellInsideDom.infty_of_control {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {A : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (h : WellInsideDom t₀ T Λ .control A) :
    WellInsideDom t₀ T Λ .infty A := by
  rw [wellInsideDom_iff] at h ⊢
  rcases h with ⟨hsub, ρ, hρ, hdist⟩
  exact ⟨hsub, ρ, hρ, fun ω hω ↦ (hdist ω hω).trans (distChi_control_le_infty Λ t₀ T ω)⟩

/-- A set $A$ is well-inside $\mathrm{Dom}(\Lambda)$ w.r.t. $\mathrm{dist}_\infty$ if and only if
$A \subseteq \mathrm{Dom}(\Lambda)$. -/
theorem wellInsideDom_infty_iff {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {A : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))} :
    WellInsideDom t₀ T Λ .infty A ↔ A ⊆ domLambda t₀ T Λ := by
  rw [wellInsideDom_iff]
  refine ⟨And.left, fun hsub ↦ ⟨hsub, 1, zero_lt_one, fun ω hω ↦ ?_⟩⟩
  rw [distChi_infty_eq_top (hsub hω)]
  exact le_top

/-- For $n \ge 1$ and the autonomous Lagrangian $\Lambda(s, y, u) = 0$ if $\|y\| \le 1$ and
$+\infty$ otherwise, the set $A = [t_0, T] \times \overline{B}_1^n \times \overline{B}_1^m$ is
well-inside $\mathrm{Dom}(\Lambda)$ w.r.t. $\mathrm{dist}_u$ (`WellInsideDom .control`) but not
w.r.t. $\mathrm{dist}_e$ (`WellInsideDom .euclid`). -/
theorem example_wellInside_control_not_euclid {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (hn : 0 < n) :
    (let Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal :=
      fun _ y _ ↦ if ‖y‖ ≤ 1 then 0 else ⊤
    let A : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
      {ω | ω.1 ∈ Icc t₀ T ∧ ‖ω.2.1‖ ≤ 1 ∧ ‖ω.2.2‖ ≤ 1}
    WellInsideDom t₀ T Λ .control A ∧ ¬ WellInsideDom t₀ T Λ .euclid A) := by
  intro Λ A
  constructor
  · rw [wellInsideDom_iff]
    refine ⟨?_, 1, zero_lt_one, ?_⟩
    · rintro ⟨s, y, u⟩ ⟨hs, hy, _⟩
      rw [mem_domLambda_iff]
      simp [Λ, hs, hy]
    · rintro ⟨s, y, u⟩ ⟨_, hy, _⟩
      rw [distChi_def]
      refine le_sInf ?_
      rintro _ ⟨⟨s', y', u'⟩, hs', hdom, rfl⟩
      by_cases heq : s = s' ∧ y = y'
      · exfalso
        apply hdom
        rw [mem_domLambda_iff]
        rcases heq with ⟨_, rfl⟩
        simp [Λ, hs', hy]
      · simp [distChiPair_control, heq]
  · intro hE
    rw [wellInsideDom_iff] at hE
    rcases hE with ⟨_, ρ, hρ, hdist⟩
    let i₀ : Fin n := ⟨0, hn⟩
    let u₀ : EuclideanSpace ℝ (Fin m) := 0
    let y₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
    have hy₀ : ‖y₀‖ = 1 := by
      simp [y₀, PiLp.norm_single]
    have hmem : (t₀, y₀, u₀) ∈ A :=
      ⟨⟨le_rfl, ht₀T⟩, hy₀.le, by simp [u₀]⟩
    have hd := hdist _ hmem
    let y₁ : EuclideanSpace ℝ (Fin n) := y₀ + (ρ / 2) • y₀
    have hy₁ : ‖y₁‖ = 1 + ρ / 2 := by
      have hy₁_eq : y₁ = (1 + ρ / 2) • y₀ := by rw [add_smul, one_smul]
      rw [hy₁_eq, norm_smul, hy₀, mul_one, Real.norm_of_nonneg (by positivity)]
    have hnot : (t₀, y₁, u₀) ∉ domLambda t₀ T Λ := by
      rw [mem_domLambda_iff]
      rintro ⟨_, hlt⟩
      dsimp only [Λ] at hlt
      split_ifs at hlt with hle
      · linarith
      · exact lt_irrefl ⊤ hlt
    have hle : distChi Λ t₀ T .euclid (t₀, y₀, u₀) ≤
        distChiPair .euclid (t₀, y₀, u₀) (t₀, y₁, u₀) := by
      rw [distChi_def]
      exact sInf_le ⟨(t₀, y₁, u₀), ⟨le_rfl, ht₀T⟩, hnot, rfl⟩
    have hdiff_norm : ‖y₀ - y₁‖ = ρ / 2 := by
      simp only [y₁, sub_add_cancel_left, norm_neg, norm_smul, hy₀, mul_one,
        Real.norm_of_nonneg (half_pos hρ).le]
    have hpair : distChiPair .euclid (t₀, y₀, u₀) (t₀, y₁, u₀) = ENNReal.ofReal (ρ / 2) := by
      rw [distChiPair_euclid]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero,
        zero_add, add_zero, hdiff_norm, Real.sqrt_sq (half_pos hρ).le]
    rw [hpair] at hle
    have hcontra := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp (hd.trans hle)
    linarith

end DomainGeometry

end Papers.arxiv_2201_06158

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bonis, Frédéric Chazal, Bertrand
   Michel, Wojciech Reise, "Topological phase estimation method for reparameterized periodic
   functions", arXiv:2205.14390 (v1), https://arxiv.org/abs/2205.14390. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.CircleDiagram
public import Papers.arxiv_2205_14390.Defs
public import Papers.arxiv_2205_14390.SamplingInterpolation

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Odometric Sequence Stability and Sampled White-Noise Guarantees (`arXiv:2205.14390v1`)

This module formalizes Section 5, Appendix C, and Appendix D of *Topological phase estimation
method for reparameterized periodic functions* by Thomas Bonis, Frédéric Chazal, Bertrand Michel,
and Wojciech Reise (`arXiv:2205.14390v1`), proved under standard Lean axioms:

- Local-minimum barrier lemma (`min_max_min_image_subset`, `min_max_min_of_diagramSeparation`)
  asserting that the image of a continuous function between two local minima contains
  $[\min(f(x_1), f(x_2)), \max(f(x_1), f(x_2)) + 2\delta]$.
- Prominent local minima $\hat{\mathcal{C}}_\tau$ (`prominentLocalMinSet`), directional valley
  escape radii $R_k^-, R_k^+$ (`leftEscRadius`, `rightEscRadius`), the uniform escape radius
  `odometryEscapeBound`, its comparison against simultaneous two-sided escape radii
  (`max_leftEscRadius_rightEscRadius_le`), and the odometric stability theorem
  (`odometry_cardinality_and_stability`, `exists_ordered_prominentLocalMin_odometry`), giving
  exact cardinality $|\hat{\mathcal{C}}_\tau| = NK$, consecutive displacement bounds
  $|\gamma(\hat{t}_{n+1,k}) - \gamma(\hat{t}_{n,k}) - 1| \le 2 R(\tau + 2\varepsilon)$, and
  non-cumulative multi-step bounds
  $|\gamma(\hat{t}_{n,k}) - \gamma(\hat{t}_{m,k}) - (n - m)| \le 2 R(\tau + 2\varepsilon)$.
- Bottleneck distance bounds between the persistence diagram of a uniformly sampled
  piecewise-linearly interpolated signal $T(f \circ \gamma)$ and the noiseless signal
  $f \circ \gamma$ (`sampled_diagram_bottleneck_sharp`, `sampled_diagram_bottleneck_bound`,
  `sampled_diagram_bottleneck_bound_of_no_localMin_Ioo`), together with the repaired white-noise
  probability lower bound for recovering $N$ under independent centered Gaussian sample noise
  (`iid_gaussian_N_stability_repaired`, `iid_gaussian_N_stability_repaired_Icc`).
-/

public section

namespace Papers.arxiv_2205_14390

open AlgebraicTopology MeasureTheory ProbabilityTheory

/-! ### Local-minimum barrier lemma -/

/-- **Local-minimum barrier estimate**: if $f$ is continuous on $[a, b]$ with finitely many local
extrema, $x_1 < x_2$ lie in `LocalMinSet a b f`, and every point $p \in
\mathrm{supp}(\mathrm{sublevelDiagram}\,a\,b\,f)$ has persistence $p_2 - p_1 \ge 2\delta$, then
$f([x_1, x_2])$ contains $[\min(f(x_1), f(x_2)), \max(f(x_1), f(x_2)) + 2\delta]$. -/
theorem min_max_min_image_subset {a b x₁ x₂ δ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hfin : {x ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite)
    (hx₁ : x₁ ∈ LocalMinSet a b f) (hx₂ : x₂ ∈ LocalMinSet a b f) (hx₁₂ : x₁ < x₂)
    (hpers : ∀ p ∈ (sublevelDiagram a b f).supp, 2 * δ ≤ p.2 - p.1) :
    Set.Icc (min (f x₁) (f x₂)) (max (f x₁) (f x₂) + 2 * δ) ⊆ f '' Set.Icc x₁ x₂ := by
  have h₁ := mem_localMinSet_iff.mp hx₁
  have h₂ := mem_localMinSet_iff.mp hx₂
  exact max_ge_add_two_mul_of_consecutive_localMin hf hfin h₁.1 h₂.1 hx₁₂ h₁.2 h₂.2 hpers

/-- **Local-minimum barrier estimate from diagram separation**: for continuous $f$ on $[a, b]$ with
finitely many local extrema, local minima $x_1 < x_2$, and $\delta \le \delta(D(f|_{[a, b]}))$,
the image $f([x_1, x_2])$ contains $[\min(f(x_1), f(x_2)), \max(f(x_1), f(x_2)) + 2\delta]$. -/
theorem min_max_min_of_diagramSeparation {a b x₁ x₂ δ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hfin : {x ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite)
    (hx₁ : x₁ ∈ LocalMinSet a b f) (hx₂ : x₂ ∈ LocalMinSet a b f) (hx₁₂ : x₁ < x₂)
    (hδ : δ ≤ diagramSeparation (sublevelDiagram a b f)) :
    Set.Icc (min (f x₁) (f x₂)) (max (f x₁) (f x₂) + 2 * δ) ⊆ f '' Set.Icc x₁ x₂ :=
  min_max_min_image_subset hf hfin hx₁ hx₂ hx₁₂ fun _ hp ↦
    (mul_le_mul_of_nonneg_left hδ (by norm_num)).trans
      (two_mul_diagramSeparation_le_pers_of_mem_supp hp)

/-! ### Prominent local minima and valley escape radii -/

/-- Set $\hat{\mathcal{C}}_\tau$ of prominent local minima of $S$ on $[0, 1]$ whose Elder
birth-death pair lies outside the $\tau$-thickened diagonal $\Delta_\tau$, i.e. satisfies
$2\tau < \mathrm{deathOfLocalMin}(0, 1, S, c) - S(c)$. -/
@[nolint defsWithUnderscore]
def prominentLocalMinSet (S : ℝ → ℝ) (τ : ℝ) : Set ℝ :=
  {t : ℝ | ∃ c : LocalMinSet 0 1 S, c.1 = t ∧ 2 * τ < deathOfLocalMin 0 1 S c - S t}

/-- Definitional formula for `prominentLocalMinSet`. -/
lemma prominentLocalMinSet_def (S : ℝ → ℝ) (τ : ℝ) :
    prominentLocalMinSet S τ =
      {t : ℝ | ∃ c : LocalMinSet 0 1 S, c.1 = t ∧ 2 * τ < deathOfLocalMin 0 1 S c - S t} := by
  rfl

/-- Membership characterization for `prominentLocalMinSet`. -/
@[simp, grind =]
lemma mem_prominentLocalMinSet_iff (S : ℝ → ℝ) (τ t : ℝ) :
    t ∈ prominentLocalMinSet S τ ↔
      ∃ c : LocalMinSet 0 1 S, c.1 = t ∧ 2 * τ < deathOfLocalMin 0 1 S c - S t := by
  rfl

/-- Every prominent local minimum belongs to `LocalMinSet 0 1 S`. -/
lemma prominentLocalMinSet_subset_localMinSet (S : ℝ → ℝ) (τ : ℝ) :
    prominentLocalMinSet S τ ⊆ LocalMinSet 0 1 S := by
  rintro t ⟨c, rfl, _⟩
  exact c.2

/-- Left directional valley escape radius
$R_k^- = \sup\{r \ge 0 \mid \forall y \in [x - r, x],\, f(y) \le f(x) + \nu\}$. -/
@[nolint defsWithUnderscore]
noncomputable def leftEscRadius (f : ℝ → ℝ) (ν x : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∀ y ∈ Set.Icc (x - r) x, f y ≤ f x + ν}

/-- Definitional formula for `leftEscRadius`. -/
lemma leftEscRadius_def (f : ℝ → ℝ) (ν x : ℝ) :
    leftEscRadius f ν x = sSup {r : ℝ | 0 ≤ r ∧ ∀ y ∈ Set.Icc (x - r) x, f y ≤ f x + ν} := by
  rfl

/-- Right directional valley escape radius
$R_k^+ = \sup\{r \ge 0 \mid \forall y \in [x, x + r],\, f(y) \le f(x) + \nu\}$. -/
@[nolint defsWithUnderscore]
noncomputable def rightEscRadius (f : ℝ → ℝ) (ν x : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∀ y ∈ Set.Icc x (x + r), f y ≤ f x + ν}

/-- Definitional formula for `rightEscRadius`. -/
lemma rightEscRadius_def (f : ℝ → ℝ) (ν x : ℝ) :
    rightEscRadius f ν x = sSup {r : ℝ | 0 ≤ r ∧ ∀ y ∈ Set.Icc x (x + r), f y ≤ f x + ν} := by
  rfl

/-- Uniform odometric escape bound
$R(\nu) = \sup_{x \in \mathrm{LocalMinSet}(0, 1, f)} \max(R^-(x), R^+(x))$ depending only on
$f$ and $\nu$. -/
@[nolint defsWithUnderscore]
noncomputable def odometryEscapeBound (f : ℝ → ℝ) (ν : ℝ) : ℝ :=
  sSup ((fun x ↦ max (leftEscRadius f ν x) (rightEscRadius f ν x)) '' LocalMinSet 0 1 f)

/-- Definitional formula for `odometryEscapeBound`. -/
lemma odometryEscapeBound_def (f : ℝ → ℝ) (ν : ℝ) :
    odometryEscapeBound f ν =
      sSup ((fun x ↦ max (leftEscRadius f ν x) (rightEscRadius f ν x)) '' LocalMinSet 0 1 f) := by
  rfl

/-- Nonnegativity of `leftEscRadius f ν x`. -/
lemma leftEscRadius_nonneg (f : ℝ → ℝ) (ν x : ℝ) : 0 ≤ leftEscRadius f ν x :=
  Real.sSup_nonneg fun _ hr ↦ hr.1

/-- Nonnegativity of `rightEscRadius f ν x`. -/
lemma rightEscRadius_nonneg (f : ℝ → ℝ) (ν x : ℝ) : 0 ≤ rightEscRadius f ν x :=
  Real.sSup_nonneg fun _ hr ↦ hr.1

/-- Nonnegativity of `odometryEscapeBound f ν`. -/
lemma odometryEscapeBound_nonneg (f : ℝ → ℝ) (ν : ℝ) : 0 ≤ odometryEscapeBound f ν :=
  Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ le_max_of_le_left (leftEscRadius_nonneg f ν x)

/-- Translation invariance of `leftEscRadius` under integer shifts of a $1$-periodic function. -/
lemma leftEscRadius_add_nat {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) (ν x : ℝ) (n : ℕ) :
    leftEscRadius f ν (x + (n : ℝ)) = leftEscRadius f ν x := by
  have hshift : ∀ y : ℝ, f (y + (n : ℝ)) = f y := fun y ↦ by simpa using hf_per.nat_mul n y
  rw [leftEscRadius_def, leftEscRadius_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have hval := h (y + (n : ℝ)) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rwa [hshift y, hshift x] at hval
  · have hval := h (y - (n : ℝ)) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsub : f (y - (n : ℝ)) = f y := by simpa using (hshift (y - (n : ℝ))).symm
    rwa [hsub, ← hshift x] at hval

/-- Translation invariance of `rightEscRadius` under integer shifts of a $1$-periodic function. -/
lemma rightEscRadius_add_nat {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) (ν x : ℝ) (n : ℕ) :
    rightEscRadius f ν (x + (n : ℝ)) = rightEscRadius f ν x := by
  have hshift : ∀ y : ℝ, f (y + (n : ℝ)) = f y := fun y ↦ by simpa using hf_per.nat_mul n y
  rw [rightEscRadius_def, rightEscRadius_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have hval := h (y + (n : ℝ)) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rwa [hshift y, hshift x] at hval
  · have hval := h (y - (n : ℝ)) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsub : f (y - (n : ℝ)) = f y := by simpa using (hshift (y - (n : ℝ))).symm
    rwa [hsub, ← hshift x] at hval

/-- Any radius $r > 0$ at which $f(x - r) - f(x) > \nu$ upper-bounds `leftEscRadius f ν x`. -/
lemma leftEscRadius_le_of_lt {f : ℝ → ℝ} {ν x r : ℝ} (hν : 0 ≤ ν) (hr : 0 < r)
    (hgt : f x + ν < f (x - r)) :
    leftEscRadius f ν x ≤ r := by
  have hne : {s : ℝ | 0 ≤ s ∧ ∀ y ∈ Set.Icc (x - s) x, f y ≤ f x + ν}.Nonempty :=
    ⟨0, le_rfl, fun y hy ↦ by rw [le_antisymm hy.2 (by linarith [hy.1])]; linarith⟩
  refine csSup_le hne fun s hs ↦ ?_
  by_contra hsr; push Not at hsr
  linarith [hs.2 (x - r) ⟨by linarith, by linarith⟩]

/-- Any radius $r > 0$ at which $f(x + r) - f(x) > \nu$ upper-bounds `rightEscRadius f ν x`. -/
lemma rightEscRadius_le_of_lt {f : ℝ → ℝ} {ν x r : ℝ} (hν : 0 ≤ ν) (hr : 0 < r)
    (hgt : f x + ν < f (x + r)) :
    rightEscRadius f ν x ≤ r := by
  have hne : {s : ℝ | 0 ≤ s ∧ ∀ y ∈ Set.Icc x (x + s), f y ≤ f x + ν}.Nonempty :=
    ⟨0, le_rfl, fun y hy ↦ by rw [le_antisymm (by linarith [hy.2]) hy.1]; linarith⟩
  refine csSup_le hne fun s hs ↦ ?_
  by_contra hsr; push Not at hsr
  linarith [hs.2 (x + r) ⟨by linarith, by linarith⟩]

/-- Comparison between directional escape radii and any simultaneous two-sided escape radius:
if $r > 0$ satisfies $f(x + r) - f(x) > \nu$ and $f(x - r) - f(x) > \nu$, then
$\max(R^-(x), R^+(x)) \le r$. -/
theorem max_leftEscRadius_rightEscRadius_le {f : ℝ → ℝ} {ν x r : ℝ} (hν : 0 ≤ ν) (hr : 0 < r)
    (hpos : ν < f (x + r) - f x) (hneg : ν < f (x - r) - f x) :
    max (leftEscRadius f ν x) (rightEscRadius f ν x) ≤ r :=
  max_le (leftEscRadius_le_of_lt hν hr (by linarith)) (rightEscRadius_le_of_lt hν hr (by linarith))

/-! ### Private helper lemmas for periodic local minima, valleys, and ordering -/

private lemma periodic_sublevelDiagram_zero_nat {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hf_max : ∀ x, f x ≤ f 0) (N : ℕ) :
    sublevelDiagram 0 (N : ℝ) f = N • sublevelDiagram 0 1 f := by
  induction N with
  | zero => simp [sublevelDiagram_self]
  | succ k ih =>
    have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hfk : f (k : ℝ) = f 0 := by simpa using hf_per.nat_mul k 0
    have hconcat := sublevelDiagram_concat_at_max (Nat.cast_nonneg k) hk1 hf_cont.continuousOn
      hfk (fun x _ ↦ hf_max x)
    have hshift : sublevelDiagram (k : ℝ) ((k + 1 : ℕ) : ℝ) f = sublevelDiagram 0 1 f := by
      have hcomp := sublevelDiagram_comp_monotoneOn (a := (0 : ℝ)) (b := 1) (c := (k : ℝ))
        (d := ((k + 1 : ℕ) : ℝ)) (f := f) (γ := fun t ↦ t + (k : ℝ)) zero_le_one hk1
        hf_cont.continuousOn (continuous_id.add continuous_const).continuousOn
        (fun _ _ _ _ h ↦ by linarith) (by ring) (by push_cast; ring)
      rw [← hcomp]
      exact sublevelDiagram_congr fun t _ ↦ by simpa using hf_per.nat_mul k t
    rw [hconcat, ih, hshift, succ_nsmul]

private lemma sublevelDiagram_comp_reparam_eq_nsmul {f γ : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hf_max : ∀ x, f x ≤ f 0)
    (hγ : IsReparametrization γ N) :
    sublevelDiagram 0 1 (f ∘ γ) = N • sublevelDiagram 0 1 f := by
  have hcomp := sublevelDiagram_comp_monotoneOn (a := (0 : ℝ)) (b := 1) (c := 0) (d := (N : ℝ))
    zero_le_one (Nat.cast_nonneg N) hf_cont.continuousOn hγ.continuousOn
    hγ.strictMonoOn.monotoneOn hγ.map_zero hγ.map_one
  rw [hcomp, periodic_sublevelDiagram_zero_nat hf_per hf_cont hf_max N]

private lemma localMin_mem_Ioo_of_forall_le {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hfin : {x ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite)
    (hfa : ∀ x ∈ Set.Icc a b, f x ≤ f a) (hfb : ∀ x ∈ Set.Icc a b, f x ≤ f b)
    {x : ℝ} (hx : x ∈ LocalMinSet a b f) :
    x ∈ Set.Ioo a b := by
  obtain ⟨hxIcc, hxmin⟩ := mem_localMinSet_iff.mp hx
  refine ⟨lt_of_le_of_ne hxIcc.1 ?_, lt_of_le_of_ne hxIcc.2 ?_⟩
  · intro hax
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hxmin
    rcases hxmin with ⟨r, hr_pos, hr_sub⟩
    set v := min b (a + r / 2)
    have hav : a < v := lt_min hab (by linarith)
    refine not_const_Icc_of_finite_localExtrema hfin le_rfl hav (min_le_left _ _) fun y hy ↦ ?_
    have hyIcc : y ∈ Set.Icc a b := ⟨hy.1, hy.2.trans (min_le_left _ _)⟩
    have hyU : y ∈ Metric.ball x r ∩ Set.Icc a b := ⟨by
      rw [Metric.mem_ball, Real.dist_eq, ← hax, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      linarith [hy.2.trans (min_le_right _ _)], hyIcc⟩
    exact le_antisymm (hfa y hyIcc) (hax ▸ hr_sub hyU)
  · intro hxb
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hxmin
    rcases hxmin with ⟨r, hr_pos, hr_sub⟩
    set u := max a (b - r / 2)
    have hau : a ≤ u := le_max_left _ _
    have hub : u < b := max_lt hab (by linarith)
    refine not_const_Icc_of_finite_localExtrema hfin hau hub le_rfl fun y hy ↦ ?_
    have hyIcc : y ∈ Set.Icc a b := ⟨hau.trans hy.1, hy.2⟩
    have hmemU : ∀ z, z ∈ Set.Icc a b → u ≤ z → z ∈ Metric.ball x r ∩ Set.Icc a b :=
      fun z hz hzu ↦ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, hxb, abs_of_nonpos (sub_nonpos.mpr hz.2)]
        linarith [(le_max_right a (b - r / 2)).trans hzu], hz⟩
    have hfy : f y = f b := le_antisymm (hfb y hyIcc) (hxb ▸ hr_sub (hmemU y hyIcc hy.1))
    have hfu : f u = f b :=
      le_antisymm (hfb u ⟨hau, hub.le⟩) (hxb ▸ hr_sub (hmemU u ⟨hau, hub.le⟩ le_rfl))
    exact hfy.trans hfu.symm

private lemma finite_localExtrema_periodic_Icc {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hfin : {x ∈ Set.Icc 0 1 |
      IsLocalMinOn f (Set.Icc 0 1) x ∨ IsLocalMaxOn f (Set.Icc 0 1) x}.Finite) (N : ℕ) :
    {x ∈ Set.Icc 0 (N : ℝ) |
      IsLocalMinOn f (Set.Icc 0 (N : ℝ)) x ∨ IsLocalMaxOn f (Set.Icc 0 (N : ℝ)) x}.Finite := by
  have hshift : ∀ (k : ℕ) (y : ℝ), f (y + (k : ℝ)) = f y := fun k y ↦ by
    simpa using hf_per.nat_mul k y
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact (Set.finite_singleton (0 : ℝ)).subset fun x hx ↦ by
      simp only [Nat.cast_zero, Set.Icc_self, Set.mem_singleton_iff] at hx ⊢; exact hx.1
  · refine (Set.finite_iUnion fun k : Fin N ↦
      hfin.image (fun u : ℝ ↦ u + (k.1 : ℝ))).subset fun x ⟨hxIcc, hext⟩ ↦ ?_
    have hexk : ∃ k : Fin N, x ∈ Set.Icc (k.1 : ℝ) ((k.1 : ℝ) + 1) := by
      rcases eq_or_lt_of_le hxIcc.2 with rfl | hlt
      · refine ⟨⟨N - 1, by omega⟩, by exact_mod_cast Nat.sub_le N 1, ?_⟩
        rw [Nat.cast_sub hN, Nat.cast_one]; linarith
      · exact ⟨⟨⌊x⌋₊, (Nat.floor_lt hxIcc.1).mpr hlt⟩, Nat.floor_le hxIcc.1,
          (Nat.lt_floor_add_one x).le⟩
    rcases hexk with ⟨k, hk_mem⟩
    refine Set.mem_iUnion.mpr ⟨k, x - (k.1 : ℝ),
      ⟨⟨by linarith [hk_mem.1], by linarith [hk_mem.2]⟩, ?_⟩, by ring⟩
    have htend : Filter.Tendsto (fun u : ℝ ↦ u + (k.1 : ℝ))
        (nhdsWithin (x - (k.1 : ℝ)) (Set.Icc 0 1))
        (nhdsWithin x (Set.Icc (k.1 : ℝ) ((k.1 : ℝ) + 1))) := by
      have hlim : Filter.Tendsto (fun u : ℝ ↦ u + (k.1 : ℝ)) (nhds (x - (k.1 : ℝ))) (nhds x) := by
        simpa [sub_add_cancel] using
          (by fun_prop : ContinuousAt (fun u : ℝ ↦ u + (k.1 : ℝ)) (x - (k.1 : ℝ))).tendsto
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hlim.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦
          ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hsub_k : Set.Icc (k.1 : ℝ) ((k.1 : ℝ) + 1) ⊆ Set.Icc 0 (N : ℝ) := fun y hy ↦
      ⟨(Nat.cast_nonneg k.1).trans hy.1, hy.2.trans (by exact_mod_cast k.2)⟩
    have hxval : f (x - (k.1 : ℝ)) = f x := by
      simpa [sub_add_cancel] using (hshift k.1 (x - (k.1 : ℝ))).symm
    rcases hext with hmin | hmax
    · left
      have hmin' := hmin.mono hsub_k
      rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem] at hmin' ⊢
      rcases hmin' with ⟨U, hU, hle⟩
      exact ⟨_, htend hU, fun u hu ↦ by
        have := hle (u + (k.1 : ℝ)) hu; rw [hshift k.1 u] at this; linarith⟩
    · right
      have hmax' := hmax.mono hsub_k
      rw [IsLocalMaxOn, IsMaxFilter, Filter.eventually_iff_exists_mem] at hmax' ⊢
      rcases hmax' with ⟨U, hU, hle⟩
      exact ⟨_, htend hU, fun u hu ↦ by
        have := hle (u + (k.1 : ℝ)) hu; rw [hshift k.1 u] at this; linarith⟩

private lemma finite_localExtrema_comp_reparam {f γ : ℝ → ℝ} {N : ℕ}
    (hγ : IsReparametrization γ N)
    (hfin : {x ∈ Set.Icc 0 (N : ℝ) |
      IsLocalMinOn f (Set.Icc 0 (N : ℝ)) x ∨ IsLocalMaxOn f (Set.Icc 0 (N : ℝ)) x}.Finite) :
    {t ∈ Set.Icc 0 1 |
      IsLocalMinOn (f ∘ γ) (Set.Icc 0 1) t ∨ IsLocalMaxOn (f ∘ γ) (Set.Icc 0 1) t}.Finite := by
  refine (hfin.image (reparamInv γ N)).subset fun t ⟨htIcc, hext⟩ ↦ ?_
  refine ⟨γ t, ⟨hγ.mem_Icc_of_mem_Icc htIcc, ?_⟩, hγ.reparamInv_apply_self htIcc⟩
  have htend : Filter.Tendsto (reparamInv γ N) (nhdsWithin (γ t) (Set.Icc 0 (N : ℝ)))
      (nhdsWithin t (Set.Icc 0 1)) := by
    have hcont : Filter.Tendsto (reparamInv γ N) (nhdsWithin (γ t) (Set.Icc 0 (N : ℝ)))
        (nhds (reparamInv γ N (γ t))) :=
      (hγ.continuousOn_reparamInv (γ t) (hγ.mem_Icc_of_mem_Icc htIcc)).tendsto
    rw [hγ.reparamInv_apply_self htIcc] at hcont
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hγ.reparamInv_mem_Icc hy)
  rcases hext with hmin | hmax
  · left
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem] at hmin ⊢
    rcases hmin with ⟨U, hU, hle⟩
    refine ⟨reparamInv γ N ⁻¹' U ∩ Set.Icc 0 (N : ℝ),
      Filter.inter_mem (htend hU) self_mem_nhdsWithin, fun y ⟨hyU, hyIcc⟩ ↦ ?_⟩
    have hval := hle (reparamInv γ N y) hyU
    change f (γ t) ≤ f (γ (reparamInv γ N y)) at hval
    rwa [hγ.apply_reparamInv hyIcc] at hval
  · right
    rw [IsLocalMaxOn, IsMaxFilter, Filter.eventually_iff_exists_mem] at hmax ⊢
    rcases hmax with ⟨U, hU, hle⟩
    refine ⟨reparamInv γ N ⁻¹' U ∩ Set.Icc 0 (N : ℝ),
      Filter.inter_mem (htend hU) self_mem_nhdsWithin, fun y ⟨hyU, hyIcc⟩ ↦ ?_⟩
    have hval := hle (reparamInv γ N y) hyU
    change f (γ (reparamInv γ N y)) ≤ f (γ t) at hval
    rwa [hγ.apply_reparamInv hyIcc] at hval

private lemma localMin_add_nat_iff {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_max : ∀ x, f x ≤ f 0)
    (hfin : {x ∈ Set.Icc 0 1 |
      IsLocalMinOn f (Set.Icc 0 1) x ∨ IsLocalMaxOn f (Set.Icc 0 1) x}.Finite)
    {N : ℕ} (hN : 0 < N) {x : ℝ} :
    x ∈ LocalMinSet 0 (N : ℝ) f ↔
      ∃ (n : Fin N) (u : ℝ), u ∈ LocalMinSet 0 1 f ∧ x = u + (n.1 : ℝ) := by
  have hshift : ∀ (k : ℕ) (y : ℝ), f (y + (k : ℝ)) = f y := fun k y ↦ by
    simpa using hf_per.nat_mul k y
  constructor
  · intro hx
    have hfN : f (N : ℝ) = f 0 := by simpa using hshift N 0
    have hx_oo : x ∈ Set.Ioo 0 (N : ℝ) := localMin_mem_Ioo_of_forall_le (Nat.cast_pos.mpr hN)
      (finite_localExtrema_periodic_Icc hf_per hfin N) (fun y _ ↦ hf_max y)
      (fun y _ ↦ hfN.symm ▸ hf_max y) hx
    let n : Fin N := ⟨⌊x⌋₊, (Nat.floor_lt hx_oo.1.le).mpr hx_oo.2⟩
    let u : ℝ := x - (n.1 : ℝ)
    refine ⟨n, u, mem_localMinSet_iff.mpr
      ⟨⟨sub_nonneg.mpr (Nat.floor_le hx_oo.1.le), by linarith [Nat.lt_floor_add_one x]⟩, ?_⟩,
      by ring⟩
    have hmin' : IsLocalMinOn f (Set.Icc (n.1 : ℝ) ((n.1 : ℝ) + 1)) x :=
      (mem_localMinSet_iff.mp hx).2.mono fun y hy ↦
        ⟨(Nat.cast_nonneg n.1).trans hy.1, hy.2.trans (by exact_mod_cast n.2)⟩
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem] at hmin' ⊢
    rcases hmin' with ⟨U, hU, hle⟩
    have htend : Filter.Tendsto (fun v : ℝ ↦ v + (n.1 : ℝ)) (nhdsWithin u (Set.Icc 0 1))
        (nhdsWithin x (Set.Icc (n.1 : ℝ) ((n.1 : ℝ) + 1))) := by
      have hlim : Filter.Tendsto (fun v : ℝ ↦ v + (n.1 : ℝ)) (nhds u) (nhds x) := by
        simpa [u, sub_add_cancel] using
          (by fun_prop : ContinuousAt (fun v : ℝ ↦ v + (n.1 : ℝ)) u).tendsto
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hlim.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun v hv ↦
          ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    refine ⟨(fun v ↦ v + (n.1 : ℝ)) ⁻¹' U, htend hU, fun v hv ↦ ?_⟩
    have hval := hle (v + (n.1 : ℝ)) hv
    rw [hshift n.1 v] at hval
    have hux : f u = f x := by simpa [u, sub_add_cancel] using (hshift n.1 u).symm
    linarith
  · rintro ⟨n, u, hu, rfl⟩
    have hf1 : f 1 = f 0 := by simpa using hf_per 0
    have hu_oo : u ∈ Set.Ioo 0 1 := localMin_mem_Ioo_of_forall_le zero_lt_one hfin
      (fun y _ ↦ hf_max y) (fun y _ ↦ hf1.symm ▸ hf_max y) hu
    have hIcc : u + (n.1 : ℝ) ∈ Set.Icc 0 (N : ℝ) :=
      ⟨by linarith [hu_oo.1, Nat.cast_nonneg (α := ℝ) n.1],
        by linarith [hu_oo.2, show (n.1 : ℝ) + 1 ≤ (N : ℝ) by exact_mod_cast n.2]⟩
    refine mem_localMinSet_iff.mpr ⟨hIcc, ?_⟩
    have hmin_u : IsLocalMin f u :=
      (mem_localMinSet_iff.mp hu).2.isLocalMin (Icc_mem_nhds hu_oo.1 hu_oo.2)
    have hmin_shift : IsLocalMin f (u + (n.1 : ℝ)) := by
      rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem] at hmin_u ⊢
      rcases hmin_u with ⟨U, hU, hle⟩
      have hlim : Filter.Tendsto (fun y : ℝ ↦ y - (n.1 : ℝ)) (nhds (u + (n.1 : ℝ))) (nhds u) := by
        simpa [add_sub_cancel_right] using
          (by fun_prop : ContinuousAt (fun y : ℝ ↦ y - (n.1 : ℝ)) (u + (n.1 : ℝ))).tendsto
      refine ⟨(fun y : ℝ ↦ y - (n.1 : ℝ)) ⁻¹' U, hlim hU, fun y hy ↦ ?_⟩
      have hval := hle (y - (n.1 : ℝ)) hy
      have hy_eq : f (y - (n.1 : ℝ)) = f y := by
        simpa [sub_add_cancel] using (hshift n.1 (y - (n.1 : ℝ))).symm
      rw [hy_eq, ← hshift n.1 u] at hval
      exact hval
    exact hmin_shift.isLocalMinOn _

private lemma mem_localMinSet_comp_reparam_iff {f γ : ℝ → ℝ} {N : ℕ}
    (hγ : IsReparametrization γ N) {t : ℝ} :
    t ∈ LocalMinSet 0 1 (f ∘ γ) ↔ t ∈ Set.Icc 0 1 ∧ γ t ∈ LocalMinSet 0 (N : ℝ) f := by
  constructor
  · intro ht
    obtain ⟨htIcc, htmin⟩ := mem_localMinSet_iff.mp ht
    refine ⟨htIcc, mem_localMinSet_iff.mpr ⟨hγ.mem_Icc_of_mem_Icc htIcc, ?_⟩⟩
    have htend : Filter.Tendsto (reparamInv γ N) (nhdsWithin (γ t) (Set.Icc 0 (N : ℝ)))
        (nhdsWithin t (Set.Icc 0 1)) := by
      have hcont : Filter.Tendsto (reparamInv γ N) (nhdsWithin (γ t) (Set.Icc 0 (N : ℝ)))
          (nhds (reparamInv γ N (γ t))) :=
        (hγ.continuousOn_reparamInv (γ t) (hγ.mem_Icc_of_mem_Icc htIcc)).tendsto
      rw [hγ.reparamInv_apply_self htIcc] at hcont
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
        (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hγ.reparamInv_mem_Icc hy)
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem] at htmin ⊢
    rcases htmin with ⟨U, hU, hle⟩
    refine ⟨reparamInv γ N ⁻¹' U ∩ Set.Icc 0 (N : ℝ),
      Filter.inter_mem (htend hU) self_mem_nhdsWithin, fun y ⟨hyU, hyIcc⟩ ↦ ?_⟩
    have hval := hle (reparamInv γ N y) hyU
    change f (γ t) ≤ f (γ (reparamInv γ N y)) at hval
    rwa [hγ.apply_reparamInv hyIcc] at hval
  · rintro ⟨htIcc, hγmin⟩
    refine mem_localMinSet_iff.mpr ⟨htIcc, ?_⟩
    have htend : Filter.Tendsto γ (nhdsWithin t (Set.Icc 0 1))
        (nhdsWithin (γ t) (Set.Icc 0 (N : ℝ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hγ.continuousOn t htIcc).tendsto
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hγ.mem_Icc_of_mem_Icc hs)
    have hmin := (mem_localMinSet_iff.mp hγmin).2
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff_exists_mem] at hmin ⊢
    rcases hmin with ⟨U, hU, hle⟩
    exact ⟨γ ⁻¹' U, htend hU, fun s hs ↦ hle (γ s) hs⟩

private lemma card_localMinSet_comp_reparam {f γ : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_max : ∀ x, f x ≤ f 0)
    (hfin : {x ∈ Set.Icc 0 1 |
      IsLocalMinOn f (Set.Icc 0 1) x ∨ IsLocalMaxOn f (Set.Icc 0 1) x}.Finite)
    (hγ : IsReparametrization γ N) :
    Nat.card (LocalMinSet 0 1 (f ∘ γ)) = N * Nat.card (LocalMinSet 0 1 f) := by
  have hf1 : f 1 = f 0 := by simpa using hf_per 0
  have hu_oo : ∀ u : LocalMinSet 0 1 f, u.1 ∈ Set.Ioo 0 1 := fun u ↦
    localMin_mem_Ioo_of_forall_le zero_lt_one hfin (fun y _ ↦ hf_max y)
      (fun y _ ↦ hf1.symm ▸ hf_max y) u.2
  let toFun : Fin N × LocalMinSet 0 1 f → LocalMinSet 0 1 (f ∘ γ) := fun p ↦ by
    have hx := (localMin_add_nat_iff hf_per hf_max hfin hγ.pos).mpr ⟨p.1, p.2.1, p.2.2, rfl⟩
    have hxIcc := (mem_localMinSet_iff.mp hx).1
    refine ⟨reparamInv γ N (p.2.1 + (p.1.1 : ℝ)), (mem_localMinSet_comp_reparam_iff hγ).mpr
      ⟨hγ.reparamInv_mem_Icc hxIcc, ?_⟩⟩
    rwa [hγ.apply_reparamInv hxIcc]
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · rintro ⟨n₁, u₁⟩ ⟨n₂, u₂⟩ heq
      have h1 : u₁.1 + (n₁.1 : ℝ) ∈ Set.Icc 0 (N : ℝ) :=
        ⟨by linarith [(hu_oo u₁).1, Nat.cast_nonneg (α := ℝ) n₁.1],
          by linarith [(hu_oo u₁).2, show (n₁.1 : ℝ) + 1 ≤ (N : ℝ) by exact_mod_cast n₁.2]⟩
      have h2 : u₂.1 + (n₂.1 : ℝ) ∈ Set.Icc 0 (N : ℝ) :=
        ⟨by linarith [(hu_oo u₂).1, Nat.cast_nonneg (α := ℝ) n₂.1],
          by linarith [(hu_oo u₂).2, show (n₂.1 : ℝ) + 1 ≤ (N : ℝ) by exact_mod_cast n₂.2]⟩
      have hsum : u₁.1 + (n₁.1 : ℝ) = u₂.1 + (n₂.1 : ℝ) := by
        have := congrArg γ (congrArg Subtype.val heq)
        rwa [hγ.apply_reparamInv h1, hγ.apply_reparamInv h2] at this
      have hn : n₁ = n₂ := Fin.ext (by
        have h12 : n₁.1 < n₂.1 + 1 := by
          have hreal : (n₁.1 : ℝ) < (n₂.1 : ℝ) + 1 := by
            linarith [(hu_oo u₁).1, (hu_oo u₂).2]
          exact_mod_cast hreal
        have h21 : n₂.1 < n₁.1 + 1 := by
          have hreal : (n₂.1 : ℝ) < (n₁.1 : ℝ) + 1 := by
            linarith [(hu_oo u₂).1, (hu_oo u₁).2]
          exact_mod_cast hreal
        omega)
      subst hn
      exact Prod.ext rfl (Subtype.ext (by linarith))
    · rintro ⟨t, ht⟩
      obtain ⟨htIcc, hγmin⟩ := (mem_localMinSet_comp_reparam_iff hγ).mp ht
      obtain ⟨n, u, hu, hγt⟩ := (localMin_add_nat_iff hf_per hf_max hfin hγ.pos).mp hγmin
      refine ⟨(n, ⟨u, hu⟩), Subtype.ext ?_⟩
      change reparamInv γ N (u + (n.1 : ℝ)) = t
      rw [← hγt, hγ.reparamInv_apply_self htIcc]
  rw [← Nat.card_congr (Equiv.ofBijective toFun hbij), Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma strictAntiOn_concat {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictAntiOn f (Set.Icc a b)) (h2 : StrictAntiOn f (Set.Icc b c)) :
    StrictAntiOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_total y b with hyb | hby
  · exact h1 ⟨hx.1, hxy.le.trans hyb⟩ ⟨hx.1.trans hxy.le, hyb⟩ hxy
  · rcases le_total x b with hxb | hbx
    · rcases eq_or_lt_of_le hxb with rfl | hxb_lt
      · exact h2 ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hxy
      · rcases eq_or_lt_of_le hby with rfl | hby_lt
        · exact h1 ⟨hx.1, hxb_lt.le⟩ ⟨hab, le_rfl⟩ hxb_lt
        · exact (h2 ⟨le_rfl, hbc⟩ ⟨hby_lt.le, hy.2⟩ hby_lt).trans
            (h1 ⟨hx.1, hxb_lt.le⟩ ⟨hab, le_rfl⟩ hxb_lt)
    · exact h2 ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy

private lemma strictMonoOn_concat {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictMonoOn f (Set.Icc a b)) (h2 : StrictMonoOn f (Set.Icc b c)) :
    StrictMonoOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_total y b with hyb | hby
  · exact h1 ⟨hx.1, hxy.le.trans hyb⟩ ⟨hx.1.trans hxy.le, hyb⟩ hxy
  · rcases le_total x b with hxb | hbx
    · rcases eq_or_lt_of_le hxb with rfl | hxb_lt
      · exact h2 ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hxy
      · rcases eq_or_lt_of_le hby with rfl | hby_lt
        · exact h1 ⟨hx.1, hxb_lt.le⟩ ⟨hab, le_rfl⟩ hxb_lt
        · exact (h1 ⟨hx.1, hxb_lt.le⟩ ⟨hab, le_rfl⟩ hxb_lt).trans
            (h2 ⟨le_rfl, hbc⟩ ⟨hby_lt.le, hy.2⟩ hby_lt)
    · exact h2 ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy

private lemma isLocalMinOn_of_anti_mono {a b u v w : ℝ} {f : ℝ → ℝ}
    (hau : a ≤ u) (huv : u < v) (hvw : v < w) (hwb : w ≤ b)
    (hL : StrictAntiOn f (Set.Icc u v)) (hR : StrictMonoOn f (Set.Icc v w)) :
    v ∈ LocalMinSet a b f := by
  refine mem_localMinSet_iff.mpr ⟨⟨hau.trans huv.le, hvw.le.trans hwb⟩, ?_⟩
  have hloc : IsLocalMin f v := Filter.eventually_of_mem (Icc_mem_nhds huv hvw) fun y hy ↦ by
    rcases le_total y v with hyv | hvy
    · exact hL.antitoneOn ⟨hy.1, hyv⟩ ⟨huv.le, le_rfl⟩ hyv
    · exact hR.monotoneOn ⟨le_rfl, hvw.le⟩ ⟨hvy, hy.2⟩ hvy
  exact hloc.isLocalMinOn _

private lemma not_strictMonoOn_left_of_localMin {a b u x : ℝ} {f : ℝ → ℝ}
    (hx : x ∈ LocalMinSet a b f) (hau : a ≤ u) (hux : u < x)
    (hmono : StrictMonoOn f (Set.Icc u x)) : False := by
  have hloc := (mem_localMinSet_iff.mp hx).2
  rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hloc
  rcases hloc with ⟨r, hr_pos, hr_sub⟩
  set y := max u (x - r / 2)
  have hy_ge : u ≤ y := le_max_left _ _
  have hy_lt : y < x := max_lt hux (by linarith)
  have hyIcc : y ∈ Set.Icc a b := ⟨hau.trans hy_ge, hy_lt.le.trans (mem_localMinSet_iff.mp hx).1.2⟩
  have hyU : y ∈ Metric.ball x r ∩ Set.Icc a b := ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy_lt.le)]
    linarith [le_max_right u (x - r / 2)], hyIcc⟩
  exact not_le_of_gt (hmono ⟨hy_ge, hy_lt.le⟩ ⟨hux.le, le_rfl⟩ hy_lt) (hr_sub hyU)

private lemma not_strictAntiOn_right_of_localMin {a b x w : ℝ} {f : ℝ → ℝ}
    (hx : x ∈ LocalMinSet a b f) (hxw : x < w) (hwb : w ≤ b)
    (hanti : StrictAntiOn f (Set.Icc x w)) : False := by
  have hloc := (mem_localMinSet_iff.mp hx).2
  rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hloc
  rcases hloc with ⟨r, hr_pos, hr_sub⟩
  set y := min w (x + r / 2)
  have hy_gt : x < y := lt_min hxw (by linarith)
  have hy_le : y ≤ w := min_le_left _ _
  have hyIcc : y ∈ Set.Icc a b := ⟨(mem_localMinSet_iff.mp hx).1.1.trans hy_gt.le, hy_le.trans hwb⟩
  have hyU : y ∈ Metric.ball x r ∩ Set.Icc a b := ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_gt.le)]
    linarith [min_le_right w (x + r / 2)], hyIcc⟩
  exact not_le_of_gt (hanti ⟨le_rfl, hxw.le⟩ ⟨hy_gt.le, hy_le⟩ hy_gt) (hr_sub hyU)

private lemma exists_valley_bounds_of_localMin {a b x δ : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hfin : {y ∈ Set.Icc a b |
      IsLocalMinOn f (Set.Icc a b) y ∨ IsLocalMaxOn f (Set.Icc a b) y}.Finite)
    (hfa : ∀ y ∈ Set.Icc a b, f y ≤ f a) (hfb : ∀ y ∈ Set.Icc a b, f y ≤ f b)
    (hx : x ∈ LocalMinSet a b f) (hδ : 0 ≤ δ)
    (hpers : ∀ p ∈ (sublevelDiagram a b f).supp, 2 * δ ≤ p.2 - p.1) :
    ∃ cL cR : ℝ, a ≤ cL ∧ cL < x ∧ x < cR ∧ cR ≤ b ∧
      f x + 2 * δ ≤ f cL ∧ f x + 2 * δ ≤ f cR ∧
      StrictAntiOn f (Set.Icc cL x) ∧ StrictMonoOn f (Set.Icc x cR) := by
  classical
  obtain ⟨n, z, _, hz0, hzn, hz, hz_all, hf_seg⟩ :=
    exists_strictMono_partition_of_finite_localExtrema hab hf hfin
  have hx_oo : x ∈ Set.Ioo a b := localMin_mem_Ioo_of_forall_le hab hfin hfa hfb hx
  obtain ⟨q, hzq⟩ := hz_all x (mem_localMinSet_iff.mp hx).1 (Or.inl (mem_localMinSet_iff.mp hx).2)
  have hq0 : 0 < q.1 := by
    by_contra h0
    have hq_eq : q = 0 := Fin.ext (by change q.1 = 0; omega)
    rw [hq_eq, hz0] at hzq; linarith [hx_oo.1]
  have hqn : q.1 < n := by
    by_contra hlast
    have hq_eq : q = Fin.last n := Fin.ext (by change q.1 = n; have := q.2; omega)
    rw [hq_eq, hzn] at hzq; linarith [hx_oo.2]
  have hmax_bound : f x + 2 * δ ≤ f a ∧ f x + 2 * δ ≤ f b := by
    let c : LocalMinSet a b f := ⟨x, hx⟩
    have hsupp := localMin_mem_supp_sublevelDiagram hab hf hfin c
    have hp := hpers _ hsupp
    have htop := (supp_sublevelDiagram_subset_Icc hab.le hf hsupp).2
    have hne_ab : (f '' Set.Icc a b).Nonempty := (Set.nonempty_Icc.mpr hab.le).image f
    have hsup_a : sSup (f '' Set.Icc a b) ≤ f a :=
      csSup_le hne_ab (by rintro _ ⟨y, hy, rfl⟩; exact hfa y hy)
    have hsup_b : sSup (f '' Set.Icc a b) ≤ f b :=
      csSup_le hne_ab (by rintro _ ⟨y, hy, rfl⟩; exact hfb y hy)
    exact ⟨by linarith, by linarith⟩
  -- Left valley boundary pL
  let SL := Finset.univ.filter fun p : Fin (n + 1) ↦ p ≤ q ∧ StrictAntiOn f (Set.Icc (z p) (z q))
  have hq_SL : q ∈ SL := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, fun _ hu _ hv huv ↦ by linarith [hu.1, hu.2, hv.1, hv.2]⟩
  let pL := SL.min' ⟨q, hq_SL⟩
  have hpL_mem := Finset.min'_mem SL ⟨q, hq_SL⟩
  have hpL_le_q : pL ≤ q := (Finset.mem_filter.mp hpL_mem).2.1
  have hpL_anti : StrictAntiOn f (Set.Icc (z pL) (z q)) := (Finset.mem_filter.mp hpL_mem).2.2
  have hpL_lt_q : pL < q := by
    let jq : Fin n := ⟨q.1 - 1, by omega⟩
    have hjq_succ : jq.succ = q := Fin.ext (by change (q.1 - 1) + 1 = q.1; omega)
    have hjq_lt : jq.castSucc < q := hjq_succ ▸ Fin.castSucc_lt_succ (i := jq)
    have hseg := hf_seg jq; rw [hjq_succ] at hseg
    have hanti_jq : StrictAntiOn f (Set.Icc (z jq.castSucc) (z q)) := by
      refine hseg.resolve_left fun hmono ↦ ?_
      have hmono' : StrictMonoOn f (Set.Icc (z jq.castSucc) x) := hzq ▸ hmono
      exact not_strictMonoOn_left_of_localMin hx (hz0 ▸ hz.monotone (Fin.zero_le _))
        (hzq ▸ hz hjq_lt) hmono'
    exact (Finset.min'_le SL jq.castSucc (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hjq_lt.le, hanti_jq⟩)).trans_lt hjq_lt
  have hpL_val : f x + 2 * δ ≤ f (z pL) := by
    by_cases hpL0 : pL.1 = 0
    · have hpL_eq : pL = 0 := Fin.ext hpL0
      rw [hpL_eq, hz0]; exact hmax_bound.1
    · let jL : Fin n := ⟨pL.1 - 1, by have := pL.2; omega⟩
      have hjL_succ : jL.succ = pL := Fin.ext (by change (pL.1 - 1) + 1 = pL.1; omega)
      have hjL_lt : jL.castSucc < pL := hjL_succ ▸ Fin.castSucc_lt_succ (i := jL)
      have hjL_mono : StrictMonoOn f (Set.Icc (z jL.castSucc) (z pL)) := by
        have hseg := hf_seg jL; rw [hjL_succ] at hseg
        exact hseg.resolve_right fun hanti ↦ not_le_of_gt hjL_lt (Finset.min'_le SL jL.castSucc
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjL_lt.le.trans hpL_le_q,
            strictAntiOn_concat (hz hjL_lt).le (hz hpL_lt_q).le hanti hpL_anti⟩))
      let Sprev := Finset.univ.filter fun r : Fin (n + 1) ↦
        r ≤ jL.castSucc ∧ StrictMonoOn f (Set.Icc (z r) (z pL))
      have hjL_in : jL.castSucc ∈ Sprev :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hjL_mono⟩
      let rL := Sprev.min' ⟨jL.castSucc, hjL_in⟩
      have hrL_mem := Finset.min'_mem Sprev ⟨jL.castSucc, hjL_in⟩
      have hrL_le : rL ≤ jL.castSucc := (Finset.mem_filter.mp hrL_mem).2.1
      have hrL_mono : StrictMonoOn f (Set.Icc (z rL) (z pL)) := (Finset.mem_filter.mp hrL_mem).2.2
      have hrL_lt_pL : rL < pL := hrL_le.trans_lt hjL_lt
      have hrL_pos : 0 < rL.1 := by
        by_contra h0
        have hr0 : rL = 0 := Fin.ext (by change rL.1 = 0; omega)
        have hlt := hrL_mono ⟨le_rfl, (hz hrL_lt_pL).le⟩ ⟨(hz hrL_lt_pL).le, le_rfl⟩ (hz hrL_lt_pL)
        rw [hr0, hz0] at hlt
        linarith [hfa (z pL) ⟨hz0 ▸ hz.monotone (Fin.zero_le _), hzn ▸ hz.monotone (Fin.le_last _)⟩]
      let jPrev : Fin n := ⟨rL.1 - 1, by have := rL.2; omega⟩
      have hjPrev_succ : jPrev.succ = rL := Fin.ext (by change (rL.1 - 1) + 1 = rL.1; omega)
      have hjPrev_lt : jPrev.castSucc < rL := hjPrev_succ ▸ Fin.castSucc_lt_succ (i := jPrev)
      have hjPrev_anti : StrictAntiOn f (Set.Icc (z jPrev.castSucc) (z rL)) := by
        have hseg := hf_seg jPrev; rw [hjPrev_succ] at hseg
        exact hseg.resolve_left fun hmono ↦ not_le_of_gt hjPrev_lt
          (Finset.min'_le Sprev jPrev.castSucc (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hjPrev_lt.le.trans hrL_le,
              strictMonoOn_concat (hz hjPrev_lt).le (hz hrL_lt_pL).le hmono hrL_mono⟩))
      have hrL_min : z rL ∈ LocalMinSet a b f :=
        isLocalMinOn_of_anti_mono (hz0 ▸ hz.monotone (Fin.zero_le _)) (hz hjPrev_lt)
          (hz hrL_lt_pL) (hzn ▸ hz.monotone (Fin.le_last _)) hjPrev_anti hrL_mono
      obtain ⟨y, hy, hfy⟩ := min_max_min_image_subset hf hfin hrL_min hx
        (hzq ▸ hz (hrL_lt_pL.trans hpL_lt_q)) hpers
        ⟨by linarith [min_le_max (a := f (z rL)) (b := f x)], le_rfl⟩
      have hfy_le : f y ≤ f (z pL) := by
        rcases le_total y (z pL) with hyle | hyge
        · exact hrL_mono.monotoneOn ⟨hy.1, hyle⟩ ⟨(hz hrL_lt_pL).le, le_rfl⟩ hyle
        · exact hpL_anti.antitoneOn ⟨le_rfl, (hz hpL_lt_q).le⟩ ⟨hyge, hzq.symm ▸ hy.2⟩ hyge
      linarith [le_max_right (f (z rL)) (f x)]
  -- Right valley boundary pR
  let SR := Finset.univ.filter fun p : Fin (n + 1) ↦ q ≤ p ∧ StrictMonoOn f (Set.Icc (z q) (z p))
  have hq_SR : q ∈ SR := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, fun _ hu _ hv huv ↦ by linarith [hu.1, hu.2, hv.1, hv.2]⟩
  let pR := SR.max' ⟨q, hq_SR⟩
  have hpR_mem := Finset.max'_mem SR ⟨q, hq_SR⟩
  have hq_le_pR : q ≤ pR := (Finset.mem_filter.mp hpR_mem).2.1
  have hpR_mono : StrictMonoOn f (Set.Icc (z q) (z pR)) := (Finset.mem_filter.mp hpR_mem).2.2
  have hq_lt_pR : q < pR := by
    let jq : Fin n := ⟨q.1, hqn⟩
    have hjq_cast : jq.castSucc = q := Fin.ext rfl
    have hjq_lt : q < jq.succ := hjq_cast ▸ Fin.castSucc_lt_succ (i := jq)
    have hseg := hf_seg jq; rw [hjq_cast] at hseg
    have hmono_jq : StrictMonoOn f (Set.Icc (z q) (z jq.succ)) := by
      refine hseg.resolve_right fun hanti ↦ ?_
      have hanti' : StrictAntiOn f (Set.Icc x (z jq.succ)) := hzq ▸ hanti
      exact not_strictAntiOn_right_of_localMin hx (hzq ▸ hz hjq_lt)
        (hzn ▸ hz.monotone (Fin.le_last _)) hanti'
    exact hjq_lt.trans_le (Finset.le_max' SR jq.succ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjq_lt.le, hmono_jq⟩))
  have hpR_val : f x + 2 * δ ≤ f (z pR) := by
    by_cases hpRn : pR.1 = n
    · have hpR_eq : pR = Fin.last n := Fin.ext hpRn
      rw [hpR_eq, hzn]; exact hmax_bound.2
    · have hpR_lt_n : pR.1 < n := by have := pR.2; omega
      let jR : Fin n := ⟨pR.1, hpR_lt_n⟩
      have hjR_cast : jR.castSucc = pR := Fin.ext rfl
      have hjR_lt : pR < jR.succ := hjR_cast ▸ Fin.castSucc_lt_succ (i := jR)
      have hjR_anti : StrictAntiOn f (Set.Icc (z pR) (z jR.succ)) := by
        have hseg := hf_seg jR; rw [hjR_cast] at hseg
        exact hseg.resolve_left fun hmono ↦ not_le_of_gt hjR_lt (Finset.le_max' SR jR.succ
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_le_pR.trans hjR_lt.le,
            strictMonoOn_concat (hz hq_lt_pR).le (hz hjR_lt).le hpR_mono hmono⟩))
      let Snext := Finset.univ.filter fun r : Fin (n + 1) ↦
        jR.succ ≤ r ∧ StrictAntiOn f (Set.Icc (z pR) (z r))
      have hjR_in : jR.succ ∈ Snext := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hjR_anti⟩
      let rR := Snext.max' ⟨jR.succ, hjR_in⟩
      have hrR_mem := Finset.max'_mem Snext ⟨jR.succ, hjR_in⟩
      have hrR_ge : jR.succ ≤ rR := (Finset.mem_filter.mp hrR_mem).2.1
      have hrR_anti : StrictAntiOn f (Set.Icc (z pR) (z rR)) := (Finset.mem_filter.mp hrR_mem).2.2
      have hpR_lt_rR : pR < rR := hjR_lt.trans_le hrR_ge
      have hrR_lt_n : rR.1 < n := by
        by_contra hlast
        have hr_eq : rR = Fin.last n := Fin.ext (by change rR.1 = n; have := rR.2; omega)
        have hlt := hrR_anti ⟨le_rfl, (hz hpR_lt_rR).le⟩ ⟨(hz hpR_lt_rR).le, le_rfl⟩ (hz hpR_lt_rR)
        rw [hr_eq, hzn] at hlt
        linarith [hfb (z pR) ⟨hz0 ▸ hz.monotone (Fin.zero_le _), hzn ▸ hz.monotone (Fin.le_last _)⟩]
      let jNext : Fin n := ⟨rR.1, hrR_lt_n⟩
      have hjNext_cast : jNext.castSucc = rR := Fin.ext rfl
      have hjNext_lt : rR < jNext.succ := hjNext_cast ▸ Fin.castSucc_lt_succ (i := jNext)
      have hjNext_mono : StrictMonoOn f (Set.Icc (z rR) (z jNext.succ)) := by
        have hseg := hf_seg jNext; rw [hjNext_cast] at hseg
        exact hseg.resolve_right fun hanti ↦ not_le_of_gt hjNext_lt
          (Finset.le_max' Snext jNext.succ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hrR_ge.trans hjNext_lt.le,
              strictAntiOn_concat (hz hpR_lt_rR).le (hz hjNext_lt).le hrR_anti hanti⟩))
      have hrR_min : z rR ∈ LocalMinSet a b f :=
        isLocalMinOn_of_anti_mono (hz0 ▸ hz.monotone (Fin.zero_le _)) (hz hpR_lt_rR)
          (hz hjNext_lt) (hzn ▸ hz.monotone (Fin.le_last _)) hrR_anti hjNext_mono
      obtain ⟨y, hy, hfy⟩ := min_max_min_image_subset hf hfin hx hrR_min
        (hzq ▸ hz (hq_lt_pR.trans hpR_lt_rR)) hpers
        ⟨by linarith [min_le_max (a := f x) (b := f (z rR))], le_rfl⟩
      have hfy_le : f y ≤ f (z pR) := by
        rcases le_total y (z pR) with hyle | hyge
        · exact hpR_mono.monotoneOn ⟨hzq.symm ▸ hy.1, hyle⟩ ⟨(hz hq_lt_pR).le, le_rfl⟩ hyle
        · exact hrR_anti.antitoneOn ⟨le_rfl, (hz hpR_lt_rR).le⟩ ⟨hyge, hy.2⟩ hyge
      linarith [le_max_left (f x) (f (z rR))]
  exact ⟨z pL, z pR, hz0 ▸ hz.monotone (Fin.zero_le _), hzq ▸ hz hpL_lt_q,
    hzq ▸ hz hq_lt_pR, hzn ▸ hz.monotone (Fin.le_last _), hpL_val, hpR_val,
    hzq ▸ hpL_anti, hzq ▸ hpR_mono⟩

private lemma valley_right_le_left_of_lt {a b x₁ x₂ cR₁ cL₂ : ℝ} {f : ℝ → ℝ}
    (hx₁ : x₁ ∈ LocalMinSet a b f) (hx₂ : x₂ ∈ LocalMinSet a b f)
    (hx₁₂ : x₁ < x₂) (h1 : x₁ < cR₁) (h2 : cL₂ < x₂)
    (hmono₁ : StrictMonoOn f (Set.Icc x₁ cR₁)) (hanti₂ : StrictAntiOn f (Set.Icc cL₂ x₂)) :
    cR₁ ≤ cL₂ := by
  have hx₂_gt : cR₁ < x₂ := by
    by_contra hle; push Not at hle
    exact not_strictMonoOn_left_of_localMin hx₂ (mem_localMinSet_iff.mp hx₁).1.1 hx₁₂
      (hmono₁.mono (Set.Icc_subset_Icc le_rfl hle))
  have hx₁_lt : x₁ < cL₂ := by
    by_contra hle; push Not at hle
    exact not_strictAntiOn_right_of_localMin hx₁ hx₁₂ (mem_localMinSet_iff.mp hx₂).1.2
      (hanti₂.mono (Set.Icc_subset_Icc hle le_rfl))
  by_contra hgt; push Not at hgt
  linarith [hmono₁ ⟨hx₁_lt.le, hgt.le⟩ ⟨h1.le, le_rfl⟩ hgt,
    hanti₂ ⟨le_rfl, h2.le⟩ ⟨hgt.le, hx₂_gt.le⟩ hgt]

private lemma valley_escape_properties {cL x cR ν : ℝ} {f : ℝ → ℝ}
    (hcLx : cL < x) (hxcR : x < cR) (hfL : ContinuousOn f (Set.Icc cL x))
    (hfR : ContinuousOn f (Set.Icc x cR)) (hanti : StrictAntiOn f (Set.Icc cL x))
    (hmono : StrictMonoOn f (Set.Icc x cR)) (hν : 0 < ν)
    (hL : f x + ν < f cL) (hR : f x + ν < f cR) :
    0 < leftEscRadius f ν x ∧ cL < x - leftEscRadius f ν x ∧
      f (x - leftEscRadius f ν x) = f x + ν ∧
    0 < rightEscRadius f ν x ∧ x + rightEscRadius f ν x < cR ∧
      f (x + rightEscRadius f ν x) = f x + ν := by
  obtain ⟨yL, hyL_mem, hyL_eq⟩ := intermediate_value_Icc' hcLx.le hfL ⟨by linarith, hL.le⟩
  have hcL_lt_yL : cL < yL := lt_of_le_of_ne hyL_mem.1 fun h ↦ by linarith [h ▸ hyL_eq]
  have hyL_lt_x : yL < x := lt_of_le_of_ne hyL_mem.2 fun h ↦ by linarith [h ▸ hyL_eq]
  have hRL_eq : leftEscRadius f ν x = x - yL := by
    rw [leftEscRadius_def]; apply le_antisymm
    · refine csSup_le ⟨x - yL, sub_nonneg.mpr hyL_lt_x.le, fun y hy ↦ by
        linarith [hanti.antitoneOn hyL_mem ⟨hcL_lt_yL.le.trans (by linarith [hy.1]), hy.2⟩
          (by linarith [hy.1])]⟩ fun r hr ↦ ?_
      by_contra hgt; push Not at hgt
      set z := max cL (x - r)
      have hzyL : z < yL := max_lt hcL_lt_yL (by linarith)
      linarith [hanti ⟨le_max_left _ _, (hzyL.trans hyL_lt_x).le⟩ hyL_mem hzyL,
        hr.2 z ⟨le_max_right _ _, (hzyL.trans hyL_lt_x).le⟩]
    · refine le_csSup ⟨x - cL, fun r hr ↦ ?_⟩ ⟨sub_nonneg.mpr hyL_lt_x.le, fun y hy ↦ by
        linarith [hanti.antitoneOn hyL_mem ⟨hcL_lt_yL.le.trans (by linarith [hy.1]), hy.2⟩
          (by linarith [hy.1])]⟩
      by_contra hgt; push Not at hgt; linarith [hr.2 cL ⟨by linarith, hcLx.le⟩]
  obtain ⟨yR, hyR_mem, hyR_eq⟩ := intermediate_value_Icc hxcR.le hfR ⟨by linarith, hR.le⟩
  have hx_lt_yR : x < yR := lt_of_le_of_ne hyR_mem.1 fun h ↦ by linarith [h ▸ hyR_eq]
  have hyR_lt_cR : yR < cR := lt_of_le_of_ne hyR_mem.2 fun h ↦ by linarith [h ▸ hyR_eq]
  have hRR_eq : rightEscRadius f ν x = yR - x := by
    rw [rightEscRadius_def]; apply le_antisymm
    · refine csSup_le ⟨yR - x, sub_nonneg.mpr hx_lt_yR.le, fun y hy ↦ by
        linarith [hmono.monotoneOn ⟨hy.1, (by linarith [hy.2] : y ≤ yR).trans hyR_lt_cR.le⟩
          hyR_mem (by linarith [hy.2])]⟩ fun r hr ↦ ?_
      by_contra hgt; push Not at hgt
      set z := min cR (x + r)
      have hyRz : yR < z := lt_min hyR_lt_cR (by linarith)
      linarith [hmono hyR_mem ⟨(hx_lt_yR.trans hyRz).le, min_le_left _ _⟩ hyRz,
        hr.2 z ⟨(hx_lt_yR.trans hyRz).le, min_le_right _ _⟩]
    · refine le_csSup ⟨cR - x, fun r hr ↦ ?_⟩ ⟨sub_nonneg.mpr hx_lt_yR.le, fun y hy ↦ by
        linarith [hmono.monotoneOn ⟨hy.1, (by linarith [hy.2] : y ≤ yR).trans hyR_lt_cR.le⟩
          hyR_mem (by linarith [hy.2])]⟩
      by_contra hgt; push Not at hgt; linarith [hr.2 cR ⟨hxcR.le, by linarith⟩]
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, ?_⟩
  · have : x - leftEscRadius f ν x = yL := by linarith
    rwa [this]
  · have : x + rightEscRadius f ν x = yR := by linarith
    rwa [this]

private lemma strictMono_fin_unique {m : ℕ} {a b : Fin m → ℝ} (ha : StrictMono a)
    (hb : StrictMono b) (hrange : Set.range a = Set.range b) :
    a = b := by
  have hmain : ∀ k : ℕ, ∀ hk : k < m, a ⟨k, hk⟩ = b ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i : Fin m := ⟨k, hk⟩
      have ⟨j, hj⟩ : a i ∈ Set.range b := hrange ▸ Set.mem_range_self i
      have ⟨i', hi'⟩ : b i ∈ Set.range a := hrange.symm ▸ Set.mem_range_self i
      have hle₁ : i.1 ≤ j.1 := by
        by_contra hlt; push Not at hlt
        have hjlt : j < i := Fin.mk_lt_mk.mpr hlt
        linarith [ih j.1 hlt j.2, ha hjlt]
      have hle₂ : j.1 ≤ i.1 := by
        by_contra hlt; push Not at hlt
        have hilt : i < j := Fin.mk_lt_mk.mpr hlt
        have hi'_lt : i' < i := ha.lt_iff_lt.mp (by linarith [hb hilt])
        linarith [ih i'.1 hi'_lt i'.2, hb hi'_lt]
      have hij : i = j := Fin.ext (le_antisymm hle₁ hle₂)
      rw [← hij] at hj
      exact hj.symm
  ext i
  exact hmain i.1 i.2

private lemma bottleneck_spectrum_gap {D₀ D : LocallyFiniteDiagram} {δ ε τ : ℝ}
    (hδ_le : δ ≤ diagramSeparation D₀) (hετ : 2 * ε < τ) (hτδ : τ < δ / 3)
    (hm : IsBottleneckMatched D₀ D ε) {q : ℝ × ℝ} (hq : q ∈ D.supp) (hgt : 2 * ε < q.2 - q.1) :
    2 * τ < q.2 - q.1 := by
  rcases hm with ⟨_, m, hpair, _, hright⟩
  let t : D.Slot := ⟨q, ⟨0, hq⟩⟩
  have ht_pt : D.point t = q := rfl
  rcases hmt : m.symm t with _ | s
  · have hdiag := hright t hmt
    rw [ht_pt, dist_diagonalProj, abs_of_pos (sub_pos.mpr (D.lt_of_mem_supp hq))] at hdiag
    linarith
  · have hd := hpair s t ((m.eq_some_iff (a := s) (b := t)).mp hmt)
    rw [ht_pt, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    have h1 := abs_le.mp ((le_max_left _ _).trans hd)
    have h2 := abs_le.mp ((le_max_right _ _).trans hd)
    linarith [two_mul_diagramSeparation_le_pers_of_mem_supp (D₀.point_mem_supp s)]

private lemma card_prominentLocalMinSet_eq_card_slots {D₀ D : LocallyFiniteDiagram} {S : ℝ → ℝ}
    {δ ε τ : ℝ} (hS_cont : ContinuousOn S (Set.Icc 0 1))
    (hS_fin : {t ∈ Set.Icc 0 1 |
      IsLocalMinOn S (Set.Icc 0 1) t ∨ IsLocalMaxOn S (Set.Icc 0 1) t}.Finite)
    (hD : D = sublevelDiagram 0 1 S)
    (hδ_le : δ ≤ diagramSeparation D₀) (hτ_pos : 0 < τ) (hετ : 2 * ε < τ) (hτδ : τ < δ / 3)
    (hm : IsBottleneckMatched D₀ D ε) :
    Nat.card (prominentLocalMinSet S τ) = Nat.card D₀.Slot := by
  classical
  subst hD
  obtain ⟨eS, heS⟩ := exists_bijection_localMin_slots zero_lt_one hS_cont hS_fin
  let e1 : prominentLocalMinSet S τ ≃
      {c : LocalMinSet 0 1 S // 2 * τ < deathOfLocalMin 0 1 S c - S c.1} :=
    { toFun := fun t ↦
        ⟨⟨t.1, prominentLocalMinSet_subset_localMinSet S τ t.2⟩, by
          rcases (mem_prominentLocalMinSet_iff S τ t.1).mp t.2 with ⟨c, hct, hlt⟩
          have hc : c = ⟨t.1, prominentLocalMinSet_subset_localMinSet S τ t.2⟩ := Subtype.ext hct
          rw [← hc, hct]; exact hlt⟩
      invFun := fun c ↦ ⟨c.1.1, (mem_prominentLocalMinSet_iff S τ c.1.1).mpr ⟨c.1, rfl, c.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  let e2 : {c : LocalMinSet 0 1 S // 2 * τ < deathOfLocalMin 0 1 S c - S c.1} ≃
      {s : (sublevelDiagram 0 1 S).Slot // ¬ inThickenedDiag τ ((sublevelDiagram 0 1 S).point s)} :=
    { toFun := fun c ↦ ⟨eS c.1, by rw [heS c.1, not_inThickenedDiag_iff]; exact c.2⟩
      invFun := fun s ↦ ⟨eS.symm s.1, by
        have hpt := heS (eS.symm s.1); rw [eS.apply_symm_apply] at hpt
        have hnot := (not_inThickenedDiag_iff τ ((sublevelDiagram 0 1 S).point s.1)).mp s.2
        rwa [hpt] at hnot⟩
      left_inv := fun c ↦ Subtype.ext (eS.symm_apply_apply c.1)
      right_inv := fun s ↦ Subtype.ext (eS.apply_symm_apply s.1) }
  rcases hm with ⟨_, m, hpair, hleft, hright⟩
  have hfwd : ∀ s₀ : D₀.Slot,
      ∃ s : {s : (sublevelDiagram 0 1 S).Slot //
        ¬ inThickenedDiag τ ((sublevelDiagram 0 1 S).point s)}, m s₀ = some s.1 := fun s₀ ↦ by
    rcases hms : m s₀ with _ | s
    · linarith [hleft s₀ hms, le_dist_diagonalProj_of_mem_supp (D₀.point_mem_supp s₀)]
    · refine ⟨⟨s, ?_⟩, rfl⟩
      rw [not_inThickenedDiag_iff]
      have hd := hpair s₀ s hms
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
      have h1 := abs_le.mp ((le_max_left _ _).trans hd)
      have h2 := abs_le.mp ((le_max_right _ _).trans hd)
      linarith [two_mul_diagramSeparation_le_pers_of_mem_supp (D₀.point_mem_supp s₀)]
  have hbwd : ∀ s : {s : (sublevelDiagram 0 1 S).Slot //
      ¬ inThickenedDiag τ ((sublevelDiagram 0 1 S).point s)},
      ∃ s₀ : D₀.Slot, m.symm s.1 = some s₀ := fun ⟨s, hs⟩ ↦ by
    rcases hms : m.symm s with _ | s₀
    · have hdiag := hright s hms
      rw [dist_diagonalProj,
        abs_of_pos (sub_pos.mpr ((sublevelDiagram 0 1 S).point_fst_lt_snd s))] at hdiag
      rw [not_inThickenedDiag_iff] at hs; linarith
    · exact ⟨s₀, rfl⟩
  choose f hf using hfwd
  choose g hg using hbwd
  let e3 : D₀.Slot ≃
      {s : (sublevelDiagram 0 1 S).Slot // ¬ inThickenedDiag τ ((sublevelDiagram 0 1 S).point s)} :=
    { toFun := f
      invFun := g
      left_inv := fun s₀ ↦ Option.some.inj ((hg (f s₀)).symm.trans
        ((m.eq_some_iff (a := s₀) (b := (f s₀).1)).mpr (hf s₀)))
      right_inv := fun s ↦ Subtype.ext (Option.some.inj ((hf (g s)).symm.trans
        ((m.eq_some_iff (a := g s) (b := s.1)).mp (hg s)))) }
  exact Nat.card_congr ((e1.trans e2).trans e3.symm)

/-! ### Odometry stability theorem (Proposition 8, `thm:odometry`) -/

/-- **Odometric sequence cardinality and non-cumulative stability**:
let $f : \mathbb{R} \to \mathbb{R}$ be continuous, $1$-periodic, with finitely many local extrema
on $[0, 1]$ and $f(x) \le f(0)$ for all $x$, and let $\gamma : [0, 1] \to [0, N]$ be a
reparametrization. Let $W$ be continuous on $[0, 1]$ with $|W(t)| \le \varepsilon$ on $[0, 1]$,
and assume the noisy signal $S(t) = f(\gamma(t)) + W(t)$ has finitely many local extrema on
$[0, 1]$. If $\delta \le \delta(D(f \circ \gamma))$, $0 \le \varepsilon$, $2\varepsilon < \tau$,
and $\tau < \delta / 3$, then:

1. $\hat{\mathcal{C}}_\tau = \mathrm{prominentLocalMinSet}\,S\,\tau$ is finite of cardinality
   $|\hat{\mathcal{C}}_\tau| = N K$, where $K = |\mathrm{LocalMinSet}(0, 1, f)|$;
2. For any strictly increasing enumeration $\hat{t} : \mathrm{Fin}(NK) \to \mathbb{R}$ of
   $\hat{\mathcal{C}}_\tau$, every $k \in \mathrm{Fin}\,K$, and all $n, m \in \mathrm{Fin}\,N$,
   $|\gamma(\hat{t}_{n,k}) - \gamma(\hat{t}_{m,k}) - (n - m)| \le 2 R(\tau + 2\varepsilon)$,
   where $R(\nu) = \mathrm{odometryEscapeBound}\,f\,\nu$;
3. In particular, for consecutive periods $n, n + 1 < N$ and every $k \in \mathrm{Fin}\,K$,
   $|\gamma(\hat{t}_{n+1,k}) - \gamma(\hat{t}_{n,k}) - 1| \le 2 R(\tau + 2\varepsilon)$. -/
theorem odometry_cardinality_and_stability {f γ W : ℝ → ℝ} {N : ℕ} {δ ε τ : ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hf_max : ∀ x, f x ≤ f 0)
    (hf_fin : {x ∈ Set.Icc 0 1 |
      IsLocalMinOn f (Set.Icc 0 1) x ∨ IsLocalMaxOn f (Set.Icc 0 1) x}.Finite)
    (hγ : IsReparametrization γ N) (hW_cont : ContinuousOn W (Set.Icc 0 1))
    (hS_fin : {t ∈ Set.Icc 0 1 |
      IsLocalMinOn (noisySignal f γ W) (Set.Icc 0 1) t ∨
        IsLocalMaxOn (noisySignal f γ W) (Set.Icc 0 1) t}.Finite)
    (hε_nonneg : 0 ≤ ε) (hW_bound : ∀ t ∈ Set.Icc 0 1, |W t| ≤ ε)
    (hδ_le : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)))
    (hετ : 2 * ε < τ) (hτδ : τ < δ / 3) :
    let K := Nat.card (LocalMinSet 0 1 f)
    (prominentLocalMinSet (noisySignal f γ W) τ).Finite ∧
      Nat.card (prominentLocalMinSet (noisySignal f γ W) τ) = N * K ∧
      ∀ (tHat : Fin (N * K) → ℝ), StrictMono tHat →
        Set.range tHat = prominentLocalMinSet (noisySignal f γ W) τ →
        (∀ (n m : Fin N) (k : Fin K),
          |γ (tHat ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩) -
            γ (tHat ⟨m.1 * K + k.1, by nlinarith [m.2, k.2]⟩) - ((n.1 : ℝ) - (m.1 : ℝ))| ≤
            2 * odometryEscapeBound f (τ + 2 * ε)) ∧
        (∀ (n : Fin N) (hn : n.1 + 1 < N) (k : Fin K),
          |γ (tHat ⟨(n.1 + 1) * K + k.1, by nlinarith [hn, k.2]⟩) -
            γ (tHat ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩) - 1| ≤
            2 * odometryEscapeBound f (τ + 2 * ε)) := by
  classical
  intro K
  set S := noisySignal f γ W
  have hτ_pos : 0 < τ := by linarith
  have hδ_pos : 0 < δ := by linarith
  have hν_pos : 0 < τ + 2 * ε := by linarith
  have hfg_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1) := hf_cont.comp_continuousOn hγ.continuousOn
  have hS_cont : ContinuousOn S (Set.Icc 0 1) := by
    rw [show S = fun t ↦ (f ∘ γ) t + W t from noisySignal_def f γ W]
    exact hfg_cont.add hW_cont
  have hfg_fin : {t ∈ Set.Icc 0 1 |
      IsLocalMinOn (f ∘ γ) (Set.Icc 0 1) t ∨ IsLocalMaxOn (f ∘ γ) (Set.Icc 0 1) t}.Finite :=
    finite_localExtrema_comp_reparam hγ (finite_localExtrema_periodic_Icc hf_per hf_fin N)
  have hm : IsBottleneckMatched (sublevelDiagram 0 1 (f ∘ γ)) (sublevelDiagram 0 1 S) ε :=
    isBottleneckMatched_sublevelDiagram zero_le_one hfg_cont hS_cont hε_nonneg fun t ht ↦ by
      have : (f ∘ γ) t - S t = -W t := by simp [S, noisySignal_apply]
      rw [this, abs_neg]; exact hW_bound t ht
  have hprom_fin : (prominentLocalMinSet S τ).Finite :=
    (hS_fin.subset fun t ht ↦
      ⟨(mem_localMinSet_iff.mp ht).1, Or.inl (mem_localMinSet_iff.mp ht).2⟩).subset
      (prominentLocalMinSet_subset_localMinSet S τ)
  have hcard_prom : Nat.card (prominentLocalMinSet S τ) = N * K := by
    have h1 := card_prominentLocalMinSet_eq_card_slots hS_cont hS_fin rfl hδ_le hτ_pos hετ hτδ hm
    obtain ⟨e0, _⟩ := exists_bijection_localMin_slots zero_lt_one hfg_cont hfg_fin
    rw [h1, ← Nat.card_congr e0, card_localMinSet_comp_reparam hf_per hf_max hf_fin hγ]
  refine ⟨hprom_fin, hcard_prom, fun tHat htHat_mono htHat_range ↦ ?_⟩
  have hmin_fin : (LocalMinSet 0 1 f).Finite :=
    hf_fin.subset fun x hx ↦ ⟨(mem_localMinSet_iff.mp hx).1, Or.inl (mem_localMinSet_iff.mp hx).2⟩
  have hK_eq : hmin_fin.toFinset.card = K := by
    have h1 := Nat.card_coe_set_eq (LocalMinSet 0 1 f)
    have h2 := Set.ncard_eq_toFinset_card (LocalMinSet 0 1 f) hmin_fin
    exact h2.symm.trans h1.symm
  let xEmb : Fin K ↪o ℝ := hmin_fin.toFinset.orderEmbOfFin hK_eq
  have hx_mem : ∀ k : Fin K, xEmb k ∈ LocalMinSet 0 1 f := fun k ↦
    hmin_fin.mem_toFinset.mp (Finset.orderEmbOfFin_mem hmin_fin.toFinset hK_eq k)
  have hδ_f : δ ≤ diagramSeparation (sublevelDiagram 0 1 f) := by
    rwa [sublevelDiagram_comp_reparam_eq_nsmul hf_per hf_cont hf_max hγ,
      diagramSeparation_smul_nat hγ.pos] at hδ_le
  have hpers_f : ∀ p ∈ (sublevelDiagram 0 1 f).supp, 2 * δ ≤ p.2 - p.1 := fun p hp ↦
    (mul_le_mul_of_nonneg_left hδ_f (by norm_num)).trans
      (two_mul_diagramSeparation_le_pers_of_mem_supp hp)
  have hf1 : f 1 = f 0 := by simpa using hf_per 0
  have hval_ex : ∀ k : Fin K, ∃ cL cR : ℝ, 0 ≤ cL ∧ cL < xEmb k ∧ xEmb k < cR ∧ cR ≤ 1 ∧
      f (xEmb k) + 2 * δ ≤ f cL ∧ f (xEmb k) + 2 * δ ≤ f cR ∧
      StrictAntiOn f (Set.Icc cL (xEmb k)) ∧ StrictMonoOn f (Set.Icc (xEmb k) cR) := fun k ↦
    exists_valley_bounds_of_localMin zero_lt_one hf_cont.continuousOn hf_fin
      (fun y _ ↦ hf_max y) (fun y _ ↦ hf1.symm ▸ hf_max y) (hx_mem k) hδ_pos.le hpers_f
  choose cL cR hcL0 hcLx hxcR hcR1 hfL hfR hanti hmono using hval_ex
  have hesc : ∀ k : Fin K,
      0 < leftEscRadius f (τ + 2 * ε) (xEmb k) ∧
        cL k < xEmb k - leftEscRadius f (τ + 2 * ε) (xEmb k) ∧
        f (xEmb k - leftEscRadius f (τ + 2 * ε) (xEmb k)) = f (xEmb k) + (τ + 2 * ε) ∧
      0 < rightEscRadius f (τ + 2 * ε) (xEmb k) ∧
        xEmb k + rightEscRadius f (τ + 2 * ε) (xEmb k) < cR k ∧
        f (xEmb k + rightEscRadius f (τ + 2 * ε) (xEmb k)) = f (xEmb k) + (τ + 2 * ε) := fun k ↦
    valley_escape_properties (hcLx k) (hxcR k) hf_cont.continuousOn hf_cont.continuousOn
      (hanti k) (hmono k) hν_pos (by linarith [hfL k]) (by linarith [hfR k])
  have hK_pos : 0 < K := by
    rcases supp_nonempty_of_diagramSeparation_pos (lt_of_lt_of_le hδ_pos hδ_f) with ⟨p₀, hp₀⟩
    obtain ⟨e_f, _⟩ := exists_bijection_localMin_slots zero_lt_one hf_cont.continuousOn hf_fin
    have hcard_pos : 0 < Nat.card (sublevelDiagram 0 1 f).Slot := by
      have _ : Finite (LocalMinSet 0 1 f) := hmin_fin.to_subtype
      have _ : Finite (sublevelDiagram 0 1 f).Slot := Finite.of_equiv _ e_f
      exact Nat.card_pos_iff.mpr ⟨⟨p₀, ⟨0, hp₀⟩⟩, inferInstance⟩
    simpa [K, ← Nat.card_congr e_f] using hcard_pos
  let nOf : Fin (N * K) → Fin N := fun i ↦
    ⟨i.1 / K, Nat.div_lt_of_lt_mul (mul_comm N K ▸ i.2)⟩
  let kOf : Fin (N * K) → Fin K := fun i ↦ ⟨i.1 % K, Nat.mod_lt i.1 hK_pos⟩
  let xL : Fin (N * K) → ℝ := fun i ↦
    xEmb (kOf i) - leftEscRadius f (τ + 2 * ε) (xEmb (kOf i)) + ((nOf i).1 : ℝ)
  let xM : Fin (N * K) → ℝ := fun i ↦ xEmb (kOf i) + ((nOf i).1 : ℝ)
  let xR : Fin (N * K) → ℝ := fun i ↦
    xEmb (kOf i) + rightEscRadius f (τ + 2 * ε) (xEmb (kOf i)) + ((nOf i).1 : ℝ)
  have hxL_Icc : ∀ i : Fin (N * K), xL i ∈ Set.Icc 0 (N : ℝ) := fun i ↦ by
    have hk := hesc (kOf i)
    have hnN : ((nOf i).1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (nOf i).2
    have hn0 : (0 : ℝ) ≤ ((nOf i).1 : ℝ) := Nat.cast_nonneg _
    dsimp [xL]
    exact ⟨by linarith [hcL0 (kOf i), hk.2.1], by linarith [hxcR (kOf i), hcR1 (kOf i), hk.1]⟩
  have hxM_Icc : ∀ i : Fin (N * K), xM i ∈ Set.Icc 0 (N : ℝ) := fun i ↦ by
    have hnN : ((nOf i).1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (nOf i).2
    have hn0 : (0 : ℝ) ≤ ((nOf i).1 : ℝ) := Nat.cast_nonneg _
    dsimp [xM]
    exact ⟨by linarith [hcL0 (kOf i), hcLx (kOf i)], by linarith [hxcR (kOf i), hcR1 (kOf i)]⟩
  have hxR_Icc : ∀ i : Fin (N * K), xR i ∈ Set.Icc 0 (N : ℝ) := fun i ↦ by
    have hk := hesc (kOf i)
    have hnN : ((nOf i).1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (nOf i).2
    have hn0 : (0 : ℝ) ≤ ((nOf i).1 : ℝ) := Nat.cast_nonneg _
    dsimp [xR]
    exact ⟨by linarith [hcL0 (kOf i), hcLx (kOf i), hk.2.2.2.1],
      by linarith [hcR1 (kOf i), hk.2.2.2.2.1]⟩
  let uL : Fin (N * K) → ℝ := fun i ↦ reparamInv γ N (xL i)
  let uM : Fin (N * K) → ℝ := fun i ↦ reparamInv γ N (xM i)
  let uR : Fin (N * K) → ℝ := fun i ↦ reparamInv γ N (xR i)
  have huL_lt_uM : ∀ i, uL i < uM i := fun i ↦
    hγ.strictMonoOn_reparamInv (hxL_Icc i) (hxM_Icc i)
      (by dsimp [xL, xM]; linarith [(hesc (kOf i)).1])
  have huM_lt_uR : ∀ i, uM i < uR i := fun i ↦
    hγ.strictMonoOn_reparamInv (hxM_Icc i) (hxR_Icc i)
      (by dsimp [xM, xR]; linarith [(hesc (kOf i)).2.2.2.1])
  have hex_in_Ioo : ∀ i : Fin (N * K),
      ∃ p ∈ prominentLocalMinSet S τ, p ∈ Set.Ioo (uL i) (uR i) := fun i ↦ by
    have hshift : ∀ y : ℝ, f (y + ((nOf i).1 : ℝ)) = f y := fun y ↦ by
      simpa using hf_per.nat_mul (nOf i).1 y
    have hSuL : f (xEmb (kOf i)) + τ + ε ≤ S (uL i) := by
      have hfuL : f (γ (uL i)) = f (xEmb (kOf i)) + (τ + 2 * ε) := by
        rw [hγ.apply_reparamInv (hxL_Icc i)]; dsimp [xL]; rw [hshift, (hesc (kOf i)).2.2.1]
      have hW := (abs_le.mp (hW_bound (uL i) (hγ.reparamInv_mem_Icc (hxL_Icc i)))).1
      simp only [S, noisySignal_apply]; linarith
    have hSuR : f (xEmb (kOf i)) + τ + ε ≤ S (uR i) := by
      have hfuR : f (γ (uR i)) = f (xEmb (kOf i)) + (τ + 2 * ε) := by
        rw [hγ.apply_reparamInv (hxR_Icc i)]; dsimp [xR]
        rw [hshift, (hesc (kOf i)).2.2.2.2.2]
      have hW := (abs_le.mp (hW_bound (uR i) (hγ.reparamInv_mem_Icc (hxR_Icc i)))).1
      simp only [S, noisySignal_apply]; linarith
    have hSuM : S (uM i) ≤ f (xEmb (kOf i)) + ε := by
      have hfuM : f (γ (uM i)) = f (xEmb (kOf i)) := by
        rw [hγ.apply_reparamInv (hxM_Icc i)]; dsimp [xM]; exact hshift _
      have hW := (abs_le.mp (hW_bound (uM i) (hγ.reparamInv_mem_Icc (hxM_Icc i)))).2
      simp only [S, noisySignal_apply]; linarith
    have hη_nonneg : 0 ≤ (2 * ε + τ) / 2 := by linarith
    have hbasin : ∃ x₀ ∈ Set.Ioo (uL i) (uR i),
        S x₀ + (2 * ε + τ) / 2 < min (S (uL i)) (S (uR i)) :=
      ⟨uM i, ⟨huL_lt_uM i, huM_lt_uR i⟩, lt_min (by linarith) (by linarith)⟩
    obtain ⟨c, hc_oo, hc_lt⟩ := exists_localMin_Ioo_lt_deathOfLocalMin hS_cont hS_fin
      (hγ.reparamInv_mem_Icc (hxL_Icc i)).1 ((huL_lt_uM i).trans (huM_lt_uR i))
      (hγ.reparamInv_mem_Icc (hxR_Icc i)).2 hη_nonneg hbasin
    have hc_gap := bottleneck_spectrum_gap hδ_le hετ hτδ hm
      (localMin_mem_supp_sublevelDiagram zero_lt_one hS_cont hS_fin c) (by dsimp; linarith)
    exact ⟨c.1, (mem_prominentLocalMinSet_iff S τ c.1).mpr ⟨c, rfl, by dsimp at hc_gap; linarith⟩,
      hc_oo⟩
  choose p hp_prom hp_oo using hex_in_Ioo
  have hxR_lt_xL : ∀ {i j : Fin (N * K)}, i < j → xR i < xL j := by
    intro i j hij
    have hdiv_le : i.1 / K ≤ j.1 / K := Nat.div_le_div_right hij.le
    rcases eq_or_lt_of_le hdiv_le with hdiv_eq | hdiv_lt
    · have hmod_lt : i.1 % K < j.1 % K := by
        have hi := Nat.div_add_mod i.1 K
        have hj := Nat.div_add_mod j.1 K
        have hlt_ij : i.1 < j.1 := hij
        rw [hdiv_eq] at hi
        omega
      have hk_lt : kOf i < kOf j := Fin.mk_lt_mk.mpr hmod_lt
      have hval_sep : cR (kOf i) ≤ cL (kOf j) :=
        valley_right_le_left_of_lt (hx_mem (kOf i)) (hx_mem (kOf j)) (xEmb.strictMono hk_lt)
          (hxcR (kOf i)) (hcLx (kOf j)) (hmono (kOf i)) (hanti (kOf j))
      dsimp [xR, xL, nOf]; rw [hdiv_eq]
      linarith [(hesc (kOf i)).2.2.2.2.1, (hesc (kOf j)).2.1]
    · have hstep : ((nOf i).1 : ℝ) + 1 ≤ ((nOf j).1 : ℝ) := by
        change ((i.1 / K : ℕ) : ℝ) + 1 ≤ ((j.1 / K : ℕ) : ℝ)
        exact_mod_cast Nat.add_one_le_iff.mpr hdiv_lt
      dsimp [xR, xL]
      linarith [(hesc (kOf i)).2.2.2.2.1, hcR1 (kOf i), hcL0 (kOf j), (hesc (kOf j)).2.1]
  have hp_mono : StrictMono p := fun i j hij ↦
    ((hp_oo i).2.trans
      (hγ.strictMonoOn_reparamInv (hxR_Icc i) (hxL_Icc j) (hxR_lt_xL hij))).trans (hp_oo j).1
  have hp_range : Set.range p = prominentLocalMinSet S τ := by
    have hsub : Set.range p ⊆ prominentLocalMinSet S τ := by rintro _ ⟨i, rfl⟩; exact hp_prom i
    have hcard_range : (Set.range p).ncard = (prominentLocalMinSet S τ).ncard := by
      rw [Set.ncard_range_of_injective hp_mono.injective, Nat.card_eq_fintype_card,
        Fintype.card_fin, ← Nat.card_coe_set_eq, hcard_prom]
    exact Set.eq_of_subset_of_ncard_le hsub hcard_range.ge hprom_fin
  have hp_eq_tHat : p = tHat :=
    strictMono_fin_unique hp_mono htHat_mono (hp_range.trans htHat_range.symm)
  have hpoint_bound : ∀ (n : Fin N) (k : Fin K),
      |γ (tHat ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩) - (xEmb k + (n.1 : ℝ))| ≤
        odometryEscapeBound f (τ + 2 * ε) := by
    intro n k
    let idx : Fin (N * K) := ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩
    have hn_idx : nOf idx = n := Fin.ext (by
      change (n.1 * K + k.1) / K = n.1
      rw [mul_comm n.1 K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt k.2, add_zero])
    have hk_idx : kOf idx = k := Fin.ext (by
      change (n.1 * K + k.1) % K = k.1
      rw [mul_comm n.1 K, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2])
    have hoo : tHat idx ∈ Set.Ioo (uL idx) (uR idx) := hp_eq_tHat ▸ hp_oo idx
    have htIcc : tHat idx ∈ Set.Icc 0 1 :=
      ⟨(hγ.reparamInv_mem_Icc (hxL_Icc idx)).1.trans hoo.1.le,
        hoo.2.le.trans (hγ.reparamInv_mem_Icc (hxR_Icc idx)).2⟩
    have hγL : xL idx < γ (tHat idx) := by
      have := hγ.strictMonoOn (hγ.reparamInv_mem_Icc (hxL_Icc idx)) htIcc hoo.1
      rwa [hγ.apply_reparamInv (hxL_Icc idx)] at this
    have hγR : γ (tHat idx) < xR idx := by
      have := hγ.strictMonoOn htIcc (hγ.reparamInv_mem_Icc (hxR_Icc idx)) hoo.2
      rwa [hγ.apply_reparamInv (hxR_Icc idx)] at this
    dsimp [xL, xR] at hγL hγR
    rw [hn_idx, hk_idx] at hγL hγR
    have hmaxL := le_max_left (leftEscRadius f (τ + 2 * ε) (xEmb k))
      (rightEscRadius f (τ + 2 * ε) (xEmb k))
    have hmaxR := le_max_right (leftEscRadius f (τ + 2 * ε) (xEmb k))
      (rightEscRadius f (τ + 2 * ε) (xEmb k))
    have habs : |γ (tHat idx) - (xEmb k + (n.1 : ℝ))| ≤
        max (leftEscRadius f (τ + 2 * ε) (xEmb k)) (rightEscRadius f (τ + 2 * ε) (xEmb k)) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact habs.trans (le_csSup (hmin_fin.image _).bddAbove ⟨xEmb k, hx_mem k, rfl⟩)
  have hnoncum : ∀ (n m : Fin N) (k : Fin K),
      |γ (tHat ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩) -
        γ (tHat ⟨m.1 * K + k.1, by nlinarith [m.2, k.2]⟩) - ((n.1 : ℝ) - (m.1 : ℝ))| ≤
        2 * odometryEscapeBound f (τ + 2 * ε) := by
    intro n m k
    have hrew :
        γ (tHat ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩) -
          γ (tHat ⟨m.1 * K + k.1, by nlinarith [m.2, k.2]⟩) - ((n.1 : ℝ) - (m.1 : ℝ)) =
        (γ (tHat ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩) - (xEmb k + (n.1 : ℝ))) -
          (γ (tHat ⟨m.1 * K + k.1, by nlinarith [m.2, k.2]⟩) - (xEmb k + (m.1 : ℝ))) := by ring
    rw [hrew]
    calc
      |(γ (tHat ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩) - (xEmb k + (n.1 : ℝ))) -
          (γ (tHat ⟨m.1 * K + k.1, by nlinarith [m.2, k.2]⟩) - (xEmb k + (m.1 : ℝ)))|
        ≤ |γ (tHat ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩) - (xEmb k + (n.1 : ℝ))| +
            |γ (tHat ⟨m.1 * K + k.1, by nlinarith [m.2, k.2]⟩) - (xEmb k + (m.1 : ℝ))| :=
          abs_sub _ _
      _ ≤ odometryEscapeBound f (τ + 2 * ε) + odometryEscapeBound f (τ + 2 * ε) :=
          add_le_add (hpoint_bound n k) (hpoint_bound m k)
      _ = 2 * odometryEscapeBound f (τ + 2 * ε) := by ring
  refine ⟨hnoncum, fun n hn k ↦ ?_⟩
  have hcast : (((n.1 + 1 : ℕ) : ℝ) - (n.1 : ℝ)) = 1 := by push_cast; ring
  simpa only [hcast] using hnoncum ⟨n.1 + 1, hn⟩ n k

/-- Existence of the canonical strictly increasing enumeration of `prominentLocalMinSet S τ`
satisfying the cardinality, consecutive, and non-cumulative noisy odometry bounds. -/
theorem exists_ordered_prominentLocalMin_odometry {f γ W : ℝ → ℝ} {N : ℕ} {δ ε τ : ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hf_max : ∀ x, f x ≤ f 0)
    (hf_fin : {x ∈ Set.Icc 0 1 |
      IsLocalMinOn f (Set.Icc 0 1) x ∨ IsLocalMaxOn f (Set.Icc 0 1) x}.Finite)
    (hγ : IsReparametrization γ N) (hW_cont : ContinuousOn W (Set.Icc 0 1))
    (hS_fin : {t ∈ Set.Icc 0 1 |
      IsLocalMinOn (noisySignal f γ W) (Set.Icc 0 1) t ∨
        IsLocalMaxOn (noisySignal f γ W) (Set.Icc 0 1) t}.Finite)
    (hε_nonneg : 0 ≤ ε) (hW_bound : ∀ t ∈ Set.Icc 0 1, |W t| ≤ ε)
    (hδ_le : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)))
    (hετ : 2 * ε < τ) (hτδ : τ < δ / 3) :
    let K := Nat.card (LocalMinSet 0 1 f)
    ∃ tHat : Fin (N * K) → ℝ, StrictMono tHat ∧
      Set.range tHat = prominentLocalMinSet (noisySignal f γ W) τ ∧
      (∀ (n m : Fin N) (k : Fin K),
        |γ (tHat ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩) -
          γ (tHat ⟨m.1 * K + k.1, by nlinarith [m.2, k.2]⟩) - ((n.1 : ℝ) - (m.1 : ℝ))| ≤
          2 * odometryEscapeBound f (τ + 2 * ε)) ∧
      (∀ (n : Fin N) (hn : n.1 + 1 < N) (k : Fin K),
        |γ (tHat ⟨(n.1 + 1) * K + k.1, by nlinarith [hn, k.2]⟩) -
          γ (tHat ⟨n.1 * K + k.1, by nlinarith [n.2, k.2]⟩) - 1| ≤
          2 * odometryEscapeBound f (τ + 2 * ε)) := by
  classical
  intro K
  obtain ⟨hfin, hcard, hord⟩ := odometry_cardinality_and_stability hf_per hf_cont hf_max hf_fin hγ
    hW_cont hS_fin hε_nonneg hW_bound hδ_le hετ hτδ
  have hcard_finset : hfin.toFinset.card = N * K := by
    have h1 := Nat.card_coe_set_eq (prominentLocalMinSet (noisySignal f γ W) τ)
    have h2 := Set.ncard_eq_toFinset_card _ hfin
    exact h2.symm.trans (h1.symm.trans hcard)
  let e : Fin (N * K) ↪o ℝ := hfin.toFinset.orderEmbOfFin hcard_finset
  have hrange : Set.range e = prominentLocalMinSet (noisySignal f γ W) τ := by
    rw [Finset.range_orderEmbOfFin]; exact hfin.coe_toFinset
  exact ⟨e, e.strictMono, hrange, hord e e.strictMono hrange⟩

/-! ### Sampled persistence-diagram stability
(Appendix C, Proposition 13, `prop:sampled_diagram_distance`) -/

/-- Because `piecewiseLinearInterp ω a` is constant on $[M / \omega, 1]$, its sublevel persistence
diagram on $[0, 1]$ coincides with its sublevel persistence diagram on $[0, M / \omega]$. -/
theorem sublevelDiagram_piecewiseLinearInterp_eq_Icc_div {ω : ℝ} (hω : 0 < ω)
    (a : Fin (sampleCount ω + 1) → ℝ) :
    sublevelDiagram 0 1 (piecewiseLinearInterp ω a) =
      sublevelDiagram 0 ((sampleCount ω : ℝ) / ω) (piecewiseLinearInterp ω a) := by
  have hb0 := sampleCount_div_nonneg hω
  have hb1 := sampleCount_div_le_one hω
  have hmono : MonotoneOn (piecewiseLinearInterp ω a) (Set.Icc ((sampleCount ω : ℝ) / ω) 1) :=
    fun x hx y hy _ ↦ by
      rw [piecewiseLinearInterp_of_div_le hω a hx.1, piecewiseLinearInterp_of_div_le hω a hy.1]
  have hle_sup : piecewiseLinearInterp ω a 1 ≤
      sSup (piecewiseLinearInterp ω a '' Set.Icc 0 ((sampleCount ω : ℝ) / ω)) := by
    have h1 : piecewiseLinearInterp ω a 1 =
        piecewiseLinearInterp ω a ((sampleCount ω : ℝ) / ω) := by
      rw [piecewiseLinearInterp_of_div_le hω a hb1, piecewiseLinearInterp_of_div_le hω a le_rfl]
    rw [h1]
    exact le_csSup (isCompact_Icc.bddAbove_image (continuousOn_piecewiseLinearInterp ω a _))
      ⟨(sampleCount ω : ℝ) / ω, ⟨hb0, le_rfl⟩, rfl⟩
  exact sublevelDiagram_restrict_right_of_monotoneOn hb0 hb1
    (continuousOn_piecewiseLinearInterp ω a _) hmono hle_sup

/-- If $f$ is continuous, $1$-periodic, attains its global maximum at $0$, $\gamma$ is a
reparametrization of degree $N$, and $f \circ \gamma$ has no local minimum in $(M / \omega, 1)$,
then $f \circ \gamma$ is monotone on $[M / \omega, 1]$ and
`sublevelDiagram 0 1 (f ∘ γ) = sublevelDiagram 0 (M / ω) (f ∘ γ)`. -/
theorem sublevelDiagram_comp_reparam_restrict_sample {f γ : ℝ → ℝ} {N : ℕ} {ω : ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hf_max : ∀ x, f x ≤ f 0)
    (hγ : IsReparametrization γ N) (hω : 0 < ω)
    (hno : ∀ t ∈ Set.Ioo ((sampleCount ω : ℝ) / ω) 1, ¬ IsLocalMinOn (f ∘ γ) (Set.Icc 0 1) t) :
    sublevelDiagram 0 1 (f ∘ γ) = sublevelDiagram 0 ((sampleCount ω : ℝ) / ω) (f ∘ γ) := by
  have hb0 := sampleCount_div_nonneg hω
  have hb1 := sampleCount_div_le_one hω
  have hfg_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1) := hf_cont.comp_continuousOn hγ.continuousOn
  have hfg1 : (f ∘ γ) 1 = f 0 := by
    change f (γ 1) = f 0; rw [hγ.map_one]; simpa using hf_per.nat_mul N 0
  have hfg0 : (f ∘ γ) 0 = f 0 := by change f (γ 0) = f 0; rw [hγ.map_zero]
  have hmono : MonotoneOn (f ∘ γ) (Set.Icc ((sampleCount ω : ℝ) / ω) 1) := by
    intro s hs t ht hst
    by_contra hlt; push Not at hlt
    obtain ⟨u, hu_mem, hu_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hs.2)
      (hfg_cont.mono (Set.Icc_subset_Icc (hb0.trans hs.1) le_rfl))
    have hfu_lt_s : (f ∘ γ) u < (f ∘ γ) s := (hu_min ⟨hst, ht.2⟩).trans_lt hlt
    have hu_gt_s : s < u := lt_of_le_of_ne hu_mem.1 fun h ↦ by linarith [h ▸ hfu_lt_s]
    have hu_lt_1 : u < 1 := lt_of_le_of_ne hu_mem.2 fun h ↦ by
      rw [h, hfg1] at hfu_lt_s
      exact absurd hfu_lt_s (not_lt_of_ge (hf_max (γ s)))
    exact hno u ⟨hs.1.trans_lt hu_gt_s, hu_lt_1⟩
      ((show IsLocalMin (f ∘ γ) u from
        Filter.eventually_of_mem (Icc_mem_nhds hu_gt_s hu_lt_1) hu_min).isLocalMinOn _)
  have hle_sup : (f ∘ γ) 1 ≤ sSup ((f ∘ γ) '' Set.Icc 0 ((sampleCount ω : ℝ) / ω)) := by
    rw [hfg1, ← hfg0]
    exact le_csSup (isCompact_Icc.bddAbove_image (hfg_cont.mono (Set.Icc_subset_Icc le_rfl hb1)))
      ⟨0, ⟨le_rfl, hb0⟩, rfl⟩
  exact sublevelDiagram_restrict_right_of_monotoneOn hb0 hb1 hfg_cont hmono hle_sup

/-- **Sharp bottleneck bound for sampled diagrams**: if $f$ is $1$-periodic $C^3$, $\gamma$ is
$C^3$, $\omega > 0$, and `sublevelDiagram 0 1 (f ∘ γ) = sublevelDiagram 0 (M / ω) (f ∘ γ)`, then
`sublevelDiagram 0 (M / ω) (sampleInterpOp ω (f ∘ γ))` and `sublevelDiagram 0 1 (f ∘ γ)` are
bottleneck matched at scale
$\frac{1}{8\omega^2} (\|f''\|_\infty \|\gamma'\|_\infty^2 + \|f'\|_\infty \|\gamma''\|_\infty)$. -/
theorem sampled_diagram_bottleneck_sharp {f γ : ℝ → ℝ} {ω : ℝ}
    (hf_per : Function.Periodic f 1) (hf : ContDiff ℝ (3 : ℕ∞) f) (hγ : ContDiff ℝ (3 : ℕ∞) γ)
    (hω : 0 < ω)
    (hdiag_eq : sublevelDiagram 0 1 (f ∘ γ) =
      sublevelDiagram 0 ((sampleCount ω : ℝ) / ω) (f ∘ γ)) :
    IsBottleneckMatched
      (sublevelDiagram 0 ((sampleCount ω : ℝ) / ω) (sampleInterpOp ω (f ∘ γ)))
      (sublevelDiagram 0 1 (f ∘ γ))
      ((1 / (8 * ω ^ 2)) *
        (supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 + supNormDeriv 1 f * supNormDerivIcc 2 γ)) := by
  rw [hdiag_eq]
  have hnonneg :
      0 ≤ (1 / (8 * ω ^ 2)) *
        (supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 + supNormDeriv 1 f * supNormDerivIcc 2 γ) := by
    have := supNormDeriv_nonneg 1 f; have := supNormDeriv_nonneg 2 f
    have := supNormDerivIcc_nonneg 1 γ; have := supNormDerivIcc_nonneg 2 γ; positivity
  exact isBottleneckMatched_sublevelDiagram (sampleCount_div_nonneg hω)
    (continuousOn_sampleInterpOp ω (f ∘ γ) _) (hf.continuous.comp hγ.continuous).continuousOn
    hnonneg fun t ht ↦ abs_sampleInterpOp_comp_sub_le hf_per hf hγ hω ht

/-- **Sampled diagram bottleneck distance bound**: under
`MonotoneOn (f ∘ γ) (Set.Icc (M / ω) 1)` with `(f ∘ γ) 1 ≤ sSup ((f ∘ γ) '' Set.Icc 0 (M / ω))`,
both the $[0, M / \omega]$ and $[0, 1]$ sublevel diagrams of $T(f \circ \gamma)$ are bottleneck
matched to $D(f \circ \gamma)$ at scale
$\frac{2}{\omega^2} (\|f''\|_\infty \|\gamma'\|_\infty^2 + \|f'\|_\infty \|\gamma''\|_\infty)$. -/
theorem sampled_diagram_bottleneck_bound {f γ : ℝ → ℝ} {ω : ℝ}
    (hf_per : Function.Periodic f 1) (hf : ContDiff ℝ (3 : ℕ∞) f) (hγ : ContDiff ℝ (3 : ℕ∞) γ)
    (hω : 0 < ω)
    (hmono : MonotoneOn (f ∘ γ) (Set.Icc ((sampleCount ω : ℝ) / ω) 1))
    (hle_sup : (f ∘ γ) 1 ≤ sSup ((f ∘ γ) '' Set.Icc 0 ((sampleCount ω : ℝ) / ω))) :
    IsBottleneckMatched
        (sublevelDiagram 0 ((sampleCount ω : ℝ) / ω) (sampleInterpOp ω (f ∘ γ)))
        (sublevelDiagram 0 1 (f ∘ γ))
        ((2 / ω ^ 2) *
          (supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 + supNormDeriv 1 f * supNormDerivIcc 2 γ)) ∧
      IsBottleneckMatched
        (sublevelDiagram 0 1 (sampleInterpOp ω (f ∘ γ)))
        (sublevelDiagram 0 1 (f ∘ γ))
        ((2 / ω ^ 2) * (supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 +
          supNormDeriv 1 f * supNormDerivIcc 2 γ)) := by
  have hdiag_eq := sublevelDiagram_restrict_right_of_monotoneOn (sampleCount_div_nonneg hω)
    (sampleCount_div_le_one hω) (hf.continuous.comp hγ.continuous).continuousOn hmono hle_sup
  have hsharp := sampled_diagram_bottleneck_sharp hf_per hf hγ hω hdiag_eq
  have hA_nonneg :
      0 ≤ supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 + supNormDeriv 1 f * supNormDerivIcc 2 γ := by
    have := supNormDeriv_nonneg 1 f; have := supNormDeriv_nonneg 2 f
    have := supNormDerivIcc_nonneg 1 γ; have := supNormDerivIcc_nonneg 2 γ; positivity
  have hcoef : 1 / (8 * ω ^ 2) ≤ 2 / ω ^ 2 := by
    rw [show 1 / (8 * ω ^ 2) = (1 / 8) / ω ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ω)
  have h1 := hsharp.mono (mul_le_mul_of_nonneg_right hcoef hA_nonneg)
  refine ⟨h1, ?_⟩
  rw [sampleInterpOp_def] at h1 ⊢
  rwa [sublevelDiagram_piecewiseLinearInterp_eq_Icc_div hω (sampleOp ω (f ∘ γ))]

/-- **Sampled diagram bottleneck bound from absence of trailing local minima**: if $f$ is
$1$-periodic $C^3$ with $f(x) \le f(0)$, $\gamma$ is a $C^3$ reparametrization of degree $N$,
$\omega > 0$, and $f \circ \gamma$ has no local minimum in $(M / \omega, 1)$, then the diagrams of
$T(f \circ \gamma)$ on $[0, M / \omega]$ and $[0, 1]$ are bottleneck matched to $D(f \circ \gamma)$
at scale
$\frac{2}{\omega^2} (\|f''\|_\infty \|\gamma'\|_\infty^2 + \|f'\|_\infty \|\gamma''\|_\infty)$. -/
theorem sampled_diagram_bottleneck_bound_of_no_localMin_Ioo {f γ : ℝ → ℝ} {N : ℕ} {ω : ℝ}
    (hf_per : Function.Periodic f 1) (hf : ContDiff ℝ (3 : ℕ∞) f) (hf_max : ∀ x, f x ≤ f 0)
    (hγ : IsReparametrization γ N) (hγ_c3 : ContDiff ℝ (3 : ℕ∞) γ) (hω : 0 < ω)
    (hno : ∀ t ∈ Set.Ioo ((sampleCount ω : ℝ) / ω) 1, ¬ IsLocalMinOn (f ∘ γ) (Set.Icc 0 1) t) :
    IsBottleneckMatched
        (sublevelDiagram 0 ((sampleCount ω : ℝ) / ω) (sampleInterpOp ω (f ∘ γ)))
        (sublevelDiagram 0 1 (f ∘ γ))
        ((2 / ω ^ 2) *
          (supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 + supNormDeriv 1 f * supNormDerivIcc 2 γ)) ∧
      IsBottleneckMatched
        (sublevelDiagram 0 1 (sampleInterpOp ω (f ∘ γ)))
        (sublevelDiagram 0 1 (f ∘ γ))
        ((2 / ω ^ 2) * (supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 +
          supNormDeriv 1 f * supNormDerivIcc 2 γ)) := by
  have hdiag_eq :=
    sublevelDiagram_comp_reparam_restrict_sample hf_per hf.continuous hf_max hγ hω hno
  have hsharp := sampled_diagram_bottleneck_sharp hf_per hf hγ_c3 hω hdiag_eq
  have hA_nonneg :
      0 ≤ supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 + supNormDeriv 1 f * supNormDerivIcc 2 γ := by
    have := supNormDeriv_nonneg 1 f; have := supNormDeriv_nonneg 2 f
    have := supNormDerivIcc_nonneg 1 γ; have := supNormDerivIcc_nonneg 2 γ; positivity
  have hcoef : 1 / (8 * ω ^ 2) ≤ 2 / ω ^ 2 := by
    rw [show 1 / (8 * ω ^ 2) = (1 / 8) / ω ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ω)
  have h1 := hsharp.mono (mul_le_mul_of_nonneg_right hcoef hA_nonneg)
  refine ⟨h1, ?_⟩
  rw [sampleInterpOp_def] at h1 ⊢
  rwa [sublevelDiagram_piecewiseLinearInterp_eq_Icc_div hω (sampleOp ω (f ∘ γ))]

/-! ### Repaired white-noise probability lower bound
(Appendix C, Proposition 14, `prop:iid_gaussian_N_stability`) -/

/-- **Repaired i.i.d. Gaussian white-noise recovery guarantee**:
for a $1$-periodic $C^3$ non-degenerate signal $f$ with $f(x) \le f(0)$ for all $x$, a $C^3$
reparametrization $\gamma$ of degree $N$, sampling rate $\omega > 0$ such that
`sublevelDiagram 0 1 (f ∘ γ) = sublevelDiagram 0 (M / ω) (f ∘ γ)`, standard deviation $\sigma > 0$,
threshold $0 < \tau < \delta / 3$ with $\delta \le \delta(D(f \circ \gamma))$, and
$\alpha = \tau / 2 - C_{f, \gamma} / \omega^2 > 0$, the probability under $M + 1$ independent
centered Gaussian samples of standard deviation $\sigma$ that the noisy estimator recovers $N$ on
$[0, M / \omega]$ is at least $(1 - 2 \Phi(-\alpha / \sigma))^{M + 1}$. -/
theorem iid_gaussian_N_stability_repaired {f γ : ℝ → ℝ} {N : ℕ} {ω σ δ τ : ℝ}
    (hf_per : Function.Periodic f 1) (hf : ContDiff ℝ (3 : ℕ∞) f) (hf_max : ∀ x, f x ≤ f 0)
    (hnd : diagramGcd (circleSublevelDiagram f) = 1)
    (hγ : IsReparametrization γ N) (hγ_c3 : ContDiff ℝ (3 : ℕ∞) γ)
    (hω : 0 < ω)
    (hdiag_eq : sublevelDiagram 0 1 (f ∘ γ) =
      sublevelDiagram 0 ((sampleCount ω : ℝ) / ω) (f ∘ γ))
    (hσ : 0 < σ) (hτ_pos : 0 < τ)
    (hδ_le : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)))
    (hτδ : τ < δ / 3) (hα_pos : 0 < τ / 2 - samplingConst f γ / ω ^ 2) :
    (1 - 2 * cdf (gaussianReal 0 1) (-((τ / 2 - samplingConst f γ / ω ^ 2) / σ))) ^
        (sampleCount ω + 1) ≤
      (iidGaussianSampleMeasure (sampleCount ω) σ).real
        {w : Fin (sampleCount ω + 1) → ℝ |
          noisyDiagramGcd
            (sublevelDiagram 0 ((sampleCount ω : ℝ) / ω)
              (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) τ = N} := by
  set M := sampleCount ω
  set α := τ / 2 - samplingConst f γ / ω ^ 2
  have hgcd_N : diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) = N := by
    have hcomp := sublevelDiagram_comp_reparam_eq_nsmul hf_per hf.continuous hf_max hγ
    have hcirc := circleSublevelDiagram_eq_sublevelDiagram_zero_one hf_per hf.continuous
      (fun x _ ↦ hf_max x)
    have hsep_pos : 0 < diagramSeparation (circleSublevelDiagram f) := by
      have hsep0 : 0 < diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)) :=
        lt_of_lt_of_le (by linarith) hδ_le
      rwa [hcomp, ← hcirc, diagramSeparation_smul_nat hγ.pos] at hsep0
    obtain ⟨hfin, hne⟩ := diagramSeparation_pos_iff.mp hsep_pos
    rw [hcomp, ← hcirc, diagramGcd_smul_nat hγ.pos hne hfin, hnd, mul_one]
  have hsub : {w : Fin (M + 1) → ℝ | ∀ m : Fin (M + 1), |w m| ≤ α} ⊆
      {w : Fin (M + 1) → ℝ |
        noisyDiagramGcd
          (sublevelDiagram 0 ((M : ℝ) / ω)
            (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) τ = N} := by
    intro w hw
    have hpert : ∀ t ∈ Set.Icc 0 ((M : ℝ) / ω),
        |(f ∘ γ) t - piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m) t| ≤ τ / 2 := by
      intro t ht
      rw [abs_sub_comm]
      have hbd := abs_piecewiseLinearInterp_noisySample_sub_le hf_per hf hγ_c3 hω hw ht
      have hsum : α + samplingConst f γ / ω ^ 2 = τ / 2 := by dsimp [α]; ring
      rwa [hsum] at hbd
    have hm : IsBottleneckMatched (sublevelDiagram 0 1 (f ∘ γ))
        (sublevelDiagram 0 ((M : ℝ) / ω)
          (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) (τ / 2) := by
      rw [hdiag_eq]
      exact isBottleneckMatched_sublevelDiagram (sampleCount_div_nonneg hω)
        (hf.continuous.comp hγ_c3.continuous).continuousOn
        (continuousOn_piecewiseLinearInterp ω _ _) (by linarith) hpert
    exact (noisyDiagramGcd_eq_diagramGcd_of_isBottleneckMatched hδ_le hτ_pos (by linarith)
      hτδ.le hm).trans hgcd_N
  calc
    (1 - 2 * cdf (gaussianReal 0 1) (-(α / σ))) ^ (M + 1)
      = (iidGaussianSampleMeasure M σ).real {w : Fin (M + 1) → ℝ | ∀ m, |w m| ≤ α} :=
        (iidGaussianSampleMeasure_abs_le_eq M hσ hα_pos.le).symm
    _ ≤ (iidGaussianSampleMeasure M σ).real
          {w : Fin (M + 1) → ℝ |
            noisyDiagramGcd
              (sublevelDiagram 0 ((M : ℝ) / ω)
                (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) τ = N} :=
        measureReal_mono hsub

/-- **Repaired i.i.d. Gaussian white-noise recovery guarantee on $[0, 1]$**: combining the trailing
no-local-minimum condition on $(M / \omega, 1)$ with `iid_gaussian_N_stability_repaired` yields the
same lower bound $(1 - 2 \Phi(-\alpha / \sigma))^{M + 1}$ for the $[0, 1]$ persistence diagram of
the noisy piecewise-linear interpolant. -/
theorem iid_gaussian_N_stability_repaired_Icc {f γ : ℝ → ℝ} {N : ℕ} {ω σ δ τ : ℝ}
    (hf_per : Function.Periodic f 1) (hf : ContDiff ℝ (3 : ℕ∞) f) (hf_max : ∀ x, f x ≤ f 0)
    (hnd : diagramGcd (circleSublevelDiagram f) = 1)
    (hγ : IsReparametrization γ N) (hγ_c3 : ContDiff ℝ (3 : ℕ∞) γ)
    (hω : 0 < ω)
    (hno : ∀ t ∈ Set.Ioo ((sampleCount ω : ℝ) / ω) 1, ¬ IsLocalMinOn (f ∘ γ) (Set.Icc 0 1) t)
    (hσ : 0 < σ) (hτ_pos : 0 < τ)
    (hδ_le : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)))
    (hτδ : τ < δ / 3) (hα_pos : 0 < τ / 2 - samplingConst f γ / ω ^ 2) :
    (1 - 2 * cdf (gaussianReal 0 1) (-((τ / 2 - samplingConst f γ / ω ^ 2) / σ))) ^
        (sampleCount ω + 1) ≤
      (iidGaussianSampleMeasure (sampleCount ω) σ).real
        {w : Fin (sampleCount ω + 1) → ℝ |
          noisyDiagramGcd
            (sublevelDiagram 0 1
              (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) τ = N} := by
  have hdiag_eq :=
    sublevelDiagram_comp_reparam_restrict_sample hf_per hf.continuous hf_max hγ hω hno
  have hbase := iid_gaussian_N_stability_repaired hf_per hf hf_max hnd hγ hγ_c3 hω hdiag_eq hσ
    hτ_pos hδ_le hτδ hα_pos
  have heq_set :
      {w : Fin (sampleCount ω + 1) → ℝ |
        noisyDiagramGcd
          (sublevelDiagram 0 1
            (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) τ = N} =
      {w : Fin (sampleCount ω + 1) → ℝ |
        noisyDiagramGcd
          (sublevelDiagram 0 ((sampleCount ω : ℝ) / ω)
            (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) τ = N} := by
    ext w
    simp only [Set.mem_ofPred_eq, sublevelDiagram_piecewiseLinearInterp_eq_Icc_div hω]
  rwa [heq_set]

end Papers.arxiv_2205_14390

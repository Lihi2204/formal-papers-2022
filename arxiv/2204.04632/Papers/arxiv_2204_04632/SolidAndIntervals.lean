module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.LocallyConvex.Separation
public import Papers.arxiv_2204_04632.Representation

/-!
# Solid Correspondences and Interval-Valued Examples

This module formalizes Propositions 12, 13, and 14 in Section 6 of
Perkkiö and Treviño-Aguilar (`arXiv:2204.04632v1`):
1. Solid closed convex-valued correspondences with solid left-limit mapping on $(0, T]$ and their
   càdlàg and left-limit representations (Proposition 12).
2. Interval-valued correspondences $\Gamma_t = [0, f(t)]$ for $f > 0$, verifying
   `IsNonOscillatingFromLeft` (Proposition 13).
3. Interval-valued correspondences $\Gamma_t = [g(t), f(t)]$ for $\cadlag$ functions $g \le f$:
   a counterexample showing that `IsNonOscillatingFromLeft` fails for disconnected open sets
   $O = (-2, -1) \cup (1, 2)$ (refuting Proposition 14 as stated in `arXiv:2204.04632v1`), together
   with the sharp repaired theorem proving `IsNonOscillatingFromLeftOnConvex` (which suffices for
   the càdlàg representation).

## Main declarations

- `Papers.arxiv_2204_04632.IsSolidSetMap`,
  `Papers.arxiv_2204_04632.exists_corners_interior_perturbation`,
  `Papers.arxiv_2204_04632.exists_Ico_mem_of_mem_interior`,
  `Papers.arxiv_2204_04632.exists_Ioo_mem_of_mem_interior_leftLimit`,
  `Papers.arxiv_2204_04632.hasCadlagRepresentation_of_solid`,
  `Papers.arxiv_2204_04632.leftLimitSetMap_eq_closure_cadlagLeftLim_of_solid`: representation of
  solid closed convex-valued correspondences (Proposition 12).
- `Papers.arxiv_2204_04632.isNonOscillatingFromLeft_Icc_zero_of_pos`:
  `IsNonOscillatingFromLeft` for $\Gamma_t = [0, f(t)]$ with $f > 0$ (Proposition 13).
- `Papers.arxiv_2204_04632.counterexampleProp15G`,
  `Papers.arxiv_2204_04632.counterexampleProp15F`,
  `Papers.arxiv_2204_04632.counterexampleProp15G_isCadlag`,
  `Papers.arxiv_2204_04632.counterexampleProp15F_isCadlag`,
  `Papers.arxiv_2204_04632.counterexampleProp15G_le_F`,
  `Papers.arxiv_2204_04632.counterexampleProp15Phi`,
  `Papers.arxiv_2204_04632.not_isNonOscillatingFromLeft_counterexampleProp15`,
  `Papers.arxiv_2204_04632.isNonOscillatingFromLeftOnConvex_Icc_cadlag`: counterexample to
  Proposition 14 for disconnected open $O$ and repaired theorem for convex open $O$.

## Source correspondence

- Source file: `MichaelSelections_11feb2022.tex`
  (`arXiv:2204.04632v1`)
- Section 6:
  - Proposition 12:
    `Papers.arxiv_2204_04632.hasCadlagRepresentation_of_solid`,
    `Papers.arxiv_2204_04632.leftLimitSetMap_eq_closure_cadlagLeftLim_of_solid`.
  - Proposition 13 (p. 11, $\Gamma_t = [0, f(t)]$):
    `Papers.arxiv_2204_04632.isNonOscillatingFromLeft_Icc_zero_of_pos`.
  - Proposition 14 (p. 11, $\Gamma_t = [g(t), f(t)]$):
    `Papers.arxiv_2204_04632.counterexampleProp15Phi`,
    `Papers.arxiv_2204_04632.not_isNonOscillatingFromLeft_counterexampleProp15`,
    `Papers.arxiv_2204_04632.isNonOscillatingFromLeftOnConvex_Icc_cadlag`.

## Formalization Notes

- In Proposition 12, $\vec{\Gamma}_0 = \{0\}$ has empty interior in
  $\mathbb{R}^d$ for $d \ge 1$, so the solid hypothesis on $\vec{\Gamma}$ is stated on $(0, T]$
  (matching the proof in `arXiv:2204.04632v1`, which assumes $\bar{t} > 0$).
- In Proposition 14 (`arXiv:2204.04632v1`, Section 6, p. 11), `IsNonOscillatingFromLeft` fails for
  disconnected open sets $O$ when $a^* = \inf(\overline{O} \cap [g(t-), f(t-)])$ lies on the
  boundary of $[g(t-), f(t-)]$ (`not_isNonOscillatingFromLeft_counterexampleProp15`); restricting
  $O$ to convex open sets (`isNonOscillatingFromLeftOnConvex_Icc_cadlag`) restores the result and
  yields the càdlàg representation.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_2204_04632

/-! ### Proposition 12: Solid closed convex-valued correspondences -/

section SolidCorrespondences

/-- A correspondence $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is *solid* if every value
$\Gamma(t)$ equals the closure of its interior. -/
def IsSolidSetMap {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t, Γ t = closure (interior (Γ t))

/-- Perturbation-stable box-corner representation of an interior point
$y_0 \in \mathrm{int} S$:
there exist $m = 2^d$ points $\bar{y}_i \in \mathrm{int} S$ and $\varepsilon > 0$ such that
$y_0 \in \mathrm{conv}\{v_i\}$ whenever $v_i \in B(\bar{y}_i, \varepsilon)$ for all $i$. -/
lemma exists_corners_interior_perturbation {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {y₀ : EuclideanSpace ℝ (Fin d)}
    (hy₀ : y₀ ∈ interior S) :
    ∃ (c : (Fin d → Bool) → EuclideanSpace ℝ (Fin d)) (ε : ℝ),
      (∀ σ, c σ ∈ interior S) ∧ 0 < ε ∧
      ∀ v : (Fin d → Bool) → EuclideanSpace ℝ (Fin d),
        (∀ σ, dist (v σ) (c σ) < ε) → y₀ ∈ convexHull ℝ (Set.range v) := by
  rcases Metric.isOpen_iff.mp isOpen_interior y₀ hy₀ with ⟨r₀, hr₀, hball₀⟩
  let r : ℝ := r₀ / ((d : ℝ) + 1)
  have hr : 0 < r := div_pos hr₀ (by positivity)
  let c : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) := fun σ ↦
    y₀ + WithLp.toLp 2 (fun i ↦ if σ i then r else -r)
  have hc_mem : ∀ σ, c σ ∈ interior S := by
    intro σ
    apply hball₀
    rw [Metric.mem_ball, dist_eq_norm]
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ if σ i then r else -r)
    have hdiff : c σ - y₀ = w := add_sub_cancel_left y₀ w
    rw [hdiff, EuclideanSpace.norm_eq]
    have hcoord : ∀ i : Fin d, ‖w.ofLp i‖ ^ 2 = r ^ 2 := by
      intro i
      have hwi : w.ofLp i = if σ i then r else -r := rfl
      rw [hwi, Real.norm_eq_abs, sq_abs]
      split_ifs <;> ring
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsqrt : Real.sqrt ((d : ℝ) * r ^ 2) ≤ (d : ℝ) * r := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hd_le : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp
        · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
      nlinarith [sq_nonneg r]
    have hlt : (d : ℝ) * r < r₀ := by
      dsimp [r]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact lt_of_le_of_lt hsqrt hlt
  refine ⟨c, r / 2, hc_mem, by positivity, fun v hv ↦ ?_⟩
  by_contra hy₀_notMem
  have hK_compact : IsCompact (convexHull ℝ (Set.range v)) :=
    (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)
  rcases geometric_hahn_banach_point_closed (convex_convexHull ℝ (Set.range v))
      hK_compact.isClosed hy₀_notMem with ⟨f, u, hfy₀, hfu⟩
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ WithLp.toLp 2 (Pi.single j (1 : ℝ))
  let σ₀ : Fin d → Bool := fun j ↦ decide (f (e j) ≤ 0)
  have hfv : 0 < f (v σ₀ - y₀) := by
    rw [map_sub]
    have h1 := hfu (v σ₀) (subset_convexHull ℝ (Set.range v) ⟨σ₀, rfl⟩)
    linarith
  have hfc : f (c σ₀ - y₀) = -r * ∑ j : Fin d, |f (e j)| := by
    have hdiff : c σ₀ - y₀ = ∑ j : Fin d, (if σ₀ j then r else -r) • e j := by
      rw [add_sub_cancel_left]
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · change (if σ₀ i then r else -r) =
          (if σ₀ i then r else -r) * Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) i
        rw [Pi.single_eq_same, mul_one]
      · intro j _ hji
        change (if σ₀ j then r else -r) * Pi.single (M := fun _ : Fin d ↦ ℝ) j (1 : ℝ) i = 0
        rw [Pi.single_eq_of_ne hji.symm, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hdiff, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    dsimp only [σ₀]
    by_cases hle : f (e j) ≤ 0
    · simp only [decide_eq_true_eq.mpr hle, ite_true, abs_of_nonpos hle]
      ring
    · rw [ite_eq_right (fun h ↦ absurd (of_decide_eq_true h) hle),
        abs_of_pos (lt_of_not_ge hle)]
  have herr : f (v σ₀ - c σ₀) ≤ (r / 2) * ∑ j : Fin d, |f (e j)| := by
    let z := v σ₀ - c σ₀
    have hz_decomp : z = ∑ j : Fin d, (z.ofLp j) • e j := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · change z.ofLp i = z.ofLp i * Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) i
        rw [Pi.single_eq_same, mul_one]
      · intro j _ hji
        change z.ofLp j * Pi.single (M := fun _ : Fin d ↦ ℝ) j (1 : ℝ) i = 0
        rw [Pi.single_eq_of_ne hji.symm, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hfz : f z = ∑ j : Fin d, (z.ofLp j) * f (e j) := by
      conv_lhs => rw [hz_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hfz, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcoord : |z.ofLp j| ≤ ‖z‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le z j
    have hznorm : ‖z‖ ≤ r / 2 := by
      dsimp only [z]
      rw [← dist_eq_norm]
      exact (hv σ₀).le
    calc (z.ofLp j) * f (e j)
        ≤ |(z.ofLp j) * f (e j)| := le_abs_self _
      _ = |z.ofLp j| * |f (e j)| := abs_mul _ _
      _ ≤ (r / 2) * |f (e j)| := by
          gcongr
          exact le_trans hcoord hznorm
  have hsum_nonneg : 0 ≤ ∑ j : Fin d, |f (e j)| :=
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hsplit : f (v σ₀ - y₀) = f (c σ₀ - y₀) + f (v σ₀ - c σ₀) := by
    rw [← map_add]
    congr 1
    abel
  nlinarith

/-- Right-interval persistence of interior points: if $\Gamma$ is convex-valued and $\tau_r$-isc,
$\bar{t} \in [0, T)$, and $y^r \in \mathrm{int}\, \Gamma(\bar{t})$, then there exists
$\bar{u} > \bar{t}$ such that $y^r \in \Gamma(u)$ for all
$u \in [\bar{t}, \bar{u}) \cap [0, T]$. -/
theorem exists_Ico_mem_of_mem_interior {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hconv : ∀ t, Convex ℝ (Γ t)) (hisc : IsTauRIsc Γ)
    {t : Set.Icc (0 : ℝ) T} (hlt : t.1 < T) {yr : EuclideanSpace ℝ (Fin d)}
    (hyr : yr ∈ interior (Γ t)) :
    ∃ u : ℝ, t.1 < u ∧ ∀ s : Set.Icc (0 : ℝ) T, t.1 ≤ s.1 → s.1 < u → yr ∈ Γ s := by
  rcases exists_corners_interior_perturbation hyr with ⟨c, ε, hc_mem, hε, hconv_pert⟩
  have h_ex : ∀ σ : Fin d → Bool, ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T,
      t.1 ≤ s.1 → s.1 < t.1 + δ → (Γ s ∩ Metric.ball (c σ) ε).Nonempty := by
    intro σ
    have ht_mem : t ∈ SetValuedMap.preimage Γ (Metric.ball (c σ) ε) :=
      ⟨c σ, interior_subset (hc_mem σ), Metric.mem_ball_self hε⟩
    exact isTauROpen_iff.mp (hisc _ Metric.isOpen_ball) t ht_mem hlt
  choose δ hδ_pos hδ_sub using h_ex
  let δMin : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδMin_pos : 0 < δMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun σ _ ↦ hδ_pos σ
  refine ⟨t.1 + δMin, lt_add_of_pos_right t.1 hδMin_pos, fun s hts hsu ↦ ?_⟩
  have hv_ex : ∀ σ : Fin d → Bool, ∃ v ∈ Γ s, dist v (c σ) < ε := by
    intro σ
    have hle : δMin ≤ δ σ := Finset.inf'_le δ (Finset.mem_univ σ)
    rcases hδ_sub σ s hts (by linarith) with ⟨v, hvΓ, hvB⟩
    exact ⟨v, hvΓ, Metric.mem_ball.mp hvB⟩
  choose v hvΓ hv_dist using hv_ex
  exact convexHull_min (Set.range_subset_iff.mpr hvΓ) (hconv s) (hconv_pert v hv_dist)

/-- Left-interval persistence of interior points of $\vec{\Gamma}$: if $\Gamma$ is convex-valued,
$\bar{t} \in (0, T]$, and $y^l \in \mathrm{int}\, \vec{\Gamma}(\bar{t})$, then there exists
$s_0 < \bar{t}$ such that $y^l \in \Gamma(u)$ for all $u \in (s_0, \bar{t}) \cap [0, T]$. -/
theorem exists_Ioo_mem_of_mem_interior_leftLimit {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hconv : ∀ t, Convex ℝ (Γ t)) {t : Set.Icc (0 : ℝ) T} (hpos : 0 < t.1)
    {yl : EuclideanSpace ℝ (Fin d)} (hyl : yl ∈ interior (leftLimitSetMap Γ t)) :
    ∃ s₀ : ℝ, s₀ < t.1 ∧ ∀ u : Set.Icc (0 : ℝ) T, s₀ < u.1 → u.1 < t.1 → yl ∈ Γ u := by
  rcases exists_corners_interior_perturbation hyl with ⟨c, ε, hc_mem, hε, hconv_pert⟩
  have h_ex : ∀ σ : Fin d → Bool, ∃ δ > 0, ∀ u : Set.Icc (0 : ℝ) T,
      t.1 - δ < u.1 → u.1 < t.1 → (Γ u ∩ Metric.ball (c σ) ε).Nonempty := by
    intro σ
    have ht_mem : t ∈ SetValuedMap.preimage (leftLimitSetMap Γ) (Metric.ball (c σ) ε) :=
      ⟨c σ, interior_subset (hc_mem σ), Metric.mem_ball_self hε⟩
    rcases exists_Ioo_subset_preimage_of_mem_leftLimitSetMap Metric.isOpen_ball hpos ht_mem with
      ⟨δ, hδ, -, hsub⟩
    exact ⟨δ, hδ, hsub⟩
  choose δ hδ_pos hδ_sub using h_ex
  let δMin : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδMin_pos : 0 < δMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun σ _ ↦ hδ_pos σ
  refine ⟨t.1 - δMin, sub_lt_self t.1 hδMin_pos, fun u hsu hut ↦ ?_⟩
  have hv_ex : ∀ σ : Fin d → Bool, ∃ v ∈ Γ u, dist v (c σ) < ε := by
    intro σ
    have hle : δMin ≤ δ σ := Finset.inf'_le δ (Finset.mem_univ σ)
    rcases hδ_sub σ u (by linarith) hut with ⟨v, hvΓ, hvB⟩
    exact ⟨v, hvΓ, Metric.mem_ball.mp hvB⟩
  choose v hvΓ hv_dist using hv_ex
  exact convexHull_min (Set.range_subset_iff.mpr hvΓ) (hconv u) (hconv_pert v hv_dist)

private lemma isCadlag_piecewise_Ico {T : ℝ} {E : Type*} [TopologicalSpace E]
    (a b : ℝ) (v : E) (y : Set.Icc (0 : ℝ) T → E) (hy : IsCadlag y) :
    IsCadlag (fun s : Set.Icc (0 : ℝ) T ↦ if a ≤ s.1 ∧ s.1 < b then v else y s) := by
  classical
  rw [isCadlag_iff_tendsto]
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · by_cases h_in : a ≤ t.1 ∧ t.1 < b
    · have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | s.1 < b} :=
        isOpen_Iio.preimage continuous_subtype_val
      have hev : (fun s : Set.Icc (0 : ℝ) T ↦ if a ≤ s.1 ∧ s.1 < b then v else y s) =ᶠ[𝓝[>] t]
          fun _ ↦ v := by
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [hopen.mem_nhds h_in.2] with s hs hts
        exact ite_eq_left_iff.mpr fun hn ↦
          absurd ⟨h_in.1.trans (le_of_lt (Subtype.coe_lt_coe.mp hts)), hs⟩ hn
      have hft : (if a ≤ t.1 ∧ t.1 < b then v else y t) = v :=
        ite_eq_left_iff.mpr fun hn ↦ absurd h_in hn
      exact continuousWithinAt_const.congr_of_eventuallyEq hev hft
    · by_cases htb : b ≤ t.1
      · have hev : (fun s : Set.Icc (0 : ℝ) T ↦ if a ≤ s.1 ∧ s.1 < b then v else y s) =ᶠ[𝓝[>] t]
            y := by
          rw [EventuallyEq, eventually_nhdsWithin_iff]
          refine Eventually.of_forall fun s hs ↦ ?_
          have hsb : b ≤ s.1 := le_trans htb (le_of_lt (Subtype.coe_lt_coe.mp hs))
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt_of_ge hsb)
        have hft : (if a ≤ t.1 ∧ t.1 < b then v else y t) = y t :=
          ite_eq_right_iff.mpr fun hn ↦ absurd hn h_in
        exact (hy.isRightContinuous t).congr_of_eventuallyEq hev hft
      · push Not at htb
        have hta : t.1 < a := by
          by_contra hle
          push Not at hle
          exact h_in ⟨hle, htb⟩
        have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | s.1 < a} :=
          isOpen_Iio.preimage continuous_subtype_val
        have hev : (fun s : Set.Icc (0 : ℝ) T ↦ if a ≤ s.1 ∧ s.1 < b then v else y s) =ᶠ[𝓝[>] t]
            y := by
          refine nhdsWithin_le_nhds (Filter.mem_of_superset (hopen.mem_nhds hta) fun s hs ↦ ?_)
          exact ite_eq_right_iff.mpr fun h ↦ absurd hs (not_lt_of_ge h.1)
        have hft : (if a ≤ t.1 ∧ t.1 < b then v else y t) = y t :=
          ite_eq_right_iff.mpr fun hn ↦ absurd hn h_in
        exact (hy.isRightContinuous t).congr_of_eventuallyEq hev hft
  · by_cases h_in : a < t.1 ∧ t.1 ≤ b
    · refine ⟨v, ?_⟩
      have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | a < s.1} :=
        isOpen_Ioi.preimage continuous_subtype_val
      have hev : (fun s : Set.Icc (0 : ℝ) T ↦ if a ≤ s.1 ∧ s.1 < b then v else y s) =ᶠ[𝓝[<] t]
          fun _ ↦ v := by
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [hopen.mem_nhds h_in.1] with s hs hst
        have hsb : s.1 < b := lt_of_lt_of_le (Subtype.coe_lt_coe.mp hst) h_in.2
        exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hs.le, hsb⟩ hn
      exact tendsto_const_nhds.congr' hev.symm
    · rcases hy.tendsto_nhdsLT t with ⟨l, hl⟩
      refine ⟨l, hl.congr' ?_⟩
      by_cases hta : t.1 ≤ a
      · rw [EventuallyEq, eventually_nhdsWithin_iff]
        refine Eventually.of_forall fun s hst ↦ ?_
        have hsa : s.1 < a := lt_of_lt_of_le (Subtype.coe_lt_coe.mp hst) hta
        exact (ite_eq_right_iff.mpr fun h ↦ absurd hsa (not_lt_of_ge h.1)).symm
      · push Not at hta
        have hbt : b < t.1 := by
          by_contra hle
          push Not at hle
          exact h_in ⟨hta, hle⟩
        have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | b < s.1} :=
          isOpen_Ioi.preimage continuous_subtype_val
        refine nhdsWithin_le_nhds (Filter.mem_of_superset (hopen.mem_nhds hbt) fun s hs ↦ ?_)
        exact (ite_eq_right_iff.mpr fun h ↦ absurd hs (not_lt_of_ge h.2.le)).symm

/-- Solid-correspondence càdlàg representation: if $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$
is closed convex-valued, solid ($\Gamma(t) = \overline{\mathrm{int}\, \Gamma(t)}$), has full
domain, is $\tau_r$-isc, and $\vec{\Gamma}$ has full domain and is solid on $(0, T]$, then
$\Gamma$ admits a càdlàg representation $\Gamma(t) = \overline{\{y(t) \mid y \in
\mathsf{D}(\Gamma)\}}$ and $\vec{\Gamma}(t) = \overline{\{y(t-) \mid y \in
\mathsf{D}(\Gamma)\}}$ for all $t \in [0, T]$. -/
theorem hasCadlagRepresentation_of_solid {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : ∀ t, IsClosed (Γ t)) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (hisc : IsTauRIsc Γ)
    (hsolid : IsSolidSetMap Γ) (hfullL : HasFullDomain (leftLimitSetMap Γ))
    (hsolidL : ∀ t : Set.Icc (0 : ℝ) T, 0 < t.1 →
      leftLimitSetMap Γ t = closure (interior (leftLimitSetMap Γ t))) :
    HasCadlagRepresentation Γ ∧
      ∀ t : Set.Icc (0 : ℝ) T,
        leftLimitSetMap Γ t = closure {v | ∃ y ∈ cadlagSelections Γ, cadlagLeftLim y t = v} := by
  classical
  have hint_ne : ∀ t : Set.Icc (0 : ℝ) T, (interior (Γ t)).Nonempty := by
    intro t
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcl := hsolid t
    rw [hemp, closure_empty] at hcl
    rcases hfull.nonempty t with ⟨y, hy⟩
    rw [hcl] at hy
    exact hy
  have hintL_ne : ∀ t : Set.Icc (0 : ℝ) T, 0 < t.1 → (interior (leftLimitSetMap Γ t)).Nonempty := by
    intro t ht
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcl := hsolidL t ht
    rw [hemp, closure_empty] at hcl
    rcases hfullL.nonempty t with ⟨y, hy⟩
    rw [hcl] at hy
    exact hy
  have hloc : ∀ t : Set.Icc (0 : ℝ) T,
      ∃ (U : Set (Set.Icc (0 : ℝ) T)) (y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)),
        IsOpen U ∧ t ∈ U ∧ IsCadlag y ∧ (∀ s ∈ U, y s ∈ Γ s) := by
    intro t
    by_cases ht0 : t.1 = 0
    · rcases hint_ne t with ⟨yr, hyr⟩
      by_cases hlt : t.1 < T
      · rcases exists_Ico_mem_of_mem_interior hconv hisc hlt hyr with ⟨u, htu, hsub⟩
        refine ⟨{s : Set.Icc (0 : ℝ) T | s.1 < u}, fun _ ↦ yr,
          isOpen_Iio.preimage continuous_subtype_val, htu, isCadlag_const yr, fun s hs ↦ ?_⟩
        exact hsub s (by linarith [s.2.1]) hs
      · refine ⟨Set.univ, fun _ ↦ yr, isOpen_univ, Set.mem_univ t, isCadlag_const yr, fun s _ ↦ ?_⟩
        have hst : s = t := Subtype.ext (by linarith [s.2.1, s.2.2, not_lt.mp hlt])
        subst hst
        exact interior_subset hyr
    · have hpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      rcases hint_ne t with ⟨yr, hyr⟩
      rcases hintL_ne t hpos with ⟨yl, hyl⟩
      rcases exists_Ioo_mem_of_mem_interior_leftLimit hconv hpos hyl with ⟨s₀, hs₀, hleft⟩
      by_cases hlt : t.1 < T
      · rcases exists_Ico_mem_of_mem_interior hconv hisc hlt hyr with ⟨u, htu, hright⟩
        refine ⟨{s : Set.Icc (0 : ℝ) T | s₀ < s.1 ∧ s.1 < u},
          fun s ↦ if s.1 < t.1 then yl else yr,
          isOpen_Ioo.preimage continuous_subtype_val, ⟨hs₀, htu⟩, ?_, fun s hs ↦ ?_⟩
        · have heq : (fun s : Set.Icc (0 : ℝ) T ↦ if s.1 < t.1 then yl else yr) =
              fun s : Set.Icc (0 : ℝ) T ↦ if 0 ≤ s.1 ∧ s.1 < t.1 then yl else yr := by
            funext s
            by_cases h1 : s.1 < t.1 <;> simp [h1, s.2.1]
          rw [heq]
          exact isCadlag_ite_Ico 0 t.1 yl yr
        · dsimp only
          split_ifs with hslt
          · exact hleft s hs.1 hslt
          · exact hright s (not_lt.mp hslt) hs.2
      · refine ⟨{s : Set.Icc (0 : ℝ) T | s₀ < s.1},
          fun s ↦ if s.1 < t.1 then yl else yr,
          isOpen_Ioi.preimage continuous_subtype_val, hs₀, ?_, fun s hs ↦ ?_⟩
        · have heq : (fun s : Set.Icc (0 : ℝ) T ↦ if s.1 < t.1 then yl else yr) =
              fun s : Set.Icc (0 : ℝ) T ↦ if 0 ≤ s.1 ∧ s.1 < t.1 then yl else yr := by
            funext s
            by_cases h1 : s.1 < t.1 <;> simp [h1, s.2.1]
          rw [heq]
          exact isCadlag_ite_Ico 0 t.1 yl yr
        · dsimp only
          split_ifs with hslt
          · exact hleft s hs hslt
          · have hst : s = t := Subtype.ext (by linarith [s.2.2, not_lt.mp hlt, not_lt.mp hslt])
            subst hst
            exact interior_subset hyr
  choose U yLoc hU_open htU hy_cad hy_mem using hloc
  rcases exists_cadlagSelection_of_local_convex (D := Set.univ) hconv U hU_open htU yLoc hy_cad
      (fun _ _ hnot ↦ absurd (Set.mem_univ _) hnot) hy_mem with ⟨yBase, hyBase_sel, -⟩
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine Set.Subset.antisymm ?_ ((hclosed t).closure_subset_iff.mpr ?_)
    · rw [hsolid t]
      refine closure_mono fun yr hyr ↦ ?_
      by_cases hlt : t.1 < T
      · rcases exists_Ico_mem_of_mem_interior hconv hisc hlt hyr with ⟨u, htu, hsub⟩
        let yTil : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) :=
          fun s ↦ if t.1 ≤ s.1 ∧ s.1 < u then yr else yBase s
        refine ⟨yTil, ⟨isCadlag_piecewise_Ico t.1 u yr yBase hyBase_sel.1, fun s ↦ ?_⟩, ?_⟩
        · dsimp only [yTil]
          split_ifs with hs
          · exact hsub s hs.1 hs.2
          · exact hyBase_sel.2 s
        · dsimp only [yTil]
          exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨le_rfl, htu⟩ hn
      · let yTil : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) :=
          fun s ↦ if t.1 ≤ s.1 ∧ s.1 < T + 1 then yr else yBase s
        refine ⟨yTil, ⟨isCadlag_piecewise_Ico t.1 (T + 1) yr yBase hyBase_sel.1, fun s ↦ ?_⟩, ?_⟩
        · dsimp only [yTil]
          split_ifs with hs
          · have hst : s = t := Subtype.ext (by linarith [s.2.2, not_lt.mp hlt, hs.1])
            subst hst
            exact interior_subset hyr
          · exact hyBase_sel.2 s
        · dsimp only [yTil]
          exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨le_rfl, by linarith [t.2.2]⟩ hn
    · rintro _ ⟨y, hy, rfl⟩
      exact hy.2 t
  · refine Set.Subset.antisymm ?_ ((isClosed_leftLimitSetMap Γ t).closure_subset_iff.mpr ?_)
    · by_cases ht0 : t.1 = 0
      · rw [leftLimitSetMap_zero Γ ht0]
        exact Set.singleton_subset_iff.mpr
          (subset_closure ⟨yBase, hyBase_sel, cadlagLeftLim_zero yBase ht0⟩)
      · have ht : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        rw [hsolidL t ht]
        refine closure_mono fun yl hyl ↦ ?_
        rcases exists_Ioo_mem_of_mem_interior_leftLimit hconv ht hyl with ⟨s₀, hs₀, hsub⟩
        let a : ℝ := max 0 ((s₀ + t.1) / 2)
        have ha_gt : s₀ < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have ha_lt : a < t.1 := max_lt ht (by linarith)
        let yTil : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) :=
          fun s ↦ if a ≤ s.1 ∧ s.1 < t.1 then yl else yBase s
        have hyTil_cad : IsCadlag yTil := isCadlag_piecewise_Ico a t.1 yl yBase hyBase_sel.1
        have hyTil_sel : yTil ∈ cadlagSelections Γ := by
          refine ⟨hyTil_cad, fun s ↦ ?_⟩
          dsimp only [yTil]
          split_ifs with hs
          · exact hsub s (lt_of_lt_of_le ha_gt hs.1) hs.2
          · exact hyBase_sel.2 s
        refine ⟨yTil, hyTil_sel, ?_⟩
        have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | a < s.1} :=
          isOpen_Ioi.preimage continuous_subtype_val
        have hev : yTil =ᶠ[𝓝[<] t] fun _ ↦ yl := by
          rw [EventuallyEq, eventually_nhdsWithin_iff]
          filter_upwards [hopen.mem_nhds ha_lt] with s hs hst
          dsimp only [yTil]
          exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hs.le, Subtype.coe_lt_coe.mp hst⟩ hn
        have hlim : Tendsto yTil (𝓝[<] t) (𝓝 yl) := tendsto_const_nhds.congr' hev.symm
        rcases exists_strictMono_tendsto_of_pos ht with ⟨r, hr_mono, hr_lim⟩
        have hr_lt : ∀ n, r n < t := fun n ↦
          lt_of_lt_of_le (hr_mono (Nat.lt_succ_self n))
            (ge_of_tendsto hr_lim (Filter.eventually_atTop.mpr ⟨n + 1, fun m hm ↦
              hr_mono.monotone hm⟩))
        have : (𝓝[<] t).NeBot :=
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
            (Eventually.of_forall hr_lt)).neBot
        exact tendsto_nhds_unique (tendsto_cadlagLeftLim hyTil_cad ht) hlim
    · rintro _ ⟨y, hy, rfl⟩
      exact cadlagLeftLim_mem_leftLimitSetMap hy t

/-- Left-limit representation corollary on $[0, T]$ for solid closed convex-valued
correspondences. -/
theorem leftLimitSetMap_eq_closure_cadlagLeftLim_of_solid {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : ∀ t, IsClosed (Γ t)) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (hisc : IsTauRIsc Γ)
    (hsolid : IsSolidSetMap Γ) (hfullL : HasFullDomain (leftLimitSetMap Γ))
    (hsolidL : ∀ t : Set.Icc (0 : ℝ) T, 0 < t.1 →
      leftLimitSetMap Γ t = closure (interior (leftLimitSetMap Γ t)))
    (t : Set.Icc (0 : ℝ) T) :
    leftLimitSetMap Γ t = closure {v | ∃ y ∈ cadlagSelections Γ, cadlagLeftLim y t = v} :=
  (hasCadlagRepresentation_of_solid hclosed hconv hfull hisc hsolid hfullL hsolidL).2 t

end SolidCorrespondences

/-! ### Propositions 13 & 14: Interval-valued correspondences $[0, f(t)]$ and $[g(t), f(t)]$ -/

section IntervalCorrespondences

/-- If $f : [0, T] \to \mathbb{R}$ satisfies $f(t) > 0$ for all $t \in [0, T]$, then the interval
correspondence $\Gamma_t = [0, f(t)]$ satisfies left-oscillation exclusion
(`IsNonOscillatingFromLeft`). -/
theorem isNonOscillatingFromLeft_Icc_zero_of_pos {T : ℝ}
    {f : Set.Icc (0 : ℝ) T → ℝ} (hf : ∀ t, 0 < f t) :
    IsNonOscillatingFromLeft (d := 1)
      (fun t ↦ {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ euclideanDim1Equiv.symm x ∧
        euclideanDim1Equiv.symm x ≤ f t}) := by
  intro t ht O hO _hO_bdd ⟨δ, hδ, hne⟩
  let OR : Set ℝ := euclideanDim1Equiv ⁻¹' O
  have hOR : IsOpen OR := hO.preimage euclideanDim1Equiv.continuous
  let E : Set ℝ := OR ∩ Set.Ici 0
  have hE_bdd : BddBelow E := ⟨0, fun _ hx ↦ hx.2⟩
  let sMid : Set.Icc (0 : ℝ) T :=
    ⟨max 0 (t.1 - δ / 2), le_max_left _ _,
      max_le (le_trans t.2.1 t.2.2) (le_trans (sub_le_self t.1 (by positivity)) t.2.2)⟩
  have hsMid_gt : t.1 - δ < sMid.1 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hsMid_lt : sMid.1 < t.1 := max_lt ht (by linarith)
  rcases hne sMid hsMid_gt hsMid_lt with ⟨xMid, hxMidΓ, hxMidO⟩
  have hE_ne : E.Nonempty := ⟨euclideanDim1Equiv.symm xMid, by
    refine ⟨?_, hxMidΓ.1⟩
    change euclideanDim1Equiv (euclideanDim1Equiv.symm xMid) ∈ O
    rw [euclideanDim1Equiv.apply_symm_apply]
    exact hxMidO⟩
  let aStar : ℝ := sInf E
  have haStar_lt_f : ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 → aStar < f s := by
    intro s hs_gt hs_lt
    rcases hne s hs_gt hs_lt with ⟨xs, hxsΓ, hxsO⟩
    have hxsE : euclideanDim1Equiv.symm xs ∈ E := ⟨by
      change euclideanDim1Equiv (euclideanDim1Equiv.symm xs) ∈ O
      rw [euclideanDim1Equiv.apply_symm_apply]
      exact hxsO, hxsΓ.1⟩
    have hle : aStar ≤ f s := le_trans (csInf_le hE_bdd hxsE) hxsΓ.2
    rcases eq_or_lt_of_le hle with heq | hlt'
    · exfalso
      by_cases hfsO : f s ∈ OR
      · rcases Metric.isOpen_iff.mp hOR (f s) hfsO with ⟨r, hr, hball⟩
        let y := f s - min (r / 2) (f s / 2)
        have hpos_fs : 0 < f s := hf s
        have hy_nonneg : 0 ≤ y := by
          dsimp only [y]
          linarith [min_le_right (r / 2) (f s / 2)]
        have hy_lt : y < aStar := by
          dsimp only [y]
          rw [heq]
          have : 0 < min (r / 2) (f s / 2) := lt_min (by positivity) (by positivity)
          linarith
        have hyO : y ∈ OR := by
          apply hball
          rw [Metric.mem_ball, Real.dist_eq]
          dsimp only [y]
          have h1 : 0 < min (r / 2) (f s / 2) := lt_min (by positivity) (by positivity)
          have h2 : min (r / 2) (f s / 2) ≤ r / 2 := min_le_left _ _
          rw [abs_of_neg (by linarith)]
          linarith
        exact not_lt_of_ge (csInf_le hE_bdd ⟨hyO, hy_nonneg⟩) hy_lt
      · have hdist : 0 < f s - euclideanDim1Equiv.symm xs :=
          lt_of_le_of_ne (sub_nonneg.mpr hxsΓ.2) fun h0 ↦
            hfsO (by have : f s = euclideanDim1Equiv.symm xs := by linarith
                     rw [this]; exact hxsE.1)
        exact not_lt_of_ge (csInf_le hE_bdd hxsE) (by linarith)
    · exact hlt'
  refine ⟨euclideanDim1Equiv aStar, (mem_leftLimitSetMap_iff_of_pos ht).mpr ?_⟩
  intro z hz_mono hz_lim
  rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
  have hz_val : Tendsto (fun n ↦ (z n).1) atTop (𝓝 t.1) :=
    (continuous_subtype_val.tendsto t).comp hz_lim
  have hz_lt : ∀ n, (z n).1 < t.1 := fun n ↦
    lt_of_lt_of_le (Subtype.coe_lt_coe.mpr (hz_mono (Nat.lt_succ_self n)))
      (ge_of_tendsto hz_val (Filter.eventually_atTop.mpr ⟨n + 1, fun m hm ↦
        Subtype.coe_le_coe.mpr (hz_mono.monotone hm)⟩))
  rcases (hz_val.eventually (lt_mem_nhds (sub_lt_self t.1 hδ))).exists_forall_of_atTop with
    ⟨N₀, hN₀⟩
  have hy_ex : ∀ n : ℕ, ∃ y : ℝ, N₀ ≤ n →
      y ∈ E ∧ y ≤ f (z n) ∧ |y - aStar| < 1 / ((n : ℝ) + 1) := by
    intro n
    by_cases hn : N₀ ≤ n
    · have ha_lt : aStar < f (z n) := haStar_lt_f (z n) (hN₀ n hn) (hz_lt n)
      let η := min (f (z n) - aStar) (1 / ((n : ℝ) + 1))
      have hη : 0 < η := lt_min (sub_pos.mpr ha_lt) (by positivity)
      rcases exists_lt_of_csInf_lt hE_ne (lt_add_of_pos_right aStar hη) with ⟨y, hyE, hy_lt⟩
      have ha_le_y : aStar ≤ y := csInf_le hE_bdd hyE
      refine ⟨y, fun _ ↦ ⟨hyE, ?_, ?_⟩⟩
      · linarith [min_le_left (f (z n) - aStar) (1 / ((n : ℝ) + 1))]
      · rw [abs_of_nonneg (sub_nonneg.mpr ha_le_y)]
        linarith [min_le_right (f (z n) - aStar) (1 / ((n : ℝ) + 1))]
    · exact ⟨0, fun h' ↦ absurd h' hn⟩
  choose y hy_spec using hy_ex
  refine ⟨fun n ↦ euclideanDim1Equiv (y n), ?_,
    Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨K, hK⟩
    refine ⟨max N₀ K, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, euclideanDim1Equiv.norm_map, Real.norm_eq_abs]
    have h1 := (hy_spec n (le_trans (le_max_left _ _) hn)).2.2
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hK' : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
      have hn' : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
      nlinarith
    exact lt_trans h1 h2
  · obtain ⟨hyE, hy_le, -⟩ := hy_spec n hn
    exact ⟨⟨hyE.2, hy_le⟩, hyE.1⟩

/-- Harmonic-band index $\lfloor 1/(1 - t) \rfloor$ on $[0, 1)$ used in the oscillating
interval-valued counterexample. -/
noncomputable def prop15BandIndex (t : ℝ) : ℕ :=
  Nat.floor (1 / (1 - t))

private lemma prop15BandIndex_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 ≤ prop15BandIndex t := by
  rw [prop15BandIndex, Nat.one_le_floor_iff, one_le_div (sub_pos.mpr ht1)]
  linarith

private lemma prop15BandIndex_spec {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 - 1 / (prop15BandIndex t : ℝ) ≤ t ∧
      t < 1 - 1 / ((prop15BandIndex t : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (prop15BandIndex t : ℝ) := by
    exact_mod_cast prop15BandIndex_pos ht0 ht1
  have h1 : (prop15BandIndex t : ℝ) ≤ 1 / (1 - t) := Nat.floor_le (by positivity)
  have h2 : 1 / (1 - t) < (prop15BandIndex t : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1' : (prop15BandIndex t : ℝ) * (1 - t) ≤ 1 := (le_div_iff₀ (sub_pos.mpr ht1)).mp h1
  have h2' : 1 < ((prop15BandIndex t : ℝ) + 1) * (1 - t) := (div_lt_iff₀ (sub_pos.mpr ht1)).mp h2
  have hsub1 : 1 - t ≤ 1 / (prop15BandIndex t : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    linarith
  have hsub2 : 1 / ((prop15BandIndex t : ℝ) + 1) < 1 - t := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma prop15BandIndex_eq_of_mem_Ico {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hlo : 1 - 1 / (n : ℝ) ≤ s) (hhi : s < 1 - 1 / ((n : ℝ) + 1)) :
    prop15BandIndex s = n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs1 : 0 < 1 - s := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  rw [prop15BandIndex, Nat.floor_eq_iff (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hs1]
    have hdiv : 1 - s ≤ 1 / (n : ℝ) := by linarith
    have hmul : (1 - s) * (n : ℝ) ≤ 1 := (le_div_iff₀ hn_pos).mp hdiv
    linarith
  · rw [div_lt_iff₀ hs1]
    have hdiv : 1 / ((n : ℝ) + 1) < 1 - s := by linarith
    have hmul : 1 < (1 - s) * ((n : ℝ) + 1) := (div_lt_iff₀ (by positivity)).mp hdiv
    nlinarith

/-- Piecewise constant harmonic-band helper on $[0, 1]$ used in the oscillating interval
counterexample. -/
noncomputable def prop15Piecewise (c : ℝ) (evenBranch oddBranch : ℕ → ℝ)
    (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  if t.1 < 1 then
    if Even (prop15BandIndex t.1) then evenBranch (prop15BandIndex t.1)
    else oddBranch (prop15BandIndex t.1)
  else c

/-- Lower endpoint function $g : [0, 1] \to \mathbb{R}$ for the oscillating interval
counterexample: $g(1) = -1$, $g(t) = -1 - 1 / n(t)$ when $n(t) = \lfloor 1/(1-t) \rfloor$ is
even, and $g(t) = -1$ when $n(t)$ is odd. -/
noncomputable def counterexampleProp15G (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  prop15Piecewise (-1) (fun n ↦ -1 - 1 / (n : ℝ)) (fun _ ↦ -1) t

/-- Upper endpoint function $f : [0, 1] \to \mathbb{R}$ for the oscillating interval
counterexample: $f(1) = 1$, $f(t) = 1 + 1 / n(t)$ when $n(t) = \lfloor 1/(1-t) \rfloor$ is
odd, and $f(t) = 1$ when $n(t)$ is even. -/
noncomputable def counterexampleProp15F (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  prop15Piecewise 1 (fun _ ↦ 1) (fun n ↦ 1 + 1 / (n : ℝ)) t

lemma counterexampleProp15G_le_F (t : Set.Icc (0 : ℝ) 1) :
    counterexampleProp15G t ≤ counterexampleProp15F t := by
  dsimp only [counterexampleProp15G, counterexampleProp15F, prop15Piecewise]
  split_ifs with h1 h2
  · have : (0 : ℝ) ≤ 1 / (prop15BandIndex t.1 : ℝ) := by positivity
    linarith
  · have : (0 : ℝ) ≤ 1 / (prop15BandIndex t.1 : ℝ) := by positivity
    linarith
  · norm_num

private lemma prop15_piecewise_isCadlag (c : ℝ) (evenBranch oddBranch : ℕ → ℝ)
    (heven_lim : Tendsto evenBranch atTop (𝓝 c))
    (hodd_lim : Tendsto oddBranch atTop (𝓝 c)) :
    IsCadlag (prop15Piecewise c evenBranch oddBranch) := by
  classical
  let φ : Set.Icc (0 : ℝ) 1 → ℝ := prop15Piecewise c evenBranch oddBranch
  change IsCadlag φ
  have hcont1 : ContinuousAt φ ⟨1, zero_le_one, le_rfl⟩ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    rcases Metric.tendsto_atTop.mp heven_lim ε hε with ⟨K₁, hK₁⟩
    rcases Metric.tendsto_atTop.mp hodd_lim ε hε with ⟨K₂, hK₂⟩
    let K := max (max K₁ K₂) 1
    refine ⟨1 / ((K : ℝ) + 1), by positivity, fun s hs ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hs
    have hval1 : φ ⟨1, zero_le_one, le_rfl⟩ = c := by
      simp [φ, prop15Piecewise]
    rw [hval1]
    dsimp only [φ, prop15Piecewise]
    by_cases hs1 : s.1 < 1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs1 hn)]
      have hlo : 1 - 1 / ((K : ℝ) + 1) < s.1 := by
        have := (abs_lt.mp hs).1
        linarith
      have hK_le : K ≤ prop15BandIndex s.1 := by
        have hfl : (K : ℝ) ≤ 1 / (1 - s.1) := by
          rw [le_div_iff₀ (sub_pos.mpr hs1)]
          have h1 : 1 - s.1 < 1 / ((K : ℝ) + 1) := by linarith
          have h2 : (1 - s.1) * ((K : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity)).mp h1
          nlinarith
        exact Nat.le_floor hfl
      split_ifs with hev
      · have hdist :=
          hK₁ (prop15BandIndex s.1) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK_le)
        rwa [Real.dist_eq] at hdist
      · have hdist :=
          hK₂ (prop15BandIndex s.1) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK_le)
        rwa [Real.dist_eq] at hdist
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs1)]
      simpa using hε
  rw [isCadlag_iff_tendsto]
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · by_cases ht1 : t.1 < 1
    · let n := prop15BandIndex t.1
      have hn1 : 1 ≤ n := prop15BandIndex_pos t.2.1 ht1
      obtain ⟨hlo, hhi⟩ := prop15BandIndex_spec t.2.1 ht1
      have hopen : IsOpen {s : Set.Icc (0 : ℝ) 1 | s.1 < 1 - 1 / ((n : ℝ) + 1)} :=
        isOpen_Iio.preimage continuous_subtype_val
      have hev : φ =ᶠ[𝓝[>] t] fun _ ↦ φ t := by
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [hopen.mem_nhds hhi] with s hs hts
        have hs1 : s.1 < 1 := lt_of_lt_of_le hs (sub_le_self 1 (by positivity))
        have hidx : prop15BandIndex s.1 = n :=
          prop15BandIndex_eq_of_mem_Ico hn1 (hlo.trans (le_of_lt (Subtype.coe_lt_coe.mp hts))) hs
        dsimp only [φ, prop15Piecewise]
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs1 hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd ht1 hn), hidx]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
    · have ht_eq : t = ⟨1, zero_le_one, le_rfl⟩ :=
        Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht1))
      subst ht_eq
      exact hcont1.continuousWithinAt
  · by_cases ht0 : t.1 = 0
    · refine ⟨φ t, ?_⟩
      have hemp : 𝓝[<] t = ⊥ := Filter.empty_mem_iff_bot.mp
        (mem_nhdsWithin.mpr ⟨Set.univ, isOpen_univ, Set.mem_univ t, fun s ⟨_, hs⟩ ↦
          False.elim (not_lt_of_ge s.2.1 (by have := Subtype.coe_lt_coe.mpr hs; linarith))⟩)
      rw [hemp]
      exact tendsto_bot
    · have ht_pos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      by_cases ht1 : t.1 < 1
      · let n := prop15BandIndex t.1
        have hn1 : 1 ≤ n := prop15BandIndex_pos t.2.1 ht1
        obtain ⟨hlo, hhi⟩ := prop15BandIndex_spec t.2.1 ht1
        rcases eq_or_lt_of_le hlo with heq_lo | hgt_lo
        · change 1 - 1 / (n : ℝ) = t.1 at heq_lo
          have hn2 : 2 ≤ n := by
            by_contra hlt2
            have hn_eq1 : n = 1 := by omega
            rw [hn_eq1] at heq_lo
            norm_num at heq_lo
            linarith
          let m := n - 1
          have hm1 : 1 ≤ m := by omega
          have hm_cast : (m : ℝ) + 1 = (n : ℝ) := by
            have : m + 1 = n := by omega
            exact_mod_cast this
          let l : ℝ := if Even m then evenBranch m else oddBranch m
          refine ⟨l, ?_⟩
          have hopen : IsOpen {s : Set.Icc (0 : ℝ) 1 | 1 - 1 / (m : ℝ) < s.1} :=
            isOpen_Ioi.preimage continuous_subtype_val
          have hmem_open : 1 - 1 / (m : ℝ) < t.1 := by
            rw [← heq_lo]
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
            have hlt_mn : (m : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : m < n)
            have : 1 / (n : ℝ) < 1 / (m : ℝ) := one_div_lt_one_div_of_lt hm_pos hlt_mn
            linarith
          have hev : φ =ᶠ[𝓝[<] t] fun _ ↦ l := by
            rw [EventuallyEq, eventually_nhdsWithin_iff]
            filter_upwards [hopen.mem_nhds hmem_open] with s hs hst
            have hs1 : s.1 < 1 := lt_trans (Subtype.coe_lt_coe.mp hst) ht1
            have hs_hi : s.1 < 1 - 1 / ((m : ℝ) + 1) := by
              rw [hm_cast, heq_lo]
              exact Subtype.coe_lt_coe.mp hst
            have hidx : prop15BandIndex s.1 = m :=
              prop15BandIndex_eq_of_mem_Ico hm1 hs.le hs_hi
            dsimp only [φ, prop15Piecewise, l]
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs1 hn), hidx]
          exact tendsto_const_nhds.congr' hev.symm
        · refine ⟨φ t, ?_⟩
          have hopen : IsOpen {s : Set.Icc (0 : ℝ) 1 | 1 - 1 / (n : ℝ) < s.1} :=
            isOpen_Ioi.preimage continuous_subtype_val
          have hev : φ =ᶠ[𝓝[<] t] fun _ ↦ φ t := by
            rw [EventuallyEq, eventually_nhdsWithin_iff]
            filter_upwards [hopen.mem_nhds hgt_lo] with s hs hst
            have hs1 : s.1 < 1 := lt_trans (Subtype.coe_lt_coe.mp hst) ht1
            have hidx : prop15BandIndex s.1 = n :=
              prop15BandIndex_eq_of_mem_Ico hn1 hs.le
                (lt_trans (Subtype.coe_lt_coe.mp hst) hhi)
            dsimp only [φ, prop15Piecewise]
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs1 hn),
              ite_eq_left_iff.mpr (fun hn ↦ absurd ht1 hn), hidx]
          exact tendsto_const_nhds.congr' hev.symm
      · have ht_eq : t = ⟨1, zero_le_one, le_rfl⟩ :=
          Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht1))
        subst ht_eq
        exact ⟨φ ⟨1, zero_le_one, le_rfl⟩, hcont1.tendsto.mono_left nhdsWithin_le_nhds⟩

lemma counterexampleProp15G_isCadlag : IsCadlag counterexampleProp15G := by
  have heven : Tendsto (fun n : ℕ ↦ -1 - 1 / (n : ℝ)) atTop (𝓝 (-1)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
  exact prop15_piecewise_isCadlag (-1) (fun n ↦ -1 - 1 / (n : ℝ)) (fun _ ↦ -1)
    heven tendsto_const_nhds

lemma counterexampleProp15F_isCadlag : IsCadlag counterexampleProp15F := by
  have hodd : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  exact prop15_piecewise_isCadlag 1 (fun _ ↦ 1) (fun n ↦ 1 + 1 / (n : ℝ))
    tendsto_const_nhds hodd

/-- Interval correspondence $\Gamma_t = [g(t), f(t)]$ formed from the $\cadlag$ functions
`counterexampleProp15G` and `counterexampleProp15F`. -/
noncomputable def counterexampleProp15Phi (t : Set.Icc (0 : ℝ) 1) :
    Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | counterexampleProp15G t ≤ euclideanDim1Equiv.symm x ∧
    euclideanDim1Equiv.symm x ≤ counterexampleProp15F t}

/-- Left-oscillation exclusion fails for `counterexampleProp15Phi` with the disconnected open
set $O = (-2, -1) \cup (1, 2)$: although `counterexampleProp15G` and `counterexampleProp15F` are
$\cadlag$ with $g \le f$ and $\Gamma_s \cap O \neq \emptyset$ for all $s \in (0, 1)$,
$\overrightarrow{(\Gamma \cap O)}_1 = \emptyset$. -/
theorem not_isNonOscillatingFromLeft_counterexampleProp15 :
    ¬ IsNonOscillatingFromLeft counterexampleProp15Phi := by
  intro hnonosc
  let O : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | (-2 < euclideanDim1Equiv.symm x ∧ euclideanDim1Equiv.symm x < -1) ∨
      (1 < euclideanDim1Equiv.symm x ∧ euclideanDim1Equiv.symm x < 2)}
  have hO : IsOpen O :=
    ((isOpen_Ioo (a := (-2 : ℝ)) (b := -1)).union (isOpen_Ioo (a := (1 : ℝ)) (b := 2))).preimage
      euclideanDim1Equiv.symm.continuous
  have hO_bdd : Bornology.IsBounded O := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2, fun x hx ↦ ?_⟩
    rw [← euclideanDim1Equiv.symm.norm_map, Real.norm_eq_abs, abs_le]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hne : ∀ s : Set.Icc (0 : ℝ) 1, t₁.1 - 1 < s.1 → s.1 < t₁.1 →
      (counterexampleProp15Phi s ∩ O).Nonempty := by
    intro s hs_gt hs_lt
    let n := prop15BandIndex s.1
    have hn1 : 1 ≤ n := prop15BandIndex_pos s.2.1 hs_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    by_cases hev : Even n
    · refine ⟨euclideanDim1Equiv (-1 - 1 / (n : ℝ)), ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · dsimp only [counterexampleProp15Phi, counterexampleProp15G, prop15Piecewise]
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs_lt hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hev hn),
            LinearIsometryEquiv.symm_apply_apply]
        · dsimp only [counterexampleProp15Phi, counterexampleProp15F, prop15Piecewise]
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs_lt hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hev hn),
            LinearIsometryEquiv.symm_apply_apply]
          have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
          linarith
      · left
        simp only [LinearIsometryEquiv.symm_apply_apply]
        have hlt2 : 1 / (n : ℝ) < 1 := by
          have hn2 : 2 ≤ n := by
            rcases hev with ⟨k, hk⟩
            omega
          rw [div_lt_one hn_pos]
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith
        have hpos_inv : 0 < 1 / (n : ℝ) := by positivity
        exact ⟨by linarith, by linarith⟩
    · refine ⟨euclideanDim1Equiv (1 + 1 / (2 * (n : ℝ))), ?_, ?_⟩
      · have hpos_half : 0 < 1 / (2 * (n : ℝ)) := by positivity
        have hle_inv : 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
          gcongr
          linarith
        refine ⟨?_, ?_⟩
        · dsimp only [counterexampleProp15Phi, counterexampleProp15G, prop15Piecewise]
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs_lt hn),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hev),
            LinearIsometryEquiv.symm_apply_apply]
          linarith
        · dsimp only [counterexampleProp15Phi, counterexampleProp15F, prop15Piecewise]
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs_lt hn),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hev),
            LinearIsometryEquiv.symm_apply_apply]
          linarith
      · right
        simp only [LinearIsometryEquiv.symm_apply_apply]
        have hpos_half : 0 < 1 / (2 * (n : ℝ)) := by positivity
        have hlt1 : 1 / (2 * (n : ℝ)) < 1 := by
          rw [div_lt_one (by positivity)]
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith
        exact ⟨by linarith, by linarith⟩
  rcases hnonosc t₁ zero_lt_one O hO hO_bdd ⟨1, zero_lt_one, hne⟩ with ⟨v, hv⟩
  let s : ℕ → Set.Icc (0 : ℝ) 1 := fun m ↦
    ⟨1 - 1 / ((m : ℝ) + 2), by
      have : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith,
      by
      have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
      linarith⟩
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun m ↦ by
    rw [← Subtype.coe_lt_coe]
    dsimp only [s]
    have hdiv : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 2) < 1 / ((m : ℝ) + 2) := by gcongr; norm_num
    linarith
  have hs_lim : Tendsto s atTop (𝓝 t₁) := by
    rw [tendsto_subtype_rng, Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨K, hK⟩
    refine ⟨K, fun m hm ↦ ?_⟩
    rw [Real.dist_eq]
    dsimp only [s, t₁]
    have h1 : 1 - 1 / ((m : ℝ) + 2) - 1 = -(1 / ((m : ℝ) + 2)) := by ring
    rw [h1, abs_neg, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    have hK' : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    have hm' : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    nlinarith
  have hs_idx : ∀ m : ℕ, prop15BandIndex (s m).1 = m + 2 := by
    intro m
    have hs1 : 0 < 1 - (s m).1 := by
      dsimp only [s]
      have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    rw [prop15BandIndex, Nat.floor_eq_iff (by positivity)]
    dsimp only [s]
    rw [sub_sub_cancel, one_div_one_div]
    norm_cast
    exact ⟨le_rfl, lt_add_one _⟩
  have hv_liminf := (mem_leftLimitSetMap_iff_of_pos zero_lt_one).mp hv s hs_mono hs_lim
  rcases TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hv_liminf with
    ⟨y, hy_lim, hy_mem⟩
  have hy_val : Tendsto (fun m ↦ euclideanDim1Equiv.symm (y m)) atTop
      (𝓝 (euclideanDim1Equiv.symm v)) :=
    (euclideanDim1Equiv.symm.continuous.tendsto v).comp hy_lim
  rcases hy_mem.exists_forall_of_atTop with ⟨N₀, hN₀⟩
  rcases Metric.tendsto_atTop.mp hy_val 1 zero_lt_one with ⟨N₁, hN₁⟩
  let k := max N₀ N₁
  have h_even : euclideanDim1Equiv.symm (y (2 * k)) < -1 := by
    obtain ⟨⟨_, hle⟩, hyO⟩ := hN₀ (2 * k) (by omega)
    dsimp only [counterexampleProp15Phi, counterexampleProp15F, prop15Piecewise] at hle
    have hs_lt : (s (2 * k)).1 < 1 := by
      dsimp only [s]
      have : (0 : ℝ) < 1 / (((2 * k : ℕ) : ℝ) + 2) := by positivity
      linarith
    have h_even_idx : Even (prop15BandIndex (s (2 * k)).1) := by
      rw [hs_idx (2 * k)]
      exact ⟨k + 1, by omega⟩
    have hle1 : euclideanDim1Equiv.symm (y (2 * k)) ≤ 1 := by
      simpa [counterexampleProp15Phi, counterexampleProp15F, prop15Piecewise, hs_lt, h_even_idx]
        using hle
    rcases hyO with ⟨_, hlt1⟩ | ⟨hgt1, _⟩
    · exact hlt1
    · linarith
  have h_odd : 1 < euclideanDim1Equiv.symm (y (2 * k + 1)) := by
    obtain ⟨⟨hge, _⟩, hyO⟩ := hN₀ (2 * k + 1) (by omega)
    dsimp only [counterexampleProp15Phi, counterexampleProp15G, prop15Piecewise] at hge
    have hs_lt : (s (2 * k + 1)).1 < 1 := by
      dsimp only [s]
      have : (0 : ℝ) < 1 / (((2 * k + 1 : ℕ) : ℝ) + 2) := by positivity
      linarith
    have hnot_even : ¬ Even (2 * k + 1 + 2) := by
      rintro ⟨r, hr⟩
      omega
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs_lt hn), hs_idx (2 * k + 1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_even)] at hge
    rcases hyO with ⟨_, hlt1⟩ | ⟨hgt1, _⟩
    · linarith
    · exact hgt1
  have hd1 := hN₁ (2 * k) (by omega)
  have hd2 := hN₁ (2 * k + 1) (by omega)
  rw [Real.dist_eq, abs_lt] at hd1 hd2
  linarith

/-- For every pair of $\cadlag$ functions $g, f : [0, T] \to \mathbb{R}$ with $g \le f$, the
interval correspondence $\Gamma_t = [g(t), f(t)]$ satisfies `IsNonOscillatingFromLeftOnConvex`
(and hence admits a càdlàg representation). -/
theorem isNonOscillatingFromLeftOnConvex_Icc_cadlag {T : ℝ}
    {g f : Set.Icc (0 : ℝ) T → ℝ} (hg : IsCadlag g) (hf : IsCadlag f) (hgf : ∀ t, g t ≤ f t) :
    IsNonOscillatingFromLeftOnConvex (d := 1)
      (fun t ↦ {x : EuclideanSpace ℝ (Fin 1) | g t ≤ euclideanDim1Equiv.symm x ∧
        euclideanDim1Equiv.symm x ≤ f t}) := by
  intro t ht O hO_conv hO _hO_bdd ⟨δ, hδ, hne⟩
  let OR : Set ℝ := euclideanDim1Equiv ⁻¹' O
  have hOR : IsOpen OR := hO.preimage euclideanDim1Equiv.continuous
  have hOR_conv : Convex ℝ OR := hO_conv.linear_preimage euclideanDim1Equiv.toLinearMap
  let gL : ℝ := cadlagLeftLim g t
  let fL : ℝ := cadlagLeftLim f t
  rcases exists_strictMono_tendsto_of_pos ht with ⟨s₀, hs₀_mono, hs₀_lim⟩
  have hs₀_val : Tendsto (fun n ↦ (s₀ n).1) atTop (𝓝 t.1) :=
    (continuous_subtype_val.tendsto t).comp hs₀_lim
  have hs₀_lt : ∀ n, (s₀ n).1 < t.1 := fun n ↦
    lt_of_lt_of_le (Subtype.coe_lt_coe.mpr (hs₀_mono (Nat.lt_succ_self n)))
      (ge_of_tendsto hs₀_val (Filter.eventually_atTop.mpr ⟨n + 1, fun m hm ↦
        Subtype.coe_le_coe.mpr (hs₀_mono.monotone hm)⟩))
  have hs₀_within : Tendsto s₀ atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs₀_lim
      (Eventually.of_forall fun n ↦ Subtype.coe_lt_coe.mp (hs₀_lt n))
  have hg_lim₀ : Tendsto (fun n ↦ g (s₀ n)) atTop (𝓝 gL) :=
    (tendsto_cadlagLeftLim hg ht).comp hs₀_within
  have hf_lim₀ : Tendsto (fun n ↦ f (s₀ n)) atTop (𝓝 fL) :=
    (tendsto_cadlagLeftLim hf ht).comp hs₀_within
  let E : Set ℝ := closure OR ∩ Set.Icc gL fL
  have hE_closed : IsClosed E := isClosed_closure.inter isClosed_Icc
  rcases (hs₀_val.eventually (lt_mem_nhds (sub_lt_self t.1 hδ))).exists_forall_of_atTop with
    ⟨M₀, hM₀⟩
  have hw₀_ex : ∀ n : ℕ, ∃ y : ℝ, y ∈ OR ∧ g (s₀ (n + M₀)) ≤ y ∧ y ≤ f (s₀ (n + M₀)) := by
    intro n
    rcases hne (s₀ (n + M₀)) (hM₀ (n + M₀) (Nat.le_add_left M₀ n)) (hs₀_lt (n + M₀)) with
      ⟨x, hxΓ, hxO⟩
    refine ⟨euclideanDim1Equiv.symm x, ?_, hxΓ.1, hxΓ.2⟩
    change euclideanDim1Equiv (euclideanDim1Equiv.symm x) ∈ O
    rw [euclideanDim1Equiv.apply_symm_apply]
    exact hxO
  choose y₀ hy₀_OR hy₀_ge hy₀_le using hw₀_ex
  rcases Metric.tendsto_atTop.mp (hg_lim₀.comp (tendsto_add_atTop_nat M₀)) 1 zero_lt_one with
    ⟨Ng, hNg⟩
  rcases Metric.tendsto_atTop.mp (hf_lim₀.comp (tendsto_add_atTop_nat M₀)) 1 zero_lt_one with
    ⟨Nf, hNf⟩
  let N_init := max Ng Nf
  let R := max (max (|gL| + 1) (|fL| + 1))
    ((Finset.range (N_init + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N_init)⟩
      (fun n ↦ |y₀ n|) + 1)
  have hy₀_ball : ∀ n : ℕ, y₀ n ∈ Metric.closedBall (0 : ℝ) R := by
    intro n
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    by_cases hn : N_init ≤ n
    · have hg_d : |g (s₀ (n + M₀)) - gL| < 1 := by
        simpa [Real.dist_eq] using hNg n (le_trans (le_max_left _ _) hn)
      have hf_d : |f (s₀ (n + M₀)) - fL| < 1 := by
        simpa [Real.dist_eq] using hNf n (le_trans (le_max_right _ _) hn)
      have hg_lo : -(|gL| + 1) ≤ g (s₀ (n + M₀)) := by
        have := (abs_lt.mp hg_d).1
        have := neg_abs_le gL
        linarith
      have hf_hi : f (s₀ (n + M₀)) ≤ |fL| + 1 := by
        have := (abs_lt.mp hf_d).2
        have := le_abs_self fL
        linarith
      exact ⟨le_trans (neg_le_neg (le_trans (le_max_left _ _) (le_max_left _ _)))
          (le_trans hg_lo (hy₀_ge n)),
        le_trans (hy₀_le n)
          (le_trans hf_hi (le_trans (le_max_right _ _) (le_max_left _ _)))⟩
    · push Not at hn
      have hmem : n ∈ Finset.range (N_init + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.le_sup' (fun k ↦ |y₀ k|) hmem
      have habs : |y₀ n| ≤ R := le_trans (le_trans hle (by linarith)) (le_max_right _ _)
      exact abs_le.mp habs
  rcases (isCompact_closedBall (0 : ℝ) R).tendsto_subseq hy₀_ball with
    ⟨yStar, -, ψ, hψ_mono, hyStar_lim⟩
  have hyStar_E : yStar ∈ E := by
    refine ⟨mem_closure_of_tendsto hyStar_lim (Eventually.of_forall fun k ↦ hy₀_OR (ψ k)), ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto
        ((hg_lim₀.comp (tendsto_add_atTop_nat M₀)).comp hψ_mono.tendsto_atTop)
        hyStar_lim (Eventually.of_forall fun k ↦ hy₀_ge (ψ k))
    · exact le_of_tendsto_of_tendsto hyStar_lim
        ((hf_lim₀.comp (tendsto_add_atTop_nat M₀)).comp hψ_mono.tendsto_atTop)
        (Eventually.of_forall fun k ↦ hy₀_le (ψ k))
  have hE_ne : E.Nonempty := ⟨yStar, hyStar_E⟩
  have hE_bdd : BddBelow E := ⟨gL, fun _ hx ↦ hx.2.1⟩
  let aStar : ℝ := sInf E
  have haStar_E : aStar ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
  refine ⟨euclideanDim1Equiv aStar, (mem_leftLimitSetMap_iff_of_pos ht).mpr ?_⟩
  intro z hz_mono hz_lim
  rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
  have hz_val : Tendsto (fun n ↦ (z n).1) atTop (𝓝 t.1) :=
    (continuous_subtype_val.tendsto t).comp hz_lim
  have hz_lt : ∀ n, (z n).1 < t.1 := fun n ↦
    lt_of_lt_of_le (Subtype.coe_lt_coe.mpr (hz_mono (Nat.lt_succ_self n)))
      (ge_of_tendsto hz_val (Filter.eventually_atTop.mpr ⟨n + 1, fun m hm ↦
        Subtype.coe_le_coe.mpr (hz_mono.monotone hm)⟩))
  have hz_within : Tendsto z atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
      (Eventually.of_forall fun n ↦ Subtype.coe_lt_coe.mp (hz_lt n))
  have hg_lim : Tendsto (fun n ↦ g (z n)) atTop (𝓝 gL) :=
    (tendsto_cadlagLeftLim hg ht).comp hz_within
  have hf_lim : Tendsto (fun n ↦ f (z n)) atTop (𝓝 fL) :=
    (tendsto_cadlagLeftLim hf ht).comp hz_within
  by_cases ha_in : aStar ∈ OR
  · let w : ℕ → ℝ := fun n ↦ max (g (z n)) (min (f (z n)) aStar)
    have hw_lim : Tendsto w atTop (𝓝 aStar) := by
      have hlim1 : Tendsto w atTop (𝓝 (max gL (min fL aStar))) :=
        hg_lim.max (hf_lim.min tendsto_const_nhds)
      have heq : max gL (min fL aStar) = aStar := by
        rw [min_eq_right haStar_E.2.2, max_eq_right haStar_E.2.1]
      rwa [heq] at hlim1
    refine ⟨fun n ↦ euclideanDim1Equiv (w n), ?_, ?_⟩
    · rw [Metric.tendsto_atTop] at hw_lim ⊢
      intro ε hε
      rcases hw_lim ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, ← map_sub, euclideanDim1Equiv.norm_map, Real.norm_eq_abs]
      simpa [Real.dist_eq] using hN n hn
    · filter_upwards [hw_lim.eventually (hOR.mem_nhds ha_in)] with n hn_OR
      refine ⟨⟨le_max_left _ _, max_le (hgf (z n)) (min_le_left _ _)⟩, ?_⟩
      simpa [OR] using hn_OR
  · rcases Metric.mem_closure_iff.mp haStar_E.1 1 zero_lt_one with ⟨p, hp_OR, _⟩
    rcases Metric.isOpen_iff.mp hOR p hp_OR with ⟨rP, hrP, hballP⟩
    have hp_ne : p ≠ aStar := fun h ↦ ha_in (h ▸ hp_OR)
    rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
    · have hIoo_sub : Set.Ioo p aStar ⊆ OR := by
        intro u ⟨hpu, hua⟩
        let θ : ℝ := (u - p) / (aStar - p)
        have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hpu) (sub_pos.mpr hp_lt)
        have hθ_lt : θ < 1 := (div_lt_one (sub_pos.mpr hp_lt)).mpr (by linarith)
        have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
        let δq : ℝ := ((1 - θ) / θ) * rP
        have hδq : 0 < δq := by positivity
        rcases Metric.mem_closure_iff.mp haStar_E.1 δq hδq with ⟨q, hq_OR, hq_dist⟩
        let p' : ℝ := (u - θ * q) / (1 - θ)
        have hp'_mem : p' ∈ OR := by
          apply hballP
          rw [Metric.mem_ball, Real.dist_eq]
          have hdiff : p' - p = -(θ / (1 - θ)) * (q - aStar) := by
            dsimp only [p', θ]
            field_simp [sub_ne_zero.mpr (ne_of_gt hp_lt), sub_ne_zero.mpr (ne_of_gt h1θ_pos),
              sub_ne_zero.mpr (ne_of_gt hua)]
            ring
          rw [hdiff, abs_mul, abs_neg, abs_of_pos (div_pos hθ_pos h1θ_pos)]
          rw [Real.dist_eq, abs_sub_comm] at hq_dist
          calc (θ / (1 - θ)) * |q - aStar|
              < (θ / (1 - θ)) * δq := by gcongr
            _ = rP := by
                dsimp only [δq]
                field_simp [ne_of_gt h1θ_pos, ne_of_gt hθ_pos]
        have hcomb : (1 - θ) * p' + θ * q = u := by
          dsimp only [p']
          field_simp [ne_of_gt h1θ_pos]
          ring
        rw [← hcomb]
        exact hOR_conv hp'_mem hq_OR (le_of_lt h1θ_pos) (le_of_lt hθ_pos) (by ring)
      have hOR_lt : ∀ u ∈ OR, u < aStar := by
        intro u hu
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact ha_in hu
        · have ht_unit : (aStar - p) / (u - p) ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos (sub_pos.mpr hp_lt) (sub_pos.mpr (lt_trans hp_lt hgt)),
              (div_lt_one (sub_pos.mpr (lt_trans hp_lt hgt))).mpr (by linarith)⟩
          have hcomb : (1 - (aStar - p) / (u - p)) * p +
              ((aStar - p) / (u - p)) * u = aStar := by
            field_simp [sub_ne_zero.mpr (ne_of_gt (lt_trans hp_lt hgt))]
            ring
          exact ha_in (hcomb ▸ hOR_conv hp_OR hu (le_of_lt (sub_pos.mpr ht_unit.2))
            (le_of_lt ht_unit.1) (by ring))
      have hg_lt_a : ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 → g s < aStar := by
        intro s hs_gt hs_lt
        rcases hne s hs_gt hs_lt with ⟨xs, hxsΓ, hxsO⟩
        have hxs_OR : euclideanDim1Equiv.symm xs ∈ OR := by
          change euclideanDim1Equiv (euclideanDim1Equiv.symm xs) ∈ O
          rw [euclideanDim1Equiv.apply_symm_apply]
          exact hxsO
        exact lt_of_le_of_lt hxsΓ.1 (hOR_lt _ hxs_OR)
      have hp_lt_fL : p < fL := lt_of_lt_of_le hp_lt haStar_E.2.2
      rcases (hz_val.eventually (lt_mem_nhds (sub_lt_self t.1 hδ))).exists_forall_of_atTop with
        ⟨N₁, hN₁⟩
      rcases (hf_lim.eventually (lt_mem_nhds hp_lt_fL)).exists_forall_of_atTop with ⟨N₂, hN₂⟩
      let N := max N₁ N₂
      let w : ℕ → ℝ := fun n ↦
        if N ≤ n then
          let η := min ((aStar - p) / 2) (min ((aStar - g (z n)) / 2) (1 / ((n : ℝ) + 1)))
          min (f (z n)) (aStar - η)
        else aStar
      have hw_lim : Tendsto w atTop (𝓝 aStar) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        rcases Metric.tendsto_atTop.mp hf_lim ε hε with ⟨Kf, hKf⟩
        rcases exists_nat_gt (1 / ε) with ⟨Kη, hKη⟩
        refine ⟨max N (max Kf Kη), fun n hn ↦ ?_⟩
        have hnN : N ≤ n := le_trans (le_max_left _ _) hn
        dsimp only [w]
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hnN hnot), Real.dist_eq]
        have hga : g (z n) < aStar :=
          hg_lt_a (z n) (hN₁ n (le_trans (le_max_left _ _) hnN)) (hz_lt n)
        have hη_pos : 0 < min ((aStar - p) / 2) (min ((aStar - g (z n)) / 2) (1 / ((n : ℝ) + 1))) :=
          lt_min (by linarith) (lt_min (by linarith) (by positivity))
        have hη_le :
            min ((aStar - p) / 2) (min ((aStar - g (z n)) / 2) (1 / ((n : ℝ) + 1))) < ε := by
          refine lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) ?_
          rw [div_lt_iff₀ (by positivity)]
          have hK' : 1 < (Kη : ℝ) * ε := (div_lt_iff₀ hε).mp hKη
          have hn' : (Kη : ℝ) ≤ (n : ℝ) :=
            Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
          nlinarith
        have hf_dist := hKf n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
        rw [Real.dist_eq, abs_lt] at hf_dist
        rw [abs_lt]
        refine ⟨?_, ?_⟩
        · have h1 : aStar - ε < f (z n) := by linarith [haStar_E.2.2]
          have h2 : aStar - ε < aStar -
              min ((aStar - p) / 2) (min ((aStar - g (z n)) / 2) (1 / ((n : ℝ) + 1))) := by
            linarith
          have h3 := lt_min h1 h2
          linarith
        · have h3 := min_le_right (f (z n))
            (aStar - min ((aStar - p) / 2) (min ((aStar - g (z n)) / 2) (1 / ((n : ℝ) + 1))))
          linarith
      refine ⟨fun n ↦ euclideanDim1Equiv (w n), ?_,
        Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
      · rw [Metric.tendsto_atTop] at hw_lim ⊢
        intro ε hε
        rcases hw_lim ε hε with ⟨K, hK⟩
        refine ⟨K, fun n hnK ↦ ?_⟩
        rw [dist_eq_norm, ← map_sub, euclideanDim1Equiv.norm_map, Real.norm_eq_abs]
        simpa [Real.dist_eq] using hK n hnK
      · dsimp only [w]
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hn hnot)]
        set η := min ((aStar - p) / 2) (min ((aStar - g (z n)) / 2) (1 / ((n : ℝ) + 1)))
        have hga : g (z n) < aStar :=
          hg_lt_a (z n) (hN₁ n (le_trans (le_max_left _ _) hn)) (hz_lt n)
        have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by positivity))
        have hη_le_g : η ≤ (aStar - g (z n)) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hη_le_p : η ≤ (aStar - p) / 2 := min_le_left _ _
        have hfp : p < f (z n) := hN₂ n (le_trans (le_max_right _ _) hn)
        have h_ge_g : g (z n) ≤ min (f (z n)) (aStar - η) :=
          le_min (hgf (z n)) (by linarith)
        have h_in_Ioo : min (f (z n)) (aStar - η) ∈ Set.Ioo p aStar :=
          ⟨lt_min hfp (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
        refine ⟨⟨h_ge_g, min_le_left _ _⟩, ?_⟩
        simpa [OR] using hIoo_sub h_in_Ioo
    · have hIoo_sub : Set.Ioo aStar p ⊆ OR := by
        intro u ⟨hau, hup⟩
        let θ : ℝ := (p - u) / (p - aStar)
        have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hup) (sub_pos.mpr hp_gt)
        have hθ_lt : θ < 1 := (div_lt_one (sub_pos.mpr hp_gt)).mpr (by linarith)
        have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
        let δq : ℝ := ((1 - θ) / θ) * rP
        have hδq : 0 < δq := by positivity
        rcases Metric.mem_closure_iff.mp haStar_E.1 δq hδq with ⟨q, hq_OR, hq_dist⟩
        let p' : ℝ := (u - θ * q) / (1 - θ)
        have hp'_mem : p' ∈ OR := by
          apply hballP
          rw [Metric.mem_ball, Real.dist_eq]
          have hdiff : p' - p = -(θ / (1 - θ)) * (q - aStar) := by
            dsimp only [p', θ]
            field_simp [sub_ne_zero.mpr (ne_of_gt hp_gt), sub_ne_zero.mpr (ne_of_gt h1θ_pos),
              sub_ne_zero.mpr (ne_of_gt hau)]
            ring
          rw [hdiff, abs_mul, abs_neg, abs_of_pos (div_pos hθ_pos h1θ_pos)]
          rw [Real.dist_eq, abs_sub_comm] at hq_dist
          calc (θ / (1 - θ)) * |q - aStar|
              < (θ / (1 - θ)) * δq := by gcongr
            _ = rP := by
                dsimp only [δq]
                field_simp [ne_of_gt h1θ_pos, ne_of_gt hθ_pos]
        have hcomb : (1 - θ) * p' + θ * q = u := by
          dsimp only [p']
          field_simp [ne_of_gt h1θ_pos]
          ring
        rw [← hcomb]
        exact hOR_conv hp'_mem hq_OR (le_of_lt h1θ_pos) (le_of_lt hθ_pos) (by ring)
      have hOR_gt : ∀ u ∈ OR, aStar < u := by
        intro u hu
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact ha_in hu
        · have ht_unit : (p - aStar) / (p - u) ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos (sub_pos.mpr hp_gt) (sub_pos.mpr (lt_trans hlt hp_gt)),
              (div_lt_one (sub_pos.mpr (lt_trans hlt hp_gt))).mpr (by linarith)⟩
          have hcomb : (1 - (p - aStar) / (p - u)) * p +
              ((p - aStar) / (p - u)) * u = aStar := by
            field_simp [sub_ne_zero.mpr (ne_of_gt (lt_trans hlt hp_gt))]
            ring
          exact ha_in (hcomb ▸ hOR_conv hp_OR hu (le_of_lt (sub_pos.mpr ht_unit.2))
            (le_of_lt ht_unit.1) (by ring))
      have hf_gt_a : ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 → aStar < f s := by
        intro s hs_gt hs_lt
        rcases hne s hs_gt hs_lt with ⟨xs, hxsΓ, hxsO⟩
        have hxs_OR : euclideanDim1Equiv.symm xs ∈ OR := by
          change euclideanDim1Equiv (euclideanDim1Equiv.symm xs) ∈ O
          rw [euclideanDim1Equiv.apply_symm_apply]
          exact hxsO
        exact lt_of_lt_of_le (hOR_gt _ hxs_OR) hxsΓ.2
      have gL_lt_p : gL < p := lt_of_le_of_lt haStar_E.2.1 hp_gt
      rcases (hz_val.eventually (lt_mem_nhds (sub_lt_self t.1 hδ))).exists_forall_of_atTop with
        ⟨N₁, hN₁⟩
      rcases (hg_lim.eventually (gt_mem_nhds gL_lt_p)).exists_forall_of_atTop with ⟨N₂, hN₂⟩
      let N := max N₁ N₂
      let w : ℕ → ℝ := fun n ↦
        if N ≤ n then
          let η := min ((p - aStar) / 2) (min ((f (z n) - aStar) / 2) (1 / ((n : ℝ) + 1)))
          max (g (z n)) (aStar + η)
        else aStar
      have hw_lim : Tendsto w atTop (𝓝 aStar) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        rcases Metric.tendsto_atTop.mp hg_lim ε hε with ⟨Kg, hKg⟩
        rcases exists_nat_gt (1 / ε) with ⟨Kη, hKη⟩
        refine ⟨max N (max Kg Kη), fun n hn ↦ ?_⟩
        have hnN : N ≤ n := le_trans (le_max_left _ _) hn
        dsimp only [w]
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hnN hnot), Real.dist_eq]
        have hfa : aStar < f (z n) :=
          hf_gt_a (z n) (hN₁ n (le_trans (le_max_left _ _) hnN)) (hz_lt n)
        have hη_pos : 0 < min ((p - aStar) / 2) (min ((f (z n) - aStar) / 2) (1 / ((n : ℝ) + 1))) :=
          lt_min (by linarith) (lt_min (by linarith) (by positivity))
        have hη_le :
            min ((p - aStar) / 2) (min ((f (z n) - aStar) / 2) (1 / ((n : ℝ) + 1))) < ε := by
          refine lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) ?_
          rw [div_lt_iff₀ (by positivity)]
          have hK' : 1 < (Kη : ℝ) * ε := (div_lt_iff₀ hε).mp hKη
          have hn' : (Kη : ℝ) ≤ (n : ℝ) :=
            Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
          nlinarith
        have hg_dist := hKg n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
        rw [Real.dist_eq, abs_lt] at hg_dist
        rw [abs_lt]
        refine ⟨?_, ?_⟩
        · have h3 := le_max_right (g (z n))
            (aStar + min ((p - aStar) / 2) (min ((f (z n) - aStar) / 2) (1 / ((n : ℝ) + 1))))
          linarith
        · have h1 : g (z n) < aStar + ε := by linarith [haStar_E.2.1]
          have h2 : aStar +
              min ((p - aStar) / 2) (min ((f (z n) - aStar) / 2) (1 / ((n : ℝ) + 1))) <
                aStar + ε := by
            linarith
          have h3 := max_lt h1 h2
          linarith
      refine ⟨fun n ↦ euclideanDim1Equiv (w n), ?_,
        Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
      · rw [Metric.tendsto_atTop] at hw_lim ⊢
        intro ε hε
        rcases hw_lim ε hε with ⟨K, hK⟩
        refine ⟨K, fun n hnK ↦ ?_⟩
        rw [dist_eq_norm, ← map_sub, euclideanDim1Equiv.norm_map, Real.norm_eq_abs]
        simpa [Real.dist_eq] using hK n hnK
      · dsimp only [w]
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hn hnot)]
        set η := min ((p - aStar) / 2) (min ((f (z n) - aStar) / 2) (1 / ((n : ℝ) + 1)))
        have hfa : aStar < f (z n) :=
          hf_gt_a (z n) (hN₁ n (le_trans (le_max_left _ _) hn)) (hz_lt n)
        have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by positivity))
        have hη_le_f : η ≤ (f (z n) - aStar) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hη_le_p : η ≤ (p - aStar) / 2 := min_le_left _ _
        have hgp : g (z n) < p := hN₂ n (le_trans (le_max_right _ _) hn)
        have h_le_f : max (g (z n)) (aStar + η) ≤ f (z n) :=
          max_le (hgf (z n)) (by linarith)
        have h_in_Ioo : max (g (z n)) (aStar + η) ∈ Set.Ioo aStar p :=
          ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt hgp (by linarith)⟩
        refine ⟨⟨le_max_left _ _, h_le_f⟩, ?_⟩
        simpa [OR] using hIoo_sub h_in_Ioo

end IntervalCorrespondences

end Papers.arxiv_2204_04632

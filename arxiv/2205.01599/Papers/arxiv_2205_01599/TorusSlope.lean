module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Fabian, A. Ioffe, and J. P. Revalski,
"A general scheme for separably reducible properties", arXiv:2205.01599 (v1),
https://arxiv.org/abs/2205.01599. Original paper copyright (c) 2022 M. Fabian, A. Ioffe, and
J. P. Revalski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2205_01599.GeneralScheme
public import TauCeti.Analysis.GradientFlow.Slope

/-!
# Separable Reducibility of Descending Slopes

This module formalizes open metric tori (open annuli), rational-triple inner sequential
approximation of open annuli, the open-annulus supremum reduction theorem for proper
extended-real-valued functions, and the separable reducibility of the descending slope
`TauCeti.descendingSlope` by rich families of closed separable subsets on arbitrary metric spaces,
together with normed-space specializations, a bounded-space counterexample to unconditional annulus
nonemptiness on the closed unit ball of `ℓ²(ℝ)`, and a concrete infinite-dimensional non-separable
witness on `ℓ²(ℝ)`.

## Main declarations

- `Papers.arxiv_2205_01599.torus`, `Papers.arxiv_2205_01599.torus_def`,
  `Papers.arxiv_2205_01599.mem_torus_iff`, `Papers.arxiv_2205_01599.torus_eq_empty_of_le`,
  `Papers.arxiv_2205_01599.biUnion_torus_eq_ball_diff_singleton`,
  `Papers.arxiv_2205_01599.torus_nonempty_of_normedSpace`: open metric tori
  `{u : X | r < dist x u ∧ dist x u < s}`, punctured-ball decomposition, and nonemptiness in
  nontrivial real normed spaces.
- `Papers.arxiv_2205_01599.countable_rat_torusParam`,
  `Papers.arxiv_2205_01599.exists_rat_torus_seq`: countability of rational open-annulus parameter
  triples and inner sequential approximation along converging center sequences.
- `Papers.arxiv_2205_01599.tendsto_torus_sub_div_dist`,
  `Papers.arxiv_2205_01599.limsup_sSup_torus_sub_div_dist_le`: reusable sequential continuity and
  sequential upper-semicontinuity lemmas for extended-real torus difference quotients of functions
  avoiding `⊥`.
- `Papers.arxiv_2205_01599.descendingSlope_eq_iInf_torus`: characterization of
  `TauCeti.descendingSlope` via nested infima and suprema over open metric tori `torus x r s`.
- `Papers.arxiv_2205_01599.isRichFamily_torus_sup_eq`,
  `Papers.arxiv_2205_01599.isRichFamily_torus_sup_eq_of_torus_nonempty`,
  `Papers.arxiv_2205_01599.isRichFamily_torus_sup_eq_normed`: rich families of closed separable
  subsets preserving open-annulus difference-quotient suprema on general metric spaces, metric
  spaces with nonempty open annuli, and nontrivial real normed spaces.
- `Papers.arxiv_2205_01599.not_separableSpace_closedUnitBall_lp_real_two`,
  `Papers.arxiv_2205_01599.not_isRichFamily_torus_unconditional_closedUnitBall_lp`:
  non-separability of the closed unit ball of `lp (fun _ : ℝ ↦ ℝ) 2` and refutation of the literal
  unconditional annulus-intersection clause on bounded metric spaces.
- `Papers.arxiv_2205_01599.descendingSlope_eq_restrict_of_torus_sup_eq`,
  `Papers.arxiv_2205_01599.exists_richFamily_descendingSlope`,
  `Papers.arxiv_2205_01599.exists_proper_subset_descendingSlope_lp_real_two`: separable
  determinacy of `TauCeti.descendingSlope` by rich families on general metric spaces and concrete
  non-separable instantiation on `lp (fun _ : ℝ ↦ ℝ) 2`.

## Source correspondence

Anchored to M. Fabian, A. Ioffe, and J. P. Revalski, *A general scheme for separably reducible
properties*, `arXiv:2205.01599v1`:

- Section 4, lines 370–376 (descending slope and open metric torus `T(x, r, s)`):
  `Papers.arxiv_2205_01599.torus`,
  `Papers.arxiv_2205_01599.biUnion_torus_eq_ball_diff_singleton`,
  `Papers.arxiv_2205_01599.descendingSlope_eq_iInf_torus`.
- Section 4, Proposition 4.1 and proof (`main.tex`, lines 377–392):
  `Papers.arxiv_2205_01599.countable_rat_torusParam`,
  `Papers.arxiv_2205_01599.exists_rat_torus_seq`,
  `Papers.arxiv_2205_01599.tendsto_torus_sub_div_dist`,
  `Papers.arxiv_2205_01599.limsup_sSup_torus_sub_div_dist_le`,
  `Papers.arxiv_2205_01599.isRichFamily_torus_sup_eq`,
  `Papers.arxiv_2205_01599.isRichFamily_torus_sup_eq_of_torus_nonempty`,
  `Papers.arxiv_2205_01599.isRichFamily_torus_sup_eq_normed`.
- Section 4, Theorem 4.2 (`main.tex`, lines 396–413):
  `Papers.arxiv_2205_01599.descendingSlope_eq_restrict_of_torus_sup_eq`,
  `Papers.arxiv_2205_01599.exists_richFamily_descendingSlope`,
  `Papers.arxiv_2205_01599.exists_proper_subset_descendingSlope_lp_real_two`.

## Formalization Notes

In `arXiv:2205.01599v1`, Section 4, Proposition 4.1 (`main.tex`, lines 377–383), the literal
statement requires `Y ∩ T(x, r, s) ≠ ∅` for every `x ∈ Y` and all `0 < r < s`. That unconditional
nonemptiness clause presupposes that every open annulus `T(x, r, s)` in `X` is nonempty: on bounded
metric spaces such as the closed unit ball of `ℓ²(ℝ)`, `T(x, r, s) = ∅` whenever `r > 2`, so no
nonempty subset `Y` can intersect every `T(x, r, s)`, refuting cofinality of the literal family
(see `Papers.arxiv_2205_01599.not_isRichFamily_torus_unconditional_closedUnitBall_lp`). Replacing
`Y ∩ T(x, r, s) ≠ ∅` with the conditional clause `(T(x, r, s)).Nonempty → (Y ∩ T(x, r, s)).Nonempty`
(`Papers.arxiv_2205_01599.isRichFamily_torus_sup_eq`) holds on every metric space and suffices
unconditionally for Theorem 4.2 (`Papers.arxiv_2205_01599.exists_richFamily_descendingSlope`),
while the literal unconditional clause holds whenever every open annulus is nonempty
(`Papers.arxiv_2205_01599.isRichFamily_torus_sup_eq_of_torus_nonempty`,
`Papers.arxiv_2205_01599.isRichFamily_torus_sup_eq_normed`).
-/

namespace Papers.arxiv_2205_01599

open Filter Set
open scoped ENNReal Topology

section NumeratorHelpers

private lemma toENNReal_sub_ne_top_of_ne_bot (t : ℝ) {v : EReal} (hv : v ≠ ⊥) :
    ((t : EReal) - v).toENNReal ≠ ⊤ := by
  induction v using EReal.rec with
  | bot => exact (hv rfl).elim
  | coe c =>
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_ne_top
  | top =>
    rw [EReal.sub_top, EReal.toENNReal_bot]
    exact ENNReal.zero_ne_top

private lemma abs_toReal_toENNReal_sub_le (t₁ t₂ : ℝ) {v : EReal} (hv : v ≠ ⊥) :
    |((t₁ : EReal) - v).toENNReal.toReal - ((t₂ : EReal) - v).toENNReal.toReal| ≤ |t₁ - t₂| := by
  induction v using EReal.rec with
  | bot => exact (hv rfl).elim
  | coe c =>
    simp only [← EReal.coe_sub, EReal.real_coe_toENNReal]
    rw [ENNReal.toReal_ofReal' (r := t₁ - c), ENNReal.toReal_ofReal' (r := t₂ - c)]
    rcases le_total (t₁ - c) 0 with h₁ | h₁ <;> rcases le_total (t₂ - c) 0 with h₂ | h₂
    · simp [max_eq_right h₁, max_eq_right h₂]
    · rw [max_eq_right h₁, max_eq_left h₂, zero_sub, abs_neg, abs_of_nonneg h₂]
      exact (by linarith : t₂ - c ≤ -(t₁ - t₂)).trans (neg_le_abs _)
    · rw [max_eq_left h₁, max_eq_right h₂, sub_zero, abs_of_nonneg h₁]
      exact (by linarith : t₁ - c ≤ t₁ - t₂).trans (le_abs_self _)
    · rw [max_eq_left h₁, max_eq_left h₂]
      exact le_of_eq (congrArg abs (by ring))
  | top =>
    simp [EReal.sub_top]

private lemma coe_ennreal_sub_div_ofReal_eq_coe
    (t : ℝ) {v : EReal} (hv : v ≠ ⊥) {d : ℝ} (hd : 0 < d) :
    ((((t : EReal) - v).toENNReal / ENNReal.ofReal d : ℝ≥0∞) : EReal) =
      ((((t : EReal) - v).toENNReal.toReal / d : ℝ) : EReal) := by
  let a : ℝ := ((t : EReal) - v).toENNReal.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hfin : ((t : EReal) - v).toENNReal ≠ ⊤ := toENNReal_sub_ne_top_of_ne_bot t hv
  have hnum : ((t : EReal) - v).toENNReal = ENNReal.ofReal a := (ENNReal.ofReal_toReal hfin).symm
  change ((((t : EReal) - v).toENNReal / ENNReal.ofReal d : ℝ≥0∞) : EReal) = ((a / d : ℝ) : EReal)
  rw [hnum, ← ENNReal.ofReal_div_of_pos hd, EReal.coe_ennreal_ofReal,
    max_eq_left (div_nonneg ha hd.le)]

private lemma coe_ennreal_biSup_eq_sSup_image {α : Type*} {S : Set α} (hS : S.Nonempty)
    (ψ : α → ℝ≥0∞) :
    ((⨆ u ∈ S, ψ u : ℝ≥0∞) : EReal) = sSup ((fun u ↦ (ψ u : EReal)) '' S) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u₀, hu₀⟩ := hS
    have h0 : (0 : EReal) ≤ sSup ((fun u ↦ (ψ u : EReal)) '' S) :=
      (EReal.coe_ennreal_nonneg (ψ u₀)).trans
        (le_sSup (Set.mem_image_of_mem (fun u ↦ (ψ u : EReal)) hu₀))
    lift sSup ((fun u ↦ (ψ u : EReal)) '' S) to ℝ≥0∞ using h0 with m hm
    rw [EReal.coe_ennreal_le_coe_ennreal_iff]
    refine iSup₂_le fun u hu ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mp ?_
    rw [hm]
    exact le_sSup (Set.mem_image_of_mem (fun v ↦ (ψ v : EReal)) hu)
  · refine sSup_le ?_
    rintro _ ⟨u, hu, rfl⟩
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_biSup ψ hu)

end NumeratorHelpers

section Torus

/-- The open metric torus (open annulus) `{u : X | r < dist x u ∧ dist x u < s}` centered at `x`
with inner radius `r` and outer radius `s`. -/
@[expose] public def torus {X : Type*} [PseudoMetricSpace X] (x : X) (r s : ℝ) : Set X :=
  {u : X | r < dist x u ∧ dist x u < s}

/-- Definitional expansion of `torus`. -/
public theorem torus_def {X : Type*} [PseudoMetricSpace X] (x : X) (r s : ℝ) :
    torus x r s = {u : X | r < dist x u ∧ dist x u < s} :=
  rfl

/-- Membership characterization for the open metric torus `torus x r s`. -/
@[simp]
public theorem mem_torus_iff {X : Type*} [PseudoMetricSpace X] {x u : X} {r s : ℝ} :
    u ∈ torus x r s ↔ r < dist x u ∧ dist x u < s :=
  Iff.rfl

/-- When the outer radius `s` does not exceed the inner radius `r`, the open metric torus
`torus x r s` is empty. -/
public theorem torus_eq_empty_of_le {X : Type*} [PseudoMetricSpace X] (x : X) {r s : ℝ} (h : s ≤
    r) :
    torus x r s = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hu ↦ lt_irrefl r ((hu.1.trans hu.2).trans_le h)

/-- In a metric space, the union of the open annuli `torus x r s` over `r ∈ Set.Ioo 0 s`
is the punctured open ball `Metric.ball x s \ {x}`. -/
public theorem biUnion_torus_eq_ball_diff_singleton {X : Type*} [MetricSpace X] (x : X) (s : ℝ) :
    (⋃ r ∈ Set.Ioo (0 : ℝ) s, torus x r s) = Metric.ball x s \ {x} := by
  ext u
  simp only [Set.mem_iUnion, Set.mem_Ioo, mem_torus_iff, Metric.mem_ball, Set.mem_sdiff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, ⟨hr0, _⟩, hru, hus⟩
    refine ⟨by rwa [dist_comm], ?_⟩
    rintro rfl
    simp only [dist_self] at hru
    linarith
  · rintro ⟨hus, hux⟩
    have hpos : 0 < dist x u := dist_pos.mpr (Ne.symm hux)
    have hus' : dist x u < s := by rwa [dist_comm]
    exact ⟨dist x u / 2, ⟨half_pos hpos, (half_lt_self hpos).trans hus'⟩,
      half_lt_self hpos, hus'⟩

/-- In a nontrivial real normed space `E`, every open annulus `torus x r s` with `0 < r`
and `r < s` is nonempty. -/
public theorem torus_nonempty_of_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (x : E) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    (torus x r s).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℝ := (r + s) / (2 * ‖v‖)
  have hc_pos : 0 < c := div_pos (by linarith) (by positivity)
  refine ⟨x + c • v, ?_⟩
  have hdist : dist x (x + c • v) = (r + s) / 2 := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc_pos]
    dsimp [c]
    field_simp
  rw [mem_torus_iff, hdist]
  exact ⟨by linarith, by linarith⟩

/-- The subset of open-annulus parameter triples `p : {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2}`
whose three coordinates are rational numbers is countable. -/
public theorem countable_rat_torusParam :
    ({p : {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2} |
      ∃ q₁ q₂ q₃ : ℚ, p.1 = ((q₁ : ℝ), (q₂ : ℝ), (q₃ : ℝ))}).Countable := by
  have heq :
      {p : {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2} |
        ∃ q₁ q₂ q₃ : ℚ, p.1 = ((q₁ : ℝ), (q₂ : ℝ), (q₃ : ℝ))} =
      Subtype.val ⁻¹' Set.range (fun q : ℚ × ℚ × ℚ ↦ ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ))) := by
    ext p
    constructor
    · rintro ⟨q₁, q₂, q₃, hp⟩
      exact ⟨(q₁, q₂, q₃), hp.symm⟩
    · rintro ⟨⟨q₁, q₂, q₃⟩, hp⟩
      exact ⟨q₁, q₂, q₃, hp.symm⟩
  rw [heq]
  exact (Set.countable_range _).preimage Subtype.val_injective

/-- Given a point `x` in a pseudometric space `X`, an open-annulus parameter triple
`p : {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2}`, a point `u ∈ torus x p.1.2.1 p.1.2.2`,
and a sequence `xSeq → x`, there exists a sequence `pSeq` of rational parameter triples converging
to `p` such that eventually `u ∈ torus (xSeq n) (pSeq n).1.2.1 (pSeq n).1.2.2` and
`torus (xSeq n) (pSeq n).1.2.1 (pSeq n).1.2.2 ⊆ torus x p.1.2.1 p.1.2.2`. -/
public theorem exists_rat_torus_seq
    {X : Type*} [PseudoMetricSpace X] {x : X}
    (p : {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2})
    {u : X} (hu : u ∈ torus x p.1.2.1 p.1.2.2)
    {xSeq : ℕ → X} (hx : Tendsto xSeq atTop (𝓝 x)) :
    ∃ pSeq : ℕ → {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2},
      (∀ n, ∃ q₁ q₂ q₃ : ℚ, (pSeq n).1 = ((q₁ : ℝ), (q₂ : ℝ), (q₃ : ℝ))) ∧
      Tendsto pSeq atTop (𝓝 p) ∧
      ∀ᶠ n in atTop, u ∈ torus (xSeq n) (pSeq n).1.2.1 (pSeq n).1.2.2 ∧
        torus (xSeq n) (pSeq n).1.2.1 (pSeq n).1.2.2 ⊆ torus x p.1.2.1 p.1.2.2 := by
  classical
  let t : ℝ := p.1.1
  let r : ℝ := p.1.2.1
  let s : ℝ := p.1.2.2
  have hr : 0 < r := p.2.1
  have hrs : r < s := p.2.2
  have hd_tend : Tendsto (fun n ↦ dist (xSeq n) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hx
  have hη_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hgap_tend :
      Tendsto (fun n : ℕ ↦ r + (2 * dist (xSeq n) x + 2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 r) := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 * dist (xSeq n) x + 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (hd_tend.const_mul 2).add (hη_tend.const_mul 2)
    simpa only [add_zero] using (tendsto_const_nhds (x := r)).add h0
  have hgood_ev : ∀ᶠ n : ℕ in atTop, r + (2 * dist (xSeq n) x + 2 * (1 / ((n : ℝ) + 1))) < s :=
    hgap_tend.eventually (gt_mem_nhds hrs)
  have hex_t : ∀ n : ℕ, ∃ q₁ : ℚ,
      t - 1 / ((n : ℝ) + 1) < (q₁ : ℝ) ∧ (q₁ : ℝ) < t + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_rat_btwn (by linarith)
  choose q₁ hq₁_gt hq₁_lt using hex_t
  have hex_rs : ∀ n : ℕ, ∃ q₂ q₃ : ℚ, 0 < (q₂ : ℝ) ∧ (q₂ : ℝ) < (q₃ : ℝ) ∧
      (r + (2 * dist (xSeq n) x + 2 * (1 / ((n : ℝ) + 1))) < s →
        r + dist (xSeq n) x < (q₂ : ℝ) ∧
        (q₂ : ℝ) < r + dist (xSeq n) x + 1 / ((n : ℝ) + 1) ∧
        s - dist (xSeq n) x - 1 / ((n : ℝ) + 1) < (q₃ : ℝ) ∧
        (q₃ : ℝ) < s - dist (xSeq n) x) := fun n ↦ by
    by_cases hn : r + (2 * dist (xSeq n) x + 2 * (1 / ((n : ℝ) + 1))) < s
    · have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hd_nonneg : 0 ≤ dist (xSeq n) x := dist_nonneg
      have hlt₂ : r + dist (xSeq n) x < r + dist (xSeq n) x + 1 / ((n : ℝ) + 1) := by linarith
      have hlt₃ : s - dist (xSeq n) x - 1 / ((n : ℝ) + 1) < s - dist (xSeq n) x := by linarith
      obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn hlt₂
      obtain ⟨q₃, hq₃_gt, hq₃_lt⟩ := exists_rat_btwn hlt₃
      exact ⟨q₂, q₃, by linarith, by linarith, fun _ ↦ ⟨hq₂_gt, hq₂_lt, hq₃_gt, hq₃_lt⟩⟩
    · exact ⟨1, 2, by norm_num, by norm_num, fun h ↦ (hn h).elim⟩
  choose q₂ q₃ hq₂_pos hq₂₃_lt hq_bounds using hex_rs
  let pSeq : ℕ → {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2} :=
    fun n ↦ ⟨((q₁ n : ℝ), (q₂ n : ℝ), (q₃ n : ℝ)), hq₂_pos n, hq₂₃_lt n⟩
  have ht_tend : Tendsto (fun n ↦ (q₁ n : ℝ)) atTop (𝓝 t) := by
    have hlow : Tendsto (fun n : ℕ ↦ t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hη_tend
    have hhigh : Tendsto (fun n : ℕ ↦ t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hη_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
      (Eventually.of_forall fun n ↦ (hq₁_gt n).le)
      (Eventually.of_forall fun n ↦ (hq₁_lt n).le)
  have hr_tend : Tendsto (fun n ↦ (q₂ n : ℝ)) atTop (𝓝 r) := by
    have hlow : Tendsto (fun n : ℕ ↦ r + dist (xSeq n) x) atTop (𝓝 r) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := r)).add hd_tend
    have hhigh : Tendsto (fun n : ℕ ↦ r + dist (xSeq n) x + 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa only [add_zero] using hlow.add hη_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
      (hgood_ev.mono fun n hn ↦ (hq_bounds n hn).1.le)
      (hgood_ev.mono fun n hn ↦ (hq_bounds n hn).2.1.le)
  have hs_tend : Tendsto (fun n ↦ (q₃ n : ℝ)) atTop (𝓝 s) := by
    have hhigh : Tendsto (fun n : ℕ ↦ s - dist (xSeq n) x) atTop (𝓝 s) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := s)).sub hd_tend
    have hlow : Tendsto (fun n : ℕ ↦ s - dist (xSeq n) x - 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
      simpa only [sub_zero] using hhigh.sub hη_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
      (hgood_ev.mono fun n hn ↦ (hq_bounds n hn).2.2.1.le)
      (hgood_ev.mono fun n hn ↦ (hq_bounds n hn).2.2.2.le)
  have hp_tend : Tendsto pSeq atTop (𝓝 p) :=
    tendsto_subtype_rng.mpr (ht_tend.prodMk_nhds (hr_tend.prodMk_nhds hs_tend))
  have hdu_tend : Tendsto (fun n ↦ dist (xSeq n) u) atTop (𝓝 (dist x u)) :=
    hx.dist tendsto_const_nhds
  rw [mem_torus_iff] at hu
  have hu_r : ∀ᶠ n in atTop, (q₂ n : ℝ) < dist (xSeq n) u := by
    have hdiff := hdu_tend.sub hr_tend
    exact (hdiff.eventually (lt_mem_nhds (sub_pos.mpr hu.1))).mono fun n hn ↦ by linarith
  have hu_s : ∀ᶠ n in atTop, dist (xSeq n) u < (q₃ n : ℝ) := by
    have hdiff := hs_tend.sub hdu_tend
    exact (hdiff.eventually (lt_mem_nhds (sub_pos.mpr hu.2))).mono fun n hn ↦ by linarith
  refine ⟨pSeq, fun n ↦ ⟨q₁ n, q₂ n, q₃ n, rfl⟩, hp_tend,
    (hu_r.and (hu_s.and hgood_ev)).mono fun n ⟨hn_r, hn_s, hn_good⟩ ↦ ⟨⟨hn_r, hn_s⟩, ?_⟩⟩
  intro v hv
  rw [mem_torus_iff] at hv ⊢
  obtain ⟨hb₁, _, _, hb₄⟩ := hq_bounds n hn_good
  refine ⟨?_, ?_⟩
  · linarith [dist_triangle (xSeq n) x v]
  · have htri : dist x v ≤ dist (xSeq n) x + dist (xSeq n) v := by
      simpa only [dist_comm x (xSeq n)] using dist_triangle x (xSeq n) v
    linarith

/-- Sequential continuity of the extended-real open-annulus difference quotient
`((x', p'), u) ↦ ((((p'.1.1 : EReal) - g u).toENNReal / ENNReal.ofReal (dist x' u) : ℝ≥0∞) : EReal)`
at `z` for every `u ∈ torus z.1 z.2.1.2.1 z.2.1.2.2`, provided `g` never takes the value
`⊥`. -/
public theorem tendsto_torus_sub_div_dist
    {X : Type*} [PseudoMetricSpace X] {g : X → EReal} (hg : ∀ u, g u ≠ ⊥)
    (z : X × {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2})
    {u : X} (hu : u ∈ torus z.1 z.2.1.2.1 z.2.1.2.2)
    {zSeq : ℕ → X × {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2}}
    (hz : Tendsto zSeq atTop (𝓝 z)) :
    Tendsto (fun n ↦ ((((zSeq n).2.1.1 : EReal) - g u).toENNReal /
      ENNReal.ofReal (dist (zSeq n).1 u) : ℝ≥0∞).toEReal)
      atTop
      (𝓝 ((((z.2.1.1 : EReal) - g u).toENNReal /
        ENNReal.ofReal (dist z.1 u) : ℝ≥0∞).toEReal)) := by
  have hd_pos : 0 < dist z.1 u := z.2.2.1.trans (mem_torus_iff.mp hu).1
  have hx_tend : Tendsto (fun n ↦ (zSeq n).1) atTop (𝓝 z.1) :=
    continuous_fst.continuousAt.tendsto.comp hz
  have ht_tend : Tendsto (fun n ↦ (zSeq n).2.1.1) atTop (𝓝 z.2.1.1) :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).continuousAt.tendsto.comp hz
  have hd_tend : Tendsto (fun n ↦ dist (zSeq n).1 u) atTop (𝓝 (dist z.1 u)) :=
    hx_tend.dist tendsto_const_nhds
  have hnum_lip : LipschitzWith 1 (fun t : ℝ ↦ ((t : EReal) - g u).toENNReal.toReal) :=
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      simpa [Real.dist_eq] using abs_toReal_toENNReal_sub_le t₁ t₂ (hg u)
  have hnum_tend : Tendsto (fun n ↦ (((zSeq n).2.1.1 : EReal) - g u).toENNReal.toReal) atTop
      (𝓝 (((z.2.1.1 : EReal) - g u).toENNReal.toReal)) :=
    hnum_lip.continuous.continuousAt.tendsto.comp ht_tend
  have hquot_tend :
      Tendsto (fun n ↦ (((((zSeq n).2.1.1 : EReal) - g u).toENNReal.toReal /
        dist (zSeq n).1 u : ℝ) : EReal))
        atTop
        (𝓝 (((((z.2.1.1 : EReal) - g u).toENNReal.toReal / dist z.1 u : ℝ) : EReal))) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp (hnum_tend.div hd_tend hd_pos.ne')
  rw [coe_ennreal_sub_div_ofReal_eq_coe z.2.1.1 (hg u) hd_pos]
  refine hquot_tend.congr' ?_
  refine (hd_tend.eventually (lt_mem_nhds hd_pos)).mono fun n hn ↦ ?_
  exact (coe_ennreal_sub_div_ofReal_eq_coe (zSeq n).2.1.1 (hg u) hn).symm

/-- Sequential upper semicontinuity of the supremum over `A ∩ torus z.1 z.2.1.2.1 z.2.1.2.2`
of the extended-real open-annulus difference quotient along any sequence `zSeq → z`, provided `g`
never takes the value `⊥`. -/
public theorem limsup_sSup_torus_sub_div_dist_le
    {X : Type*} [PseudoMetricSpace X] {g : X → EReal} (hg : ∀ u, g u ≠ ⊥)
    (z : X × {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2})
    (A : Set X) (hAG : (A ∩ torus z.1 z.2.1.2.1 z.2.1.2.2).Nonempty)
    {zSeq : ℕ → X × {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2}}
    (hz : Tendsto zSeq atTop (𝓝 z)) :
    Filter.limsup (fun n ↦ sSup ((fun u ↦
      ((((zSeq n).2.1.1 : EReal) - g u).toENNReal /
        ENNReal.ofReal (dist (zSeq n).1 u)).toEReal) ''
        (A ∩ torus z.1 z.2.1.2.1 z.2.1.2.2))) atTop ≤
      sSup ((fun u ↦
        (((z.2.1.1 : EReal) - g u).toENNReal /
          ENNReal.ofReal (dist z.1 u)).toEReal) ''
        (A ∩ torus z.1 z.2.1.2.1 z.2.1.2.2)) := by
  let S : Set X := A ∩ torus z.1 z.2.1.2.1 z.2.1.2.2
  let Φ : (X × {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2}) × X → EReal :=
    fun q ↦ ((((q.1.2.1.1 : EReal) - g q.2).toENNReal /
      ENNReal.ofReal (dist q.1.1 q.2) : ℝ≥0∞) : EReal)
  change Filter.limsup (fun n ↦ sSup ((fun u ↦ Φ (zSeq n, u)) '' S)) atTop ≤
    sSup ((fun u ↦ Φ (z, u)) '' S)
  obtain ⟨u₀, hu₀S⟩ := hAG
  have h0_le : (0 : EReal) ≤ sSup ((fun u ↦ Φ (z, u)) '' S) :=
    (EReal.coe_ennreal_nonneg _).trans
      (le_sSup (Set.mem_image_of_mem (fun u ↦ Φ (z, u)) hu₀S))
  generalize hM : sSup ((fun u ↦ Φ (z, u)) '' S) = M
  rw [hM] at h0_le
  induction M using EReal.rec with
  | bot => exact (not_le_of_gt (EReal.bot_lt_coe 0) h0_le).elim
  | top => exact le_top
  | coe B =>
    have hB_nonneg : 0 ≤ B := EReal.coe_le_coe_iff.mp h0_le
    rw [← hM]
    refine limsup_sSup_le_of_eventually_le_add fun ε hε ↦ ?_
    let x : X := z.1
    let t : ℝ := z.2.1.1
    let r : ℝ := z.2.1.2.1
    let s : ℝ := z.2.1.2.2
    have hr : 0 < r := z.2.2.1
    have hrs : r < s := z.2.2.2
    have hr2 : 0 < r / 2 := half_pos hr
    have hrr : 0 < (r / 2) * r := mul_pos hr2 hr
    have hx_tend : Tendsto (fun n ↦ dist (zSeq n).1 x) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (continuous_fst.continuousAt.tendsto.comp hz)
    have ht_tend : Tendsto (fun n ↦ |(zSeq n).2.1.1 - t|) atTop (𝓝 0) := by
      have ht' : Tendsto (fun n ↦ (zSeq n).2.1.1) atTop (𝓝 t) :=
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).continuousAt.tendsto.comp
          hz
      simpa only [sub_self, abs_zero] using (ht'.sub (tendsto_const_nhds (x := t))).abs
    have herr_tend :
        Tendsto (fun n ↦ |(zSeq n).2.1.1 - t| / (r / 2) +
          (B * s) * dist (zSeq n).1 x / ((r / 2) * r)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ |(zSeq n).2.1.1 - t| / (r / 2)) atTop (𝓝 0) := by
        simpa only [zero_div] using ht_tend.div_const (r / 2)
      have h2 : Tendsto (fun n ↦ (B * s) * dist (zSeq n).1 x / ((r / 2) * r)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_div] using
          (hx_tend.const_mul (B * s)).div_const ((r / 2) * r)
      simpa only [add_zero] using h1.add h2
    refine ((hx_tend.eventually (gt_mem_nhds hr2)).and
      (herr_tend.eventually (gt_mem_nhds hε))).mono fun n ⟨hn_dist, hn_err⟩ u huS ↦ ?_
    have hu_tor : r < dist x u ∧ dist x u < s := mem_torus_iff.mp huS.2
    have hdu_pos : 0 < dist x u := hr.trans hu_tor.1
    have hdn_gt : r / 2 < dist (zSeq n).1 u := by
      have htri : dist x u ≤ dist (zSeq n).1 x + dist (zSeq n).1 u := by
        simpa only [dist_comm x (zSeq n).1] using dist_triangle x (zSeq n).1 u
      linarith
    have hdn_pos : 0 < dist (zSeq n).1 u := hr2.trans hdn_gt
    have hΦ_z : Φ (z, u) = ((((t : EReal) - g u).toENNReal.toReal / dist x u : ℝ) : EReal) :=
      coe_ennreal_sub_div_ofReal_eq_coe t (hg u) hdu_pos
    have hΦ_n : Φ (zSeq n, u) =
        (((((zSeq n).2.1.1 : EReal) - g u).toENNReal.toReal / dist (zSeq n).1 u : ℝ) : EReal) :=
      coe_ennreal_sub_div_ofReal_eq_coe (zSeq n).2.1.1 (hg u) hdn_pos
    have hu_le_B : ((t : EReal) - g u).toENNReal.toReal / dist x u ≤ B := by
      refine EReal.coe_le_coe_iff.mp ?_
      rw [← hΦ_z, ← hM]
      exact le_sSup (Set.mem_image_of_mem (fun v ↦ Φ (z, v)) huS)
    have hnum_le : ((t : EReal) - g u).toENNReal.toReal ≤ B * s := by
      have h1 : ((t : EReal) - g u).toENNReal.toReal ≤ B * dist x u :=
        (div_le_iff₀ hdu_pos).mp hu_le_B
      exact h1.trans (mul_le_mul_of_nonneg_left hu_tor.2.le hB_nonneg)
    let a_n : ℝ := (((zSeq n).2.1.1 : EReal) - g u).toENNReal.toReal
    let a : ℝ := ((t : EReal) - g u).toENNReal.toReal
    have ha_nonneg : 0 ≤ a := ENNReal.toReal_nonneg
    have hsplit : a_n / dist (zSeq n).1 u - a / dist x u =
        (a_n - a) / dist (zSeq n).1 u +
          a * (dist x u - dist (zSeq n).1 u) / (dist (zSeq n).1 u * dist x u) := by
      have hne1 : dist (zSeq n).1 u ≠ 0 := hdn_pos.ne'
      have hne2 : dist x u ≠ 0 := hdu_pos.ne'
      field_simp
      ring
    have hterm1 : (a_n - a) / dist (zSeq n).1 u ≤ |(zSeq n).2.1.1 - t| / (r / 2) := by
      have h1 : a_n - a ≤ |(zSeq n).2.1.1 - t| :=
        (le_abs_self _).trans (abs_toReal_toENNReal_sub_le (zSeq n).2.1.1 t (hg u))
      exact (div_le_div_of_nonneg_right h1 hdn_pos.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hr2 hdn_gt.le)
    have hterm2 : a * (dist x u - dist (zSeq n).1 u) / (dist (zSeq n).1 u * dist x u) ≤
        (B * s) * dist (zSeq n).1 x / ((r / 2) * r) := by
      have hd_diff : dist x u - dist (zSeq n).1 u ≤ dist (zSeq n).1 x := by
        have htri : dist x u ≤ dist (zSeq n).1 x + dist (zSeq n).1 u := by
          simpa only [dist_comm x (zSeq n).1] using dist_triangle x (zSeq n).1 u
        linarith
      have hmul_num : a * (dist x u - dist (zSeq n).1 u) ≤ (B * s) * dist (zSeq n).1 x := by
        calc
          a * (dist x u - dist (zSeq n).1 u) ≤ a * dist (zSeq n).1 x :=
            mul_le_mul_of_nonneg_left hd_diff ha_nonneg
          _ ≤ (B * s) * dist (zSeq n).1 x :=
            mul_le_mul_of_nonneg_right hnum_le dist_nonneg
      have hmul_den : (r / 2) * r ≤ dist (zSeq n).1 u * dist x u :=
        mul_le_mul hdn_gt.le hu_tor.1.le hr.le hdn_pos.le
      have hnum_nonneg : 0 ≤ (B * s) * dist (zSeq n).1 x :=
        mul_nonneg (mul_nonneg hB_nonneg (hr.trans hrs).le) dist_nonneg
      exact (div_le_div_of_nonneg_right hmul_num (mul_pos hdn_pos hdu_pos).le).trans
        (div_le_div_of_nonneg_left hnum_nonneg hrr hmul_den)
    rw [hΦ_n, hΦ_z, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

end Torus

section DescendingSlopeTorus

/-- In any metric space `X`, the descending slope `TauCeti.descendingSlope f x` of an extended-real
function `f : X → EReal` at `x` equals the nested infimum-supremum over open annuli
`torus x r s` for `0 < r < s`. -/
public theorem descendingSlope_eq_iInf_torus {X : Type*} [MetricSpace X] (f : X → EReal) (x : X) :
    TauCeti.descendingSlope f x =
      ⨅ s > (0 : ℝ), ⨆ r ∈ Set.Ioo (0 : ℝ) s,
        ⨆ u ∈ torus x r s, (f x - f u).toENNReal / edist x u := by
  have hbas : (𝓝[≠] x).HasBasis (fun s : ℝ ↦ 0 < s) (fun s ↦ Metric.ball x s ∩ {x}ᶜ) :=
    Metric.nhds_basis_ball.inf_principal {x}ᶜ
  rw [TauCeti.descendingSlope_def, hbas.limsup_eq_iInf_iSup]
  refine iInf_congr fun s ↦ iInf_congr fun _ ↦ ?_
  have hset : Metric.ball x s ∩ {x}ᶜ = ⋃ r ∈ Set.Ioo (0 : ℝ) s, torus x r s := by
    rw [← Set.sdiff_eq, biUnion_torus_eq_ball_diff_singleton]
  rw [hset]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u hu ↦ ?_
    obtain ⟨r, hr, hur⟩ := Set.mem_iUnion₂.mp hu
    exact le_iSup₂_of_le r hr
      (le_biSup (fun v ↦ (f x - f v).toENNReal / edist x v) hur)
  · exact iSup₂_le fun r hr ↦ iSup₂_le fun u hur ↦
      le_biSup (fun v ↦ (f x - f v).toENNReal / edist x v) (Set.mem_biUnion hr hur)

/-- For any metric space `X` and any extended-real function `f : X → EReal` that never takes the
value `⊥`, the closed separable subsets `Y ⊆ X` such that for every `x ∈ Y` and all `t, r, s : ℝ`
with `0 < r < s` the intersection `Y ∩ torus x r s` is nonempty whenever `torus x r s` is nonempty
and attains the same difference-quotient supremum as `torus x r s` form a rich family. -/
public theorem isRichFamily_torus_sup_eq {X : Type*} [MetricSpace X] {f : X → EReal}
    (hf : ∀ x, f x ≠ ⊥) :
    TopologicalSpace.IsRichFamily {Y : Set X | IsClosed Y ∧ TopologicalSpace.IsSeparable Y ∧
      ∀ x ∈ Y, ∀ (t r s : ℝ), 0 < r → r < s →
        ((torus x r s).Nonempty → (Y ∩ torus x r s).Nonempty) ∧
        (⨆ u ∈ torus x r s,
          ((t : EReal) - f u).toENNReal / ENNReal.ofReal (dist x u)) =
        (⨆ u ∈ Y ∩ torus x r s,
          ((t : EReal) - f u).toENNReal / ENNReal.ofReal (dist x u))} := by
  let P := {p : ℝ × ℝ × ℝ // 0 < p.2.1 ∧ p.2.1 < p.2.2}
  let G : X × P → Set X := fun z ↦ torus z.1 z.2.1.2.1 z.2.1.2.2
  let Φ : (X × P) × X → EReal := fun q ↦
    ((((q.1.2.1.1 : EReal) - f q.2).toENNReal / ENNReal.ofReal (dist q.1.1 q.2) : ℝ≥0∞) : EReal)
  have hgen := isRichFamily_sup_eq_one_of_general
    (G := G) (Φ := Φ) countable_rat_torusParam
    (fun _ p _ hu _ hx ↦ exists_rat_torus_seq p hu hx)
    (fun z _ hu _ hz ↦ tendsto_torus_sub_div_dist hf z hu hz)
    (fun z A hAG _ hz ↦ limsup_sSup_torus_sub_div_dist_le hf z A hAG hz)
  convert hgen using 1
  ext Y
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  constructor
  · intro h p
    obtain ⟨hne, hsup⟩ := h p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
    refine ⟨hne, ?_⟩
    rcases (G (x, p)).eq_empty_or_nonempty with hG_emp | hG_ne
    · simp [hG_emp]
    · have hYG_ne : (Y ∩ G (x, p)).Nonempty := hne hG_ne
      let ψ : X → ℝ≥0∞ := fun u ↦
        ((p.1.1 : EReal) - f u).toENNReal / ENNReal.ofReal (dist x u)
      have h1 := coe_ennreal_biSup_eq_sSup_image hG_ne ψ
      have h2 := coe_ennreal_biSup_eq_sSup_image hYG_ne ψ
      exact (h1.symm.trans (congrArg ((↑) : ℝ≥0∞ → EReal) hsup)).trans h2
  · intro h t r s hr hrs
    let p : P := ⟨(t, r, s), hr, hrs⟩
    obtain ⟨hne, hsup⟩ := h p
    refine ⟨hne, ?_⟩
    rcases (torus x r s).eq_empty_or_nonempty with hT_emp | hT_ne
    · simp [hT_emp]
    · have hYT_ne : (Y ∩ torus x r s).Nonempty := hne hT_ne
      let ψ : X → ℝ≥0∞ := fun u ↦
        ((t : EReal) - f u).toENNReal / ENNReal.ofReal (dist x u)
      have h1 := coe_ennreal_biSup_eq_sSup_image hT_ne ψ
      have h2 := coe_ennreal_biSup_eq_sSup_image hYT_ne ψ
      exact EReal.coe_ennreal_eq_coe_ennreal_iff.mp ((h1.trans hsup).trans h2.symm)

/-- In a metric space `X` where every open annulus `torus x r s` (`0 < r < s`) is nonempty,
for any `f : X → EReal` avoiding `⊥`, the closed separable subsets `Y ⊆ X` such that
`Y ∩ torus x r s` is nonempty and preserves the difference-quotient supremum for all `x ∈ Y`
and `0 < r < s` form a rich family. -/
public theorem isRichFamily_torus_sup_eq_of_torus_nonempty {X : Type*} [MetricSpace X]
    {f : X → EReal} (hf : ∀ x, f x ≠ ⊥)
    (htorus : ∀ (x : X) {r s : ℝ}, 0 < r → r < s → (torus x r s).Nonempty) :
    TopologicalSpace.IsRichFamily {Y : Set X | IsClosed Y ∧ TopologicalSpace.IsSeparable Y ∧
      ∀ x ∈ Y, ∀ (t r s : ℝ), 0 < r → r < s →
        (Y ∩ torus x r s).Nonempty ∧
        (⨆ u ∈ torus x r s,
          ((t : EReal) - f u).toENNReal / ENNReal.ofReal (dist x u)) =
        (⨆ u ∈ Y ∩ torus x r s,
          ((t : EReal) - f u).toENNReal / ENNReal.ofReal (dist x u))} := by
  convert isRichFamily_torus_sup_eq hf using 1
  ext Y
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦
    forall_congr' fun t ↦ forall_congr' fun r ↦ forall_congr' fun s ↦
      imp_congr_right fun hr ↦ imp_congr_right fun hrs ↦ ?_
  simp [htorus x hr hrs]

/-- In a nontrivial real normed space `E`, for any `f : E → EReal` avoiding `⊥`, the closed
separable subsets `Y ⊆ E` such that `Y ∩ torus x r s` is nonempty and preserves the
difference-quotient supremum for all `x ∈ Y` and `0 < r < s` form a rich family. -/
public theorem isRichFamily_torus_sup_eq_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {f : E → EReal} (hf : ∀ x, f x ≠ ⊥) :
    TopologicalSpace.IsRichFamily {Y : Set E | IsClosed Y ∧ TopologicalSpace.IsSeparable Y ∧
      ∀ x ∈ Y, ∀ (t r s : ℝ), 0 < r → r < s →
        (Y ∩ torus x r s).Nonempty ∧
        (⨆ u ∈ torus x r s,
          ((t : EReal) - f u).toENNReal / ENNReal.ofReal (dist x u)) =
        (⨆ u ∈ Y ∩ torus x r s,
          ((t : EReal) - f u).toENNReal / ENNReal.ofReal (dist x u))} :=
  isRichFamily_torus_sup_eq_of_torus_nonempty hf fun x _ _ hr hrs ↦
    torus_nonempty_of_normedSpace x hr hrs

/-- If `f : X → EReal` never takes the value `⊥` and at a point `x : Y` restricting every open
annulus `torus x.1 r s` (`0 < r < s`) to `Y` preserves the supremum of
`((t : EReal) - f u).toENNReal / ENNReal.ofReal (dist x.1 u)` for all `t : ℝ`, then the ambient
descending slope `TauCeti.descendingSlope f x.1` coincides with the restricted descending slope
`TauCeti.descendingSlope (Y.domRestrict f) x`. -/
public theorem descendingSlope_eq_restrict_of_torus_sup_eq
    {X : Type*} [MetricSpace X] {Y : Set X} {f : X → EReal} (hf : ∀ u, f u ≠ ⊥) (x : Y)
    (hsup : ∀ (t r s : ℝ), 0 < r → r < s →
      (⨆ u ∈ torus x.1 r s,
        ((t : EReal) - f u).toENNReal / ENNReal.ofReal (dist x.1 u)) =
      (⨆ u ∈ Y ∩ torus x.1 r s,
        ((t : EReal) - f u).toENNReal / ENNReal.ofReal (dist x.1 u))) :
    TauCeti.descendingSlope f x.1 = TauCeti.descendingSlope (Y.domRestrict f) x := by
  rw [descendingSlope_eq_iInf_torus, descendingSlope_eq_iInf_torus]
  refine iInf_congr fun s ↦ iInf_congr fun _ ↦ iSup_congr fun r ↦ iSup_congr fun hr_mem ↦ ?_
  obtain ⟨hr, hrs⟩ := hr_mem
  have hsub_eq :
      (⨆ u ∈ torus x r s,
          (Y.domRestrict f x - Y.domRestrict f u).toENNReal / edist x u) =
        ⨆ u ∈ Y ∩ torus x.1 r s,
          (f x.1 - f u).toENNReal / ENNReal.ofReal (dist x.1 u) := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun u hu ↦ ?_
      have hu' : u.1 ∈ Y ∩ torus x.1 r s := ⟨u.2, hu⟩
      have hval : (Y.domRestrict f x - Y.domRestrict f u).toENNReal / edist x u =
          (f x.1 - f u.1).toENNReal / ENNReal.ofReal (dist x.1 u.1) := by
        simp [Set.domRestrict_apply, edist_dist, Subtype.dist_eq]
      rw [hval]
      exact le_biSup (fun v ↦ (f x.1 - f v).toENNReal / ENNReal.ofReal (dist x.1 v)) hu'
    · refine iSup₂_le fun u ⟨huY, huT⟩ ↦ ?_
      let u' : Y := ⟨u, huY⟩
      have hu'_mem : u' ∈ torus x r s := huT
      have hval : (f x.1 - f u).toENNReal / ENNReal.ofReal (dist x.1 u) =
          (Y.domRestrict f x - Y.domRestrict f u').toENNReal / edist x u' := by
        simp [u', Set.domRestrict_apply, edist_dist, Subtype.dist_eq]
      rw [hval]
      exact le_biSup
        (fun v : Y ↦ (Y.domRestrict f x - Y.domRestrict f v).toENNReal / edist x v) hu'_mem
  have hamb_eq :
      (⨆ u ∈ torus x.1 r s, (f x.1 - f u).toENNReal / edist x.1 u) =
        ⨆ u ∈ torus x.1 r s,
          (f x.1 - f u).toENNReal / ENNReal.ofReal (dist x.1 u) :=
    iSup_congr fun u ↦ iSup_congr fun _ ↦ by rw [edist_dist]
  rw [hamb_eq, hsub_eq]
  induction hx : f x.1 using EReal.rec with
  | bot => exact (hf x.1 hx).elim
  | coe t => exact hsup t r s hr hrs
  | top =>
    refine le_antisymm ?_ (biSup_mono Set.inter_subset_right)
    by_cases hex : ∃ u₀ ∈ torus x.1 r s, f u₀ ≠ ⊤
    · obtain ⟨u₀, hu₀_tor, hu₀_top⟩ := hex
      lift f u₀ to ℝ using ⟨hu₀_top, hf u₀⟩ with c hc
      have hpos : 0 < (((c + 1 : ℝ) : EReal) - f u₀).toENNReal / ENNReal.ofReal (dist x.1 u₀) := by
        rw [← hc, ← EReal.coe_sub, EReal.real_coe_toENNReal]
        have h1 : c + 1 - c = 1 := by ring
        rw [h1, ENNReal.ofReal_one]
        exact ENNReal.div_pos one_ne_zero ENNReal.ofReal_ne_top
      have hpos_sup :
          0 < ⨆ u ∈ Y ∩ torus x.1 r s,
            (((c + 1 : ℝ) : EReal) - f u).toENNReal / ENNReal.ofReal (dist x.1 u) := by
        rw [← hsup (c + 1) r s hr hrs]
        exact hpos.trans_le
          (le_biSup (fun u ↦ (((c + 1 : ℝ) : EReal) - f u).toENNReal /
            ENNReal.ofReal (dist x.1 u)) hu₀_tor)
      have hex_v : ∃ v ∈ Y ∩ torus x.1 r s,
          0 < (((c + 1 : ℝ) : EReal) - f v).toENNReal / ENNReal.ofReal (dist x.1 v) := by
        by_contra! hall
        exact hpos_sup.not_ge (iSup₂_le fun v hv ↦ hall v hv)
      obtain ⟨v, hv_mem, hv_pos⟩ := hex_v
      have hv_ne_top : f v ≠ ⊤ := by
        intro hv_top
        rw [hv_top, EReal.sub_top, EReal.toENNReal_bot, ENNReal.zero_div] at hv_pos
        exact lt_irrefl 0 hv_pos
      have hv_top_eq : ((⊤ : EReal) - f v).toENNReal / ENNReal.ofReal (dist x.1 v) = ⊤ := by
        rw [EReal.top_sub hv_ne_top, EReal.toENNReal_top,
          ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
      have hrhs_top :
          (⨆ u ∈ Y ∩ torus x.1 r s,
            ((⊤ : EReal) - f u).toENNReal / ENNReal.ofReal (dist x.1 u)) = ⊤ :=
        top_unique <| hv_top_eq ▸
          le_biSup (fun u ↦ ((⊤ : EReal) - f u).toENNReal / ENNReal.ofReal (dist x.1 u)) hv_mem
      rw [hrhs_top]
      exact le_top
    · push Not at hex
      refine iSup₂_le fun u hu ↦ ?_
      rw [hex u hu, EReal.sub_top, EReal.toENNReal_bot, ENNReal.zero_div]
      exact zero_le

/-- Separable reducibility of the descending slope: for any metric space `X` and any extended-real
function `f : X → EReal` avoiding `⊥`, there exists a rich family `ℛ` of closed separable subsets
of `X` such that for every `Y ∈ ℛ` and every `x : Y` one has
`TauCeti.descendingSlope f x.1 = TauCeti.descendingSlope (Y.domRestrict f) x`. -/
public theorem exists_richFamily_descendingSlope {X : Type*} [MetricSpace X] {f : X → EReal}
    (hf : ∀ x, f x ≠ ⊥) :
    ∃ ℛ : Set (Set X), TopologicalSpace.IsRichFamily ℛ ∧
      ∀ Y ∈ ℛ, ∀ x : Y,
        TauCeti.descendingSlope f x.1 = TauCeti.descendingSlope (Y.domRestrict f) x := by
  refine ⟨_, isRichFamily_torus_sup_eq hf, fun Y hY x ↦ ?_⟩
  exact descendingSlope_eq_restrict_of_torus_sup_eq hf x fun t r s hr hrs ↦
    (hY.2.2 x.1 x.2 t r s hr hrs).2

end DescendingSlopeTorus

section NonSeparableCounterexampleAndWitness

/-- The closed unit ball of the non-separable Hilbert space `lp (fun _ : ℝ ↦ ℝ) 2` is not a
separable topological space. -/
public theorem not_separableSpace_closedUnitBall_lp_real_two :
    ¬ TopologicalSpace.SeparableSpace (Metric.closedBall (0 : lp (fun _ : ℝ ↦ ℝ) 2) 1) := by
  intro hsep
  let E : Type := lp (fun _ : ℝ ↦ ℝ) 2
  let B : Set E := Metric.closedBall (0 : E) 1
  have hB_sep : TopologicalSpace.IsSeparable B :=
    TopologicalSpace.isSeparable_iff_separableSpace.mpr hsep
  have huniv :
      (Set.univ : Set E) = ⋃ n : ℕ, (fun x : E ↦ ((n : ℝ) + 1) • x) '' B := by
    refine (Set.eq_univ_of_forall fun y ↦ ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let x : E := (((n : ℝ) + 1)⁻¹ : ℝ) • y
    have hxB : x ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_one]
      linarith
    exact Set.mem_iUnion.mpr ⟨n, x, hxB, smul_inv_smul₀ hpos.ne' y⟩
  have huniv_sep : TopologicalSpace.IsSeparable (Set.univ : Set E) := by
    rw [huniv]
    exact TopologicalSpace.IsSeparable.iUnion fun n ↦
      hB_sep.image (continuous_const_smul ((n : ℝ) + 1))
  exact not_separableSpace_lp_real_two (TopologicalSpace.isSeparable_univ_iff.mp huniv_sep)

/-- On the closed unit ball `X` of `lp (fun _ : ℝ ↦ ℝ) 2`, the continuous proper function
`f x = (‖x.1‖ : EReal)` avoids `⊥` and is finite everywhere, yet the family of closed separable
subsets `Y ⊆ X` satisfying unconditional annulus nonemptiness `(Y ∩ torus x r s).Nonempty`
for all `x ∈ Y` and `0 < r < s` is not a rich family because `torus x 3 4 = ∅`. -/
public theorem not_isRichFamily_torus_unconditional_closedUnitBall_lp :
    let X := Metric.closedBall (0 : lp (fun _ : ℝ ↦ ℝ) 2) 1
    let f : X → EReal := fun x ↦ (‖x.1‖ : EReal)
    (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧
      ¬ TopologicalSpace.IsRichFamily {Y : Set X |
        IsClosed Y ∧ TopologicalSpace.IsSeparable Y ∧
        ∀ x ∈ Y, ∀ (t r s : ℝ), 0 < r → r < s →
          (Y ∩ torus x r s).Nonempty ∧
          (⨆ u ∈ torus x r s,
            ((t : EReal) - f u).toENNReal / ENNReal.ofReal (dist x u)) =
          (⨆ u ∈ Y ∩ torus x r s,
            ((t : EReal) - f u).toENNReal / ENNReal.ofReal (dist x u))} := by
  let X := Metric.closedBall (0 : lp (fun _ : ℝ ↦ ℝ) 2) 1
  let x₀ : X := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  refine ⟨fun x ↦ EReal.coe_ne_bot _, ⟨x₀, EReal.coe_ne_top _⟩, fun hrich ↦ ?_⟩
  obtain ⟨Y, hY_mem, hx₀_sub⟩ := hrich.exists_superset (Set.finite_singleton x₀).isSeparable
  have hx₀Y : x₀ ∈ Y := hx₀_sub (Set.mem_singleton x₀)
  obtain ⟨⟨u, _, hu_tor⟩, _⟩ := hY_mem.2.2 x₀ hx₀Y 0 3 4 (by norm_num) (by norm_num)
  have hgt : (3 : ℝ) < dist x₀ u := (mem_torus_iff.mp hu_tor).1
  have hle : dist x₀ u ≤ 1 := by
    have hu_ball : dist u.1 0 ≤ 1 := Metric.mem_closedBall.mp u.2
    simpa [x₀, Subtype.dist_eq, dist_comm] using hu_ball
  linarith

/-- Concrete infinite-dimensional non-separable witness on `E := lp (fun _ : ℝ ↦ ℝ) 2`: for the
proper extended-real function `f x = if ‖x‖ ≤ 1 then (‖x‖ : EReal) else ⊤`, there exists a proper
closed separable subset `Y ≠ Set.univ` containing `0` (where `f 0 = 0` and
`TauCeti.descendingSlope f 0 = 0`), `lp.single 2 0 1` (where `f = 1` and
`TauCeti.descendingSlope f = 1`), and `(2 : ℝ) • lp.single 2 0 1` (where `f = ⊤`), on which
`TauCeti.descendingSlope (Y.domRestrict f)` agrees with `TauCeti.descendingSlope f` everywhere. -/
public theorem exists_proper_subset_descendingSlope_lp_real_two :
    let E : Type := lp (fun _ : ℝ ↦ ℝ) 2
    let f : E → EReal := fun x ↦ if ‖x‖ ≤ 1 then (‖x‖ : EReal) else ⊤
    let e₀ : E := lp.single 2 (0 : ℝ) (1 : ℝ)
    ∃ Y : Set E, IsClosed Y ∧ TopologicalSpace.IsSeparable Y ∧ Y ≠ Set.univ ∧
      (0 : E) ∈ Y ∧ e₀ ∈ Y ∧ (2 : ℝ) • e₀ ∈ Y ∧
      f 0 = 0 ∧ TauCeti.descendingSlope f 0 = 0 ∧
      f e₀ = 1 ∧ TauCeti.descendingSlope f e₀ = 1 ∧
      f ((2 : ℝ) • e₀) = ⊤ ∧
      ∀ x : Y,
        TauCeti.descendingSlope f x.1 = TauCeti.descendingSlope (Y.domRestrict f) x := by
  let E : Type := lp (fun _ : ℝ ↦ ℝ) 2
  let f : E → EReal := fun x ↦ if ‖x‖ ≤ 1 then (‖x‖ : EReal) else ⊤
  let e₀ : E := lp.single 2 (0 : ℝ) (1 : ℝ)
  have hf : ∀ x : E, f x ≠ ⊥ := fun x ↦ by
    by_cases h : ‖x‖ ≤ 1 <;> simp [f, h]
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single (E := fun _ : ℝ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) (0 : ℝ) (1 : ℝ),
      norm_one]
  obtain ⟨ℛ, hrich, hslope⟩ := exists_richFamily_descendingSlope hf
  let S₀ : Set E := {0, e₀, (2 : ℝ) • e₀}
  have hS₀_sep : TopologicalSpace.IsSeparable S₀ :=
    (((Set.finite_singleton ((2 : ℝ) • e₀)).insert e₀).insert 0).isSeparable
  obtain ⟨Y, hY_mem, hS₀_sub⟩ := hrich.exists_superset hS₀_sep
  have hf0 : f 0 = 0 := by simp [f]
  have hmin0 : IsLocalMin f 0 := Eventually.of_forall fun y ↦ by
    rw [hf0]
    by_cases hy : ‖y‖ ≤ 1
    · simp only [f, hy, ↓reduceIte]
      exact EReal.coe_nonneg.mpr (norm_nonneg y)
    · simp [f, hy]
  have hslope0 : TauCeti.descendingSlope f 0 = 0 := hmin0.descendingSlope_eq_zero
  have hfe₀ : f e₀ = 1 := by simp [f, he₀_norm]
  have hslope_e₀ : TauCeti.descendingSlope f e₀ = 1 := by
    refine le_antisymm ?_ ?_
    · refine TauCeti.descendingSlope_le_of_eventually_le (Eventually.of_forall fun y ↦ ?_)
      rw [one_mul, hfe₀]
      by_cases hy : ‖y‖ ≤ 1
      · simp only [f, hy, ↓reduceIte]
        rw [show (1 : EReal) = ((1 : ℝ) : EReal) by rfl, ← EReal.coe_sub,
          EReal.real_coe_toENNReal, edist_dist, dist_eq_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have htri := norm_sub_norm_le e₀ y
        rwa [he₀_norm] at htri
      · simp [f, hy, EReal.sub_top]
    · let ray : ℝ → E := fun t ↦ (1 - t) • e₀
      have hray_cont : Continuous ray := (continuous_const.sub continuous_id).smul continuous_const
      have hray_tend : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝[≠] e₀) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ray ?_ ?_
        · simpa only [ray, sub_zero, one_smul] using
            (hray_cont.tendsto 0).mono_left nhdsWithin_le_nhds
        · refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) h_mem ↦ ?_
          have h_eq : ray t = e₀ := Set.mem_singleton_iff.mp h_mem
          have hnorm_diff : ‖e₀ - ray t‖ = 0 := by rw [h_eq, sub_self, norm_zero]
          have hcalc : ‖e₀ - ray t‖ = t := by
            have hsub : e₀ - ray t = t • e₀ := by
              dsimp [ray]
              rw [sub_smul, one_smul, sub_sub_cancel]
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht, he₀_norm, mul_one]
          linarith
      refine TauCeti.le_descendingSlope_of_tendsto hray_tend
        (f := fun _ : ℝ ↦ (1 : ℝ≥0∞)) tendsto_const_nhds ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have ht_pos : 0 < t := ht.1
      have ht_lt1 : t < 1 := ht.2
      have hray_norm : ‖ray t‖ = 1 - t := by
        dsimp [ray]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), he₀_norm, mul_one]
      have hray_le : ‖ray t‖ ≤ 1 := by linarith
      have hsub_e₀ : ‖e₀ - ray t‖ = t := by
        have hsub : e₀ - ray t = t • e₀ := by
          dsimp [ray]
          rw [sub_smul, one_smul, sub_sub_cancel]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one]
      have hf_ray : f (ray t) = ((1 - t : ℝ) : EReal) := by
        simp only [f, hray_le, ↓reduceIte]
        rw [hray_norm]
      rw [hfe₀, hf_ray,
        show (1 : EReal) = ((1 : ℝ) : EReal) by rfl, ← EReal.coe_sub, EReal.real_coe_toENNReal,
        show (1 : ℝ) - (1 - t) = t by ring, edist_dist, dist_eq_norm, hsub_e₀,
        ENNReal.div_self (ENNReal.ofReal_pos.mpr ht_pos).ne' ENNReal.ofReal_ne_top]
  have hf2 : f ((2 : ℝ) • e₀) = ⊤ := by
    have hnorm2 : ‖(2 : ℝ) • e₀‖ = 2 := by
      rw [norm_smul, Real.norm_eq_abs, he₀_norm]
      norm_num
    have hnot : ¬ ‖(2 : ℝ) • e₀‖ ≤ 1 := by linarith
    simp [f, hnot]
  exact ⟨Y, hrich.isClosed hY_mem, hrich.isSeparable hY_mem,
    ne_univ_of_mem_isRichFamily_lp_real_two hrich hY_mem,
    hS₀_sub (Set.mem_insert 0 _),
    hS₀_sub (Set.mem_insert_of_mem 0 (Set.mem_insert e₀ _)),
    hS₀_sub (Set.mem_insert_of_mem 0 (Set.mem_insert_of_mem e₀ (Set.mem_singleton _))),
    hf0, hslope0, hfe₀, hslope_e₀, hf2, hslope Y hY_mem⟩

end NonSeparableCounterexampleAndWitness

end Papers.arxiv_2205_01599

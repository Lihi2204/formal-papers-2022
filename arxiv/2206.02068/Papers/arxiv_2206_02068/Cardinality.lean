module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck and Carl Wagner,
   "A Further Look at the Bayes Blind Spot", arXiv:2206.02068 (v1),
   https://arxiv.org/abs/2206.02068. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2206_02068.JeffreyConditioning

import Mathlib.Analysis.Real.Cardinality

/-!
# Cardinality of the Bayes Blind Spot (`arXiv:2206.02068v1`, Section 3)

This module formalizes Section 3 ("The cardinality of $BS(p)$") of Mark Shattuck and Carl Wagner,
*A Further Look at the Bayes Blind Spot* (`arXiv:2206.02068v1`, lines 106–120).

For any countable state space `X` (covering both finite spaces with `|X| ≥ 2` and countably
infinite spaces, polymorphically across universes) and any countable family `P` of strictly
positive probability distributions on `X`:

1. We construct by strong recursion along an injection `X → ℕ` a strictly positive probability
   distribution `q ∈ simplexBlindSpotFamily P`, establishing nonemptiness of the joint Bayes blind
   spot (`exists_pos_mem_simplexBlindSpotFamily`, `nonempty_simplexBlindSpotFamily`).
2. Using a two-coordinate perturbation `q_δ` on distinct states `x₁ ≠ x₂` across all parameters `δ`
   in an open interval `(0, ε)` outside a countable exceptional set, together with the upper bound
   `#(l1ProbSimplex X) ≤ 𝔠 ^ ℵ₀ = 𝔠`, we prove that the joint Bayes blind spot has continuum
   cardinality `𝔠` across all three canonical representations (`l1ProbSimplex X`, `PMF X`, and
   `Measure X`), as well as the ambient spaces of probability distributions themselves.
3. We instantiate the hypotheses on concrete finite (`X = Fin 2`) and countably infinite (`X = ℕ`,
   with an infinite family of distinct geometric priors) benchmarks.

## Main declarations

- **Strictly positive blind-spot witnesses and nonemptiness**:
  - `exists_pos_mem_simplexBlindSpotFamily`,
    `exists_pos_mem_simplexBlindSpot`,
    `nonempty_simplexBlindSpotFamily`,
    `nonempty_simplexBlindSpot`,
    `nonempty_pmfBlindSpotFamily`,
    `nonempty_pmfBlindSpot`,
    `nonempty_bayesBlindSpotFamily`,
    `nonempty_bayesBlindSpot`.
- **Cardinality of the probability simplex, `PMF X`, and discrete probability measures**:
  - `mk_l1ProbSimplex_eq_continuum`,
    `mk_pmf_eq_continuum`,
    `mk_probabilityMeasure_eq_continuum`.
- **Continuum cardinality of the Bayes blind spot**:
  - `mk_simplexBlindSpotFamily_eq_continuum`,
    `mk_simplexBlindSpot_eq_continuum`,
    `mk_pmfBlindSpotFamily_eq_continuum`,
    `mk_pmfBlindSpot_eq_continuum`,
    `mk_bayesBlindSpotFamily_eq_continuum`,
    `mk_bayesBlindSpot_eq_continuum`.
- **Finite and countably infinite benchmarks**:
  - `mk_simplexBlindSpot_uniformFinTwoSimplex`,
    `mk_bayesBlindSpot_uniformFinTwoSimplex`,
    `geometricNatSimplex`, `geometricNatSimplex_def`,
    `geometricNatSimplex_apply`, `geometricNatSimplex_pos`,
    `infinite_range_geometricNatSimplex`,
    `mk_simplexBlindSpotFamily_range_geometricNatSimplex`,
    `mk_bayesBlindSpotFamily_range_geometricNatSimplex`.

## Source correspondence

- **Joint Bayes blind spot nonemptiness and strictly positive construction** (`main.tex`,
  line 115, first paragraph of the proof of Theorem 3.1):
  `exists_pos_mem_simplexBlindSpotFamily`, `nonempty_simplexBlindSpotFamily`,
  `nonempty_pmfBlindSpotFamily`, `nonempty_bayesBlindSpotFamily`.
- **Ambient space cardinality bound $|S| = \mathfrak{c}$** (`main.tex`, line 118):
  `mk_l1ProbSimplex_eq_continuum`, `mk_pmf_eq_continuum`,
  `mk_probabilityMeasure_eq_continuum`.
- **Theorem 3.1** (, `main.tex`, lines 110–119):
  `mk_simplexBlindSpotFamily_eq_continuum`, `mk_simplexBlindSpot_eq_continuum`,
  `mk_pmfBlindSpotFamily_eq_continuum`, `mk_pmfBlindSpot_eq_continuum`,
  `mk_bayesBlindSpotFamily_eq_continuum`, `mk_bayesBlindSpot_eq_continuum`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Cardinal ENNReal

namespace Papers.arxiv_2206_02068

open ProbabilityTheory

/-! ### 1. Cardinality Helpers on Real Open Intervals -/

section IntervalHelpers

private lemma mk_Ioo_sdiff_countable {a b : ℝ} (hab : a < b) {B : Set ℝ} (hB : B.Countable) :
    #(Set.Ioo a b \ B : Set ℝ) = 𝔠 := by
  have hIoo : #(Set.Ioo a b) = 𝔠 := Cardinal.mk_Ioo_real hab
  have hlt : #B < #(Set.Ioo a b) := by
    rw [hIoo]
    exact hB.le_aleph0.trans_lt Cardinal.aleph0_lt_continuum
  have hinf : (Set.Ioo a b).Infinite := by
    rw [← Set.infinite_coe_iff, ← Cardinal.aleph0_le_mk_iff, hIoo]
    exact Cardinal.aleph0_le_continuum
  rw [Cardinal.mk_sdiff_eq_left hinf hlt, hIoo]

private lemma nonempty_Ioo_sdiff_countable {a b : ℝ} (hab : a < b) {B : Set ℝ}
    (hB : B.Countable) : (Set.Ioo a b \ B).Nonempty := by
  refine Cardinal.sdiff_nonempty_of_mk_lt_mk ?_
  rw [Cardinal.mk_Ioo_real hab]
  exact hB.le_aleph0.trans_lt Cardinal.aleph0_lt_continuum

end IntervalHelpers

/-! ### 2. Strictly Positive Member Existence and Nonemptiness -/

section ExistenceAndNonemptiness

/-- For any countable family `P` of strictly positive probability distributions on a nonempty
countable type `X`, there exists a probability distribution `q ∈ simplexBlindSpotFamily P` whose
coordinates are all strictly positive. -/
theorem exists_pos_mem_simplexBlindSpotFamily {X : Type*} [Countable X] [Nonempty X]
    {P : Set (l1ProbSimplex X)} (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    ∃ q ∈ simplexBlindSpotFamily P, ∀ x : X, 0 < (q : lp (fun _ : X ↦ ℝ) 1) x := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat X
  have : Countable P := hPct.to_subtype
  let badSet (n : ℕ) (prev : (k : ℕ) → k < n → ℝ) : Set ℝ :=
    Set.range fun i : P × X × {y : X // e y < n} ↦
      (prev (e i.2.2.1) i.2.2.2 / (i.1.1 : lp (fun _ : X ↦ ℝ) 1) i.2.2.1) *
        (i.1.1 : lp (fun _ : X ↦ ℝ) 1) i.2.1
  have hbad_ct (n : ℕ) (prev : (k : ℕ) → k < n → ℝ) : (badSet n prev).Countable :=
    Set.countable_range _
  have hstep_ne (n : ℕ) (prev : (k : ℕ) → k < n → ℝ) :
      (Set.Ioo (0 : ℝ) ((1 / 2 : ℝ) ^ (n + 1)) \ badSet n prev).Nonempty :=
    nonempty_Ioo_sdiff_countable (pow_pos (by norm_num) (n + 1)) (hbad_ct n prev)
  let step (n : ℕ) (prev : (k : ℕ) → k < n → ℝ) : ℝ := (hstep_ne n prev).some
  let g : ℕ → ℝ := WellFounded.fix Nat.lt_wfRel.wf step
  have hg_spec (n : ℕ) :
      g n ∈ Set.Ioo (0 : ℝ) ((1 / 2 : ℝ) ^ (n + 1)) \ badSet n (fun k _ ↦ g k) := by
    change WellFounded.fix Nat.lt_wfRel.wf step n ∈ _
    rw [WellFounded.fix_eq Nat.lt_wfRel.wf step n]
    exact (hstep_ne n (fun k _ ↦ g k)).some_mem
  have hg_pos (n : ℕ) : 0 < g n := (hg_spec n).1.1
  have hg_le (n : ℕ) : g n ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    have hlt := (hg_spec n).1.2
    linarith [pow_succ' (1 / 2 : ℝ) n]
  have hg_sum : Summable g :=
    (summable_geometric_two.mul_left (1 / 2 : ℝ)).of_nonneg_of_le
      (fun n ↦ (hg_pos n).le) hg_le
  have hf_sum : Summable (fun x : X ↦ g (e x)) := hg_sum.comp_injective he
  let m : ℝ := ∑' x : X, g (e x)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hm_pos : 0 < m :=
    (hg_pos (e x₀)).trans_le (hf_sum.le_tsum x₀ fun x _ ↦ (hg_pos (e x)).le)
  let q : l1ProbSimplex X :=
    l1ProbSimplex.mkOfHasSum (fun x ↦ g (e x) / m)
      (fun x ↦ div_nonneg (hg_pos (e x)).le hm_pos.le)
      (by
        have h1 : HasSum (fun x ↦ g (e x) / m) (m / m) := by
          simpa only [div_eq_mul_inv] using hf_sum.hasSum.mul_right m⁻¹
        rwa [div_self hm_pos.ne'] at h1)
  refine ⟨q, ?_, fun x ↦ ?_⟩
  · rw [mem_simplexBlindSpotFamily_iff_injective hpos]
    intro p hpP x₁ x₂ hEq
    simp only [q, l1ProbSimplex.mkOfHasSum_apply] at hEq
    have hEq' :
        g (e x₁) / (p : lp (fun _ : X ↦ ℝ) 1) x₁ =
          g (e x₂) / (p : lp (fun _ : X ↦ ℝ) 1) x₂ := by
      have hm := congrArg (· * m) hEq
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hm_pos.ne',
        div_mul_eq_mul_div, div_mul_cancel₀ _ hm_pos.ne'] at hm
    by_contra hne
    rcases lt_trichotomy (e x₁) (e x₂) with hlt | heq_nat | hgt
    · have hp₂ : 0 < (p : lp (fun _ : X ↦ ℝ) 1) x₂ := hpos p hpP x₂
      have hbad_mem : g (e x₂) ∈ badSet (e x₂) (fun k _ ↦ g k) := by
        refine ⟨⟨⟨p, hpP⟩, x₂, ⟨x₁, hlt⟩⟩, ?_⟩
        dsimp only
        rw [hEq', div_mul_cancel₀ _ hp₂.ne']
      exact (hg_spec (e x₂)).2 hbad_mem
    · exact hne (he heq_nat)
    · have hp₁ : 0 < (p : lp (fun _ : X ↦ ℝ) 1) x₁ := hpos p hpP x₁
      have hbad_mem : g (e x₁) ∈ badSet (e x₁) (fun k _ ↦ g k) := by
        refine ⟨⟨⟨p, hpP⟩, x₁, ⟨x₂, hgt⟩⟩, ?_⟩
        dsimp only
        rw [← hEq', div_mul_cancel₀ _ hp₁.ne']
      exact (hg_spec (e x₁)).2 hbad_mem
  · rw [l1ProbSimplex.mkOfHasSum_apply]
    exact div_pos (hg_pos (e x)) hm_pos

/-- For any strictly positive prior `p` on a nonempty countable type `X`, there exists a strictly
positive probability distribution `q ∈ simplexBlindSpot p`. -/
theorem exists_pos_mem_simplexBlindSpot {X : Type*} [Countable X] [Nonempty X]
    {p : l1ProbSimplex X} (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    ∃ q ∈ simplexBlindSpot p, ∀ x : X, 0 < (q : lp (fun _ : X ↦ ℝ) 1) x := by
  rw [← simplexBlindSpotFamily_singleton]
  exact exists_pos_mem_simplexBlindSpotFamily (Set.countable_singleton p)
    (fun r hr ↦ (Set.mem_singleton_iff.mp hr) ▸ hp)

/-- For any countable family `P` of strictly positive probability distributions on a nonempty
countable type `X`, the joint Bayes blind spot `simplexBlindSpotFamily P` is nonempty. -/
theorem nonempty_simplexBlindSpotFamily {X : Type*} [Countable X] [Nonempty X]
    {P : Set (l1ProbSimplex X)} (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    (simplexBlindSpotFamily P).Nonempty := by
  obtain ⟨q, hq, _⟩ := exists_pos_mem_simplexBlindSpotFamily hPct hpos
  exact ⟨q, hq⟩

/-- For any strictly positive prior `p` on a nonempty countable type `X`, `simplexBlindSpot p` is
nonempty. -/
theorem nonempty_simplexBlindSpot {X : Type*} [Countable X] [Nonempty X] {p : l1ProbSimplex X}
    (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    (simplexBlindSpot p).Nonempty := by
  obtain ⟨q, hq, _⟩ := exists_pos_mem_simplexBlindSpot hp
  exact ⟨q, hq⟩

end ExistenceAndNonemptiness

/-! ### 3. Continuum Cardinality of the Joint Bayes Blind Spot and Ambient Spaces -/

section ContinuumCardinality

universe u

private lemma mk_l1ProbSimplex_le_continuum {X : Type u} [Countable X] :
    #(l1ProbSimplex X) ≤ 𝔠 := by
  let toSeq : l1ProbSimplex X → X → ULift.{u} ℝ :=
    fun s x ↦ ULift.up ((s : lp (fun _ : X ↦ ℝ) 1) x)
  have h_inj : Function.Injective toSeq := fun s t hst ↦
    l1ProbSimplex.ext fun x ↦ ULift.up.inj (congrFun hst x)
  calc
    #(l1ProbSimplex X) ≤ #(X → ULift.{u} ℝ) := Cardinal.mk_le_of_injective h_inj
    _ = #(ULift.{u} ℝ) ^ #X := (Cardinal.power_def (ULift.{u} ℝ) X).symm
    _ = 𝔠 ^ #X := by rw [Cardinal.mk_uLift, Cardinal.mk_real, Cardinal.lift_continuum]
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_left Cardinal.continuum_ne_zero Cardinal.mk_le_aleph0
    _ = 𝔠 := Cardinal.continuum_power_aleph0

/-- For any countable family `P` of strictly positive probability distributions on a countable type
`X` with at least two elements, the joint Bayes blind spot `simplexBlindSpotFamily P` has
cardinality equal to the continuum `𝔠`. -/
theorem mk_simplexBlindSpotFamily_eq_continuum {X : Type u} [Countable X] [Nontrivial X]
    {P : Set (l1ProbSimplex X)} (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    Cardinal.mk (simplexBlindSpotFamily P) = Cardinal.continuum := by
  classical
  refine le_antisymm
    ((Cardinal.mk_set_le (simplexBlindSpotFamily P)).trans mk_l1ProbSimplex_le_continuum) ?_
  obtain ⟨x₁, x₂, hx₁₂⟩ := exists_pair_ne X
  obtain ⟨q, hqBS, hq_pos⟩ := exists_pos_mem_simplexBlindSpotFamily hPct hpos
  let qVal : X → ℝ := fun x ↦ (q : lp (fun _ : X ↦ ℝ) 1) x
  have hq₁₂_le : qVal x₁ + qVal x₂ ≤ 1 := by
    have hpair :
        (∑ x ∈ ({x₁, x₂} : Finset X), qVal x) ≤ ∑' x : X, qVal x :=
      (l1ProbSimplex.summable q).sum_le_tsum ({x₁, x₂} : Finset X)
        fun x _ ↦ l1ProbSimplex.apply_nonneg q x
    rwa [Finset.sum_pair hx₁₂, l1ProbSimplex.tsum_eq_one q] at hpair
  let ε : ℝ := min (1 - qVal x₁) (qVal x₂)
  have hε_pos : 0 < ε := lt_min (by linarith [hq_pos x₂]) (hq_pos x₂)
  have : Countable P := hPct.to_subtype
  let bad₁ : Set ℝ :=
    Set.range fun p : P ↦
      (qVal x₂ * (p.1 : lp (fun _ : X ↦ ℝ) 1) x₁ -
          qVal x₁ * (p.1 : lp (fun _ : X ↦ ℝ) 1) x₂) /
        ((p.1 : lp (fun _ : X ↦ ℝ) 1) x₁ + (p.1 : lp (fun _ : X ↦ ℝ) 1) x₂)
  let bad₂ : Set ℝ :=
    Set.range fun pw : P × X ↦
      (qVal pw.2 / (pw.1.1 : lp (fun _ : X ↦ ℝ) 1) pw.2) *
          (pw.1.1 : lp (fun _ : X ↦ ℝ) 1) x₁ - qVal x₁
  let bad₃ : Set ℝ :=
    Set.range fun pw : P × X ↦
      qVal x₂ -
        (qVal pw.2 / (pw.1.1 : lp (fun _ : X ↦ ℝ) 1) pw.2) *
          (pw.1.1 : lp (fun _ : X ↦ ℝ) 1) x₂
  let bad : Set ℝ := bad₁ ∪ bad₂ ∪ bad₃
  have hbad_ct : bad.Countable :=
    ((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_range _)
  let fPerturb (δ : ℝ) (x : X) : ℝ :=
    qVal x + (if x = x₁ then δ else 0) - (if x = x₂ then δ else 0)
  have hf_nn {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 ε) (x : X) : 0 ≤ fPerturb δ x := by
    have hδ_lt_q₂ : δ < qVal x₂ := hδ.2.trans_le (min_le_right _ _)
    by_cases hx₁ : x = x₁
    · subst hx₁
      simp only [fPerturb, ↓reduceIte, hx₁₂, sub_zero]
      linarith [l1ProbSimplex.apply_nonneg q x, hδ.1]
    · by_cases hx₂ : x = x₂
      · subst hx₂
        simp only [fPerturb, hx₁, ↓reduceIte, add_zero]
        linarith
      · simp only [fPerturb, hx₁, hx₂, ↓reduceIte, add_zero, sub_zero]
        exact l1ProbSimplex.apply_nonneg q x
  have hf_sum (δ : ℝ) : HasSum (fPerturb δ) 1 := by
    have h :=
      ((l1ProbSimplex.hasSum q).add (hasSum_ite_eq x₁ δ)).sub (hasSum_ite_eq x₂ δ)
    simpa only [fPerturb, add_sub_cancel_right] using h
  let qPerturb (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 ε) : l1ProbSimplex X :=
    l1ProbSimplex.mkOfHasSum (fPerturb δ) (hf_nn hδ) (hf_sum δ)
  have hqPerturb_mem {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 ε \ bad) :
      qPerturb δ hδ.1 ∈ simplexBlindSpotFamily P := by
    rw [mem_simplexBlindSpotFamily_iff_injective hpos]
    intro p hpP y z hEq
    simp only [qPerturb, l1ProbSimplex.mkOfHasSum_apply] at hEq
    have hq_inj :
        Function.Injective (fun x : X ↦ qVal x / (p : lp (fun _ : X ↦ ℝ) 1) x) :=
      (mem_simplexBlindSpotFamily_iff_injective hpos).mp hqBS p hpP
    have hp₁ : 0 < (p : lp (fun _ : X ↦ ℝ) 1) x₁ := hpos p hpP x₁
    have hp₂ : 0 < (p : lp (fun _ : X ↦ ℝ) 1) x₂ := hpos p hpP x₂
    have hnot_bad₁ : δ ∉ bad₁ := fun hm ↦ hδ.2 (Or.inl (Or.inl hm))
    have hnot_bad₂ : δ ∉ bad₂ := fun hm ↦ hδ.2 (Or.inl (Or.inr hm))
    have hnot_bad₃ : δ ∉ bad₃ := fun hm ↦ hδ.2 (Or.inr hm)
    by_contra hyz
    have hcase12 :
        (qVal x₁ + δ) / (p : lp (fun _ : X ↦ ℝ) 1) x₁ ≠
          (qVal x₂ - δ) / (p : lp (fun _ : X ↦ ℝ) 1) x₂ := by
      intro h12
      apply hnot_bad₁
      refine ⟨⟨p, hpP⟩, ?_⟩
      dsimp only
      rw [div_eq_iff (add_pos hp₁ hp₂).ne']
      have hmul := (div_eq_div_iff hp₁.ne' hp₂.ne').mp h12
      linarith
    have hcase1w (w : X) :
        (qVal x₁ + δ) / (p : lp (fun _ : X ↦ ℝ) 1) x₁ ≠
          qVal w / (p : lp (fun _ : X ↦ ℝ) 1) w := by
      intro h1w
      apply hnot_bad₂
      refine ⟨⟨⟨p, hpP⟩, w⟩, ?_⟩
      dsimp only
      have hmul := (div_eq_iff hp₁.ne').mp h1w
      linarith
    have hcase2w (w : X) :
        (qVal x₂ - δ) / (p : lp (fun _ : X ↦ ℝ) 1) x₂ ≠
          qVal w / (p : lp (fun _ : X ↦ ℝ) 1) w := by
      intro h2w
      apply hnot_bad₃
      refine ⟨⟨⟨p, hpP⟩, w⟩, ?_⟩
      dsimp only
      have hmul := (div_eq_iff hp₂.ne').mp h2w
      linarith
    have hf_x₁ : fPerturb δ x₁ = qVal x₁ + δ := by
      simp only [fPerturb, ↓reduceIte, hx₁₂, sub_zero]
    have hf_x₂ : fPerturb δ x₂ = qVal x₂ - δ := by
      simp only [fPerturb, hx₁₂.symm, ↓reduceIte, add_zero]
    have hf_other {w : X} (hw₁ : w ≠ x₁) (hw₂ : w ≠ x₂) : fPerturb δ w = qVal w := by
      simp only [fPerturb, hw₁, hw₂, ↓reduceIte, add_zero, sub_zero]
    by_cases hy₁ : y = x₁
    · by_cases hz₁ : z = x₁
      · exact hyz (hy₁.trans hz₁.symm)
      · by_cases hz₂ : z = x₂
        · rw [hy₁, hz₂, hf_x₁, hf_x₂] at hEq
          exact hcase12 hEq
        · rw [hy₁, hf_x₁, hf_other hz₁ hz₂] at hEq
          exact hcase1w z hEq
    · by_cases hy₂ : y = x₂
      · by_cases hz₁ : z = x₁
        · rw [hy₂, hz₁, hf_x₂, hf_x₁] at hEq
          exact hcase12 hEq.symm
        · by_cases hz₂ : z = x₂
          · exact hyz (hy₂.trans hz₂.symm)
          · rw [hy₂, hf_x₂, hf_other hz₁ hz₂] at hEq
            exact hcase2w z hEq
      · by_cases hz₁ : z = x₁
        · rw [hz₁, hf_other hy₁ hy₂, hf_x₁] at hEq
          exact hcase1w y hEq.symm
        · by_cases hz₂ : z = x₂
          · rw [hz₂, hf_other hy₁ hy₂, hf_x₂] at hEq
            exact hcase2w y hEq.symm
          · rw [hf_other hy₁ hy₂, hf_other hz₁ hz₂] at hEq
            exact hyz (hq_inj hEq)
  let G : Set ℝ := Set.Ioo 0 ε \ bad
  let emb : ULift.{u} G → simplexBlindSpotFamily P :=
    fun d ↦ ⟨qPerturb d.down.1 d.down.2.1, hqPerturb_mem d.down.2⟩
  have hemb_inj : Function.Injective emb := by
    intro d₁ d₂ hd
    have hval :
        ((qPerturb d₁.down.1 d₁.down.2.1 : l1ProbSimplex X) : lp (fun _ : X ↦ ℝ) 1) x₁ =
          ((qPerturb d₂.down.1 d₂.down.2.1 : l1ProbSimplex X) : lp (fun _ : X ↦ ℝ) 1) x₁ :=
      congrArg (fun s : simplexBlindSpotFamily P ↦ (s.1 : lp (fun _ : X ↦ ℝ) 1) x₁) hd
    simp only [qPerturb, l1ProbSimplex.mkOfHasSum_apply, fPerturb, ↓reduceIte, hx₁₂,
      sub_zero] at hval
    exact ULift.ext (Subtype.ext (by linarith))
  calc
    𝔠 = Cardinal.lift.{u} #G := by
      rw [mk_Ioo_sdiff_countable hε_pos hbad_ct, Cardinal.lift_continuum]
    _ = #(ULift.{u} G) := (Cardinal.mk_uLift G).symm
    _ ≤ #(simplexBlindSpotFamily P) := Cardinal.mk_le_of_injective hemb_inj

/-- On any countable type `X` with at least two elements, the $\ell^1$ probability simplex
`l1ProbSimplex X` has cardinality equal to the continuum `𝔠`. -/
theorem mk_l1ProbSimplex_eq_continuum {X : Type*} [Countable X] [Nontrivial X] :
    Cardinal.mk (l1ProbSimplex X) = Cardinal.continuum := by
  refine le_antisymm mk_l1ProbSimplex_le_continuum ?_
  have h_empty : #(simplexBlindSpotFamily (∅ : Set (l1ProbSimplex X))) = 𝔠 :=
    mk_simplexBlindSpotFamily_eq_continuum Set.countable_empty (by simp)
  exact h_empty ▸ Cardinal.mk_set_le (simplexBlindSpotFamily (∅ : Set (l1ProbSimplex X)))

/-- On any countable type `X` with at least two elements, `PMF X` has cardinality equal to the
continuum `𝔠`. -/
theorem mk_pmf_eq_continuum {X : Type*} [Countable X] [Nontrivial X] :
    Cardinal.mk (PMF X) = Cardinal.continuum := by
  rw [← Cardinal.mk_congr l1ProbSimplexEquivPMF, mk_l1ProbSimplex_eq_continuum]

/-- On any countable measurable space `X` with measurable singletons and at least two elements, the
type of probability measures on `X` has cardinality equal to the continuum `𝔠`. -/
theorem mk_probabilityMeasure_eq_continuum {X : Type*} [Countable X] [Nontrivial X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    Cardinal.mk {q : Measure X // IsProbabilityMeasure q} = Cardinal.continuum := by
  rw [← Cardinal.mk_congr l1ProbSimplexEquivMeasure, mk_l1ProbSimplex_eq_continuum]

/-- For any strictly positive prior `p : l1ProbSimplex X` on a countable type `X` with at least two
elements, `simplexBlindSpot p` has cardinality equal to the continuum `𝔠`. -/
theorem mk_simplexBlindSpot_eq_continuum {X : Type*} [Countable X] [Nontrivial X]
    {p : l1ProbSimplex X} (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    Cardinal.mk (simplexBlindSpot p) = Cardinal.continuum := by
  rw [← simplexBlindSpotFamily_singleton]
  exact mk_simplexBlindSpotFamily_eq_continuum (Set.countable_singleton p)
    (fun r hr ↦ (Set.mem_singleton_iff.mp hr) ▸ hp)

/-- For any countable family `P` of everywhere-nonzero probability mass functions on a countable
type `X` with at least two elements, `pmfBlindSpotFamily P` has cardinality equal to the continuum
`𝔠`. -/
theorem mk_pmfBlindSpotFamily_eq_continuum {X : Type*} [Countable X] [Nontrivial X]
    {P : Set (PMF X)} (hPct : P.Countable) (hpos : ∀ p ∈ P, ∀ x : X, p x ≠ 0) :
    Cardinal.mk (pmfBlindSpotFamily P) = Cardinal.continuum := by
  let P' : Set (l1ProbSimplex X) := l1ProbSimplexEquivPMF.symm '' P
  have hP'_img : l1ProbSimplexEquivPMF '' P' = P :=
    l1ProbSimplexEquivPMF.image_symm_image P
  have hpre : l1ProbSimplexEquivPMF ⁻¹' pmfBlindSpotFamily P = simplexBlindSpotFamily P' := by
    rw [← hP'_img, preimage_l1ProbSimplexEquivPMF_pmfBlindSpotFamily]
  let e : simplexBlindSpotFamily P' ≃ pmfBlindSpotFamily P :=
    Equiv.subtypeEquiv l1ProbSimplexEquivPMF fun q ↦ by
      rw [← hpre, Set.mem_preimage]
  have hP'ct : P'.Countable := hPct.image _
  have hP'pos : ∀ s ∈ P', ∀ x : X, 0 < (s : lp (fun _ : X ↦ ℝ) 1) x := by
    rintro s ⟨p, hpP, rfl⟩ x
    rw [l1ProbSimplexEquivPMF_symm_apply]
    exact ENNReal.toReal_pos (hpos p hpP x) (p.apply_ne_top x)
  rw [← Cardinal.mk_congr e, mk_simplexBlindSpotFamily_eq_continuum hP'ct hP'pos]

/-- For any everywhere-nonzero prior `p : PMF X` on a countable type `X` with at least two
elements, `pmfBlindSpot p` has cardinality equal to the continuum `𝔠`. -/
theorem mk_pmfBlindSpot_eq_continuum {X : Type*} [Countable X] [Nontrivial X]
    {p : PMF X} (hp : ∀ x : X, p x ≠ 0) :
    Cardinal.mk (pmfBlindSpot p) = Cardinal.continuum := by
  rw [← pmfBlindSpotFamily_singleton]
  exact mk_pmfBlindSpotFamily_eq_continuum (Set.countable_singleton p)
    (fun r hr ↦ (Set.mem_singleton_iff.mp hr) ▸ hp)

/-- For any countable family `P` of everywhere-nonzero probability mass functions on a nonempty
countable type `X`, the joint Bayes blind spot `pmfBlindSpotFamily P` is nonempty. -/
theorem nonempty_pmfBlindSpotFamily {X : Type*} [Countable X] [Nonempty X]
    {P : Set (PMF X)} (hPct : P.Countable) (hpos : ∀ p ∈ P, ∀ x : X, p x ≠ 0) :
    (pmfBlindSpotFamily P).Nonempty := by
  let P' : Set (l1ProbSimplex X) := l1ProbSimplexEquivPMF.symm '' P
  have hP'_img : l1ProbSimplexEquivPMF '' P' = P :=
    l1ProbSimplexEquivPMF.image_symm_image P
  have hP'pos : ∀ s ∈ P', ∀ x : X, 0 < (s : lp (fun _ : X ↦ ℝ) 1) x := by
    rintro s ⟨p, hpP, rfl⟩ x
    rw [l1ProbSimplexEquivPMF_symm_apply]
    exact ENNReal.toReal_pos (hpos p hpP x) (p.apply_ne_top x)
  obtain ⟨q, hq⟩ := nonempty_simplexBlindSpotFamily (hPct.image _) hP'pos
  refine ⟨l1ProbSimplexEquivPMF q, ?_⟩
  rw [← Set.mem_preimage, ← hP'_img, preimage_l1ProbSimplexEquivPMF_pmfBlindSpotFamily]
  exact hq

/-- For any everywhere-nonzero prior `p : PMF X` on a nonempty countable type `X`,
`pmfBlindSpot p` is nonempty. -/
theorem nonempty_pmfBlindSpot {X : Type*} [Countable X] [Nonempty X] {p : PMF X}
    (hp : ∀ x : X, p x ≠ 0) :
    (pmfBlindSpot p).Nonempty := by
  rw [← pmfBlindSpotFamily_singleton]
  exact nonempty_pmfBlindSpotFamily (Set.countable_singleton p)
    (fun r hr ↦ (Set.mem_singleton_iff.mp hr) ▸ hp)

/-- For any nonempty countable family `P` of strictly coherent prior measures on a countable
measurable space `X` with measurable singletons and at least two elements, the joint Bayes blind
spot `bayesBlindSpotFamily P` has cardinality equal to the continuum `𝔠`. -/
theorem mk_bayesBlindSpotFamily_eq_continuum {X : Type*} [Countable X] [Nontrivial X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {P : Set (Measure X)}
    (hPne : P.Nonempty) (hPct : P.Countable) (hP : ∀ p ∈ P, IsStrictlyCoherent p) :
    Cardinal.mk (bayesBlindSpotFamily P) = Cardinal.continuum := by
  have : Countable P := hPct.to_subtype
  let toSimplex (p : P) : l1ProbSimplex X :=
    l1ProbSimplexEquivMeasure.symm ⟨p.1, (hP p.1 p.2).isProbabilityMeasure⟩
  let P' : Set (l1ProbSimplex X) := Set.range toSimplex
  have hP'ne : P'.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hPne
    exact ⟨toSimplex ⟨p₀, hp₀⟩, ⟨⟨p₀, hp₀⟩, rfl⟩⟩
  have hP'_img : (fun s ↦ (l1ProbSimplexEquivMeasure s).1) '' P' = P := by
    ext μ
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      simp only [toSimplex, Equiv.apply_symm_apply]
      exact p.2
    · intro hμ
      exact ⟨toSimplex ⟨μ, hμ⟩, ⟨⟨μ, hμ⟩, rfl⟩, by simp only [toSimplex, Equiv.apply_symm_apply]⟩
  have himg_bs :
      (fun q ↦ (l1ProbSimplexEquivMeasure q).1) '' simplexBlindSpotFamily P' =
        bayesBlindSpotFamily P := by
    rw [image_val_l1ProbSimplexEquivMeasure_simplexBlindSpotFamily hP'ne, hP'_img]
  have hval_inj : Function.Injective (fun q : l1ProbSimplex X ↦ (l1ProbSimplexEquivMeasure q).1) :=
    Subtype.val_injective.comp l1ProbSimplexEquivMeasure.injective
  have hP'ct : P'.Countable := Set.countable_range toSimplex
  have hP'pos : ∀ s ∈ P', ∀ x : X, 0 < (s : lp (fun _ : X ↦ ℝ) 1) x := by
    rintro s ⟨p, rfl⟩ x
    simp only [toSimplex, l1ProbSimplexEquivMeasure_symm_apply]
    exact (isStrictlyCoherent_iff_singleton_real_pos.mp (hP p.1 p.2)).2 x
  rw [← himg_bs, Cardinal.mk_image_eq hval_inj, mk_simplexBlindSpotFamily_eq_continuum hP'ct hP'pos]

/-- For any strictly coherent prior measure `p` on a countable measurable space `X` with measurable
singletons and at least two elements, `bayesBlindSpot p` has cardinality equal to the continuum
`𝔠`. -/
theorem mk_bayesBlindSpot_eq_continuum {X : Type*} [Countable X] [Nontrivial X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {p : Measure X}
    (hp : IsStrictlyCoherent p) :
    Cardinal.mk (bayesBlindSpot p) = Cardinal.continuum := by
  rw [← bayesBlindSpotFamily_singleton]
  exact mk_bayesBlindSpotFamily_eq_continuum (Set.singleton_nonempty p)
    (Set.countable_singleton p) (fun r hr ↦ (Set.mem_singleton_iff.mp hr) ▸ hp)

/-- For any countable family `P` of strictly coherent prior measures on a nonempty countable
measurable space `X` with measurable singletons, `bayesBlindSpotFamily P` is nonempty. -/
theorem nonempty_bayesBlindSpotFamily {X : Type*} [Countable X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {P : Set (Measure X)}
    (hPct : P.Countable) (hP : ∀ p ∈ P, IsStrictlyCoherent p) :
    (bayesBlindSpotFamily P).Nonempty := by
  have : Countable P := hPct.to_subtype
  let toSimplex (p : P) : l1ProbSimplex X :=
    l1ProbSimplexEquivMeasure.symm ⟨p.1, (hP p.1 p.2).isProbabilityMeasure⟩
  let P' : Set (l1ProbSimplex X) := Set.range toSimplex
  have hP'pos : ∀ s ∈ P', ∀ x : X, 0 < (s : lp (fun _ : X ↦ ℝ) 1) x := by
    rintro s ⟨p, rfl⟩ x
    simp only [toSimplex, l1ProbSimplexEquivMeasure_symm_apply]
    exact (isStrictlyCoherent_iff_singleton_real_pos.mp (hP p.1 p.2)).2 x
  obtain ⟨q, hq⟩ := nonempty_simplexBlindSpotFamily (Set.countable_range toSimplex) hP'pos
  refine ⟨(l1ProbSimplexEquivMeasure q).1, ?_⟩
  rw [mem_bayesBlindSpotFamily_iff]
  intro μ hμ
  have hqμ : q ∈ simplexBlindSpot (toSimplex ⟨μ, hμ⟩) :=
    mem_simplexBlindSpotFamily_iff.mp hq (toSimplex ⟨μ, hμ⟩) ⟨⟨μ, hμ⟩, rfl⟩
  have hmem := mem_simplexBlindSpot_iff_mem_bayesBlindSpot.mp hqμ
  simpa only [toSimplex, Equiv.apply_symm_apply] using hmem

/-- For any strictly coherent prior measure `p` on a nonempty countable measurable space `X` with
measurable singletons, `bayesBlindSpot p` is nonempty. -/
theorem nonempty_bayesBlindSpot {X : Type*} [Countable X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {p : Measure X}
    (hp : IsStrictlyCoherent p) :
    (bayesBlindSpot p).Nonempty := by
  rw [← bayesBlindSpotFamily_singleton]
  exact nonempty_bayesBlindSpotFamily (Set.countable_singleton p)
    (fun r hr ↦ (Set.mem_singleton_iff.mp hr) ▸ hp)

end ContinuumCardinality

/-! ### 4. Non-Vacuity Benchmarks on `Fin 2` (Finite) and `ℕ` (Countably Infinite) -/

section Benchmarks

private lemma uniformFinTwoSimplex_pos (i : Fin 2) :
    0 < (uniformFinTwoSimplex : lp (fun _ : Fin 2 ↦ ℝ) 1) i := by
  let p : Measure (Fin 2) := (l1ProbSimplexEquivMeasure uniformFinTwoSimplex).1
  have : IsProbabilityMeasure p := (l1ProbSimplexEquivMeasure uniformFinTwoSimplex).2
  have hpart : Setoid.IsPartition ({Set.univ} : Set (Set (Fin 2))) := by
    refine ⟨Set.notMem_singleton_iff.mpr Set.univ_nonempty.ne_empty.symm, fun x ↦ ?_⟩
    exact ⟨Set.univ, ⟨rfl, trivial⟩, fun B hB ↦ hB.1⟩
  have hcm : IsCountableMeasurablePartition ({Set.univ} : Set (Set (Fin 2))) :=
    isCountableMeasurablePartition_iff_isPartition.mpr hpart
  have hnt : ({Set.univ} : Set (Set (Fin 2))) ≠ trivialPartition (Fin 2) :=
    (ne_trivialPartition_iff hpart).mpr ⟨Set.univ, rfl, 0, trivial, 1, trivial, by decide⟩
  have hJC : ComesFromByJC p {Set.univ} p :=
    (comesFromByJC_iff_isRigidOnPartition hcm).mpr fun _ _ _ _ _ ↦ rfl
  have hnot_bs : uniformFinTwoSimplex ∉ simplexBlindSpot uniformFinTwoSimplex := by
    rw [mem_simplexBlindSpot_iff_mem_bayesBlindSpot, mem_bayesBlindSpot_iff]
    exact fun h ↦ h.2 ⟨{Set.univ}, hcm, hnt, hJC⟩
  have h0 : (uniformFinTwoSimplex : lp (fun _ : Fin 2 ↦ ℝ) 1) 0 = 1 / 2 := by
    by_contra hne
    exact hnot_bs ((mem_simplexBlindSpot_uniformFinTwoSimplex_iff uniformFinTwoSimplex).mpr hne)
  have hsum :
      (uniformFinTwoSimplex : lp (fun _ : Fin 2 ↦ ℝ) 1) 0 +
        (uniformFinTwoSimplex : lp (fun _ : Fin 2 ↦ ℝ) 1) 1 = 1 := by
    have h := l1ProbSimplex.tsum_eq_one uniformFinTwoSimplex
    rwa [tsum_fintype, Fin.sum_univ_two] at h
  fin_cases i <;> (dsimp; linarith)

/-- On `Fin 2`, the Bayes blind spot of the uniform prior `(1 / 2, 1 / 2)` in
`l1ProbSimplex (Fin 2)` has cardinality `𝔠`. -/
theorem mk_simplexBlindSpot_uniformFinTwoSimplex :
    Cardinal.mk (simplexBlindSpot uniformFinTwoSimplex) = Cardinal.continuum :=
  mk_simplexBlindSpot_eq_continuum uniformFinTwoSimplex_pos

/-- On `Fin 2`, the measure-level Bayes blind spot of the uniform probability measure associated to
`uniformFinTwoSimplex` has cardinality `𝔠`. -/
theorem mk_bayesBlindSpot_uniformFinTwoSimplex :
    Cardinal.mk (bayesBlindSpot (l1ProbSimplexEquivMeasure uniformFinTwoSimplex).1) =
      Cardinal.continuum :=
  mk_bayesBlindSpot_eq_continuum
    (isStrictlyCoherent_l1ProbSimplexEquivMeasure_iff.mpr uniformFinTwoSimplex_pos)

private lemma geometricNatSimplex_nonneg (k n : ℕ) :
    0 ≤ (1 - 1 / ((k : ℝ) + 2)) * (1 / ((k : ℝ) + 2)) ^ n := by
  have hr_lt : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact mul_nonneg (sub_nonneg.mpr hr_lt.le) (pow_nonneg (by positivity) n)

private lemma geometricNatSimplex_hasSum (k : ℕ) :
    HasSum (fun n : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * (1 / ((k : ℝ) + 2)) ^ n) 1 := by
  let r : ℝ := 1 / ((k : ℝ) + 2)
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left (1 - r)
  rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hr_lt.ne')] at h

/-- The `k`-th geometric distribution on `ℕ` in `l1ProbSimplex ℕ`, assigning mass
`(1 - 1 / (k + 2)) * (1 / (k + 2)) ^ n` to `n : ℕ`. -/
def geometricNatSimplex (k : ℕ) : l1ProbSimplex ℕ :=
  l1ProbSimplex.mkOfHasSum
    (fun n ↦ (1 - 1 / ((k : ℝ) + 2)) * (1 / ((k : ℝ) + 2)) ^ n)
    (geometricNatSimplex_nonneg k)
    (geometricNatSimplex_hasSum k)

/-- Unfolding equation for `geometricNatSimplex`. -/
theorem geometricNatSimplex_def (k : ℕ) :
    geometricNatSimplex k =
      l1ProbSimplex.mkOfHasSum
        (fun n ↦ (1 - 1 / ((k : ℝ) + 2)) * (1 / ((k : ℝ) + 2)) ^ n)
        (fun n ↦ by
          have hr_lt : (1 : ℝ) / ((k : ℝ) + 2) < 1 :=
            (div_lt_one (by positivity)).mpr (by linarith)
          exact mul_nonneg (sub_nonneg.mpr hr_lt.le) (pow_nonneg (by positivity) n))
        (by
          have hr_nn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
          have hr_lt : (1 : ℝ) / ((k : ℝ) + 2) < 1 :=
            (div_lt_one (by positivity)).mpr (by linarith)
          have h := (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left (1 - 1 / ((k : ℝ) + 2))
          rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hr_lt.ne')] at h) := by
  rfl

@[simp, grind =]
theorem geometricNatSimplex_apply (k n : ℕ) :
    ((geometricNatSimplex k : l1ProbSimplex ℕ) : lp (fun _ : ℕ ↦ ℝ) 1) n =
      (1 - 1 / ((k : ℝ) + 2)) * (1 / ((k : ℝ) + 2)) ^ n := by
  rw [geometricNatSimplex, l1ProbSimplex.mkOfHasSum_apply]

/-- Every coordinate of `geometricNatSimplex k` is strictly positive. -/
theorem geometricNatSimplex_pos (k n : ℕ) :
    0 < ((geometricNatSimplex k : l1ProbSimplex ℕ) : lp (fun _ : ℕ ↦ ℝ) 1) n := by
  rw [geometricNatSimplex_apply]
  have hr_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  have hr_lt : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact mul_pos (sub_pos.mpr hr_lt) (pow_pos hr_pos n)

/-- The family `Set.range geometricNatSimplex` of geometric priors on `ℕ` is countably infinite. -/
theorem infinite_range_geometricNatSimplex : (Set.range geometricNatSimplex).Infinite := by
  refine Set.infinite_range_of_injective fun j k hjk ↦ ?_
  have h0 :
      ((geometricNatSimplex j : l1ProbSimplex ℕ) : lp (fun _ : ℕ ↦ ℝ) 1) 0 =
        ((geometricNatSimplex k : l1ProbSimplex ℕ) : lp (fun _ : ℕ ↦ ℝ) 1) 0 :=
    congrArg (fun s : l1ProbSimplex ℕ ↦ (s : lp (fun _ : ℕ ↦ ℝ) 1) 0) hjk
  simp only [geometricNatSimplex_apply, pow_zero, mul_one] at h0
  have hdiv : (1 : ℝ) / ((j : ℝ) + 2) = 1 / ((k : ℝ) + 2) := by linarith
  have hmul : 1 * ((k : ℝ) + 2) = 1 * ((j : ℝ) + 2) :=
    (div_eq_div_iff (by positivity) (by positivity)).mp hdiv
  exact Nat.cast_injective (by linarith : (j : ℝ) = (k : ℝ))

/-- On `ℕ`, the joint Bayes blind spot `simplexBlindSpotFamily` of the countably infinite family of
geometric priors `Set.range geometricNatSimplex` has cardinality `𝔠`. -/
theorem mk_simplexBlindSpotFamily_range_geometricNatSimplex :
    Cardinal.mk (simplexBlindSpotFamily (Set.range geometricNatSimplex)) =
      Cardinal.continuum := by
  refine mk_simplexBlindSpotFamily_eq_continuum (Set.countable_range geometricNatSimplex) ?_
  rintro _ ⟨k, rfl⟩ n
  exact geometricNatSimplex_pos k n

/-- On `ℕ`, the measure-level joint Bayes blind spot `bayesBlindSpotFamily` of the countably
infinite family of strictly coherent geometric probability measures has cardinality `𝔠`. -/
theorem mk_bayesBlindSpotFamily_range_geometricNatSimplex :
    Cardinal.mk
        (bayesBlindSpotFamily
          (Set.range fun k : ℕ ↦ (l1ProbSimplexEquivMeasure (geometricNatSimplex k)).1)) =
      Cardinal.continuum := by
  refine mk_bayesBlindSpotFamily_eq_continuum
    (Set.range_nonempty _) (Set.countable_range _) ?_
  rintro _ ⟨k, rfl⟩
  exact isStrictlyCoherent_l1ProbSimplexEquivMeasure_iff.mpr (geometricNatSimplex_pos k)

end Benchmarks

end Papers.arxiv_2206_02068

end

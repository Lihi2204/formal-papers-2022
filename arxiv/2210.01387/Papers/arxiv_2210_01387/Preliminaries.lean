module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suprova Ghosh, Debdas Ghosh, "Generalized
   Hukuhara Weak Subdifferential and its Application on Identifying Optimality Conditions for
   Nonsmooth Interval-valued Functions", arXiv:2210.01387 (v1), https://arxiv.org/abs/2210.01387.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_01387.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for gH-Weak Subdifferential Calculus

Formalization of Section 2 (Preliminaries) and supporting interval-vector and Fréchet calculus
lemmas for `arXiv:2210.01387v1` (`Version9.tex`).

## Main declarations

* Interval-order and `markovSub` arithmetic lemmas (`compLe_add_of_compLe`,
  `compLe_iff_zero_compLe_markovSub`, `markovSub_ivDot_of_length_le`).
* Section 2 lemmas and examples: `isConcaveIVF_iff_endpoints` (`cr1`),
  `not_isConcaveIVF_ivDot_sub_norm`, `isConcaveIVF_ivDot_sub_norm_orthant` (Section 2.2 example),
  `isGHContinuousOn_iff_endpoints` (`lc2`), `isGHLinearIVF_ivDot`,
  `compLe_markovSub_of_pure_compLe` (`dr2`), `markovSub_add_subset_add_markovSub` (`gh2`),
  `zero_markovSub_neg_eq` (`ldr1`), `markovSub_zero_compLe_of_zero_compLe` through
  `markovSub_compLe_of_compLe_add` (`yure` (i)-(v)),
  `tendsto_ivVec_iff_ivVecNorm_markovSub`, `tendsto_ivVec_iff_endpoints` (`uparmk`),
  `isExtInf_intervalInf`, `isExtSup_intervalSup` (`lbound`).
* Section 3 prerequisites: `neg_norm_mul_ivVecNorm_le_norm_ivDot` (`yuv`),
  `pure_neg_norm_mul_ivVecNorm_compLe_ivDot`, `hasGHFrechetDerivAt_iff_hasMarkovFDerivAt`,
  `HasGHFrechetDerivAt.hasGHGateauxDerivAt`, `neg_smul_mem_ghFrechetLowerSubdiff` (`fsg`).

## Source correspondence

* `Version9.tex`:
  * `\label{cr1}` -> `isConcaveIVF_iff_endpoints`
  * Section 2.2 Example (L212) -> `not_isConcaveIVF_ivDot_sub_norm`,
    `isConcaveIVF_ivDot_sub_norm_orthant`
  * `\label{lc2}` -> `isGHContinuousOn_iff_endpoints`
  * `\label{dr2}` -> `compLe_markovSub_of_pure_compLe`
  * `\label{gh2}` -> `markovSub_add_subset_add_markovSub`
  * `\label{ldr1}` -> `zero_markovSub_neg_eq`
  * `\label{yure}` -> `markovSub_zero_compLe_of_zero_compLe`,
    `markovSub_compLe_markovSub_of_compLe`, `pure_neg_compLe_markovSub_symm`,
    `markovSub_pure_compLe_of_pure_neg_compLe`, `markovSub_compLe_of_compLe_add`
  * Section 2.3 convergence & `\label{uparmk}` -> `tendsto_ivVec_iff_ivVecNorm_markovSub`,
    `tendsto_ivVec_iff_endpoints`
  * `\label{lbound}` Remark -> `isExtInf_intervalInf`, `isExtSup_intervalSup`
  * `\label{yuv}` -> `neg_norm_mul_ivVecNorm_le_norm_ivDot`
  * `\label{fsg}` -> `neg_smul_mem_ghFrechetLowerSubdiff`
-/

public section

namespace Papers.arxiv_2210_01387

open Filter Set Topology

/-! ### Componentwise order, Minkowski sum, and Markov difference lemmas -/

theorem compLe_add_of_compLe {a b c d : NonemptyInterval ℝ}
    (hab : NonemptyInterval.compLe a b) (hcd : NonemptyInterval.compLe c d) :
    NonemptyInterval.compLe (a + c) (b + d) :=
  ⟨add_le_add hab.1 hcd.1, add_le_add hab.2 hcd.2⟩

theorem compLe_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {a b : NonemptyInterval ℝ}
    (hab : NonemptyInterval.compLe a b) :
    NonemptyInterval.compLe (c • a) (c • b) := by
  rw [NonemptyInterval.smul_of_nonneg hc, NonemptyInterval.smul_of_nonneg hc]
  exact ⟨mul_le_mul_of_nonneg_left hab.1 hc, mul_le_mul_of_nonneg_left hab.2 hc⟩

theorem compLe_smul_of_nonpos {c : ℝ} (hc : c ≤ 0) {a b : NonemptyInterval ℝ}
    (hab : NonemptyInterval.compLe a b) :
    NonemptyInterval.compLe (c • b) (c • a) := by
  rw [NonemptyInterval.smul_of_nonpos hc, NonemptyInterval.smul_of_nonpos hc]
  exact ⟨mul_le_mul_of_nonpos_left hab.2 hc, mul_le_mul_of_nonpos_left hab.1 hc⟩

theorem compLe_iff_zero_compLe_markovSub (a b : NonemptyInterval ℝ) :
    NonemptyInterval.compLe a b ↔
      NonemptyInterval.compLe 0 (NonemptyInterval.markovSub b a) := by
  simp only [NonemptyInterval.compLe_def, NonemptyInterval.toProd_zero, Prod.fst_zero,
    Prod.snd_zero, NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub,
    le_min_iff, le_max_iff, sub_nonneg]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2⟩, .inl h1⟩
  · rintro ⟨⟨h1, h2⟩, _⟩
    exact ⟨h1, h2⟩

theorem compLe_markovSub_right {a b c : NonemptyInterval ℝ}
    (hab : NonemptyInterval.compLe a b) :
    NonemptyInterval.compLe (NonemptyInterval.markovSub a c)
      (NonemptyInterval.markovSub b c) := by
  rw [NonemptyInterval.compLe_def] at hab ⊢
  simp only [NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub]
  exact ⟨min_le_min (sub_le_sub_right hab.1 _) (sub_le_sub_right hab.2 _),
    max_le_max (sub_le_sub_right hab.1 _) (sub_le_sub_right hab.2 _)⟩

theorem compLe_markovSub_left {a b c : NonemptyInterval ℝ}
    (hab : NonemptyInterval.compLe a b) :
    NonemptyInterval.compLe (NonemptyInterval.markovSub c b)
      (NonemptyInterval.markovSub c a) := by
  rw [NonemptyInterval.compLe_def] at hab ⊢
  simp only [NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub]
  exact ⟨min_le_min (sub_le_sub_left hab.1 _) (sub_le_sub_left hab.2 _),
    max_le_max (sub_le_sub_left hab.1 _) (sub_le_sub_left hab.2 _)⟩

theorem fst_markovSub_pure (a : NonemptyInterval ℝ) (r : ℝ) :
    (NonemptyInterval.markovSub a (NonemptyInterval.pure r)).fst = a.fst - r := by
  simp only [NonemptyInterval.fst_markovSub, NonemptyInterval.pure_fst]
  exact min_eq_left (sub_le_sub_right a.fst_le_snd r)

theorem snd_markovSub_pure (a : NonemptyInterval ℝ) (r : ℝ) :
    (NonemptyInterval.markovSub a (NonemptyInterval.pure r)).snd = a.snd - r := by
  simp only [NonemptyInterval.snd_markovSub, NonemptyInterval.pure_snd]
  exact max_eq_right (sub_le_sub_right a.fst_le_snd r)

@[scoped simp]
theorem pure_compLe_iff {r : ℝ} {a : NonemptyInterval ℝ} :
    NonemptyInterval.compLe (NonemptyInterval.pure r) a ↔ r ≤ a.fst := by
  rw [NonemptyInterval.compLe_def]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.trans a.fst_le_snd⟩⟩

@[scoped simp]
theorem compLe_pure_iff_snd {a : NonemptyInterval ℝ} {r : ℝ} :
    NonemptyInterval.compLe a (NonemptyInterval.pure r) ↔ a.snd ≤ r := by
  rw [NonemptyInterval.compLe_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨a.fst_le_snd.trans h, h⟩⟩

theorem neg_one_smul_markovSub (a b : NonemptyInterval ℝ) :
    NonemptyInterval.markovSub ((-1 : ℝ) • a) ((-1 : ℝ) • b) =
      (-1 : ℝ) • NonemptyInterval.markovSub a b :=
  (NonemptyInterval.smul_markovSub (-1) a b).symm

theorem markovSub_pure_add (a b : NonemptyInterval ℝ) (r s : ℝ) :
    NonemptyInterval.markovSub (a + b) (NonemptyInterval.pure (r + s)) =
      NonemptyInterval.markovSub a (NonemptyInterval.pure r) +
        NonemptyInterval.markovSub b (NonemptyInterval.pure s) := by
  ext
  · change (NonemptyInterval.markovSub (a + b) (NonemptyInterval.pure (r + s))).fst =
      (NonemptyInterval.markovSub a (NonemptyInterval.pure r)).fst +
        (NonemptyInterval.markovSub b (NonemptyInterval.pure s)).fst
    rw [fst_markovSub_pure, fst_markovSub_pure, fst_markovSub_pure]
    change a.fst + b.fst - (r + s) = a.fst - r + (b.fst - s)
    ring
  · change (NonemptyInterval.markovSub (a + b) (NonemptyInterval.pure (r + s))).snd =
      (NonemptyInterval.markovSub a (NonemptyInterval.pure r)).snd +
        (NonemptyInterval.markovSub b (NonemptyInterval.pure s)).snd
    rw [snd_markovSub_pure, snd_markovSub_pure, snd_markovSub_pure]
    change a.snd + b.snd - (r + s) = a.snd - r + (b.snd - s)
    ring

theorem markovSub_pure_comm (a b : NonemptyInterval ℝ) (r : ℝ) :
    NonemptyInterval.markovSub (NonemptyInterval.markovSub a (NonemptyInterval.pure r)) b =
      NonemptyInterval.markovSub (NonemptyInterval.markovSub a b) (NonemptyInterval.pure r) := by
  ext
  · rw [NonemptyInterval.fst_markovSub, fst_markovSub_pure, fst_markovSub_pure, snd_markovSub_pure,
      NonemptyInterval.fst_markovSub]
    rcases le_total (a.fst - b.fst) (a.snd - b.snd) with h | h
    · have h' : a.fst - r - b.fst ≤ a.snd - r - b.snd := by linarith
      rw [min_eq_left h', min_eq_left h]
      ring
    · have h' : a.snd - r - b.snd ≤ a.fst - r - b.fst := by linarith
      rw [min_eq_right h', min_eq_right h]
      ring
  · rw [NonemptyInterval.snd_markovSub, snd_markovSub_pure, fst_markovSub_pure, snd_markovSub_pure,
      NonemptyInterval.snd_markovSub]
    rcases le_total (a.fst - b.fst) (a.snd - b.snd) with h | h
    · have h' : a.fst - r - b.fst ≤ a.snd - r - b.snd := by linarith
      rw [max_eq_right h', max_eq_right h]
      ring
    · have h' : a.snd - r - b.snd ≤ a.fst - r - b.fst := by linarith
      rw [max_eq_left h', max_eq_left h]
      ring

theorem length_smul (c : ℝ) (a : NonemptyInterval ℝ) :
    (c • a).length = |c| * a.length := by
  rw [NonemptyInterval.length, NonemptyInterval.length]
  rcases le_total 0 c with hc | hc
  · rw [NonemptyInterval.smul_of_nonneg hc, abs_of_nonneg hc]
    change c * a.snd - c * a.fst = c * (a.snd - a.fst)
    ring
  · rw [NonemptyInterval.smul_of_nonpos hc, abs_of_nonpos hc]
    change c * a.fst - c * a.snd = -c * (a.snd - a.fst)
    ring

theorem fst_markovSub_of_length_le {a b : NonemptyInterval ℝ} (h : a.length ≤ b.length) :
    (NonemptyInterval.markovSub b a).fst = b.fst - a.fst := by
  rw [NonemptyInterval.fst_markovSub]
  apply min_eq_left
  rw [NonemptyInterval.length, NonemptyInterval.length] at h
  linarith

theorem snd_markovSub_of_length_le {a b : NonemptyInterval ℝ} (h : a.length ≤ b.length) :
    (NonemptyInterval.markovSub b a).snd = b.snd - a.snd := by
  rw [NonemptyInterval.snd_markovSub]
  apply max_eq_right
  rw [NonemptyInterval.length, NonemptyInterval.length] at h
  linarith

theorem fst_markovSub_of_length_ge {a b : NonemptyInterval ℝ} (h : b.length ≤ a.length) :
    (NonemptyInterval.markovSub b a).fst = b.snd - a.snd := by
  rw [NonemptyInterval.fst_markovSub]
  apply min_eq_right
  rw [NonemptyInterval.length, NonemptyInterval.length] at h
  linarith

theorem snd_markovSub_of_length_ge {a b : NonemptyInterval ℝ} (h : b.length ≤ a.length) :
    (NonemptyInterval.markovSub b a).snd = b.fst - a.fst := by
  rw [NonemptyInterval.snd_markovSub]
  apply max_eq_left
  rw [NonemptyInterval.length, NonemptyInterval.length] at h
  linarith

theorem markovSub_add_cancel_of_length_le {a b : NonemptyInterval ℝ}
    (h : a.length ≤ b.length) :
    NonemptyInterval.markovSub b a + a = b := by
  ext
  · change (NonemptyInterval.markovSub b a).fst + a.fst = b.fst
    rw [fst_markovSub_of_length_le h]
    ring
  · change (NonemptyInterval.markovSub b a).snd + a.snd = b.snd
    rw [snd_markovSub_of_length_le h]
    ring

theorem markovSub_ivDot_of_length_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    {G H : Fin n → NonemptyInterval ℝ} (h : ∀ i, (H i).length ≤ (G i).length) :
    NonemptyInterval.markovSub (ivDot v G) (ivDot v H) =
      ivDot v (fun i ↦ NonemptyInterval.markovSub (G i) (H i)) := by
  have hterm : ∀ i : Fin n, (v i • H i).length ≤ (v i • G i).length := fun i ↦ by
    rw [length_smul, length_smul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg (v i))
  have hsum_le : (ivDot v H).length ≤ (ivDot v G).length := by
    rw [ivDot_def, ivDot_def, NonemptyInterval.length_sum, NonemptyInterval.length_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hfsts : ∀ s : Finset (Fin n),
      (∑ i ∈ s, v i • NonemptyInterval.markovSub (G i) (H i)).fst =
        (∑ i ∈ s, v i • G i).fst - (∑ i ∈ s, v i • H i).fst := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
      change (v i • NonemptyInterval.markovSub (G i) (H i)).fst + _ =
        ((v i • G i).fst + _) - ((v i • H i).fst + _)
      rw [NonemptyInterval.smul_markovSub, fst_markovSub_of_length_le (hterm i), ih]
      ring
  have hsnds : ∀ s : Finset (Fin n),
      (∑ i ∈ s, v i • NonemptyInterval.markovSub (G i) (H i)).snd =
        (∑ i ∈ s, v i • G i).snd - (∑ i ∈ s, v i • H i).snd := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
      change (v i • NonemptyInterval.markovSub (G i) (H i)).snd + _ =
        ((v i • G i).snd + _) - ((v i • H i).snd + _)
      rw [NonemptyInterval.smul_markovSub, snd_markovSub_of_length_le (hterm i), ih]
      ring
  ext
  · rw [fst_markovSub_of_length_le hsum_le, ivDot_def, ivDot_def, ivDot_def,
      ← hfsts Finset.univ]
  · rw [snd_markovSub_of_length_le hsum_le, ivDot_def, ivDot_def, ivDot_def,
      ← hsnds Finset.univ]

theorem isClosed_compLe_left (b : NonemptyInterval ℝ) :
    IsClosed {a : NonemptyInterval ℝ | NonemptyInterval.compLe a b} := by
  have h1 : IsClosed {a : NonemptyInterval ℝ | a.fst ≤ b.fst} :=
    isClosed_le NonemptyInterval.continuous_fst continuous_const
  have h2 : IsClosed {a : NonemptyInterval ℝ | a.snd ≤ b.snd} :=
    isClosed_le NonemptyInterval.continuous_snd continuous_const
  exact h1.inter h2

theorem isClosed_compLe_right (a : NonemptyInterval ℝ) :
    IsClosed {b : NonemptyInterval ℝ | NonemptyInterval.compLe a b} := by
  have h1 : IsClosed {b : NonemptyInterval ℝ | a.fst ≤ b.fst} :=
    isClosed_le continuous_const NonemptyInterval.continuous_fst
  have h2 : IsClosed {b : NonemptyInterval ℝ | a.snd ≤ b.snd} :=
    isClosed_le continuous_const NonemptyInterval.continuous_snd
  exact h1.inter h2

@[continuity, fun_prop]
theorem continuous_ivDot_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun G : Fin n → NonemptyInterval ℝ ↦ ivDot v G) := by
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun G : Fin n → NonemptyInterval ℝ ↦ ∑ i ∈ s, v i • G i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hterm : Continuous (fun G : Fin n → NonemptyInterval ℝ ↦ v i • G i) :=
        NonemptyInterval.continuous_smul.comp (continuous_const.prodMk (continuous_apply i))
      exact NonemptyInterval.continuous_add.comp (hterm.prodMk ih)
  simpa only [ivDot_def] using hsum Finset.univ

@[continuity, fun_prop]
theorem continuous_ivDot_left {n : ℕ} (G : Fin n → NonemptyInterval ℝ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ivDot v G) := by
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, v i • G i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hterm : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ v i • G i) :=
        NonemptyInterval.continuous_smul.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).prodMk continuous_const)
      exact NonemptyInterval.continuous_add.comp (hterm.prodMk ih)
  simpa only [ivDot_def] using hsum Finset.univ

/-! ### Section 2.2: Concavity, continuity, and Section 2 Example -/

/-- An interval-valued function `Φ` is concave on `Y` if and only if both endpoint functions
`y ↦ (Φ y).fst` and `y ↦ (Φ y).snd` are concave on `Y`. -/
theorem isConcaveIVF_iff_endpoints {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} :
    IsConcaveIVF Y Φ ↔
      ConcaveOn ℝ Y (fun y ↦ (Φ y).fst) ∧ ConcaveOn ℝ Y (fun y ↦ (Φ y).snd) := by
  rw [isConcaveIVF_def]
  constructor
  · rintro ⟨hconv, hle⟩
    refine ⟨⟨hconv, ?_⟩, ⟨hconv, ?_⟩⟩
    · intro x hx y hy a b ha hb hab
      have h := hle hx hy ha hb hab
      rw [NonemptyInterval.compLe_def] at h
      simpa [NonemptyInterval.smul_of_nonneg ha, NonemptyInterval.smul_of_nonneg hb,
        smul_eq_mul] using h.1
    · intro x hx y hy a b ha hb hab
      have h := hle hx hy ha hb hab
      rw [NonemptyInterval.compLe_def] at h
      simpa [NonemptyInterval.smul_of_nonneg ha, NonemptyInterval.smul_of_nonneg hb,
        smul_eq_mul] using h.2
  · rintro ⟨⟨hconv, h1⟩, ⟨_, h2⟩⟩
    refine ⟨hconv, fun y₁ hy₁ y₂ hy₂ β₁ β₂ hβ₁ hβ₂ hsum ↦ ?_⟩
    rw [NonemptyInterval.compLe_def]
    have hfst := h1 hy₁ hy₂ hβ₁ hβ₂ hsum
    have hsnd := h2 hy₁ hy₂ hβ₁ hβ₂ hsum
    simpa [NonemptyInterval.smul_of_nonneg hβ₁, NonemptyInterval.smul_of_nonneg hβ₂,
      smul_eq_mul] using And.intro hfst hsnd

/-- Counterexample showing `y ↦ M^T ⊙ y ⊖_{gH} ‖y‖` need not be globally concave on `ℝ¹`:
for `M = [0, 10]`, concavity fails across `y₁ = 1` and `y₂ = -1`. -/
theorem not_isConcaveIVF_ivDot_sub_norm :
    ∃ M : Fin 1 → NonemptyInterval ℝ,
      ¬ IsConcaveIVF (univ : Set (EuclideanSpace ℝ (Fin 1)))
        (fun y ↦ NonemptyInterval.markovSub (ivDot y M) (NonemptyInterval.pure ‖y‖)) := by
  let M : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(0, 10), by norm_num⟩
  refine ⟨M, fun h ↦ ?_⟩
  rw [isConcaveIVF_def] at h
  let y₁ : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let y₂ : EuclideanSpace ℝ (Fin 1) := !₂[-1]
  have hle := h.2 (mem_univ y₁) (mem_univ y₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ = 0 := by
    ext i
    fin_cases i
    simp [y₁, y₂]
  have hn1 : ‖y₁‖ = 1 := by
    have h1 : y₁ = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i
      fin_cases i
      simp [y₁]
    rw [h1, PiLp.norm_single, norm_one]
  have hn2 : ‖y₂‖ = 1 := by
    have h2 : y₂ = EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) := by
      ext i
      fin_cases i
      simp [y₂]
    rw [h2, PiLp.norm_single, norm_neg, norm_one]
  rw [hmid, ivDot_zero_left, norm_zero, NonemptyInterval.pure_zero,
    NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def] at hle
  have hsnd := hle.2
  simp only [NonemptyInterval.smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    NonemptyInterval.toProd_add, Prod.snd_add, snd_markovSub_pure, ivDot_finOne,
    NonemptyInterval.snd_smul, M, hn1, hn2] at hsnd
  have hy10 : y₁ 0 = 1 := by simp [y₁]
  have hy20 : y₂ 0 = -1 := by simp [y₂]
  rw [hy10, hy20] at hsnd
  norm_num at hsnd

/-- On any fixed sign-pattern orthant `{y | ∀ i, if s i then 0 ≤ y i else y i ≤ 0}`,
`y ↦ M^T ⊙ y ⊖_{gH} ‖y‖` is a concave interval-valued function. -/
theorem isConcaveIVF_ivDot_sub_norm_orthant {n : ℕ} (M : Fin n → NonemptyInterval ℝ)
    (s : Fin n → Bool) :
    IsConcaveIVF {y : EuclideanSpace ℝ (Fin n) | ∀ i, if s i then 0 ≤ y i else y i ≤ 0}
      (fun y ↦ NonemptyInterval.markovSub (ivDot y M) (NonemptyInterval.pure ‖y‖)) := by
  have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin n) | ∀ i, if s i then 0 ≤ y i else y i ≤ 0} := by
    intro x hx y hy a b ha hb _ i
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hxi := hx i
    have hyi := hy i
    cases hsi : s i
    · simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hxi hyi ⊢
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hxi)
        (mul_nonpos_of_nonneg_of_nonpos hb hyi)
    · simp only [hsi, ↓reduceIte] at hxi hyi ⊢
      exact add_nonneg (mul_nonneg ha hxi) (mul_nonneg hb hyi)
  rw [isConcaveIVF_def]
  refine ⟨hconv, fun y₁ hy₁ y₂ hy₂ β₁ β₂ hβ₁ hβ₂ hsum ↦ ?_⟩
  have hnorm : ‖β₁ • y₁ + β₂ • y₂‖ ≤ β₁ * ‖y₁‖ + β₂ * ‖y₂‖ := by
    calc ‖β₁ • y₁ + β₂ • y₂‖ ≤ ‖β₁ • y₁‖ + ‖β₂ • y₂‖ := norm_add_le _ _
      _ = β₁ * ‖y₁‖ + β₂ * ‖y₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ₁, Real.norm_of_nonneg hβ₂]
  have hcomb := hconv hy₁ hy₂ hβ₁ hβ₂ hsum
  have hdot_eq : ivDot (β₁ • y₁ + β₂ • y₂) M = β₁ • ivDot y₁ M + β₂ • ivDot y₂ M := by
    simp only [ivDot_def, NonemptyInterval.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      ← NonemptyInterval.mul_smul_real, ← NonemptyInterval.mul_smul_real]
    have h1 := hy₁ i
    have h2 := hy₂ i
    have hmul : 0 ≤ (β₁ * y₁ i) * (β₂ * y₂ i) := by
      cases hsi : s i
      · simp only [hsi, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hβ₁ h1)
          (mul_nonpos_of_nonneg_of_nonpos hβ₂ h2)
      · simp only [hsi, ↓reduceIte] at h1 h2
        exact mul_nonneg (mul_nonneg hβ₁ h1) (mul_nonneg hβ₂ h2)
    exact NonemptyInterval.add_smul_of_mul_nonneg hmul (M i)
  rw [hdot_eq, NonemptyInterval.compLe_def]
  simp only [NonemptyInterval.smul_of_nonneg hβ₁, NonemptyInterval.smul_of_nonneg hβ₂,
    fst_markovSub_pure, snd_markovSub_pure, NonemptyInterval.toProd_add,
    Prod.fst_add, Prod.snd_add]
  constructor <;> linarith

theorem isGHContinuousAt_iff_continuousWithinAt {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    IsGHContinuousAt Φ Y u ↔ ContinuousWithinAt Φ Y u := by
  rw [isGHContinuousAt_def, ContinuousWithinAt, Metric.tendsto_nhds, Metric.tendsto_nhds]
  simp only [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff, mem_preimage,
    dist_zero_right, ← NonemptyInterval.norm_eq_dist_zero, NonemptyInterval.norm_markovSub]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun y hyu hy ↦ ?_⟩
    have h1 := hball (y := y - u) (by simpa [dist_eq_norm] using hyu)
      (by simpa [add_sub_cancel] using hy)
    simpa [add_sub_cancel] using h1
  · intro h ε hε
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun d hd hmem ↦ ?_⟩
    exact hball (y := u + d) (by simpa [dist_eq_norm] using hd) hmem

/-- `Φ` is `gH`-continuous on `Y` if and only if both endpoint functions `y ↦ (Φ y).fst` and
`y ↦ (Φ y).snd` are continuous on `Y`. -/
theorem isGHContinuousOn_iff_endpoints {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) :
    IsGHContinuousOn Φ Y ↔
      ContinuousOn (fun y ↦ (Φ y).fst) Y ∧ ContinuousOn (fun y ↦ (Φ y).snd) Y := by
  simp only [isGHContinuousOn_def, isGHContinuousAt_iff_continuousWithinAt, ContinuousOn]
  refine ⟨fun h ↦ ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩, fun ⟨h1, h2⟩ u hu ↦ ?_⟩
  · exact (NonemptyInterval.continuous_fst.continuousAt.comp_continuousWithinAt (h u hu))
  · exact (NonemptyInterval.continuous_snd.continuousAt.comp_continuousWithinAt (h u hu))
  · rw [ContinuousWithinAt, NonemptyInterval.tendsto_iff_endpoints]
    exact ⟨h1 u hu, h2 u hu⟩

/-- Every interval-vector pairing `h ↦ ivDot h G` is a linear IVF (`IsGHLinearIVF`). -/
theorem isGHLinearIVF_ivDot {n : ℕ} (G : Fin n → NonemptyInterval ℝ) :
    IsGHLinearIVF (fun h : EuclideanSpace ℝ (Fin n) ↦ ivDot h G) := by
  rw [isGHLinearIVF_def]
  exact ⟨G, fun _ ↦ rfl⟩

/-- Every `IsGHLinearIVF` is continuous (`gH`-continuous on `ℝ^n`). -/
theorem IsGHLinearIVF.continuous {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} (hL : IsGHLinearIVF L) :
    Continuous L := by
  obtain ⟨G, hG⟩ := (isGHLinearIVF_def L).mp hL
  have heq : L = fun h ↦ ivDot h G := funext hG
  rw [heq]
  exact continuous_ivDot_left G

/-- Every `IsGHLinearIVF` is real-homogeneous: `L (c • h) = c • L h`. -/
theorem IsGHLinearIVF.map_smul {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} (hL : IsGHLinearIVF L)
    (c : ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    L (c • h) = c • L h := by
  obtain ⟨G, hG⟩ := (isGHLinearIVF_def L).mp hL
  rw [hG (c • h), hG h, ivDot_smul_left]

/-- Characterization of `IsGHLinearIVF` via standard-basis coordinate expansion
`L h = ∑ i, h i • L (single i 1)`. -/
theorem isGHLinearIVF_iff_sum_basis {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) :
    IsGHLinearIVF L ↔
      ∀ h : EuclideanSpace ℝ (Fin n),
        L h = ∑ i : Fin n, h i • L (EuclideanSpace.single i (1 : ℝ)) := by
  rw [isGHLinearIVF_def]
  constructor
  · rintro ⟨G, hG⟩ h
    rw [hG h, ivDot_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdot : ivDot (EuclideanSpace.single i (1 : ℝ)) G = G i := by
      simp [ivDot_def, PiLp.single_apply]
    rw [hG (EuclideanSpace.single i (1 : ℝ)), hdot]
  · intro hsum
    refine ⟨fun i ↦ L (EuclideanSpace.single i (1 : ℝ)), fun h ↦ ?_⟩
    rw [hsum h, ivDot_def]

/-! ### Section 2.3: Interval inequalities, Markov difference identities, convergence, inf/sup -/

/-- For `W, Y, Z ∈ I(ℝ)` and any `ε : ℝ`, `[ε, ε] ≤ᵢ (W ⊖_{gH} Y) ⊖_{gH} Z` implies
`Z ⊕ [ε, ε] ≤ᵢ W ⊖_{gH} Y`. -/
theorem compLe_markovSub_of_pure_compLe {W Y Z : NonemptyInterval ℝ} {ε : ℝ}
    (h : NonemptyInterval.compLe (NonemptyInterval.pure ε)
      (NonemptyInterval.markovSub (NonemptyInterval.markovSub W Y) Z)) :
    NonemptyInterval.compLe (Z + NonemptyInterval.pure ε) (NonemptyInterval.markovSub W Y) := by
  rw [pure_compLe_iff, NonemptyInterval.fst_markovSub, le_min_iff] at h
  rw [NonemptyInterval.compLe_def, NonemptyInterval.toProd_add, Prod.fst_add, Prod.snd_add,
    NonemptyInterval.pure_fst, NonemptyInterval.pure_snd]
  exact ⟨by linarith, by linarith⟩

/-- Set inclusion `(X ⊕ Y) ⊖_{gH} (Z ⊕ W) ⊆ (X ⊖_{gH} Z) ⊕ (Y ⊖_{gH} W)` for compact intervals. -/
theorem markovSub_add_subset_add_markovSub (X Y Z W : NonemptyInterval ℝ) :
    ((NonemptyInterval.markovSub (X + Y) (Z + W) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ((NonemptyInterval.markovSub X Z + NonemptyInterval.markovSub Y W :
        NonemptyInterval ℝ) : Set ℝ) := by
  rw [NonemptyInterval.coe_subset_coe, NonemptyInterval.le_def]
  simp only [NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub,
    NonemptyInterval.toProd_add, Prod.fst_add, Prod.snd_add]
  refine ⟨?_, ?_⟩
  · have hmin1 : min (X.fst - Z.fst) (X.snd - Z.snd) + min (Y.fst - W.fst) (Y.snd - W.snd) ≤
        (X.fst + Y.fst) - (Z.fst + W.fst) := by
      linarith [min_le_left (X.fst - Z.fst) (X.snd - Z.snd),
        min_le_left (Y.fst - W.fst) (Y.snd - W.snd)]
    have hmin2 : min (X.fst - Z.fst) (X.snd - Z.snd) + min (Y.fst - W.fst) (Y.snd - W.snd) ≤
        (X.snd + Y.snd) - (Z.snd + W.snd) := by
      linarith [min_le_right (X.fst - Z.fst) (X.snd - Z.snd),
        min_le_right (Y.fst - W.fst) (Y.snd - W.snd)]
    exact le_min hmin1 hmin2
  · have hmax1 : (X.fst + Y.fst) - (Z.fst + W.fst) ≤
        max (X.fst - Z.fst) (X.snd - Z.snd) + max (Y.fst - W.fst) (Y.snd - W.snd) := by
      linarith [le_max_left (X.fst - Z.fst) (X.snd - Z.snd),
        le_max_left (Y.fst - W.fst) (Y.snd - W.snd)]
    have hmax2 : (X.snd + Y.snd) - (Z.snd + W.snd) ≤
        max (X.fst - Z.fst) (X.snd - Z.snd) + max (Y.fst - W.fst) (Y.snd - W.snd) := by
      linarith [le_max_right (X.fst - Z.fst) (X.snd - Z.snd),
        le_max_right (Y.fst - W.fst) (Y.snd - W.snd)]
    exact max_le hmax1 hmax2

/-- Double-negation identity
`0 ⊖_{gH} (((-1 • W) ⊖_{gH} (-1 • Y)) ⊖_{gH} (-1 • Z)) = (W ⊖_{gH} Y) ⊖_{gH} Z`. -/
theorem zero_markovSub_neg_eq (W Y Z : NonemptyInterval ℝ) :
    NonemptyInterval.markovSub 0
      (NonemptyInterval.markovSub
        (NonemptyInterval.markovSub ((-1 : ℝ) • W) ((-1 : ℝ) • Y))
        ((-1 : ℝ) • Z)) =
      NonemptyInterval.markovSub (NonemptyInterval.markovSub W Y) Z := by
  rw [neg_one_smul_markovSub, neg_one_smul_markovSub, NonemptyInterval.zero_markovSub,
    ← NonemptyInterval.mul_smul_real]
  norm_num

/-- Right `gH`-subtraction monotonicity from `0`:
`0 ≤ᵢ X ⊖_{gH} Y → 0 ⊖_{gH} Z ≤ᵢ (X ⊖_{gH} Y) ⊖_{gH} Z`. -/
theorem markovSub_zero_compLe_of_zero_compLe {X Y : NonemptyInterval ℝ} (Z : NonemptyInterval ℝ)
    (h : NonemptyInterval.compLe 0 (NonemptyInterval.markovSub X Y)) :
    NonemptyInterval.compLe (NonemptyInterval.markovSub 0 Z)
      (NonemptyInterval.markovSub (NonemptyInterval.markovSub X Y) Z) :=
  compLe_markovSub_right h

/-- Right `gH`-subtraction monotonicity:
`Z ≤ᵢ X ⊖_{gH} Y → Z ⊖_{gH} W ≤ᵢ (X ⊖_{gH} Y) ⊖_{gH} W`. -/
theorem markovSub_compLe_markovSub_of_compLe {X Y Z : NonemptyInterval ℝ} (W : NonemptyInterval ℝ)
    (h : NonemptyInterval.compLe Z (NonemptyInterval.markovSub X Y)) :
    NonemptyInterval.compLe (NonemptyInterval.markovSub Z W)
      (NonemptyInterval.markovSub (NonemptyInterval.markovSub X Y) W) :=
  compLe_markovSub_right h

/-- Symmetry of pure upper/lower bounds on `gH`-differences:
`X ⊖_{gH} Y ≤ᵢ [L, L] → [-L, -L] ≤ᵢ Y ⊖_{gH} X`. -/
theorem pure_neg_compLe_markovSub_symm {X Y : NonemptyInterval ℝ} {L : ℝ}
    (h : NonemptyInterval.compLe (NonemptyInterval.markovSub X Y) (NonemptyInterval.pure L)) :
    NonemptyInterval.compLe (NonemptyInterval.pure (-L)) (NonemptyInterval.markovSub Y X) := by
  rw [compLe_pure_iff_snd, NonemptyInterval.snd_markovSub, max_le_iff] at h
  rw [pure_compLe_iff, NonemptyInterval.fst_markovSub, le_min_iff]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Shifting a pure lower bound across `gH`-subtraction:
`[-γ, -γ] ≤ᵢ X ⊖_{gH} Y → Y ⊖_{gH} [γ, γ] ≤ᵢ X`. -/
theorem markovSub_pure_compLe_of_pure_neg_compLe {X Y : NonemptyInterval ℝ} {γ : ℝ}
    (h : NonemptyInterval.compLe (NonemptyInterval.pure (-γ)) (NonemptyInterval.markovSub X Y)) :
    NonemptyInterval.compLe (NonemptyInterval.markovSub Y (NonemptyInterval.pure γ)) X := by
  rw [pure_compLe_iff, NonemptyInterval.fst_markovSub, le_min_iff] at h
  rw [NonemptyInterval.compLe_def, fst_markovSub_pure, snd_markovSub_pure]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Adjunction-like inequality `Z ≤ᵢ X ⊕ Y → Z ⊖_{gH} Y ≤ᵢ X`. -/
theorem markovSub_compLe_of_compLe_add {X Y Z : NonemptyInterval ℝ}
    (h : NonemptyInterval.compLe Z (X + Y)) :
    NonemptyInterval.compLe (NonemptyInterval.markovSub Z Y) X := by
  rw [NonemptyInterval.compLe_def] at h ⊢
  simp only [NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub,
    NonemptyInterval.toProd_add, Prod.fst_add, Prod.snd_add] at h ⊢
  refine ⟨min_le_of_left_le (by linarith [h.1]), max_le ?_ ?_⟩
  · linarith [h.1, X.fst_le_snd]
  · linarith [h.2]

/-- Equivalence between product-topology convergence in `I(ℝ)^n` and convergence of the paper's
`ℓ¹` `gH`-difference norm `ivVecNorm (fun j ↦ M k j ⊖_{gH} M₀ j) → 0`. -/
theorem tendsto_ivVec_iff_ivVecNorm_markovSub {n : ℕ} {α : Type*} {l : Filter α}
    {M : α → Fin n → NonemptyInterval ℝ} {M₀ : Fin n → NonemptyInterval ℝ} :
    Tendsto M l (𝓝 M₀) ↔
      Tendsto (fun k ↦ ivVecNorm (fun j ↦ NonemptyInterval.markovSub (M k j) (M₀ j))) l (𝓝 0) := by
  rw [tendsto_pi_nhds]
  constructor
  · intro h
    have hterm : ∀ j : Fin n,
        Tendsto (fun k ↦ ‖NonemptyInterval.markovSub (M k j) (M₀ j)‖) l (𝓝 0) := fun j ↦ by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (h j) ε hε] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (NonemptyInterval.norm_nonneg _),
        NonemptyInterval.norm_markovSub]
      exact hk
    have hsum : ∀ s : Finset (Fin n),
        Tendsto (fun k ↦ ∑ j ∈ s, ‖NonemptyInterval.markovSub (M k j) (M₀ j)‖) l (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | insert j s hj ih =>
        simpa [Finset.sum_insert hj] using (hterm j).add ih
    simpa only [ivVecNorm_def] using hsum Finset.univ
  · intro h j
    rw [Metric.tendsto_nhds] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ivVecNorm_nonneg _)] at hk
    have hj : ‖NonemptyInterval.markovSub (M k j) (M₀ j)‖ ≤
        ivVecNorm (fun i ↦ NonemptyInterval.markovSub (M k i) (M₀ i)) := by
      rw [ivVecNorm_def]
      exact Finset.single_le_sum (f := fun i ↦ ‖NonemptyInterval.markovSub (M k i) (M₀ i)‖)
        (fun i _ ↦ NonemptyInterval.norm_nonneg _) (Finset.mem_univ j)
    rw [← NonemptyInterval.norm_markovSub]
    exact lt_of_le_of_lt hj hk

/-- Convergence in `I(ℝ)^n` is equivalent to componentwise endpoint convergence in `ℝ`. -/
theorem tendsto_ivVec_iff_endpoints {n : ℕ} {α : Type*} {l : Filter α}
    {M : α → Fin n → NonemptyInterval ℝ} {M₀ : Fin n → NonemptyInterval ℝ} :
    Tendsto M l (𝓝 M₀) ↔
      ∀ j : Fin n,
        Tendsto (fun k ↦ (M k j).fst) l (𝓝 (M₀ j).fst) ∧
          Tendsto (fun k ↦ (M k j).snd) l (𝓝 (M₀ j).snd) := by
  rw [tendsto_pi_nhds]
  refine forall_congr' fun j ↦ ?_
  exact NonemptyInterval.tendsto_iff_endpoints

/-- `intervalInf` is the `ExtendedInterval` infimum of `{.finite (a i) | i}` when bounded below
and `ι` is nonempty. -/
theorem isExtInf_intervalInf {ι : Type*} [Nonempty ι] (a : ι → NonemptyInterval ℝ)
    (h_bdd : BddBelow (range fun i ↦ (a i).fst)) :
    IsExtInf {X : ExtendedInterval | ∃ i, X = .finite (a i)}
      (.finite (intervalInf a h_bdd)) := by
  have h_bdd_snd : BddBelow (range fun i ↦ (a i).snd) := by
    obtain ⟨b, hb⟩ := h_bdd
    exact ⟨b, by
      rintro _ ⟨j, rfl⟩
      exact le_trans (hb ⟨j, rfl⟩) (a j).fst_le_snd⟩
  rw [isExtInf_def, isExtLowerBound_def]
  constructor
  · rintro _ ⟨i, rfl⟩
    rw [compLeExt_finite_iff, NonemptyInterval.compLe_def, fst_intervalInf, snd_intervalInf]
    exact ⟨ciInf_le h_bdd i, ciInf_le h_bdd_snd i⟩
  · intro Z hZ
    rw [isExtLowerBound_def] at hZ
    cases Z with
    | negInf => exact compLeExt_negInf_left _
    | posInf =>
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact absurd (hZ (.finite (a i₀)) ⟨i₀, rfl⟩) (not_compLeExt_posInf_finite _)
    | finite z =>
      rw [compLeExt_finite_iff, NonemptyInterval.compLe_def, fst_intervalInf, snd_intervalInf]
      refine ⟨le_ciInf fun i ↦ ?_, le_ciInf fun i ↦ ?_⟩
      · have hi := hZ (.finite (a i)) ⟨i, rfl⟩
        rw [compLeExt_finite_iff, NonemptyInterval.compLe_def] at hi
        exact hi.1
      · have hi := hZ (.finite (a i)) ⟨i, rfl⟩
        rw [compLeExt_finite_iff, NonemptyInterval.compLe_def] at hi
        exact hi.2

/-- `intervalSup` is the `ExtendedInterval` supremum of `{.finite (a i) | i}` when bounded above
and `ι` is nonempty. -/
theorem isExtSup_intervalSup {ι : Type*} [Nonempty ι] (a : ι → NonemptyInterval ℝ)
    (h_bdd : BddAbove (range fun i ↦ (a i).snd)) :
    IsExtSup {X : ExtendedInterval | ∃ i, X = .finite (a i)}
      (.finite (intervalSup a h_bdd)) := by
  have h_bdd_fst : BddAbove (range fun i ↦ (a i).fst) := by
    obtain ⟨b, hb⟩ := h_bdd
    exact ⟨b, by
      rintro _ ⟨j, rfl⟩
      exact le_trans (a j).fst_le_snd (hb ⟨j, rfl⟩)⟩
  rw [isExtSup_def, isExtUpperBound_def]
  constructor
  · rintro _ ⟨i, rfl⟩
    rw [compLeExt_finite_iff, NonemptyInterval.compLe_def, fst_intervalSup, snd_intervalSup]
    exact ⟨le_ciSup h_bdd_fst i, le_ciSup h_bdd i⟩
  · intro Z hZ
    rw [isExtUpperBound_def] at hZ
    cases Z with
    | posInf => exact compLeExt_posInf_right _
    | negInf =>
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact absurd (hZ (.finite (a i₀)) ⟨i₀, rfl⟩) (not_compLeExt_finite_negInf _)
    | finite z =>
      rw [compLeExt_finite_iff, NonemptyInterval.compLe_def, fst_intervalSup, snd_intervalSup]
      refine ⟨ciSup_le fun i ↦ ?_, ciSup_le fun i ↦ ?_⟩
      · have hi := hZ (.finite (a i)) ⟨i, rfl⟩
        rw [compLeExt_finite_iff, NonemptyInterval.compLe_def] at hi
        exact hi.1
      · have hi := hZ (.finite (a i)) ⟨i, rfl⟩
        rw [compLeExt_finite_iff, NonemptyInterval.compLe_def] at hi
        exact hi.2

/-! ### Interval-vector norm bound and Fréchet calculus bridges -/

theorem norm_ivDot_le {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (C : Fin n → NonemptyInterval ℝ) :
    ‖ivDot y C‖ ≤ ‖y‖ * ivVecNorm C := by
  have htri : ∀ s : Finset (Fin n), ‖∑ i ∈ s, y i • C i‖ ≤ ∑ i ∈ s, ‖y i • C i‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have hadd : ∀ a b : NonemptyInterval ℝ, ‖a + b‖ ≤ ‖a‖ + ‖b‖ := fun a b ↦ by
        simp only [NonemptyInterval.norm_eq, NonemptyInterval.toProd_add, Prod.fst_add,
          Prod.snd_add, max_le_iff]
        exact ⟨(abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)),
          (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))⟩
      exact (hadd _ _).trans (add_le_add (le_refl _) ih)
  calc ‖ivDot y C‖
      ≤ ∑ i : Fin n, ‖y i • C i‖ := by simpa [ivDot_def] using htri Finset.univ
    _ = ∑ i : Fin n, |y i| * ‖C i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ NonemptyInterval.norm_smul (y i) (C i)
    _ ≤ ∑ i : Fin n, ‖y‖ * ‖C i‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le y i) (NonemptyInterval.norm_nonneg _)
    _ = ‖y‖ * ivVecNorm C := by rw [← Finset.mul_sum, ivVecNorm_def]

/-- Lower norm bound `-‖y‖ ‖C‖_{I(ℝ)^n} ≤ ‖y^T ⊙ C‖_{I(ℝ)}` for interval-vector pairings. -/
theorem neg_norm_mul_ivVecNorm_le_norm_ivDot {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (C : Fin n → NonemptyInterval ℝ) :
    -(‖y‖ * ivVecNorm C) ≤ ‖ivDot y C‖ := by
  have h0 : 0 ≤ ‖y‖ * ivVecNorm C := mul_nonneg (norm_nonneg y) (ivVecNorm_nonneg C)
  linarith [NonemptyInterval.norm_nonneg (ivDot y C)]

/-- Pure-interval lower bound `[-(‖y‖ * ivVecNorm C), -(‖y‖ * ivVecNorm C)] ≤ᵢ y^T ⊙ C`. -/
theorem pure_neg_norm_mul_ivVecNorm_compLe_ivDot {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (C : Fin n → NonemptyInterval ℝ) :
    NonemptyInterval.compLe (NonemptyInterval.pure (-(‖y‖ * ivVecNorm C))) (ivDot y C) := by
  rw [pure_compLe_iff]
  have h1 := (abs_le.mp ((NonemptyInterval.abs_fst_le_norm (ivDot y C)).trans
    (norm_ivDot_le y C))).1
  exact h1

/-- Bridge between `HasGHFrechetDerivAt` and `NonemptyInterval.HasMarkovFDerivAt`. -/
theorem hasGHFrechetDerivAt_iff_hasMarkovFDerivAt {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) (G : Fin n → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    HasGHFrechetDerivAt Φ G Y u ↔
      u ∈ Y ∧ IsOpen Y ∧ NonemptyInterval.HasMarkovFDerivAt Φ G u := by
  rw [hasGHFrechetDerivAt_def, NonemptyInterval.hasMarkovFDerivAt_def]
  constructor
  · rintro ⟨hu, hopen, hlim⟩
    refine ⟨hu, hopen, fun i ↦ ?_, ?_⟩
    · rw [NonemptyInterval.hasIntervalPartialDerivAt_def,
        NonemptyInterval.hasMarkovLineDerivAt_def,
        NonemptyInterval.hasMarkovDerivAt_iff_tendsto_dist]
      have hmap : Tendsto (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuous_id.smul continuous_const |>.tendsto 0).congr'
          (Eventually.of_forall fun _ ↦ rfl) |>.mono_left nhdsWithin_le_nhds |>.trans (by simp),
          ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        exact smul_ne_zero ht (by simp)
      refine (hlim.comp hmap).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      dsimp only [Function.comp_def]
      have hnorm : ‖t • EuclideanSpace.single i (1 : ℝ)‖ = |t| := by
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
      have hdot : ivDot (t • EuclideanSpace.single i (1 : ℝ)) G = t • G i := by
        simp [ivDot_def, PiLp.smul_apply, PiLp.single_apply]
      simp only [zero_add, _root_.zero_smul, add_zero]
      rw [hnorm, hdot, NonemptyInterval.norm_markovSub]
    · refine hlim.congr fun h ↦ ?_
      rw [NonemptyInterval.norm_markovSub, ivDot_def]
  · rintro ⟨hu, hopen, _, hlim⟩
    refine ⟨hu, hopen, hlim.congr fun h ↦ ?_⟩
    rw [NonemptyInterval.norm_markovSub, ivDot_def]

/-- Every `gH`-Fréchet differentiable IVF at `u` is `gH`-Gâteaux differentiable at `u` with the
same derivative `G`. -/
theorem HasGHFrechetDerivAt.hasGHGateauxDerivAt {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (h : HasGHFrechetDerivAt Φ G Y u) :
    HasGHGateauxDerivAt Φ G Y u := by
  obtain ⟨hu, hopen, hm⟩ := (hasGHFrechetDerivAt_iff_hasMarkovFDerivAt Φ G Y u).mp h
  rw [hasGHGateauxDerivAt_def]
  refine ⟨hu, hopen, fun v ↦ ?_⟩
  have hline := hm.hasMarkovLineDerivAt v
  rw [NonemptyInterval.hasMarkovLineDerivAt_def,
    NonemptyInterval.hasMarkovDerivAt_iff_tendsto_add_zero] at hline
  have hlim : Tendsto (fun β : ℝ ↦ β⁻¹ • NonemptyInterval.markovSub (Φ (u + β • v)) (Φ u))
      (𝓝[≠] 0) (𝓝 (ivDot v G)) := by
    simpa only [zero_add, _root_.zero_smul, add_zero, ← ivDot_def] using hline
  exact hlim.mono_left (nhdsGT_le_nhdsNE 0)

/-- Negating a `gH`-Fréchet differentiable IVF negates its `gH`-Fréchet derivative. -/
theorem hasGHFrechetDerivAt_neg {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (h : HasGHFrechetDerivAt Φ G Y u) :
    HasGHFrechetDerivAt (fun y ↦ (-1 : ℝ) • Φ y) (fun i ↦ (-1 : ℝ) • G i) Y u := by
  rw [hasGHFrechetDerivAt_def] at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.congr fun x ↦ ?_⟩
  have heq : NonemptyInterval.markovSub
      (NonemptyInterval.markovSub ((-1 : ℝ) • Φ (u + x)) ((-1 : ℝ) • Φ u))
      (ivDot x fun i ↦ (-1 : ℝ) • G i) =
      (-1 : ℝ) • NonemptyInterval.markovSub
        (NonemptyInterval.markovSub (Φ (u + x)) (Φ u)) (ivDot x G) := by
    rw [ivDot_smul_right, neg_one_smul_markovSub, neg_one_smul_markovSub]
  rw [heq, NonemptyInterval.norm_smul, abs_neg, abs_one, one_mul]

/-- If `Φ` is `gH`-Fréchet differentiable at `u` with derivative `G`, then
`-1 • G ∈ ∂^-_F (-1 • Φ)(u)`. -/
theorem neg_smul_mem_ghFrechetLowerSubdiff {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (h : HasGHFrechetDerivAt Φ G Y u) :
    (fun i ↦ (-1 : ℝ) • G i) ∈ ghFrechetLowerSubdiff (fun y ↦ (-1 : ℝ) • Φ y) Y u := by
  have hneg := hasGHFrechetDerivAt_neg h
  rw [hasGHFrechetDerivAt_def] at hneg
  have hmap : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ y - u) (𝓝[Y \ {u}] u) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsub : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ y - u) (𝓝 u) (𝓝 0) :=
        (continuous_sub_right u).tendsto' u 0 (sub_self u)
      exact hsub.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_ne_zero.mpr hy.2
  have hzero : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖y - u‖⁻¹ • NonemptyInterval.markovSub
        (NonemptyInterval.markovSub ((-1 : ℝ) • Φ y) ((-1 : ℝ) • Φ u))
        (ivDot (y - u) (fun i ↦ (-1 : ℝ) • G i)))
      (𝓝[Y \ {u}] u) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev := Metric.tendsto_nhds.mp (hneg.2.2.comp hmap) ε hε
    filter_upwards [hev] with y hy
    change dist (‖y - u‖⁻¹ * ‖NonemptyInterval.markovSub
      (NonemptyInterval.markovSub ((-1 : ℝ) • Φ (u + (y - u))) ((-1 : ℝ) • Φ u))
      (ivDot (y - u) (fun i ↦ (-1 : ℝ) • G i))‖) 0 < ε at hy
    rw [add_sub_cancel, dist_zero_right, Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (NonemptyInterval.norm_nonneg _))] at hy
    rw [← NonemptyInterval.norm_eq_dist_zero, NonemptyInterval.norm_smul, abs_inv, abs_norm]
    exact hy
  have hfst : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦
      ((‖y - u‖⁻¹ • NonemptyInterval.markovSub
        (NonemptyInterval.markovSub ((-1 : ℝ) • Φ y) ((-1 : ℝ) • Φ u))
        (ivDot (y - u) (fun i ↦ (-1 : ℝ) • G i))).fst : EReal))
      (𝓝[Y \ {u}] u) (𝓝 (0 : EReal)) := by
    have h1 := (NonemptyInterval.continuous_fst.tendsto 0).comp hzero
    exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp h1
  have hsnd : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦
      ((‖y - u‖⁻¹ • NonemptyInterval.markovSub
        (NonemptyInterval.markovSub ((-1 : ℝ) • Φ y) ((-1 : ℝ) • Φ u))
        (ivDot (y - u) (fun i ↦ (-1 : ℝ) • G i))).snd : EReal))
      (𝓝[Y \ {u}] u) (𝓝 (0 : EReal)) := by
    have h1 := (NonemptyInterval.continuous_snd.tendsto 0).comp hzero
    exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp h1
  rw [mem_ghFrechetLowerSubdiff]
  by_cases hbot : 𝓝[Y \ {u}] u = ⊥
  · simp [hbot]
  · have : NeBot (𝓝[Y \ {u}] u) := ⟨hbot⟩
    exact ⟨hfst.liminf_eq.ge, hsnd.liminf_eq.ge⟩

end Papers.arxiv_2210_01387

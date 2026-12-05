module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yukihiko Nakata, "Period two solution for a class of distributed delay differential equations",
arXiv:2207.13615v3 (2025-02-26), https://arxiv.org/abs/2207.13615v3. Original paper copyright
(c) 2022
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2207_13615.SeparableDefs

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Hamiltonian ODE Theory, Symmetries, Energy Conservation, and Period Formula

ODE uniqueness under local Lipschitz regularity, Lipschitz-free ODE uniqueness under
`OddSignCond` and continuity, reversal symmetries, Hamiltonian potential and separable energy
conservation, orbit symmetries, the quarter-period integral formula, and a non-minimal-period
counterexample to the literal Appendix A Proposition in `main.tex`
(`arXiv:2207.13615v3`, 2025-02-26).

## Main declarations

* ODE uniqueness under `LocallyLipschitzOn`: `Papers.arxiv_2207_13615.IsHamSol.eq_of_eq_at`,
  `Papers.arxiv_2207_13615.IsGeneralHamSol.eq_of_eq_at`.
* Lipschitz-free ODE uniqueness and minimal period under `OddSignCond`:
  `Papers.arxiv_2207_13615.IsSepHamSol.eq_of_eq_at_of_oddSignCond`,
  `Papers.arxiv_2207_13615.isLeast_periodic_pair_iff_fst_of_isSepHamSol`.
* Hamiltonian reversal symmetries: `Papers.arxiv_2207_13615.IsHamSol.neg`,
  `Papers.arxiv_2207_13615.IsHamSol.rev_snd_neg`,
  `Papers.arxiv_2207_13615.IsGeneralHamSol.rev_snd_neg`,
  `Papers.arxiv_2207_13615.IsHamSol.fst_neg_rev`,
  `Papers.arxiv_2207_13615.IsSepHamSol.neg`,
  `Papers.arxiv_2207_13615.IsSepHamSol.rev_snd_neg`,
  `Papers.arxiv_2207_13615.IsGenSepHamSol.rev_snd_neg`,
  `Papers.arxiv_2207_13615.IsSepHamSol.fst_neg_rev`.
* Hamiltonian potential and energy invariants: `Papers.arxiv_2207_13615.hamPotential`,
  `Papers.arxiv_2207_13615.hamPotential_def`, `Papers.arxiv_2207_13615.hamPotential_zero`,
  `Papers.arxiv_2207_13615.hasDerivAt_hamPotential`, `Papers.arxiv_2207_13615.hamPotential_neg`,
  `Papers.arxiv_2207_13615.strictMonoOn_hamPotential_nonneg`,
  `Papers.arxiv_2207_13615.hamPotential_pos_of_ne_zero`,
  `Papers.arxiv_2207_13615.hamPotential_nonneg`,
  `Papers.arxiv_2207_13615.hamPotential_eq_zero_iff`,
  `Papers.arxiv_2207_13615.hamPotential_injOn_nonneg`,
  `Papers.arxiv_2207_13615.hamPotential_injOn_nonpos`,
  `Papers.arxiv_2207_13615.hamEnergy`, `Papers.arxiv_2207_13615.hamEnergy_def`,
  `Papers.arxiv_2207_13615.hasDerivAt_hamEnergy_zero`,
  `Papers.arxiv_2207_13615.hamEnergy_eq_const`,
  `Papers.arxiv_2207_13615.hamEnergy_eq_four_mul_hamPotential_of_zero`,
  `Papers.arxiv_2207_13615.hamSepEnergy`, `Papers.arxiv_2207_13615.hamSepEnergy_def`,
  `Papers.arxiv_2207_13615.hasDerivAt_hamSepEnergy_zero`,
  `Papers.arxiv_2207_13615.hamSepEnergy_eq_const`,
  `Papers.arxiv_2207_13615.hamSepEnergy_eq_two_mul_hamPotential_of_zero`.
* Periodic-orbit symmetries, period integral, and Appendix A witness:
  `Papers.arxiv_2207_13615.IsHamSol.even_fst_odd_snd_of_snd_zero`,
  `Papers.arxiv_2207_13615.IsSepHamSol.even_fst_odd_snd_of_snd_zero`,
  `Papers.arxiv_2207_13615.IsSepHamSol.half_period_antiperiodic`,
  `Papers.arxiv_2207_13615.IsHamSol.half_period_antiperiodic`,
  `Papers.arxiv_2207_13615.IsSepHamSol.quarter_period_symm`,
  `Papers.arxiv_2207_13615.IsHamSol.quarter_period_symm`,
  `Papers.arxiv_2207_13615.IsHamSol.period_eq_two_mul_integral`,
  `Papers.arxiv_2207_13615.appendixA_prop_nonminimal_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2207.13615v3`, 2025-02-26):
  - Eq. `\label{eq:Ham_func}` and `\label{eq:Ham}`: `Papers.arxiv_2207_13615.hamPotential`,
    `Papers.arxiv_2207_13615.hamEnergy`, `Papers.arxiv_2207_13615.hasDerivAt_hamEnergy_zero`,
    `Papers.arxiv_2207_13615.hamEnergy_eq_const`,
    `Papers.arxiv_2207_13615.hamEnergy_eq_four_mul_hamPotential_of_zero`,
    `Papers.arxiv_2207_13615.hamSepEnergy`,
    `Papers.arxiv_2207_13615.hasDerivAt_hamSepEnergy_zero`,
    `Papers.arxiv_2207_13615.hamSepEnergy_eq_const`,
    `Papers.arxiv_2207_13615.hamSepEnergy_eq_two_mul_hamPotential_of_zero`.
  - Section 2 (`\label{prop:per2}`, uniqueness for `\label{eq:HP}`):
    `Papers.arxiv_2207_13615.IsGeneralHamSol.eq_of_eq_at`,
    `Papers.arxiv_2207_13615.IsGeneralHamSol.rev_snd_neg`,
    `Papers.arxiv_2207_13615.IsGenSepHamSol.rev_snd_neg`.
  - Section 3 and Appendix A:
    `Papers.arxiv_2207_13615.IsHamSol.eq_of_eq_at`,
    `Papers.arxiv_2207_13615.IsSepHamSol.eq_of_eq_at_of_oddSignCond`,
    `Papers.arxiv_2207_13615.isLeast_periodic_pair_iff_fst_of_isSepHamSol`,
    `Papers.arxiv_2207_13615.IsHamSol.neg`, `Papers.arxiv_2207_13615.IsHamSol.rev_snd_neg`,
    `Papers.arxiv_2207_13615.IsHamSol.fst_neg_rev`,
    `Papers.arxiv_2207_13615.IsSepHamSol.neg`,
    `Papers.arxiv_2207_13615.IsSepHamSol.rev_snd_neg`,
    `Papers.arxiv_2207_13615.IsSepHamSol.fst_neg_rev`.
  - Appendix A period formula and Proposition (`main.tex:818-835`):
    `Papers.arxiv_2207_13615.IsHamSol.even_fst_odd_snd_of_snd_zero`,
    `Papers.arxiv_2207_13615.IsSepHamSol.even_fst_odd_snd_of_snd_zero`,
    `Papers.arxiv_2207_13615.IsSepHamSol.half_period_antiperiodic`,
    `Papers.arxiv_2207_13615.IsHamSol.half_period_antiperiodic`,
    `Papers.arxiv_2207_13615.IsSepHamSol.quarter_period_symm`,
    `Papers.arxiv_2207_13615.IsHamSol.quarter_period_symm`,
    `Papers.arxiv_2207_13615.IsHamSol.period_eq_two_mul_integral`.

## Formalization notes

* In `main.tex` (`arXiv:2207.13615v3`, 2025-02-26), the Appendix A
  Proposition (`main.tex:818-835`) omits the word "minimal" before "period $T$". For a non-minimal
  positive period (such as `T = 2 * √2 * π` for the harmonic oscillator `(cos(√2 t), √2 sin(√2 t))`
  of minimal period `√2 * π`), item (2) and the first two half-period reflection identities fail
  (see `Papers.arxiv_2207_13615.appendixA_prop_nonminimal_counterexample`). Under the minimal
  positive period assumption `IsLeast {p | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} T`,
  all conclusions hold for general `(f, g)` without local Lipschitz regularity, as formalized in
  `Papers.arxiv_2207_13615.IsSepHamSol.quarter_period_symm` and
  `Papers.arxiv_2207_13615.IsHamSol.quarter_period_symm`.
-/

@[expose] public section

namespace Papers.arxiv_2207_13615

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

/-! ### 1. ODE Uniqueness under `LocallyLipschitzOn` -/

/-- Shared uniqueness engine for planar ODEs `(x', y') = (-y, g(x))` when `g` is locally
Lipschitz on a subset `S ⊆ ℝ` containing the trajectories `x₁` and `x₂`. -/
private lemma planar_eq_of_eq_at {g : ℝ → ℝ} {S : Set ℝ} {x₁ y₁ x₂ y₂ : ℝ → ℝ} {t₀ : ℝ}
    (hg : LocallyLipschitzOn S g)
    (hx₁ : Continuous x₁) (hy₁ : Continuous y₁)
    (hx₂ : Continuous x₂) (hy₂ : Continuous y₂)
    (h₁ : ∀ t : ℝ, x₁ t ∈ S ∧ HasDerivAt (fun s ↦ (x₁ s, y₁ s)) (-y₁ t, g (x₁ t)) t)
    (h₂ : ∀ t : ℝ, x₂ t ∈ S ∧ HasDerivAt (fun s ↦ (x₂ s, y₂ s)) (-y₂ t, g (x₂ t)) t)
    (hx₀ : x₁ t₀ = x₂ t₀) (hy₀ : y₁ t₀ = y₂ t₀) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  let z₁ : ℝ → ℝ × ℝ := fun t ↦ (x₁ t, y₁ t)
  let z₂ : ℝ → ℝ × ℝ := fun t ↦ (x₂ t, y₂ t)
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ p ↦ (-p.2, g p.1)
  let A : Set ℝ := {t : ℝ | z₁ t = z₂ t}
  have hz₁_cont : Continuous z₁ := hx₁.prodMk hy₁
  have hz₂_cont : Continuous z₂ := hx₂.prodMk hy₂
  have hA_closed : IsClosed A := isClosed_eq hz₁_cont hz₂_cont
  have hA_open : IsOpen A := by
    rw [isOpen_iff_eventually]
    intro t₁ ht₁
    have hz₁₂ : z₁ t₁ = z₂ t₁ := ht₁
    have hx₁₂ : x₁ t₁ = x₂ t₁ := congrArg Prod.fst hz₁₂
    obtain ⟨K, U, hU_nhds, hgLip⟩ := hg (h₁ t₁).1
    obtain ⟨V, hV_open, ht₁V, hVU⟩ := mem_nhdsWithin.mp hU_nhds
    have hV₁ : ∀ᶠ t in 𝓝 t₁, x₁ t ∈ V :=
      hx₁.continuousAt.eventually_mem (hV_open.mem_nhds ht₁V)
    have hV₂ : ∀ᶠ t in 𝓝 t₁, x₂ t ∈ V :=
      hx₂.continuousAt.eventually_mem (hV_open.mem_nhds (hx₁₂ ▸ ht₁V))
    have hLip_prod : LipschitzOnWith (max 1 K) (v t₁) ((V ∩ S) ×ˢ Set.univ) := by
      intro p hp q hq
      have hgp : edist (g p.1) (g q.1) ≤ K * edist p.1 q.1 :=
        hgLip (hVU ⟨hp.1.1, hp.1.2⟩) (hVU ⟨hq.1.1, hq.1.2⟩)
      have hneg : edist (-p.2) (-q.2) ≤ (1 : ℝ≥0) * edist p.2 q.2 := by
        simp only [ENNReal.coe_one, one_mul, edist_neg_neg, le_rfl]
      rw [Prod.edist_eq, Prod.edist_eq, ENNReal.coe_mono.map_max, max_mul]
      refine max_le_max ?_ ?_
      · refine hneg.trans ?_
        gcongr
        exact le_max_right _ _
      · refine hgp.trans ?_
        gcongr
        exact le_max_left _ _
    have huniq : z₁ =ᶠ[𝓝 t₁] z₂ := by
      refine ODE_solution_unique_of_eventually (K := max 1 K)
        (v := v) (s := fun _ ↦ (V ∩ S) ×ˢ Set.univ) ?_ ?_ ?_ hz₁₂
      · exact Eventually.of_forall fun _ ↦ hLip_prod
      · filter_upwards [hV₁] with t ht
        exact ⟨(h₁ t).2, ⟨ht, (h₁ t).1⟩, Set.mem_univ _⟩
      · filter_upwards [hV₂] with t ht
        exact ⟨(h₂ t).2, ⟨ht, (h₂ t).1⟩, Set.mem_univ _⟩
    exact huniq.mono fun _ ht ↦ ht
  have hA_clopen : IsClopen A := ⟨hA_closed, hA_open⟩
  have hA_ne : A.Nonempty := ⟨t₀, Prod.ext hx₀ hy₀⟩
  have hA_univ : A = Set.univ := hA_clopen.eq_univ hA_ne
  refine ⟨funext fun t ↦ ?_, funext fun t ↦ ?_⟩
  · have ht : z₁ t = z₂ t := by change t ∈ A; rw [hA_univ]; exact Set.mem_univ t
    exact congrArg Prod.fst ht
  · have ht : z₁ t = z₂ t := by change t ∈ A; rw [hA_univ]; exact Set.mem_univ t
    exact congrArg Prod.snd ht

/-- Global uniqueness for `Papers.arxiv_2207_13615.IsHamSol` when `f` is locally Lipschitz
on `D`. -/
theorem IsHamSol.eq_of_eq_at {f : ℝ → ℝ} {D : Set ℝ} {x₁ y₁ x₂ y₂ : ℝ → ℝ} {t₀ : ℝ}
    (hf : LocallyLipschitzOn D f) (h₁ : IsHamSol f D x₁ y₁) (h₂ : IsHamSol f D x₂ y₂)
    (hx₀ : x₁ t₀ = x₂ t₀) (hy₀ : y₁ t₀ = y₂ t₀) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h₂f : LocallyLipschitzOn D (fun x ↦ 2 * f x) := by
    intro x hx
    obtain ⟨K, U, hU, hLip⟩ := hf hx
    refine ⟨2 * K, U, hU, fun a ha b hb ↦ ?_⟩
    have hmul : edist (2 * f a) (2 * f b) = (2 : ℝ≥0) * edist (f a) (f b) := by
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_mul (by norm_num)]
      simp only [ENNReal.ofReal_ofNat, ENNReal.coe_ofNat]
    rw [hmul, ENNReal.coe_mul, mul_assoc]
    gcongr
    exact hLip ha hb
  refine planar_eq_of_eq_at h₂f h₁.continuous_fst h₁.continuous_snd h₂.continuous_fst
    h₂.continuous_snd ?_ ?_ hx₀ hy₀
  · intro t
    exact ⟨h₁.mem_domain t, (h₁.hasDerivAt_fst t).prodMk (h₁.hasDerivAt_snd t)⟩
  · intro t
    exact ⟨h₂.mem_domain t, (h₂.hasDerivAt_fst t).prodMk (h₂.hasDerivAt_snd t)⟩

/-- Global uniqueness for `Papers.arxiv_2207_13615.IsGeneralHamSol` when `f` is locally
Lipschitz on `D`. -/
theorem IsGeneralHamSol.eq_of_eq_at {f : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    {t₀ : ℝ} (hf : LocallyLipschitzOn D f) (h₁ : IsGeneralHamSol f D c x₁ y₁)
    (h₂ : IsGeneralHamSol f D c x₂ y₂) (hx₀ : x₁ t₀ = x₂ t₀) (hy₀ : y₁ t₀ = y₂ t₀) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  let S : Set ℝ := D ∩ (fun x ↦ c - x) ⁻¹' D
  have hg : LocallyLipschitzOn S (fun x ↦ f x - f (c - x)) := by
    intro x hx
    obtain ⟨K₁, U₁, hU₁, hLip₁⟩ := hf hx.1
    obtain ⟨K₂, U₂, hU₂, hLip₂⟩ := hf hx.2
    obtain ⟨V₁, hV₁_open, hxV₁, hV₁U₁⟩ := mem_nhdsWithin.mp hU₁
    obtain ⟨V₂, hV₂_open, hcxV₂, hV₂U₂⟩ := mem_nhdsWithin.mp hU₂
    let V : Set ℝ := V₁ ∩ (fun z ↦ c - z) ⁻¹' V₂
    have hV_open : IsOpen V :=
      hV₁_open.inter (hV₂_open.preimage (continuous_const.sub continuous_id))
    have hxV : x ∈ V := ⟨hxV₁, hcxV₂⟩
    refine ⟨K₁ + K₂, S ∩ V, inter_mem_nhdsWithin S (hV_open.mem_nhds hxV),
      fun a ha b hb ↦ ?_⟩
    have ha₁ : a ∈ U₁ := hV₁U₁ ⟨ha.2.1, ha.1.1⟩
    have hb₁ : b ∈ U₁ := hV₁U₁ ⟨hb.2.1, hb.1.1⟩
    have ha₂ : c - a ∈ U₂ := hV₂U₂ ⟨ha.2.2, ha.1.2⟩
    have hb₂ : c - b ∈ U₂ := hV₂U₂ ⟨hb.2.2, hb.1.2⟩
    have h1 : edist (f a) (f b) ≤ K₁ * edist a b := hLip₁ ha₁ hb₁
    have h2 : edist (f (c - a)) (f (c - b)) ≤ K₂ * edist a b := by
      simpa only [edist_sub_left] using hLip₂ ha₂ hb₂
    calc
      edist (f a - f (c - a)) (f b - f (c - b))
          ≤ edist (f a - f (c - a)) (f b - f (c - a)) +
            edist (f b - f (c - a)) (f b - f (c - b)) := edist_triangle _ _ _
      _ = edist (f a) (f b) + edist (f (c - a)) (f (c - b)) := by
            rw [edist_sub_right, edist_sub_left]
      _ ≤ K₁ * edist a b + K₂ * edist a b := add_le_add h1 h2
      _ = ↑(K₁ + K₂) * edist a b := by rw [ENNReal.coe_add, add_mul]
  refine planar_eq_of_eq_at hg h₁.continuous_fst h₁.continuous_snd h₂.continuous_fst
    h₂.continuous_snd ?_ ?_ hx₀ hy₀
  · intro t
    exact ⟨⟨h₁.mem_domain t, h₁.sub_mem_domain t⟩,
      (h₁.hasDerivAt_fst t).prodMk (h₁.hasDerivAt_snd t)⟩
  · intro t
    exact ⟨⟨h₂.mem_domain t, h₂.sub_mem_domain t⟩,
      (h₂.hasDerivAt_fst t).prodMk (h₂.hasDerivAt_snd t)⟩

/-! ### 2. Hamiltonian Reversal Symmetries -/

/-- Under `Papers.arxiv_2207_13615.OddSignCond`, negating both components preserves
`Papers.arxiv_2207_13615.IsHamSol`. -/
theorem IsHamSol.neg {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hf : OddSignCond f D) (h : IsHamSol f D x y) :
    IsHamSol f D (fun t ↦ -x t) (fun t ↦ -y t) := by
  intro t
  refine ⟨hf.neg_mem (h.mem_domain t), ?_, ?_⟩
  · simpa only [neg_neg] using (h.hasDerivAt_fst t).fun_neg
  · have hodd : -(2 * f (x t)) = 2 * f (-x t) := by
      rw [hf.odd (h.mem_domain t)]
      ring
    simpa only [hodd] using (h.hasDerivAt_snd t).fun_neg

/-- Time reversal combined with negation of `y` preserves
`Papers.arxiv_2207_13615.IsHamSol`. -/
theorem IsHamSol.rev_snd_neg {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsHamSol f D x y) :
    IsHamSol f D (fun t ↦ x (-t)) (fun t ↦ -y (-t)) := by
  intro t
  refine ⟨h.mem_domain (-t), ?_, ?_⟩
  · have hx := (h.hasDerivAt_fst (-t)).comp t (hasDerivAt_neg t)
    simpa only [Function.comp_def, neg_neg, mul_neg_one] using hx
  · have hy := ((h.hasDerivAt_snd (-t)).comp t (hasDerivAt_neg t)).fun_neg
    simpa only [Function.comp_def, mul_neg_one, neg_neg] using hy

/-- Time reversal combined with negation of `y` preserves
`Papers.arxiv_2207_13615.IsGeneralHamSol`. -/
theorem IsGeneralHamSol.rev_snd_neg {f : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGeneralHamSol f D c x y) :
    IsGeneralHamSol f D c (fun t ↦ x (-t)) (fun t ↦ -y (-t)) := by
  intro t
  refine ⟨h.mem_domain (-t), h.sub_mem_domain (-t), ?_, ?_⟩
  · have hx := (h.hasDerivAt_fst (-t)).comp t (hasDerivAt_neg t)
    simpa only [Function.comp_def, neg_neg, mul_neg_one] using hx
  · have hy := ((h.hasDerivAt_snd (-t)).comp t (hasDerivAt_neg t)).fun_neg
    simpa only [Function.comp_def, mul_neg_one, neg_neg] using hy

/-- Under `Papers.arxiv_2207_13615.OddSignCond`, time reversal combined with negation of `x`
preserves `Papers.arxiv_2207_13615.IsHamSol`. -/
theorem IsHamSol.fst_neg_rev {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hf : OddSignCond f D) (h : IsHamSol f D x y) :
    IsHamSol f D (fun t ↦ -x (-t)) (fun t ↦ y (-t)) := by
  simpa only [neg_neg] using (h.neg hf).rev_snd_neg

/-- Under `Papers.arxiv_2207_13615.OddSignCond` for both `f` and `g`, negating both components
preserves `Papers.arxiv_2207_13615.IsSepHamSol` (Appendix A `\label{lem:sol_Ham}`). -/
theorem IsSepHamSol.neg {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hf : OddSignCond f D) (hg : OddSignCond g Set.univ) (h : IsSepHamSol f g D x y) :
    IsSepHamSol f g D (fun t ↦ -x t) (fun t ↦ -y t) := by
  intro t
  refine ⟨hf.neg_mem (h.mem_domain t), ?_, ?_⟩
  · have hodd_g : -(-g (y t)) = -g (-y t) := by
      rw [hg.odd (Set.mem_univ (y t))]
    simpa only [hodd_g] using (h.hasDerivAt_fst t).fun_neg
  · have hodd_f : -(2 * f (x t)) = 2 * f (-x t) := by
      rw [hf.odd (h.mem_domain t)]
      ring
    simpa only [hodd_f] using (h.hasDerivAt_snd t).fun_neg

/-- Under `Papers.arxiv_2207_13615.OddSignCond` for `g`, time reversal combined with negation
of `y` preserves `Papers.arxiv_2207_13615.IsSepHamSol` (Appendix A `\label{lem:sol_Ham}`). -/
theorem IsSepHamSol.rev_snd_neg {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hg : OddSignCond g Set.univ) (h : IsSepHamSol f g D x y) :
    IsSepHamSol f g D (fun t ↦ x (-t)) (fun t ↦ -y (-t)) := by
  intro t
  refine ⟨h.mem_domain (-t), ?_, ?_⟩
  · have hx := (h.hasDerivAt_fst (-t)).comp t (hasDerivAt_neg t)
    have hodd_g : -g (y (-t)) * -1 = -g (-y (-t)) := by
      rw [hg.odd (Set.mem_univ (y (-t)))]
      ring
    simpa only [Function.comp_def, hodd_g] using hx
  · have hy := ((h.hasDerivAt_snd (-t)).comp t (hasDerivAt_neg t)).fun_neg
    simpa only [Function.comp_def, mul_neg_one, neg_neg] using hy

/-- Under `Papers.arxiv_2207_13615.OddSignCond` for `g`, time reversal combined with negation
of `y` preserves `Papers.arxiv_2207_13615.IsGenSepHamSol`. -/
theorem IsGenSepHamSol.rev_snd_neg {f g : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (hg : OddSignCond g Set.univ) (h : IsGenSepHamSol f g D c x y) :
    IsGenSepHamSol f g D c (fun t ↦ x (-t)) (fun t ↦ -y (-t)) := by
  intro t
  refine ⟨h.mem_domain (-t), h.sub_mem_domain (-t), ?_, ?_⟩
  · have hx := (h.hasDerivAt_fst (-t)).comp t (hasDerivAt_neg t)
    have hodd_g : -g (y (-t)) * -1 = -g (-y (-t)) := by
      rw [hg.odd (Set.mem_univ (y (-t)))]
      ring
    simpa only [Function.comp_def, hodd_g] using hx
  · have hy := ((h.hasDerivAt_snd (-t)).comp t (hasDerivAt_neg t)).fun_neg
    simpa only [Function.comp_def, mul_neg_one, neg_neg] using hy

/-- Under `Papers.arxiv_2207_13615.OddSignCond` for `f`, time reversal combined with negation
of `x` preserves `Papers.arxiv_2207_13615.IsSepHamSol` (Appendix A `\label{lem:sol_Ham}`). -/
theorem IsSepHamSol.fst_neg_rev {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hf : OddSignCond f D) (h : IsSepHamSol f g D x y) :
    IsSepHamSol f g D (fun t ↦ -x (-t)) (fun t ↦ y (-t)) := by
  intro t
  refine ⟨hf.neg_mem (h.mem_domain (-t)), ?_, ?_⟩
  · have hx := ((h.hasDerivAt_fst (-t)).comp t (hasDerivAt_neg t)).fun_neg
    simpa only [Function.comp_def, mul_neg_one, neg_neg] using hx
  · have hy := (h.hasDerivAt_snd (-t)).comp t (hasDerivAt_neg t)
    have hodd_f : 2 * f (x (-t)) * -1 = 2 * f (-x (-t)) := by
      rw [hf.odd (h.mem_domain (-t))]
      ring
    simpa only [Function.comp_def, hodd_f] using hy

/-! ### 3. Hamiltonian Potential and Energy Invariant -/

/-- The Hamiltonian potential `F(x) = ∫_{0}^{x} f(ξ) dξ` associated with the nonlinearity `f`. -/
noncomputable def hamPotential (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, f ξ

/-- Explicit defining formula for `Papers.arxiv_2207_13615.hamPotential`. -/
theorem hamPotential_def (f : ℝ → ℝ) (x : ℝ) :
    hamPotential f x = ∫ ξ in (0 : ℝ)..x, f ξ :=
  rfl

/-- Evaluation of `Papers.arxiv_2207_13615.hamPotential` at `0`. -/
@[simp]
theorem hamPotential_zero (f : ℝ → ℝ) : hamPotential f 0 = 0 := by
  simp only [hamPotential_def, intervalIntegral.integral_same]

/-- Derivative of `Papers.arxiv_2207_13615.hamPotential` at any `x ∈ D` when `D` is open and
convex, `0 ∈ D`, and `f` is continuous on `D`. -/
theorem hasDerivAt_hamPotential {f : ℝ → ℝ} {D : Set ℝ}
    (hf : ContinuousOn f D) (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (h0 : (0 : ℝ) ∈ D) {x : ℝ} (hx : x ∈ D) :
    HasDerivAt (hamPotential f) (f x) x := by
  have hsub : [[(0 : ℝ), x]] ⊆ D := hD_conv.ordConnected.uIcc_subset h0 hx
  have hint : IntervalIntegrable f volume 0 x := (hf.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume :=
    hf.stronglyMeasurableAtFilter hD_open x hx
  have hcont : ContinuousAt f x := hf.continuousAt (hD_open.mem_nhds hx)
  convert intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  rfl

/-- Evenness of `Papers.arxiv_2207_13615.hamPotential` on `D` under
`Papers.arxiv_2207_13615.OddSignCond`. -/
theorem hamPotential_neg {f : ℝ → ℝ} {D : Set ℝ}
    (hf : OddSignCond f D) {x : ℝ} (hx : x ∈ D) :
    hamPotential f (-x) = hamPotential f x := by
  rw [hamPotential_def, hamPotential_def]
  have hcomp : (∫ ξ in (0 : ℝ)..(-x), f ξ) = ∫ ξ in x..0, f (-ξ) := by
    have h := (intervalIntegral.integral_comp_neg (a := x) (b := 0) (f := f)).symm
    simpa only [neg_zero] using h
  rw [hcomp, intervalIntegral.integral_symm]
  have hcongr : (∫ ξ in (0 : ℝ)..x, f (-ξ)) = ∫ ξ in (0 : ℝ)..x, (-f ξ) := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    have hsub : [[(0 : ℝ), x]] ⊆ D := hf.convex.ordConnected.uIcc_subset hf.zero_mem hx
    exact hf.odd (hsub hξ)
  rw [hcongr, intervalIntegral.integral_neg, neg_neg]

/-- Strict monotonicity of `Papers.arxiv_2207_13615.hamPotential` on `D ∩ [0, ∞)` under
`Papers.arxiv_2207_13615.OddSignCond` and `ContinuousOn f D`. -/
theorem strictMonoOn_hamPotential_nonneg {f : ℝ → ℝ} {D : Set ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D) :
    StrictMonoOn (hamPotential f) (D ∩ Set.Ici 0) := by
  intro x hx y hy hxy
  rw [hamPotential_def, hamPotential_def]
  have hx0 : 0 ≤ x := hx.2
  have hint0x : IntervalIntegrable f volume 0 x :=
    (hf_cont.mono (hf.convex.ordConnected.uIcc_subset hf.zero_mem hx.1)).intervalIntegrable
  have hintxy : IntervalIntegrable f volume x y :=
    (hf_cont.mono (hf.convex.ordConnected.uIcc_subset hx.1 hy.1)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint0x hintxy
  have hpos : 0 < ∫ ξ in x..y, f ξ := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hintxy ?_ hxy
    intro ξ hξ
    have hξu : ξ ∈ [[x, y]] := Icc_subset_uIcc (Ioo_subset_Icc_self hξ)
    have hξD : ξ ∈ D := hf.convex.ordConnected.uIcc_subset hx.1 hy.1 hξu
    exact hf.pos_of_pos hξD (lt_of_le_of_lt hx0 hξ.1)
  linarith

/-- Strict positivity of `Papers.arxiv_2207_13615.hamPotential` at any nonzero `x ∈ D`
under `Papers.arxiv_2207_13615.OddSignCond` and `ContinuousOn f D`. -/
theorem hamPotential_pos_of_ne_zero {f : ℝ → ℝ} {D : Set ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D)
    {x : ℝ} (hx : x ∈ D) (hx0 : x ≠ 0) :
    0 < hamPotential f x := by
  have hmono := strictMonoOn_hamPotential_nonneg hf hf_cont
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · rw [← hamPotential_neg hf hx, ← hamPotential_zero f]
    exact hmono ⟨hf.zero_mem, le_rfl⟩ ⟨hf.neg_mem hx, (neg_pos.mpr hx_neg).le⟩
      (neg_pos.mpr hx_neg)
  · rw [← hamPotential_zero f]
    exact hmono ⟨hf.zero_mem, le_rfl⟩ ⟨hx, hx_pos.le⟩ hx_pos

/-- Nonnegativity of `Papers.arxiv_2207_13615.hamPotential` on `D` under
`Papers.arxiv_2207_13615.OddSignCond` and `ContinuousOn f D`. -/
theorem hamPotential_nonneg {f : ℝ → ℝ} {D : Set ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D) {x : ℝ} (hx : x ∈ D) :
    0 ≤ hamPotential f x := by
  by_cases hx0 : x = 0
  · simp only [hx0, hamPotential_zero, le_rfl]
  · exact (hamPotential_pos_of_ne_zero hf hf_cont hx hx0).le

/-- Zero-locus characterization `hamPotential f x = 0 ↔ x = 0` on `D` under
`Papers.arxiv_2207_13615.OddSignCond` and `ContinuousOn f D`. -/
theorem hamPotential_eq_zero_iff {f : ℝ → ℝ} {D : Set ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D) {x : ℝ} (hx : x ∈ D) :
    hamPotential f x = 0 ↔ x = 0 := by
  constructor
  · intro hzero
    by_contra hx0
    exact (hamPotential_pos_of_ne_zero hf hf_cont hx hx0).ne' hzero
  · rintro rfl
    exact hamPotential_zero f

/-- Injectivity of `Papers.arxiv_2207_13615.hamPotential` on `D ∩ [0, ∞)` under
`Papers.arxiv_2207_13615.OddSignCond` and `ContinuousOn f D`. -/
theorem hamPotential_injOn_nonneg {f : ℝ → ℝ} {D : Set ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D) :
    Set.InjOn (hamPotential f) (D ∩ Set.Ici 0) :=
  (strictMonoOn_hamPotential_nonneg hf hf_cont).injOn

/-- Injectivity of `Papers.arxiv_2207_13615.hamPotential` on `D ∩ (-∞, 0]` under
`Papers.arxiv_2207_13615.OddSignCond` and `ContinuousOn f D`. -/
theorem hamPotential_injOn_nonpos {f : ℝ → ℝ} {D : Set ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D) :
    Set.InjOn (hamPotential f) (D ∩ Set.Iic 0) := by
  intro x hx y hy hxy
  have hneg_eq : hamPotential f (-x) = hamPotential f (-y) := by
    rw [hamPotential_neg hf hx.1, hamPotential_neg hf hy.1, hxy]
  have hinj := hamPotential_injOn_nonneg hf hf_cont
    ⟨hf.neg_mem hx.1, neg_nonneg.mpr hx.2⟩
    ⟨hf.neg_mem hy.1, neg_nonneg.mpr hy.2⟩ hneg_eq
  linarith

/-- The Hamiltonian energy `H(x, y) = y^2 + 4 F(x)` evaluated along `(x(t), y(t))`. -/
noncomputable def hamEnergy (f : ℝ → ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  y t ^ 2 + 4 * hamPotential f (x t)

/-- Explicit defining formula for `Papers.arxiv_2207_13615.hamEnergy`. -/
theorem hamEnergy_def (f : ℝ → ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    hamEnergy f x y t = y t ^ 2 + 4 * hamPotential f (x t) :=
  rfl

/-- Time derivative of `Papers.arxiv_2207_13615.hamEnergy` vanishes identically along any
`Papers.arxiv_2207_13615.IsHamSol` when `f` is continuous on an open convex domain `D`
containing `0`. -/
theorem hasDerivAt_hamEnergy_zero {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (h0 : (0 : ℝ) ∈ D)
    (hf : ContinuousOn f D) (h : IsHamSol f D x y) (t : ℝ) :
    HasDerivAt (hamEnergy f x y) 0 t := by
  have hy2 : HasDerivAt (fun s ↦ y s ^ 2) (2 * y t * (2 * f (x t))) t := by
    convert (h.hasDerivAt_snd t).fun_pow 2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_assoc]
  have hpot : HasDerivAt (fun s ↦ 4 * hamPotential f (x s)) (4 * (f (x t) * (-y t))) t := by
    have hF : HasDerivAt (hamPotential f) (f (x t)) (x t) :=
      hasDerivAt_hamPotential hf hD_open hD_conv h0 (h.mem_domain t)
    exact (hF.comp t (h.hasDerivAt_fst t)).const_mul 4
  have hsum := hy2.add hpot
  have hzero : 2 * y t * (2 * f (x t)) + 4 * (f (x t) * (-y t)) = 0 := by ring
  rw [hzero] at hsum
  exact hsum

/-- Energy conservation along a Hamiltonian solution: `hamEnergy f x y t = hamEnergy f x y 0`. -/
theorem hamEnergy_eq_const {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (h0 : (0 : ℝ) ∈ D)
    (hf : ContinuousOn f D) (h : IsHamSol f D x y) :
    ∀ t : ℝ, hamEnergy f x y t = hamEnergy f x y 0 := by
  have hdiff : Differentiable ℝ (hamEnergy f x y) :=
    fun t ↦ (hasDerivAt_hamEnergy_zero hD_open hD_conv h0 hf h t).differentiableAt
  have hderiv : ∀ t : ℝ, deriv (hamEnergy f x y) t = 0 :=
    fun t ↦ (hasDerivAt_hamEnergy_zero hD_open hD_conv h0 hf h t).deriv
  intro t
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

/-- Energy level along a Hamiltonian solution starting at `(a, 0)`:
`hamEnergy f x y t = 4 * hamPotential f a`. -/
theorem hamEnergy_eq_four_mul_hamPotential_of_zero {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ} {a : ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (h0 : (0 : ℝ) ∈ D)
    (hf : ContinuousOn f D) (h : IsHamSol f D x y) (hx₀ : x 0 = a) (hy₀ : y 0 = 0) :
    ∀ t : ℝ, hamEnergy f x y t = 4 * hamPotential f a := by
  intro t
  rw [hamEnergy_eq_const hD_open hD_conv h0 hf h t, hamEnergy_def, hx₀, hy₀]
  ring

/-- The separable Hamiltonian energy `G(y) + 2 F(x) = ∫_0^{y(t)} g(ξ) dξ + 2 ∫_0^{x(t)} f(ξ) dξ`. -/
noncomputable def hamSepEnergy (f g : ℝ → ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  hamPotential g (y t) + 2 * hamPotential f (x t)

/-- Explicit defining formula for `Papers.arxiv_2207_13615.hamSepEnergy`. -/
theorem hamSepEnergy_def (f g : ℝ → ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    hamSepEnergy f g x y t = hamPotential g (y t) + 2 * hamPotential f (x t) :=
  rfl

/-- Time derivative of `Papers.arxiv_2207_13615.hamSepEnergy` vanishes identically along any
`Papers.arxiv_2207_13615.IsSepHamSol` when `f` is continuous on an open convex domain `D`
containing `0` and `g` is continuous. -/
theorem hasDerivAt_hamSepEnergy_zero {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (h0 : (0 : ℝ) ∈ D)
    (hf : ContinuousOn f D) (hg : Continuous g) (h : IsSepHamSol f g D x y) (t : ℝ) :
    HasDerivAt (hamSepEnergy f g x y) 0 t := by
  have hG : HasDerivAt (fun s ↦ hamPotential g (y s)) (g (y t) * (2 * f (x t))) t := by
    have hGp : HasDerivAt (hamPotential g) (g (y t)) (y t) :=
      hasDerivAt_hamPotential hg.continuousOn isOpen_univ convex_univ
        (Set.mem_univ 0) (Set.mem_univ (y t))
    exact hGp.comp t (h.hasDerivAt_snd t)
  have hF : HasDerivAt (fun s ↦ 2 * hamPotential f (x s)) (2 * (f (x t) * (-g (y t)))) t := by
    have hFp : HasDerivAt (hamPotential f) (f (x t)) (x t) :=
      hasDerivAt_hamPotential hf hD_open hD_conv h0 (h.mem_domain t)
    exact (hFp.comp t (h.hasDerivAt_fst t)).const_mul 2
  have hsum := hG.add hF
  have hzero : g (y t) * (2 * f (x t)) + 2 * (f (x t) * (-g (y t))) = 0 := by ring
  rw [hzero] at hsum
  exact hsum

/-- Energy conservation along a separable Hamiltonian solution:
`hamSepEnergy f g x y t = hamSepEnergy f g x y 0`. -/
theorem hamSepEnergy_eq_const {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (h0 : (0 : ℝ) ∈ D)
    (hf : ContinuousOn f D) (hg : Continuous g) (h : IsSepHamSol f g D x y) :
    ∀ t : ℝ, hamSepEnergy f g x y t = hamSepEnergy f g x y 0 := by
  have hdiff : Differentiable ℝ (hamSepEnergy f g x y) :=
    fun t ↦ (hasDerivAt_hamSepEnergy_zero hD_open hD_conv h0 hf hg h t).differentiableAt
  have hderiv : ∀ t : ℝ, deriv (hamSepEnergy f g x y) t = 0 :=
    fun t ↦ (hasDerivAt_hamSepEnergy_zero hD_open hD_conv h0 hf hg h t).deriv
  intro t
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

/-- Energy level along a separable Hamiltonian solution starting at `(a, 0)`:
`hamSepEnergy f g x y t = 2 * hamPotential f a`. -/
theorem hamSepEnergy_eq_two_mul_hamPotential_of_zero {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    {a : ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (h0 : (0 : ℝ) ∈ D)
    (hf : ContinuousOn f D) (hg : Continuous g) (h : IsSepHamSol f g D x y)
    (hx₀ : x 0 = a) (hy₀ : y 0 = 0) :
    ∀ t : ℝ, hamSepEnergy f g x y t = 2 * hamPotential f a := by
  intro t
  rw [hamSepEnergy_eq_const hD_open hD_conv h0 hf hg h t, hamSepEnergy_def, hx₀, hy₀,
    hamPotential_zero, zero_add]

/-! ### 4. Lipschitz-Free ODE Uniqueness and Minimal Period under `OddSignCond` -/

/-- Local inverse derivative helper for a strictly increasing differentiable function `ϕ` on
`[a, b]`. -/
private lemma invFunOn_hasDerivAt_of_strictMonoOn {ϕ d : ℝ → ℝ} {a b u : ℝ}
    (hab : a ≤ b) (hϕ_cont : ContinuousOn ϕ (Set.Icc a b))
    (hϕ_mono : StrictMonoOn ϕ (Set.Icc a b))
    (hϕ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt ϕ (d t) t ∧ 0 < d t)
    (hu : u ∈ Set.Ioo (ϕ a) (ϕ b)) :
    let s := Function.invFunOn ϕ (Set.Icc a b)
    s u ∈ Set.Ioo a b ∧ ϕ (s u) = u ∧ HasDerivAt s (d (s u))⁻¹ u := by
  intro s
  have hmem_Icc : ∀ v ∈ Set.Icc (ϕ a) (ϕ b), s v ∈ Set.Icc a b ∧ ϕ (s v) = v := by
    intro v hv
    have hex : ∃ t ∈ Set.Icc a b, ϕ t = v := intermediate_value_Icc hab hϕ_cont hv
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have hsu_Icc : s u ∈ Set.Icc a b := (hmem_Icc u (Ioo_subset_Icc_self hu)).1
  have hϕsu : ϕ (s u) = u := (hmem_Icc u (Ioo_subset_Icc_self hu)).2
  have hsu_Ioo : s u ∈ Set.Ioo a b := by
    refine ⟨lt_of_le_of_ne hsu_Icc.1 ?_, lt_of_le_of_ne hsu_Icc.2 ?_⟩
    · intro hEq
      have hϕa : ϕ a = u := by rw [hEq, hϕsu]
      linarith [hu.1]
    · intro hEq
      have hϕb : ϕ b = u := by rw [← hEq, hϕsu]
      linarith [hu.2]
  have hs_mono : StrictMonoOn s (Set.Icc (ϕ a) (ϕ b)) := by
    intro v₁ hv₁ v₂ hv₂ hv
    by_contra hle
    push Not at hle
    have h1 := hmem_Icc v₁ hv₁
    have h2 := hmem_Icc v₂ hv₂
    have hϕ_le : ϕ (s v₂) ≤ ϕ (s v₁) := hϕ_mono.monotoneOn h2.1 h1.1 hle
    linarith [h1.2, h2.2]
  have hs_cont : ContinuousAt s u := by
    have hsub : Set.Ioo a b ⊆ s '' Set.Ioo (ϕ a) (ϕ b) := by
      intro t ht
      refine ⟨ϕ t, ⟨hϕ_mono ⟨le_rfl, hab⟩ (Ioo_subset_Icc_self ht) ht.1,
        hϕ_mono (Ioo_subset_Icc_self ht) ⟨hab, le_rfl⟩ ht.2⟩, ?_⟩
      exact hϕ_mono.injOn.leftInvOn_invFunOn (Ioo_subset_Icc_self ht)
    exact (hs_mono.mono Ioo_subset_Icc_self).continuousAt_of_image_mem_nhds
      (Ioo_mem_nhds hu.1 hu.2) (mem_of_superset (Ioo_mem_nhds hsu_Ioo.1 hsu_Ioo.2) hsub)
  have hev : ∀ᶠ v in 𝓝 u, ϕ (s v) = v := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact (hmem_Icc v (Ioo_subset_Icc_self hv)).2
  have hderiv : HasDerivAt s (d (s u))⁻¹ u :=
    HasDerivAt.of_local_left_inverse hs_cont (hϕ_deriv (s u) hsu_Ioo).1
      (hϕ_deriv (s u) hsu_Ioo).2.ne' hev
  exact ⟨hsu_Ioo, hϕsu, hderiv⟩

/-- If two strictly increasing differentiable functions on `[a, b]` agree at `t₁ ∈ (a, b)` and
their derivatives agree whenever their values coincide, then they coincide on a neighborhood of
`t₁`. -/
private lemma eq_eventually_of_strictMonoOn_local_inv
    {ϕ₁ ϕ₂ d₁ d₂ : ℝ → ℝ} {a b t₁ : ℝ}
    (ha : a < t₁) (hb : t₁ < b)
    (hϕ₁_cont : ContinuousOn ϕ₁ (Set.Icc a b))
    (hϕ₂_cont : ContinuousOn ϕ₂ (Set.Icc a b))
    (hϕ₁_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt ϕ₁ (d₁ t) t ∧ 0 < d₁ t)
    (hϕ₂_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt ϕ₂ (d₂ t) t ∧ 0 < d₂ t)
    (ht₁ : ϕ₁ t₁ = ϕ₂ t₁)
    (hd_eq : ∀ s₁ s₂ : ℝ, s₁ ∈ Set.Ioo a b → s₂ ∈ Set.Ioo a b →
      ϕ₁ s₁ = ϕ₂ s₂ → d₁ s₁ = d₂ s₂) :
    ∀ᶠ t in 𝓝 t₁, ϕ₁ t = ϕ₂ t := by
  have hab : a ≤ b := (ha.trans hb).le
  have hϕ₁_mono : StrictMonoOn ϕ₁ (Set.Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hϕ₁_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hϕ₁_deriv t ht).1.deriv]
    exact (hϕ₁_deriv t ht).2
  have hϕ₂_mono : StrictMonoOn ϕ₂ (Set.Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hϕ₂_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hϕ₂_deriv t ht).1.deriv]
    exact (hϕ₂_deriv t ht).2
  let u₀ : ℝ := ϕ₁ t₁
  let u_low : ℝ := max (ϕ₁ a) (ϕ₂ a)
  let u_high : ℝ := min (ϕ₁ b) (ϕ₂ b)
  let U : Set ℝ := Set.Ioo u_low u_high
  have ht₁_Icc : t₁ ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
  have hu₀_mem : u₀ ∈ U := by
    refine ⟨max_lt (hϕ₁_mono ⟨le_rfl, hab⟩ ht₁_Icc ha) ?_,
      lt_min (hϕ₁_mono ht₁_Icc ⟨hab, le_rfl⟩ hb) ?_⟩
    · dsimp only [u₀]
      rw [ht₁]
      exact hϕ₂_mono ⟨le_rfl, hab⟩ ht₁_Icc ha
    · dsimp only [u₀]
      rw [ht₁]
      exact hϕ₂_mono ht₁_Icc ⟨hab, le_rfl⟩ hb
  let s₁ : ℝ → ℝ := Function.invFunOn ϕ₁ (Set.Icc a b)
  let s₂ : ℝ → ℝ := Function.invFunOn ϕ₂ (Set.Icc a b)
  have hs₁_prop : ∀ u ∈ U,
      s₁ u ∈ Set.Ioo a b ∧ ϕ₁ (s₁ u) = u ∧ HasDerivAt s₁ (d₁ (s₁ u))⁻¹ u := fun u hu ↦
    invFunOn_hasDerivAt_of_strictMonoOn hab hϕ₁_cont hϕ₁_mono hϕ₁_deriv
      ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩
  have hs₂_prop : ∀ u ∈ U,
      s₂ u ∈ Set.Ioo a b ∧ ϕ₂ (s₂ u) = u ∧ HasDerivAt s₂ (d₂ (s₂ u))⁻¹ u := fun u hu ↦
    invFunOn_hasDerivAt_of_strictMonoOn hab hϕ₂_cont hϕ₂_mono hϕ₂_deriv
      ⟨lt_of_le_of_lt (le_max_right _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
  have hdiff_deriv : ∀ u ∈ U, HasDerivAt (fun v ↦ s₁ v - s₂ v) 0 u := by
    intro u hu
    obtain ⟨h1_mem, h1_eq, h1_d⟩ := hs₁_prop u hu
    obtain ⟨h2_mem, h2_eq, h2_d⟩ := hs₂_prop u hu
    have hd_same : d₁ (s₁ u) = d₂ (s₂ u) :=
      hd_eq (s₁ u) (s₂ u) h1_mem h2_mem (h1_eq.trans h2_eq.symm)
    have hsub := h1_d.sub h2_d
    rw [hd_same, sub_self] at hsub
    exact hsub
  have hs_eq_on : ∀ u ∈ U, s₁ u = s₂ u := by
    intro u hu
    have hconst : s₁ u - s₂ u = s₁ u₀ - s₂ u₀ :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun v hv ↦ (hdiff_deriv v hv).differentiableAt.differentiableWithinAt)
        (fun v hv ↦ (hdiff_deriv v hv).deriv) hu hu₀_mem
    have hs₁_u₀ : s₁ u₀ = t₁ := hϕ₁_mono.injOn.leftInvOn_invFunOn ht₁_Icc
    have hs₂_u₀ : s₂ u₀ = t₁ := by
      change Function.invFunOn ϕ₂ (Set.Icc a b) (ϕ₁ t₁) = t₁
      rw [ht₁]
      exact hϕ₂_mono.injOn.leftInvOn_invFunOn ht₁_Icc
    linarith
  have hϕ₁_at : ContinuousAt ϕ₁ t₁ := hϕ₁_cont.continuousAt (Icc_mem_nhds ha hb)
  have hU_ev : ∀ᶠ t in 𝓝 t₁, ϕ₁ t ∈ U := hϕ₁_at.eventually_mem (isOpen_Ioo.mem_nhds hu₀_mem)
  filter_upwards [Ioo_mem_nhds ha hb, hU_ev] with t ht_Ioo ht_U
  have hs₁_t : s₁ (ϕ₁ t) = t := hϕ₁_mono.injOn.leftInvOn_invFunOn (Ioo_subset_Icc_self ht_Ioo)
  have hs₂_t : s₂ (ϕ₁ t) = t := (hs_eq_on (ϕ₁ t) ht_U).symm.trans hs₁_t
  have hϕ₂_inv : ϕ₂ (s₂ (ϕ₁ t)) = ϕ₁ t := (hs₂_prop (ϕ₁ t) ht_U).2.1
  rw [hs₂_t] at hϕ₂_inv
  exact hϕ₂_inv.symm

/-- Shared interval positivity helper around `t₁` for two continuous functions agreeing at `t₁`.
-/
private lemma exists_pos_on_Icc_of_pos_at {u₁ u₂ : ℝ → ℝ} {t₁ : ℝ}
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) (heq : u₁ t₁ = u₂ t₁) (hpos : 0 < u₁ t₁) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (t₁ - δ) (t₁ + δ), 0 < u₁ t ∧ 0 < u₂ t := by
  have hev : ∀ᶠ t in 𝓝 t₁, 0 < u₁ t ∧ 0 < u₂ t :=
    (hu₁.continuousAt.eventually (Ioi_mem_nhds hpos)).and
      (hu₂.continuousAt.eventually (Ioi_mem_nhds (heq ▸ hpos)))
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε / 2, half_pos hε_pos, fun t ht ↦ hε ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [ht.1, ht.2, half_lt_self hε_pos]

/-- Shared energy equality between two `IsSepHamSol` trajectories that agree at `t₁`. -/
private lemma hamSepEnergy_eq_of_eq_at {f g : ℝ → ℝ} {D : Set ℝ} {x₁ y₁ x₂ y₂ : ℝ → ℝ} {t₁ : ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (h0 : (0 : ℝ) ∈ D)
    (hf_cont : ContinuousOn f D) (hg_cont : Continuous g)
    (h₁ : IsSepHamSol f g D x₁ y₁) (h₂ : IsSepHamSol f g D x₂ y₂)
    (hx₁ : x₁ t₁ = x₂ t₁) (hy₁ : y₁ t₁ = y₂ t₁) (s₁ s₂ : ℝ) :
    hamSepEnergy f g x₁ y₁ s₁ = hamSepEnergy f g x₂ y₂ s₂ := by
  have hE₁ := hamSepEnergy_eq_const hD_open hD_conv h0 hf_cont hg_cont h₁
  have hE₂ := hamSepEnergy_eq_const hD_open hD_conv h0 hf_cont hg_cont h₂
  have ht₁ : hamSepEnergy f g x₁ y₁ t₁ = hamSepEnergy f g x₂ y₂ t₁ := by
    simp only [hamSepEnergy_def, hx₁, hy₁]
  linarith [hE₁ s₁, hE₁ t₁, hE₂ s₂, hE₂ t₁]

/-- Local coincidence of two separable Hamiltonian solutions around a point where
`x₁ t₁ = x₂ t₁ > 0` and `y₁ t₁ = y₂ t₁`. -/
private lemma isSepHamSol_eq_eventually_of_pos_fst {f g : ℝ → ℝ} {D : Set ℝ}
    {x₁ y₁ x₂ y₂ : ℝ → ℝ} {t₁ : ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D) (hg_cont : Continuous g)
    (h₁ : IsSepHamSol f g D x₁ y₁) (h₂ : IsSepHamSol f g D x₂ y₂)
    (hx₁ : x₁ t₁ = x₂ t₁) (hy₁ : y₁ t₁ = y₂ t₁) (hx_pos : 0 < x₁ t₁) :
    ∀ᶠ t in 𝓝 t₁, (x₁ t, y₁ t) = (x₂ t, y₂ t) := by
  obtain ⟨δ, hδ_pos, hpos_Icc⟩ :=
    exists_pos_on_Icc_of_pos_at h₁.continuous_fst h₂.continuous_fst hx₁ hx_pos
  have hx_eq_of_y_eq : ∀ s₁ s₂ : ℝ, s₁ ∈ Set.Ioo (t₁ - δ) (t₁ + δ) →
      s₂ ∈ Set.Ioo (t₁ - δ) (t₁ + δ) → y₁ s₁ = y₂ s₂ → x₁ s₁ = x₂ s₂ := by
    intro s₁ s₂ hs₁ hs₂ hy_eq
    have h1 := (hpos_Icc s₁ (Ioo_subset_Icc_self hs₁)).1
    have h2 := (hpos_Icc s₂ (Ioo_subset_Icc_self hs₂)).2
    have hEs := hamSepEnergy_eq_of_eq_at hf.isOpen hf.convex hf.zero_mem
      hf_cont hg_cont h₁ h₂ hx₁ hy₁ s₁ s₂
    simp only [hamSepEnergy_def, hy_eq] at hEs
    exact hamPotential_injOn_nonneg hf hf_cont
      ⟨h₁.mem_domain s₁, h1.le⟩ ⟨h₂.mem_domain s₂, h2.le⟩ (by linarith)
  have hy_ev : ∀ᶠ t in 𝓝 t₁, y₁ t = y₂ t := by
    refine eq_eventually_of_strictMonoOn_local_inv (a := t₁ - δ) (b := t₁ + δ)
      (by linarith) (by linarith)
      h₁.continuous_snd.continuousOn h₂.continuous_snd.continuousOn
      (fun t ht ↦ ⟨h₁.hasDerivAt_snd t, mul_pos zero_lt_two
        (hf.pos_of_pos (h₁.mem_domain t) (hpos_Icc t (Ioo_subset_Icc_self ht)).1)⟩)
      (fun t ht ↦ ⟨h₂.hasDerivAt_snd t, mul_pos zero_lt_two
        (hf.pos_of_pos (h₂.mem_domain t) (hpos_Icc t (Ioo_subset_Icc_self ht)).2)⟩)
      hy₁ (fun s₁ s₂ hs₁ hs₂ hy_eq ↦ by rw [hx_eq_of_y_eq s₁ s₂ hs₁ hs₂ hy_eq])
  filter_upwards [Ioo_mem_nhds (by linarith : t₁ - δ < t₁) (by linarith : t₁ < t₁ + δ), hy_ev] with
    t ht_Ioo hy_eq
  exact Prod.ext (hx_eq_of_y_eq t t ht_Ioo ht_Ioo hy_eq) hy_eq

/-- Local coincidence of two separable Hamiltonian solutions around a point where `x₁ t₁ = x₂ t₁`
and `y₁ t₁ = y₂ t₁ > 0`. -/
private lemma isSepHamSol_eq_eventually_of_pos_snd {f g : ℝ → ℝ} {D : Set ℝ}
    {x₁ y₁ x₂ y₂ : ℝ → ℝ} {t₁ : ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (h₁ : IsSepHamSol f g D x₁ y₁) (h₂ : IsSepHamSol f g D x₂ y₂)
    (hx₁ : x₁ t₁ = x₂ t₁) (hy₁ : y₁ t₁ = y₂ t₁) (hy_pos : 0 < y₁ t₁) :
    ∀ᶠ t in 𝓝 t₁, (x₁ t, y₁ t) = (x₂ t, y₂ t) := by
  obtain ⟨δ, hδ_pos, hpos_Icc⟩ :=
    exists_pos_on_Icc_of_pos_at h₁.continuous_snd h₂.continuous_snd hy₁ hy_pos
  have hy_eq_of_neg_x_eq : ∀ s₁ s₂ : ℝ, s₁ ∈ Set.Ioo (t₁ - δ) (t₁ + δ) →
      s₂ ∈ Set.Ioo (t₁ - δ) (t₁ + δ) → -x₁ s₁ = -x₂ s₂ → y₁ s₁ = y₂ s₂ := by
    intro s₁ s₂ hs₁ hs₂ hneg_eq
    have hx_eq : x₁ s₁ = x₂ s₂ := by linarith
    have h1 := (hpos_Icc s₁ (Ioo_subset_Icc_self hs₁)).1
    have h2 := (hpos_Icc s₂ (Ioo_subset_Icc_self hs₂)).2
    have hEs := hamSepEnergy_eq_of_eq_at hf.isOpen hf.convex hf.zero_mem
      hf_cont hg_cont h₁ h₂ hx₁ hy₁ s₁ s₂
    simp only [hamSepEnergy_def, hx_eq] at hEs
    exact hamPotential_injOn_nonneg hg hg_cont.continuousOn
      ⟨Set.mem_univ _, h1.le⟩ ⟨Set.mem_univ _, h2.le⟩ (by linarith)
  have hneg_x_ev : ∀ᶠ t in 𝓝 t₁, -x₁ t = -x₂ t := by
    refine eq_eventually_of_strictMonoOn_local_inv (a := t₁ - δ) (b := t₁ + δ)
      (by linarith) (by linarith)
      h₁.continuous_fst.neg.continuousOn h₂.continuous_fst.neg.continuousOn
      (fun t ht ↦ ⟨by simpa only [neg_neg] using (h₁.hasDerivAt_fst t).fun_neg,
        hg.pos_of_pos (Set.mem_univ _) (hpos_Icc t (Ioo_subset_Icc_self ht)).1⟩)
      (fun t ht ↦ ⟨by simpa only [neg_neg] using (h₂.hasDerivAt_fst t).fun_neg,
        hg.pos_of_pos (Set.mem_univ _) (hpos_Icc t (Ioo_subset_Icc_self ht)).2⟩)
      (congrArg Neg.neg hx₁)
      (fun s₁ s₂ hs₁ hs₂ hneg_eq ↦ by rw [hy_eq_of_neg_x_eq s₁ s₂ hs₁ hs₂ hneg_eq])
  filter_upwards [Ioo_mem_nhds (by linarith : t₁ - δ < t₁) (by linarith : t₁ < t₁ + δ),
    hneg_x_ev] with t ht_Ioo hneg_eq
  exact Prod.ext (by linarith) (hy_eq_of_neg_x_eq t t ht_Ioo ht_Ioo hneg_eq)

/-- Lipschitz-free global uniqueness for `Papers.arxiv_2207_13615.IsSepHamSol` under
`Papers.arxiv_2207_13615.OddSignCond` and continuity of `f` and `g`. -/
theorem IsSepHamSol.eq_of_eq_at_of_oddSignCond {f g : ℝ → ℝ} {D : Set ℝ}
    {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (h₁ : IsSepHamSol f g D x₁ y₁) (h₂ : IsSepHamSol f g D x₂ y₂)
    {t₀ : ℝ} (hx₀ : x₁ t₀ = x₂ t₀) (hy₀ : y₁ t₀ = y₂ t₀) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  let E : ℝ := hamSepEnergy f g x₁ y₁ t₀
  have hE₁ : ∀ t : ℝ, hamSepEnergy f g x₁ y₁ t = E := by
    intro t
    have h1 := hamSepEnergy_eq_const hf.isOpen hf.convex hf.zero_mem hf_cont hg_cont h₁ t
    have h0 := hamSepEnergy_eq_const hf.isOpen hf.convex hf.zero_mem hf_cont hg_cont h₁ t₀
    exact h1.trans h0.symm
  have hE₂ : ∀ t : ℝ, hamSepEnergy f g x₂ y₂ t = E := by
    intro t
    exact (hamSepEnergy_eq_of_eq_at hf.isOpen hf.convex hf.zero_mem
      hf_cont hg_cont h₁ h₂ hx₀ hy₀ t₀ t).symm.trans (hE₁ t₀)
  have hE_nonneg : 0 ≤ E := by
    have hG := hamPotential_nonneg hg hg_cont.continuousOn (Set.mem_univ (y₁ t₀))
    have hF := hamPotential_nonneg hf hf_cont (h₁.mem_domain t₀)
    change 0 ≤ hamPotential g (y₁ t₀) + 2 * hamPotential f (x₁ t₀)
    linarith
  rcases eq_or_lt_of_le hE_nonneg with hE_zero | hE_pos
  · have hzero_of_sol : ∀ {x y : ℝ → ℝ}, IsSepHamSol f g D x y →
        (∀ t, hamSepEnergy f g x y t = E) → ∀ t, x t = 0 ∧ y t = 0 := by
      intro x y h hE t
      have hG := hamPotential_nonneg hg hg_cont.continuousOn (Set.mem_univ (y t))
      have hF := hamPotential_nonneg hf hf_cont (h.mem_domain t)
      have hEt : hamPotential g (y t) + 2 * hamPotential f (x t) = 0 :=
        (hE t).trans hE_zero.symm
      exact ⟨(hamPotential_eq_zero_iff hf hf_cont (h.mem_domain t)).mp (by linarith),
        (hamPotential_eq_zero_iff hg hg_cont.continuousOn (Set.mem_univ (y t))).mp (by linarith)⟩
    exact ⟨funext fun t ↦ (hzero_of_sol h₁ hE₁ t).1.trans (hzero_of_sol h₂ hE₂ t).1.symm,
      funext fun t ↦ (hzero_of_sol h₁ hE₁ t).2.trans (hzero_of_sol h₂ hE₂ t).2.symm⟩
  · let A : Set ℝ := {t : ℝ | (x₁ t, y₁ t) = (x₂ t, y₂ t)}
    have hA_closed : IsClosed A :=
      isClosed_eq (h₁.continuous_fst.prodMk h₁.continuous_snd)
        (h₂.continuous_fst.prodMk h₂.continuous_snd)
    have hA_open : IsOpen A := by
      rw [isOpen_iff_eventually]
      intro t₁ ht₁
      have hx₁ : x₁ t₁ = x₂ t₁ := congrArg Prod.fst ht₁
      have hy₁ : y₁ t₁ = y₂ t₁ := congrArg Prod.snd ht₁
      have hne : x₁ t₁ ≠ 0 ∨ y₁ t₁ ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have hEt₁ : E = 0 := by
          rw [← hE₁ t₁, hamSepEnergy_def, hboth.1, hboth.2, hamPotential_zero, hamPotential_zero]
          ring
        linarith
      rcases hne with hx_ne | hy_ne
      · rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
        · have hev := isSepHamSol_eq_eventually_of_pos_fst hf hf_cont hg_cont
            (h₁.neg hf hg) (h₂.neg hf hg) (by simp only [hx₁]) (by simp only [hy₁])
            (neg_pos.mpr hx_neg)
          refine hev.mono fun t ht ↦ Prod.ext ?_ ?_
          · linarith [congrArg Prod.fst ht]
          · linarith [congrArg Prod.snd ht]
        · exact isSepHamSol_eq_eventually_of_pos_fst hf hf_cont hg_cont h₁ h₂ hx₁ hy₁ hx_pos
      · rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
        · have hev := isSepHamSol_eq_eventually_of_pos_snd hf hf_cont hg hg_cont
            (h₁.neg hf hg) (h₂.neg hf hg) (by simp only [hx₁]) (by simp only [hy₁])
            (neg_pos.mpr hy_neg)
          refine hev.mono fun t ht ↦ Prod.ext ?_ ?_
          · linarith [congrArg Prod.fst ht]
          · linarith [congrArg Prod.snd ht]
        · exact isSepHamSol_eq_eventually_of_pos_snd hf hf_cont hg hg_cont h₁ h₂ hx₁ hy₁ hy_pos
    have hA_clopen : IsClopen A := ⟨hA_closed, hA_open⟩
    have hA_univ : A = Set.univ := hA_clopen.eq_univ ⟨t₀, Prod.ext hx₀ hy₀⟩
    refine ⟨funext fun t ↦ ?_, funext fun t ↦ ?_⟩
    · have ht : (x₁ t, y₁ t) = (x₂ t, y₂ t) := by
        change t ∈ A
        rw [hA_univ]
        exact Set.mem_univ t
      exact congrArg Prod.fst ht
    · have ht : (x₁ t, y₁ t) = (x₂ t, y₂ t) := by
        change t ∈ A
        rw [hA_univ]
        exact Set.mem_univ t
      exact congrArg Prod.snd ht

/-- For a separable Hamiltonian ODE solution `(x, y)` with `f` continuous on an open convex
domain `D` containing `0` and `g` continuous satisfying `OddSignCond`, `(x, y)` has minimal
positive period `T` iff `x` has minimal positive period `T` (without requiring `g` injective). -/
theorem isLeast_periodic_pair_iff_fst_of_isSepHamSol {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hf_cont : ContinuousOn f D) (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (h0 : (0 : ℝ) ∈ D) (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (h : IsSepHamSol f g D x y) (T : ℝ) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} T ↔
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T := by
  have hper : ∀ p : ℝ, Function.Periodic (fun t ↦ (x t, y t)) p ↔ Function.Periodic x p := by
    intro p
    constructor
    · intro hper t
      exact congrArg Prod.fst (hper t)
    · intro hx_per t
      have hfun : (fun u ↦ x (u + p)) = x := funext hx_per
      have hd1 : HasDerivAt x (-g (y (t + p))) t := by
        simpa only [hfun] using (h.hasDerivAt_fst (t + p)).comp_add_const t p
      have hg_eq : g (y (t + p)) = g (y t) := by
        have hneg : -g (y (t + p)) = -g (y t) := hd1.unique (h.hasDerivAt_fst t)
        linarith
      have hE1 := hamSepEnergy_eq_const hD_open hD_conv h0 hf_cont hg_cont h (t + p)
      have hE2 := hamSepEnergy_eq_const hD_open hD_conv h0 hf_cont hg_cont h t
      have hpot_eq : hamPotential g (y (t + p)) = hamPotential g (y t) := by
        have hE : hamSepEnergy f g x y (t + p) = hamSepEnergy f g x y t := hE1.trans hE2.symm
        simp only [hamSepEnergy_def, hx_per t] at hE
        linarith
      have habs_pot : hamPotential g |y (t + p)| = hamPotential g |y t| := by
        have hpot_abs : ∀ u : ℝ, hamPotential g |u| = hamPotential g u := fun u ↦ by
          rcases le_total 0 u with hu | hu
          · rw [abs_of_nonneg hu]
          · rw [abs_of_nonpos hu, hamPotential_neg hg (Set.mem_univ u)]
        rw [hpot_abs, hpot_abs, hpot_eq]
      have habs_eq : |y (t + p)| = |y t| :=
        hamPotential_injOn_nonneg hg hg_cont.continuousOn
          ⟨Set.mem_univ _, abs_nonneg _⟩ ⟨Set.mem_univ _, abs_nonneg _⟩ habs_pot
      have hy_eq : y (t + p) = y t := by
        rcases eq_or_ne (y (t + p)) (y t) with heq | hne
        · exact heq
        · exfalso
          have hneg : y (t + p) = -y t := by
            rcases abs_eq_abs.mp habs_eq with h1 | h2
            · exact (hne h1).elim
            · exact h2
          have hy_ne : y t ≠ 0 := by
            intro hy0
            rw [hy0, neg_zero] at hneg
            exact hne (hneg.trans hy0.symm)
          rw [hneg, hg.odd (Set.mem_univ (y t))] at hg_eq
          have hgt0 : g (y t) = 0 := by linarith
          exact hy_ne ((hg.eq_zero_iff (Set.mem_univ (y t))).mp hgt0)
      exact Prod.ext (hx_per t) hy_eq
  simp only [hper]

/-! ### 5. Symmetries and Period Formula for Periodic Hamiltonian Orbits -/

/-- Any `t : ℝ` is congruent modulo `T > 0` to a point in `[a, a + T]`. -/
private lemma exists_mem_Icc_periodic_eq {x : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hx : Function.Periodic x T) (a t : ℝ) :
    ∃ s ∈ Set.Icc a (a + T), x t = x s := by
  let k : ℤ := ⌊(t - a) / T⌋
  let s : ℝ := t - k * T
  have hdiv : 0 ≤ (t - a) / T - k ∧ (t - a) / T - k < 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  have hdiff : s - a = T * ((t - a) / T - k) := by
    dsimp only [s]
    field_simp [hT.ne']
    ring
  have hs_ge : a ≤ s := by
    have h0 : 0 ≤ s - a := hdiff ▸ mul_nonneg hT.le hdiv.1
    linarith
  have hs_le : s ≤ a + T := by
    have h1 : s - a ≤ T := by
      rw [hdiff]
      nlinarith [hdiv.2]
    linarith
  exact ⟨s, ⟨hs_ge, hs_le⟩, (hx.sub_int_mul_eq k).symm⟩

/-- Reflection symmetry of a Hamiltonian solution `(x, y)` about any time `t₀` where `y t₀ = 0`:
`x(t₀ + t) = x(t₀ - t)` and `y(t₀ + t) = -y(t₀ - t)`. -/
theorem IsHamSol.even_fst_odd_snd_of_snd_zero {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ} {t₀ : ℝ}
    (hLip : LocallyLipschitzOn D f) (h : IsHamSol f D x y)
    (hy₀ : y t₀ = 0) :
    ∀ t : ℝ, x (t₀ + t) = x (t₀ - t) ∧ y (t₀ + t) = -y (t₀ - t) := by
  let x₁ : ℝ → ℝ := fun t ↦ x (t₀ + t)
  let y₁ : ℝ → ℝ := fun t ↦ y (t₀ + t)
  let x₂ : ℝ → ℝ := fun t ↦ x (t₀ - t)
  let y₂ : ℝ → ℝ := fun t ↦ -y (t₀ - t)
  have h₁ : IsHamSol f D x₁ y₁ := by
    simpa only [x₁, y₁, add_comm t₀] using h.shift t₀
  have h₂ : IsHamSol f D x₂ y₂ := by
    have hs := (h.shift t₀).rev_snd_neg
    simpa only [x₂, y₂, add_comm t₀, sub_eq_add_neg] using hs
  have hx₀ : x₁ 0 = x₂ 0 := by simp only [x₁, x₂, add_zero, sub_zero]
  have hy0 : y₁ 0 = y₂ 0 := by simp only [y₁, y₂, add_zero, sub_zero, hy₀, neg_zero]
  obtain ⟨hx_eq, hy_eq⟩ := IsHamSol.eq_of_eq_at hLip h₁ h₂ hx₀ hy0
  intro t
  exact ⟨congrFun hx_eq t, congrFun hy_eq t⟩

/-- Lipschitz-free reflection symmetry of a separable Hamiltonian solution `(x, y)` about any
time `t₀` where `y t₀ = 0`: `x(t₀ + t) = x(t₀ - t)` and `y(t₀ + t) = -y(t₀ - t)`. -/
theorem IsSepHamSol.even_fst_odd_snd_of_snd_zero {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    {t₀ : ℝ} (hf : OddSignCond f D) (hf_cont : ContinuousOn f D)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (h : IsSepHamSol f g D x y) (hy₀ : y t₀ = 0) :
    ∀ t : ℝ, x (t₀ + t) = x (t₀ - t) ∧ y (t₀ + t) = -y (t₀ - t) := by
  let x₁ : ℝ → ℝ := fun t ↦ x (t₀ + t)
  let y₁ : ℝ → ℝ := fun t ↦ y (t₀ + t)
  let x₂ : ℝ → ℝ := fun t ↦ x (t₀ - t)
  let y₂ : ℝ → ℝ := fun t ↦ -y (t₀ - t)
  have h₁ : IsSepHamSol f g D x₁ y₁ := by
    simpa only [x₁, y₁, add_comm t₀] using h.shift t₀
  have h₂ : IsSepHamSol f g D x₂ y₂ := by
    have hs := (h.shift t₀).rev_snd_neg hg
    simpa only [x₂, y₂, add_comm t₀, sub_eq_add_neg] using hs
  have hx₀ : x₁ 0 = x₂ 0 := by simp only [x₁, x₂, add_zero, sub_zero]
  have hy0 : y₁ 0 = y₂ 0 := by simp only [y₁, y₂, add_zero, sub_zero, hy₀, neg_zero]
  obtain ⟨hx_eq, hy_eq⟩ :=
    IsSepHamSol.eq_of_eq_at_of_oddSignCond hf hf_cont hg hg_cont h₁ h₂ hx₀ hy0
  intro t
  exact ⟨congrFun hx_eq t, congrFun hy_eq t⟩

/-- Half-period antiperiodicity of any periodic separable Hamiltonian orbit with minimal positive
period `T` under `Papers.arxiv_2207_13615.OddSignCond` and continuity of `f` and `g` (without
local Lipschitz regularity): `x(t + T / 2) = -x(t)` and `y(t + T / 2) = -y(t)`. -/
theorem IsSepHamSol.half_period_antiperiodic {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ} {T : ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (h : IsSepHamSol f g D x y)
    (hT : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} T) :
    ∀ t : ℝ, x (t + T / 2) = -x t ∧ y (t + T / 2) = -y t := by
  have hT_pos : 0 < T := isLeast_periodic_pos hT
  have hT_per : Function.Periodic (fun t ↦ (x t, y t)) T := isLeast_periodic_periodic hT
  have hx_per : Function.Periodic x T := fun u ↦ congrArg Prod.fst (hT_per u)
  have hIcc_ne : (Set.Icc 0 T).Nonempty := ⟨0, le_rfl, hT_pos.le⟩
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne h.continuous_fst.continuousOn
  have ht_max_global : IsMaxOn x Set.univ t_max := by
    intro t _
    obtain ⟨s, hs_mem, hxs⟩ := exists_mem_Icc_periodic_eq hT_pos hx_per 0 t
    change x t ≤ x t_max
    rw [zero_add] at hs_mem
    rw [hxs]
    exact ht_max hs_mem
  have hy_max : y t_max = 0 := by
    have hloc : IsLocalMax x t_max := ht_max_global.isLocalMax Filter.univ_mem
    have hderiv0 : deriv x t_max = 0 := hloc.deriv_eq_zero
    have hderiv : deriv x t_max = -g (y t_max) := (h.hasDerivAt_fst t_max).deriv
    have hg0 : g (y t_max) = 0 := by linarith
    exact (hg.eq_zero_iff (Set.mem_univ (y t_max))).mp hg0
  have hE_eq : ∀ t : ℝ, hamSepEnergy f g x y t = 2 * hamPotential f (x t_max) := by
    intro t
    have hshift := h.shift t_max
    have hc := hamSepEnergy_eq_two_mul_hamPotential_of_zero hf.isOpen hf.convex hf.zero_mem
      hf_cont hg_cont hshift (a := x t_max) (by simp only [zero_add])
      (by simpa only [zero_add] using hy_max) (t - t_max)
    simpa only [hamSepEnergy_def, sub_add_cancel] using hc
  have ha_pos : 0 < x t_max := by
    by_contra hle
    push Not at hle
    have hpot_le : ∀ t : ℝ, hamPotential f (x t_max) ≤ hamPotential f (x t) := by
      intro t
      have hxt : x t ≤ x t_max := ht_max_global (Set.mem_univ t)
      have h1 : 0 ≤ -x t_max := by linarith
      have h2 : -x t_max ≤ -x t := by linarith
      have hmono := strictMonoOn_hamPotential_nonneg hf hf_cont
      rw [← hamPotential_neg hf (h.mem_domain t_max), ← hamPotential_neg hf (h.mem_domain t)]
      exact hmono.monotoneOn ⟨hf.neg_mem (h.mem_domain t_max), h1⟩
        ⟨hf.neg_mem (h.mem_domain t), h1.trans h2⟩ h2
    have hy_zero : ∀ t : ℝ, y t = 0 := by
      intro t
      have hEt := hE_eq t
      rw [hamSepEnergy_def] at hEt
      have h4 := hpot_le t
      have hpot_le0 : hamPotential g (y t) ≤ 0 := by linarith
      have hpot_ge0 : 0 ≤ hamPotential g (y t) :=
        hamPotential_nonneg hg hg_cont.continuousOn (Set.mem_univ (y t))
      exact (hamPotential_eq_zero_iff hg hg_cont.continuousOn (Set.mem_univ (y t))).mp
        (le_antisymm hpot_le0 hpot_ge0)
    have hx_const : ∀ t : ℝ, x t = x 0 := by
      have hd : ∀ t : ℝ, deriv x t = 0 := fun t ↦ by
        rw [(h.hasDerivAt_fst t).deriv, hy_zero t, hg.map_zero, neg_zero]
      exact fun t ↦ is_const_of_deriv_eq_zero h.differentiable_fst hd t 0
    have hconst_x : x = fun _ ↦ x 0 := funext hx_const
    have hTx : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T :=
      (isLeast_periodic_pair_iff_fst_of_isSepHamSol hf_cont hf.isOpen hf.convex hf.zero_mem
        hg hg_cont h T).mp hT
    rw [hconst_x] at hTx
    exact not_isLeast_periodic_const (x 0) T hT_pos hTx
  have hIcc_min_ne : (Set.Icc t_max (t_max + T)).Nonempty :=
    ⟨t_max, le_rfl, le_add_of_nonneg_right hT_pos.le⟩
  obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn hIcc_min_ne h.continuous_fst.continuousOn
  have ht_min_global : IsMinOn x Set.univ t_min := by
    intro t _
    obtain ⟨s, hs_mem, hxs⟩ := exists_mem_Icc_periodic_eq hT_pos hx_per t_max t
    change x t_min ≤ x t
    rw [hxs]
    exact ht_min hs_mem
  have hy_min : y t_min = 0 := by
    have hloc : IsLocalMin x t_min := ht_min_global.isLocalMin Filter.univ_mem
    have hderiv0 : deriv x t_min = 0 := hloc.deriv_eq_zero
    have hderiv : deriv x t_min = -g (y t_min) := (h.hasDerivAt_fst t_min).deriv
    have hg0 : g (y t_min) = 0 := by linarith
    exact (hg.eq_zero_iff (Set.mem_univ (y t_min))).mp hg0
  have hx_min_neg : x t_min < 0 := by
    by_contra hge
    push Not at hge
    have hpot_eq : hamPotential f (x t_min) = hamPotential f (x t_max) := by
      have hEt := hE_eq t_min
      rw [hamSepEnergy_def, hy_min, hamPotential_zero, zero_add] at hEt
      linarith
    have hx_eq : x t_min = x t_max :=
      hamPotential_injOn_nonneg hf hf_cont
        ⟨h.mem_domain t_min, hge⟩ ⟨h.mem_domain t_max, ha_pos.le⟩ hpot_eq
    have hx_const : ∀ t : ℝ, x t = x t_max := fun t ↦
      le_antisymm (ht_max_global (Set.mem_univ t)) (hx_eq ▸ ht_min_global (Set.mem_univ t))
    have hconst_x : x = fun _ ↦ x t_max := funext hx_const
    have hTx : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T :=
      (isLeast_periodic_pair_iff_fst_of_isSepHamSol hf_cont hf.isOpen hf.convex hf.zero_mem
        hg hg_cont h T).mp hT
    rw [hconst_x] at hTx
    exact not_isLeast_periodic_const (x t_max) T hT_pos hTx
  have hx_min_eq : x t_min = -x t_max := by
    have hpot_eq : hamPotential f (-x t_min) = hamPotential f (x t_max) := by
      rw [hamPotential_neg hf (h.mem_domain t_min)]
      have hEt := hE_eq t_min
      rw [hamSepEnergy_def, hy_min, hamPotential_zero, zero_add] at hEt
      linarith
    have hneg_eq : -x t_min = x t_max :=
      hamPotential_injOn_nonneg hf hf_cont
        ⟨hf.neg_mem (h.mem_domain t_min), (neg_pos.mpr hx_min_neg).le⟩
        ⟨h.mem_domain t_max, ha_pos.le⟩ hpot_eq
    linarith
  let τ : ℝ := t_min - t_max
  have hτ_pos : 0 < τ := by
    refine lt_of_le_of_ne (sub_nonneg.mpr ht_min_mem.1) ?_
    intro h0
    have hteq : t_min = t_max := by linarith
    rw [hteq] at hx_min_eq
    linarith
  have hτ_lt : τ < T := by
    refine lt_of_le_of_ne (sub_le_iff_le_add'.mpr ht_min_mem.2) ?_
    intro hT_eq
    have hteq : t_min = t_max + T := by linarith
    have hx_eq : x t_min = x t_max := by rw [hteq]; exact hx_per t_max
    linarith
  have hsym_max := h.even_fst_odd_snd_of_snd_zero hf hf_cont hg hg_cont hy_max
  have hsym_min := h.even_fst_odd_snd_of_snd_zero hf hf_cont hg hg_cont hy_min
  have h2τ_per : Function.Periodic (fun t ↦ (x t, y t)) (2 * τ) := by
    intro t
    let u : ℝ := t + τ - t_max
    have hu1 : t_min + u = t + 2 * τ := by dsimp only [τ, u]; ring
    have hu2 : t_min - u = t_max - (t - t_max) := by dsimp only [τ, u]; ring
    have hu3 : t_max + (t - t_max) = t := by ring
    have hx_step : x (t + 2 * τ) = x t := by
      rw [← hu1, (hsym_min u).1, hu2, ← (hsym_max (t - t_max)).1, hu3]
    have hy_step : y (t + 2 * τ) = y t := by
      have hmax := (hsym_max (t - t_max)).2
      rw [hu3] at hmax
      rw [← hu1, (hsym_min u).2, hu2]
      linarith
    exact Prod.ext hx_step hy_step
  have hle_2τ : T ≤ 2 * τ := isLeast_periodic_le hT (by linarith) h2τ_per
  have h2T_sub_per : Function.Periodic (fun t ↦ (x t, y t)) (2 * T - 2 * τ) := by
    have h2T : Function.Periodic (fun t ↦ (x t, y t)) (2 * T) := by
      simpa only [Nat.cast_ofNat] using hT_per.nat_mul 2
    exact h2T.sub_period h2τ_per
  have hle_sub : T ≤ 2 * T - 2 * τ := isLeast_periodic_le hT (by linarith) h2T_sub_per
  have hτ_eq : τ = T / 2 := by linarith
  have ht_min_eq : t_min = t_max + T / 2 := by linarith
  have h_eq := IsSepHamSol.eq_of_eq_at_of_oddSignCond hf hf_cont hg hg_cont
    (h.shift (T / 2)) (h.neg hf hg) (t₀ := t_max)
    (by simp only [← ht_min_eq, hx_min_eq])
    (by simp only [← ht_min_eq, hy_min, hy_max, neg_zero])
  intro t
  exact ⟨congrFun h_eq.1 t, congrFun h_eq.2 t⟩

/-- Half-period antiperiodicity of any periodic Hamiltonian orbit with minimal positive period `T`
under `Papers.arxiv_2207_13615.OddSignCond` and `ContinuousOn f D`:
`x(t + T / 2) = -x(t)` and `y(t + T / 2) = -y(t)`. -/
theorem IsHamSol.half_period_antiperiodic {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ} {T : ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D) (h : IsHamSol f D x y)
    (hT : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} T) :
    ∀ t : ℝ, x (t + T / 2) = -x t ∧ y (t + T / 2) = -y t :=
  IsSepHamSol.half_period_antiperiodic hf hf_cont oddSignCond_id continuous_id h hT

/-- Quarter-period and half-period symmetries for a periodic separable Hamiltonian orbit starting on
the horizontal axis `y(0) = 0` with minimal positive period `T`, under
`Papers.arxiv_2207_13615.OddSignCond` and continuity of `f` and `g` (Appendix A Proposition in
`arXiv:2207.13615v3`, `main.tex:818-835`, without local Lipschitz regularity). -/
theorem IsSepHamSol.quarter_period_symm {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ} {T : ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (h : IsSepHamSol f g D x y) (hy₀ : y 0 = 0)
    (hT : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} T) :
    ((∀ t : ℝ, x (-t) = x t) ∧ (∀ t : ℝ, y (-t) = -y t)) ∧
      ((∀ t : ℝ, x (T / 4 - t) = -x (T / 4 + t)) ∧
        (∀ t : ℝ, y (T / 4 - t) = y (T / 4 + t))) ∧
      (∀ t : ℝ, (x t, y t) = (-x (T / 2 - t), y (T / 2 - t)) ∧
        (x t, y t) = (-x (T / 2 + t), -y (T / 2 + t)) ∧
        (x t, y t) = (x (T - t), -y (T - t))) := by
  have heven : ∀ t : ℝ, x (-t) = x t := fun t ↦ by
    simpa only [zero_add, zero_sub] using
      (h.even_fst_odd_snd_of_snd_zero hf hf_cont hg hg_cont hy₀ t).1.symm
  have hodd : ∀ t : ℝ, y (-t) = -y t := fun t ↦ by
    have hy := (h.even_fst_odd_snd_of_snd_zero hf hf_cont hg hg_cont hy₀ t).2
    simp only [zero_add, zero_sub] at hy
    linarith
  have hanti := h.half_period_antiperiodic hf hf_cont hg hg_cont hT
  have hper := isLeast_periodic_periodic hT
  refine ⟨⟨heven, hodd⟩, ⟨?_, ?_⟩, ?_⟩
  · intro t
    have h1 := (hanti (-(T / 4 + t))).1
    have harg : -(T / 4 + t) + T / 2 = T / 4 - t := by ring
    rw [harg, heven] at h1
    exact h1
  · intro t
    have h1 := (hanti (-(T / 4 + t))).2
    have harg : -(T / 4 + t) + T / 2 = T / 4 - t := by ring
    rw [harg, hodd, neg_neg] at h1
    exact h1
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · have hx1 : x (T / 2 - t) = -x (-t) := by
        simpa only [neg_add_eq_sub] using (hanti (-t)).1
      have hy1 : y (T / 2 - t) = -y (-t) := by
        simpa only [neg_add_eq_sub] using (hanti (-t)).2
      rw [heven] at hx1
      rw [hodd, neg_neg] at hy1
      exact Prod.ext (by linarith) hy1.symm
    · have h1 := hanti t
      rw [add_comm t (T / 2)] at h1
      exact Prod.ext (by linarith [h1.1]) (by linarith [h1.2])
    · have hpt : (x (-t + T), y (-t + T)) = (x (-t), y (-t)) := hper (-t)
      have harg : -t + T = T - t := by ring
      rw [harg, heven, hodd] at hpt
      exact Prod.ext (congrArg Prod.fst hpt).symm (by linarith [congrArg Prod.snd hpt])

/-- Quarter-period and half-period symmetries for a periodic Hamiltonian orbit starting on the
horizontal axis `y(0) = 0` under `Papers.arxiv_2207_13615.OddSignCond` and `ContinuousOn f D`. -/
theorem IsHamSol.quarter_period_symm {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ} {T : ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D) (h : IsHamSol f D x y)
    (hy₀ : y 0 = 0)
    (hT : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} T) :
    ((∀ t : ℝ, x (-t) = x t) ∧ (∀ t : ℝ, y (-t) = -y t)) ∧
      ((∀ t : ℝ, x (T / 4 - t) = -x (T / 4 + t)) ∧
        (∀ t : ℝ, y (T / 4 - t) = y (T / 4 + t))) ∧
      (∀ t : ℝ, (x t, y t) = (-x (T / 2 - t), y (T / 2 - t)) ∧
        (x t, y t) = (-x (T / 2 + t), -y (T / 2 + t)) ∧
        (x t, y t) = (x (T - t), -y (T - t))) :=
  IsSepHamSol.quarter_period_symm hf hf_cont oddSignCond_id continuous_id h hy₀ hT

/-- Period integral formula for a periodic Hamiltonian orbit starting at `(a, 0)` with `a > 0`:
`T = 2 * ∫ u in 0..a, 1 / Real.sqrt (hamPotential f a - hamPotential f u)`. -/
theorem IsHamSol.period_eq_two_mul_integral {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ} {a T : ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D) (h : IsHamSol f D x y)
    (hx₀ : x 0 = a) (ha : 0 < a) (hy₀ : y 0 = 0)
    (hT : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} T) :
    T = 2 * ∫ u in (0 : ℝ)..a, 1 / Real.sqrt (hamPotential f a - hamPotential f u) := by
  have hT_pos : 0 < T := isLeast_periodic_pos hT
  have hsym := h.quarter_period_symm hf hf_cont hy₀ hT
  have hx_qtr : x (T / 4) = 0 := by
    have hq := hsym.2.1.1 0
    simp only [sub_zero, add_zero] at hq
    linarith
  have hy_deriv0 : HasDerivAt y (2 * f a) 0 := by
    simpa only [hx₀] using h.hasDerivAt_snd 0
  have hfa_pos : 0 < f a := hf.pos_of_pos (hx₀ ▸ h.mem_domain 0) ha
  have hy_pos_near : ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, 0 < y t := by
    have hslope : Tendsto (slope y 0) (𝓝[>] 0) (𝓝 (2 * f a)) :=
      (hasDerivAt_iff_tendsto_slope.mp hy_deriv0).mono_left (nhdsGT_le_nhdsNE 0)
    have hev : ∀ᶠ t in 𝓝[>] 0, 0 < slope y 0 t := hslope (Ioi_mem_nhds (by positivity))
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGT_basis 0).eventually_iff.mp hev
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    have hs := hδ ht
    rw [slope_def_field, hy₀, sub_zero, sub_zero] at hs
    exact (div_pos_iff_of_pos_right ht.1).mp hs
  obtain ⟨δ, hδ_pos, hδ⟩ := hy_pos_near
  have hy_pos_Ioo : ∀ t ∈ Set.Ioo 0 (T / 2), 0 < y t := by
    intro t ht
    by_contra hle
    push Not at hle
    let t₁ : ℝ := min (t / 2) (δ / 2)
    have ht₁_pos : 0 < t₁ := lt_min (half_pos ht.1) (half_pos hδ_pos)
    have ht₁_lt_t : t₁ < t := (min_le_left _ _).trans_lt (half_lt_self ht.1)
    have ht₁_lt_δ : t₁ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hyt₁ : 0 < y t₁ := hδ t₁ ⟨ht₁_pos, ht₁_lt_δ⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (y t) (y t₁) := ⟨hle, hyt₁.le⟩
    obtain ⟨s, hs_mem, hys⟩ :=
      intermediate_value_Icc' ht₁_lt_t.le h.continuous_snd.continuousOn h0_mem
    have hs_pos : 0 < s := lt_of_lt_of_le ht₁_pos hs_mem.1
    have hs_lt : s < T / 2 := lt_of_le_of_lt hs_mem.2 ht.2
    have hsym0 := IsSepHamSol.even_fst_odd_snd_of_snd_zero hf hf_cont oddSignCond_id continuous_id
      h hy₀
    have hsyms := IsSepHamSol.even_fst_odd_snd_of_snd_zero hf hf_cont oddSignCond_id continuous_id
      h hys
    have h2s_per : Function.Periodic (fun u ↦ (x u, y u)) (2 * s) := by
      intro u
      have hx_u : x (u + 2 * s) = x u := by
        have h1 : x (s + (s + u)) = x (s - (s + u)) := (hsyms (s + u)).1
        have h2 : x (0 + u) = x (0 - u) := (hsym0 u).1
        have ha1 : s + (s + u) = u + 2 * s := by ring
        have ha2 : s - (s + u) = 0 - u := by ring
        rw [ha1, ha2] at h1
        rw [h1, ← h2, zero_add]
      have hy_u : y (u + 2 * s) = y u := by
        have h1 : y (s + (s + u)) = -y (s - (s + u)) := (hsyms (s + u)).2
        have h2 : y (0 + u) = -y (0 - u) := (hsym0 u).2
        have ha1 : s + (s + u) = u + 2 * s := by ring
        have ha2 : s - (s + u) = 0 - u := by ring
        rw [ha1, ha2] at h1
        rw [zero_add] at h2
        linarith
      exact Prod.ext hx_u hy_u
    have hle_2s : T ≤ 2 * s := isLeast_periodic_le hT (by linarith) h2s_per
    linarith
  have hy_pos_Ioc : ∀ t ∈ Set.Ioc 0 (T / 4), 0 < y t :=
    fun t ht ↦ hy_pos_Ioo t ⟨ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
  let g : ℝ → ℝ := fun u ↦ 1 / Real.sqrt (hamPotential f a - hamPotential f u)
  have hsub :
      (∫ t in (0 : ℝ)..(T / 4), (g ∘ x) t * (-y t)) = ∫ u in x 0..x (T / 4), g u := by
    refine intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      h.continuous_fst.continuousOn (fun t _ ↦ h.hasDerivAt_fst t) fun t ht ↦ ?_
    rw [min_eq_left (by linarith : (0 : ℝ) ≤ T / 4),
      max_eq_right (by linarith : (0 : ℝ) ≤ T / 4)] at ht
    have hy_gt : 0 < y t := hy_pos_Ioo t ⟨ht.1, ht.2.trans (by linarith)⟩
    linarith
  have hrhs : (∫ u in x 0..x (T / 4), g u) = -∫ u in (0 : ℝ)..a, g u := by
    rw [hx₀, hx_qtr, intervalIntegral.integral_symm]
  have hlhs_eq : Set.EqOn (fun t ↦ (g ∘ x) t * (-y t)) (fun _ ↦ -2) (Set.Ioc 0 (T / 4)) := by
    intro t ht
    have hy_gt : 0 < y t := hy_pos_Ioc t ht
    have hE := hamEnergy_eq_four_mul_hamPotential_of_zero hf.isOpen hf.convex hf.zero_mem
      hf_cont h hx₀ hy₀ t
    rw [hamEnergy_def] at hE
    have hdiff : hamPotential f a - hamPotential f (x t) = (y t / 2) ^ 2 := by linarith
    have hsq : Real.sqrt (hamPotential f a - hamPotential f (x t)) = y t / 2 := by
      rw [hdiff, Real.sqrt_sq (by linarith)]
    dsimp only [Function.comp_def, g]
    rw [hsq]
    field_simp [hy_gt.ne']
  have hlhs : (∫ t in (0 : ℝ)..(T / 4), (g ∘ x) t * (-y t)) = -(T / 2) := by
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ T / 4)]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hlhs_eq]
    rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ T / 4)]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  linarith

/-- Explicit counterexample to the literal omission of "minimal" period in the Appendix A
Proposition (`main.tex:818-835`): for the linear harmonic
oscillator `(x(t), y(t)) = (cos(√2 t), √2 sin(√2 t))` with initial condition `(1, 0)` and
minimal positive period `√2 π`, the double period `T = 2 √2 π > 0` is also a period, yet
`x(T / 4 + t)` is not odd, `y(T / 4 + t)` is not even, and
`(x 0, y 0) ≠ (-x (T / 2 - 0), y (T / 2 - 0))` (and likewise for
`(-x (T / 2 + 0), -y (T / 2 + 0))`). -/
theorem appendixA_prop_nonminimal_counterexample :
    let x : ℝ → ℝ := fun t ↦ Real.cos (Real.sqrt 2 * t)
    let y : ℝ → ℝ := fun t ↦ Real.sqrt 2 * Real.sin (Real.sqrt 2 * t)
    let T : ℝ := 2 * Real.sqrt 2 * Real.pi
    IsSepHamSol id id Set.univ x y ∧
      OddSignCond id Set.univ ∧
      LipschitzWith 1 (id : ℝ → ℝ) ∧
      LocallyLipschitzOn (Set.univ : Set ℝ) id ∧
      x 0 = 1 ∧
      y 0 = 0 ∧
      0 < T ∧
      Function.Periodic (fun t ↦ (x t, y t)) T ∧
      ¬ (∀ t : ℝ, x (T / 4 - t) = -x (T / 4 + t)) ∧
      ¬ (∀ t : ℝ, y (T / 4 - t) = y (T / 4 + t)) ∧
      ¬ (∀ t : ℝ, (x t, y t) = (-x (T / 2 - t), y (T / 2 - t))) ∧
      ¬ (∀ t : ℝ, (x t, y t) = (-x (T / 2 + t), -y (T / 2 + t))) := by
  dsimp only
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hT_pos : 0 < 2 * Real.sqrt 2 * Real.pi := by positivity
  have hmul_T : Real.sqrt 2 * (2 * Real.sqrt 2 * Real.pi) = (2 : ℕ) * (2 * Real.pi) := by
    calc
      Real.sqrt 2 * (2 * Real.sqrt 2 * Real.pi)
          = 2 * (Real.sqrt 2 * Real.sqrt 2) * Real.pi := by ring
      _ = 2 * 2 * Real.pi := by rw [Real.mul_self_sqrt zero_le_two]
      _ = (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have hper :
      Function.Periodic (fun t ↦ (Real.cos (Real.sqrt 2 * t),
        Real.sqrt 2 * Real.sin (Real.sqrt 2 * t))) (2 * Real.sqrt 2 * Real.pi) := by
    intro t
    have harg : Real.sqrt 2 * (t + 2 * Real.sqrt 2 * Real.pi) =
        Real.sqrt 2 * t + (2 : ℕ) * (2 * Real.pi) := by
      rw [mul_add, hmul_T]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [harg]
      simpa only [nsmul_eq_mul] using Real.cos_periodic.nat_mul 2 (Real.sqrt 2 * t)
    · dsimp only
      rw [harg]
      congr 1
      simpa only [nsmul_eq_mul] using Real.sin_periodic.nat_mul 2 (Real.sqrt 2 * t)
  have hqtr : Real.sqrt 2 * (2 * Real.sqrt 2 * Real.pi / 4) = Real.pi := by
    calc
      Real.sqrt 2 * (2 * Real.sqrt 2 * Real.pi / 4)
          = (Real.sqrt 2 * Real.sqrt 2) * Real.pi / 2 := by ring
      _ = 2 * Real.pi / 2 := by rw [Real.mul_self_sqrt zero_le_two]
      _ = Real.pi := by ring
  have h_eighth : Real.sqrt 2 * (2 * Real.sqrt 2 * Real.pi / 8) = Real.pi / 2 := by
    calc
      Real.sqrt 2 * (2 * Real.sqrt 2 * Real.pi / 8)
          = (Real.sqrt 2 * Real.sqrt 2) * Real.pi / 4 := by ring
      _ = 2 * Real.pi / 4 := by rw [Real.mul_self_sqrt zero_le_two]
      _ = Real.pi / 2 := by ring
  have hhalf : Real.sqrt 2 * (2 * Real.sqrt 2 * Real.pi / 2) = 2 * Real.pi := by
    calc
      Real.sqrt 2 * (2 * Real.sqrt 2 * Real.pi / 2)
          = (Real.sqrt 2 * Real.sqrt 2) * Real.pi := by ring
      _ = 2 * Real.pi := by rw [Real.mul_self_sqrt zero_le_two]
  refine ⟨(isSepHamSol_id_iff id Set.univ _ _).mpr isHamSol_linear_witness,
    oddSignCond_id, LipschitzWith.id, (LocallyLipschitz.id (α := ℝ)).locallyLipschitzOn,
    ?_, ?_, hT_pos, hper, ?_, ?_, ?_, ?_⟩
  · simp only [mul_zero, Real.cos_zero]
  · simp only [mul_zero, Real.sin_zero, mul_zero]
  · intro hforall
    have h0 := hforall 0
    simp only [sub_zero, add_zero, hqtr, Real.cos_pi] at h0
    linarith
  · intro hforall
    let s : ℝ := 2 * Real.sqrt 2 * Real.pi / 8
    have hs := hforall s
    have hm : 2 * Real.sqrt 2 * Real.pi / 4 - s = s := by dsimp only [s]; ring
    rw [hm, mul_add, hqtr, h_eighth, Real.sin_add, Real.sin_pi, Real.cos_pi,
      Real.sin_pi_div_two] at hs
    linarith
  · intro hforall
    have h0 := congrArg Prod.fst (hforall 0)
    simp only [mul_zero, Real.cos_zero, sub_zero, hhalf, Real.cos_two_pi] at h0
    linarith
  · intro hforall
    have h0 := congrArg Prod.fst (hforall 0)
    simp only [mul_zero, Real.cos_zero, add_zero, hhalf, Real.cos_two_pi] at h0
    linarith

end Papers.arxiv_2207_13615

end

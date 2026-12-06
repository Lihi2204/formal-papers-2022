module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Elena Fernández, Yolanda
   Hinojosa, "Hub Location with Protection under Link Failures", arXiv:2204.03707 (v1),
   https://arxiv.org/abs/2204.03707v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sym
public import Papers.arxiv_2204_03707.LambdaConnected
public import Papers.arxiv_2204_03707.Problem
public import Papers.arxiv_2204_03707.SingleBackupModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backbone Network Density, Optimal Attainment, and Concrete Protected Networks

Formalizes discounted loop service costs, outer finite-domain global minimum attainment across
`(HLP)`, `(HLP^1)`, `(HLPLF)`, and `(HLPLF-λ)`, shortest-backup-path decoding from `(HLPLF-λ)`
solutions, full constraint verification for the bridged-`K_4` cutset counterexample, backbone
network density indices `I_1` and `I_2`, the four-hub backup-routing example (`fig3a`–`fig3d`),
and joint non-vacuity on `K_4 ⊂ Fin 5` from `HLPF_Arxiv.tex`
(`arXiv:2204.03707v1`, Sections 2, 3, 4, 5.1, and 5.3, Figures 1 and 2).

## Main declarations

- `Papers.arxiv_2204_03707.HubNetwork.ofDiscountedCosts_c_diag`: Loop routing cost reduction
  `c_{kk} = α (a_k + d_k)` when `c'_{kk} = 0`.
- `Papers.arxiv_2204_03707.exists_optimal_hlp`,
  `Papers.arxiv_2204_03707.exists_optimal_hlp1`,
  `Papers.arxiv_2204_03707.exists_optimal_hlplfComb`,
  `Papers.arxiv_2204_03707.exists_optimal_hlplfLambda_of_feasible`: Global minimum attainment
  for `(HLP)`, `(HLP^1)`, combinatorial `(HLPLF)`, and `(HLPLF-λ)`.
- `Papers.arxiv_2204_03707.IsHlplfLambdaFeasible.exists_min_backup_comb`: Decoding any
  `(HLPLF-λ)`-feasible solution (`λ ≥ 2`) to a combinatorially feasible `(HLPLF)` routing plan
  with minimum-cost backup paths in the surviving backbone.
- `Papers.arxiv_2204_03707.twoK4x`,
  `Papers.arxiv_2204_03707.twoK4Bridged_non_cutset_constraints`,
  `Papers.arxiv_2204_03707.exists_violated_singleLambdaCut_iff_cutTree_argmax`: Full
  verification that the two bridged `K_4` cliques satisfy all non-cutset `(HLPLF-3)` constraints
  and all small-subset `(2.6')` inequalities while violating `(HLPLF-3)` feasibility, plus the
  Gomory–Hu cut-tree `argmax` separation characterization.
- `Papers.arxiv_2204_03707.activatedLoopEdges`,
  `Papers.arxiv_2204_03707.backboneDensityWithLoops`,
  `Papers.arxiv_2204_03707.backboneDensityNoLoops`,
  `Papers.arxiv_2204_03707.IsBackbone.backboneDensityWithLoops_mem_Icc`,
  `Papers.arxiv_2204_03707.IsBackbone.backboneDensityNoLoops_mem_Icc`: Backbone density indices
  `I_1, I_2 ∈ [0, 1]` and their extremal characterizations.
- `Papers.arxiv_2204_03707.fig1Edges`, `Papers.arxiv_2204_03707.fig1Network`,
  `Papers.arxiv_2204_03707.fig3b_isComb1bpFeasible`,
  `Papers.arxiv_2204_03707.fig3d_isComb1bpFeasible`,
  `Papers.arxiv_2204_03707.fig3c_isHlplfCombFeasible`,
  `Papers.arxiv_2204_03707.fig2_loop_orig_backup_feasible`,
  `Papers.arxiv_2204_03707.k4InFin5_joint_nonvacuity`: Concrete four-hub backup routing modes
  and joint non-vacuity of the `λ`-connected framework on `K_4 ⊂ Fin 5`.

## Source correspondence

- `HLPF_Arxiv.tex` Section 2 (`(HLP)` at line 169, `(HLP^1)` at line 177, `(HLPLF)` at line 198):
  outer optimization over backbones `(H, E_H)` and routing paths.
- `HLPF_Arxiv.tex` Section 3 (Figure 1, `fig3a`, `fig3b`, `fig3d`) and Section 4 (Figure 2,
  `fig3b`, `fig3c`, `fig3d`, lines 408–428, 466–496): single-arc vs multi-arc backup routing,
  shortest-path backup decoding, Proposition 4.1 replacement remark, and Gomory–Hu `argmax`
  separation.
- `HLPF_Arxiv.tex` Section 5.1 (line 514): loop handling cost `c_{kk} = α (a_k + d_k)`.
- `HLPF_Arxiv.tex` Section 5.3 (lines 875–880): backbone network density indices `I_1` and `I_2`.

## Formalization Notes

- Complements `Papers.arxiv_2204_03707.LambdaConnected`: `twoK4Bridged_non_cutset_constraints`
  confirms that `(twoK4x, twoK4y, fun _ ↦ 1)` satisfies `(2.1)`–`(2.5)`, `(2.7)`–`(2.9)` and
  `(2.6')` on all nonempty `S` with `|S| ≤ λ - 1 = 2`, yet violates `(2.6)` on `|S| = 4`; and
  `fig3c_isHlplfCombFeasible` confirms that the Figure 1 / Figure 2 four-hub network supports
  two-arc backup routing after failure of `{k, l}` even though it is not `(HLPLF-2)`-feasible.
-/

public section

open Finset

namespace Papers.arxiv_2204_03707

universe u v

/-! ### Discounted loop cost and outer finite-domain optimal attainment -/

section OptimalAttainment

variable {V : Type u} {R : Type v}

/-- When the direct self-transportation cost vanishes (`cPrime k k = 0`), the discounted inter-hub
unit routing cost on a loop `(k, k)` reduces to `α * (a k + dCol k)`. -/
theorem HubNetwork.ofDiscountedCosts_c_diag (f : V → ℝ) (h : Sym2 V → ℝ) (α : ℝ)
    (a dCol : V → ℝ) (cPrime : V → V → ℝ) (o d : R → V) (w : R → ℝ) (p : Sym2 V → ℝ)
    (k : V) (hc : cPrime k k = 0) :
    (HubNetwork.ofDiscountedCosts f h α a dCol cPrime o d w p).c k k = α * (a k + dCol k) := by
  rw [HubNetwork.ofDiscountedCosts_c, hc, add_zero]

/-- On a nonempty finite vertex set and finite commodity set under nonnegative network costs,
`hlpTotalCost` attains its global minimum over all feasible backbones and arbitrarily long hub
routing paths. -/
theorem exists_optimal_hlp [Finite V] [Nonempty V] [Fintype R] {N : HubNetwork V R}
    (hN : N.NonnegCosts) :
    ∃ (H : Finset V) (E_H : Finset (Sym2 V)) (k₁ : R → V) (ks : R → List V),
      IsHlpFeasible H E_H k₁ ks ∧
      ∀ H' E_H' k₁' ks', IsHlpFeasible H' E_H' k₁' ks' →
        hlpTotalCost N H E_H k₁ ks ≤ hlpTotalCost N H' E_H' k₁' ks' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let B : Finset (Finset V × Finset (Sym2 V)) :=
    univ.filter fun p ↦ IsBackbone p.1 p.2 ∧ ∀ r : R, ∃ k₁ ks, IsFeasibleHubPath p.1 p.2 k₁ ks
  let v₀ : V := Classical.arbitrary V
  have huniv : ((univ : Finset V), (univ : Finset (Sym2 V))) ∈ B := mem_filter.mpr
    ⟨mem_univ _, (isBackbone_iff _ _).mpr fun _ _ _ _ ↦ mem_univ _, fun _ ↦
      ⟨v₀, [], (isFeasibleHubPath_iff _ _ v₀ []).mpr
        ⟨mem_univ v₀, by simp, List.isChain_singleton v₀⟩⟩⟩
  let opt (p : {p // p ∈ B}) (r : R) :=
    exists_min_pathRoutingCost hN r p.1.1 p.1.2 ((mem_filter.mp p.2).2.2 r)
  let k₁Of (p : {p // p ∈ B}) (r : R) : V := (opt p r).choose
  let ksOf (p : {p // p ∈ B}) (r : R) : List V := (opt p r).choose_spec.choose
  have hopt (p : {p // p ∈ B}) (r : R) := (opt p r).choose_spec.choose_spec
  obtain ⟨pMin, _, hmin⟩ := B.attach.exists_min_image
    (fun p ↦ hlpTotalCost N p.1.1 p.1.2 (k₁Of p) (ksOf p)) ⟨⟨(univ, univ), huniv⟩, mem_attach B _⟩
  refine ⟨pMin.1.1, pMin.1.2, k₁Of pMin, ksOf pMin,
    (isHlpFeasible_iff _ _ _ _).mpr ⟨(mem_filter.mp pMin.2).2.1, fun r ↦ (hopt pMin r).1⟩,
    fun H' E_H' k₁' ks' h' ↦ ?_⟩
  rcases (isHlpFeasible_iff _ _ _ _).mp h' with ⟨hB', hpath'⟩
  let q : {p // p ∈ B} :=
    ⟨(H', E_H'), mem_filter.mpr ⟨mem_univ _, hB', fun r ↦ ⟨k₁' r, ks' r, hpath' r⟩⟩⟩
  refine (hmin q (mem_attach B q)).trans ?_
  rw [hlpTotalCost_def, hlpTotalCost_def]
  exact add_le_add le_rfl (sum_le_sum fun r _ ↦ (hopt q r).2 (k₁' r) (ks' r) (hpath' r))

/-- On a nonempty finite vertex set and finite commodity set, `hlp1TotalCost` attains its global
minimum over all feasible backbones and single-arc hub routing assignments. -/
theorem exists_optimal_hlp1 [Finite V] [Nonempty V] [Fintype R] (N : HubNetwork V R) :
    ∃ (H : Finset V) (E_H : Finset (Sym2 V)) (orig : R → V × V),
      IsHlp1Feasible H E_H orig ∧
      ∀ H' E_H' orig', IsHlp1Feasible H' E_H' orig' →
        hlp1TotalCost N H E_H orig ≤ hlp1TotalCost N H' E_H' orig' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset (Finset V × Finset (Sym2 V) × (R → V × V)) :=
    univ.filter fun t ↦ IsHlp1Feasible t.1 t.2.1 t.2.2
  let v₀ : V := Classical.arbitrary V
  have h₀ : ((univ : Finset V), (univ : Finset (Sym2 V)), fun _ : R ↦ (v₀, v₀)) ∈ S :=
    mem_filter.mpr ⟨mem_univ _, (isHlp1Feasible_iff _ _ _).mpr
      ⟨(isBackbone_iff _ _).mpr fun _ _ _ _ ↦ mem_univ _,
        fun _ ↦ (isSingleArcPath_iff _ _ v₀ v₀).mpr ⟨mem_univ v₀, mem_univ v₀, mem_univ _⟩⟩⟩
  obtain ⟨tMin, htMin, hmin⟩ := S.exists_min_image
    (fun t ↦ hlp1TotalCost N t.1 t.2.1 t.2.2) ⟨_, h₀⟩
  exact ⟨tMin.1, tMin.2.1, tMin.2.2, (mem_filter.mp htMin).2, fun H' E_H' orig' h' ↦
    hmin (H', E_H', orig') (mem_filter.mpr ⟨mem_univ _, h'⟩)⟩

/-- On a finite vertex set with at least two vertices and a finite commodity set under nonnegative
network costs and valid failure probabilities, `hlplfCombCost` attains its global minimum over all
feasible backbones, single-arc original paths, and arbitrarily long surviving backup paths. -/
theorem exists_optimal_hlplfComb [Finite V] [DecidableEq V] [Nontrivial V] [Fintype R]
    {N : HubNetwork V R} (hN : N.NonnegCosts) (hp : N.ValidProbs) :
    ∃ (H : Finset V) (E_H : Finset (Sym2 V)) (orig : R → V × V) (kBar : R → V)
      (ksBar : R → List V),
      IsHlplfCombFeasible H E_H orig kBar ksBar ∧
      ∀ H' E_H' orig' kBar' ksBar', IsHlplfCombFeasible H' E_H' orig' kBar' ksBar' →
        hlplfCombCost N H E_H orig kBar ksBar ≤
          hlplfCombCost N H' E_H' orig' kBar' ksBar' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset (Finset V × Finset (Sym2 V) × (R → V × V)) := univ.filter fun t ↦
    IsBackbone t.1 t.2.1 ∧ ∀ r : R, IsSingleArcPath t.1 t.2.1 (t.2.2 r).1 (t.2.2 r).2 ∧
      ∃ k₁ ks, ks ≠ [] ∧ IsFeasibleHubPath t.1 (t.2.1.erase s((t.2.2 r).1, (t.2.2 r).2)) k₁ ks
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hsne : s(v, v) ≠ s(u, u) := fun hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨hvu, _⟩ | ⟨hvu, _⟩ <;> exact huv hvu.symm
  have h₀ : ((univ : Finset V), (univ : Finset (Sym2 V)), fun _ : R ↦ (u, u)) ∈ S :=
    mem_filter.mpr ⟨mem_univ _, (isBackbone_iff _ _).mpr fun _ _ _ _ ↦ mem_univ _,
      fun _ ↦ ⟨(isSingleArcPath_iff _ _ u u).mpr ⟨mem_univ u, mem_univ u, mem_univ _⟩,
        v, [v], List.cons_ne_nil _ _, (isFeasibleHubPath_iff _ _ v [v]).mpr ⟨mem_univ v, by simp,
          List.isChain_cons_cons.mpr ⟨mem_erase.mpr ⟨hsne, mem_univ _⟩,
            List.isChain_singleton v⟩⟩⟩⟩
  let opt (t : {t // t ∈ S}) (r : R) := exists_min_nonempty_pathRoutingCost hN r t.1.1
    (t.1.2.1.erase s((t.1.2.2 r).1, (t.1.2.2 r).2)) (((mem_filter.mp t.2).2.2 r).2)
  let kBarOf (t : {t // t ∈ S}) (r : R) : V := (opt t r).choose
  let ksBarOf (t : {t // t ∈ S}) (r : R) : List V := (opt t r).choose_spec.choose
  have hopt (t : {t // t ∈ S}) (r : R) := (opt t r).choose_spec.choose_spec
  obtain ⟨tMin, _, hmin⟩ := S.attach.exists_min_image
    (fun t ↦ hlplfCombCost N t.1.1 t.1.2.1 t.1.2.2 (kBarOf t) (ksBarOf t)) ⟨⟨_, h₀⟩, mem_attach S _⟩
  refine ⟨tMin.1.1, tMin.1.2.1, tMin.1.2.2, kBarOf tMin, ksBarOf tMin,
    (isHlplfCombFeasible_iff _ _ _ _ _).mpr ⟨(mem_filter.mp tMin.2).2.1, fun r ↦
      ⟨((mem_filter.mp tMin.2).2.2 r).1, (hopt tMin r).1, (hopt tMin r).2.1⟩⟩,
    fun H' E_H' orig' kBar' ksBar' h' ↦ ?_⟩
  rcases (isHlplfCombFeasible_iff _ _ _ _ _).mp h' with ⟨hB', hr'⟩
  let q : {t // t ∈ S} := ⟨(H', E_H', orig'), mem_filter.mpr ⟨mem_univ _, hB', fun r ↦
    ⟨(hr' r).1, kBar' r, ksBar' r, (hr' r).2.1, (hr' r).2.2⟩⟩⟩
  refine (hmin q (mem_attach S q)).trans ?_
  rw [hlplfCombCost_def, hlplfCombCost_def]
  refine add_le_add le_rfl (sum_le_sum fun r _ ↦ ?_)
  rw [expectedPathCost_def, expectedPathCost_def]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((hopt q r).2.2 (kBar' r) (ksBar' r) (hr' r).2.1 (hr' r).2.2) (hp.nonneg _))

/-- Whenever `IsHlplfLambdaFeasible lam` admits at least one feasible solution on finite vertex
and commodity sets, `hlplfLambdaObj N cBarEst` attains its global minimum over all feasible
solutions. -/
theorem exists_optimal_hlplfLambda_of_feasible [Fintype V] [Fintype R] (N : HubNetwork V R)
    (cBarEst : R → V → V → ℝ) {lam : ℕ}
    (hex : ∃ (x : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ),
      IsHlplfLambdaFeasible lam x y z) :
    ∃ (x : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ),
      IsHlplfLambdaFeasible lam x y z ∧
      ∀ x' y' z', IsHlplfLambdaFeasible lam x' y' z' →
        hlplfLambdaObj N cBarEst x y z ≤ hlplfLambdaObj N cBarEst x' y' z' := by
  classical
  let b2r : Bool → ℝ := fun b ↦ if b then 1 else 0
  let B := (R → V → V → Bool) × (Sym2 V → Bool) × (V → Bool)
  let dx : B → R → V → V → ℝ := fun b r k l ↦ b2r (b.1 r k l)
  let dy : B → Sym2 V → ℝ := fun b e ↦ b2r (b.2.1 e)
  let dz : B → V → ℝ := fun b k ↦ b2r (b.2.2 k)
  let S : Finset B := univ.filter fun b ↦ IsHlplfLambdaFeasible lam (dx b) (dy b) (dz b)
  have hmem : ∀ {x : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ},
      IsHlplfLambdaFeasible lam x y z → ∃ b ∈ S, dx b = x ∧ dy b = y ∧ dz b = z := by
    intro x y z hfeas
    let b : B := (fun r k l ↦ decide (x r k l = 1),
      fun e ↦ decide (y e = 1), fun k ↦ decide (z k = 1))
    have hdx : dx b = x := funext fun r ↦ funext fun k ↦ funext fun l ↦ by
      rcases hfeas.x_isBinary r k l with h0 | h1 <;> [simp [dx, b, b2r, h0]; simp [dx, b, b2r, h1]]
    have hdy : dy b = y := funext fun e ↦ by
      rcases hfeas.y_isBinary e with h0 | h1 <;> [simp [dy, b, b2r, h0]; simp [dy, b, b2r, h1]]
    have hdz : dz b = z := funext fun k ↦ by
      rcases hfeas.z_isBinary k with h0 | h1 <;> [simp [dz, b, b2r, h0]; simp [dz, b, b2r, h1]]
    exact ⟨b, mem_filter.mpr ⟨mem_univ b, by rwa [hdx, hdy, hdz]⟩, hdx, hdy, hdz⟩
  rcases hex with ⟨x₀, y₀, z₀, h₀⟩
  obtain ⟨b₀, hb₀, -⟩ := hmem h₀
  obtain ⟨bMin, hbMin, hmin⟩ :=
    S.exists_min_image (fun b ↦ hlplfLambdaObj N cBarEst (dx b) (dy b) (dz b)) ⟨b₀, hb₀⟩
  refine ⟨dx bMin, dy bMin, dz bMin, (mem_filter.mp hbMin).2, fun x' y' z' h' ↦ ?_⟩
  obtain ⟨b', hb', rfl, rfl, rfl⟩ := hmem h'
  exact hmin b' hb'

end OptimalAttainment

/-! ### Shortest-backup-path decoding and bridged-clique counterexample verification -/

section LambdaDecodingAndSharpness

variable {V : Type u} {R : Type v}

private lemma existsUnique_orig_of_lambdaFeasible [Fintype V] {lam : ℕ}
    {x : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlplfLambdaFeasible lam x y z) (r : R) :
    ∃! p : V × V, x r p.1 p.2 = 1 := by
  classical
  have hsum : ∑ p : V × V, x r p.1 p.2 = 1 := by
    simpa [Fintype.sum_prod_type] using h.sum_x_eq_one r
  have hex : ∃ p : V × V, x r p.1 p.2 = 1 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ p : V × V, x r p.1 p.2 = 0 :=
      sum_eq_zero fun p _ ↦ (h.x_isBinary r p.1 p.2).eq_zero_of_ne_one (hnone p)
    linarith
  rcases hex with ⟨p, hp⟩
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  by_contra hqp
  have h1 := add_sum_erase univ (fun a : V × V ↦ x r a.1 a.2) (mem_univ p)
  have h2 :=
    single_le_sum (fun a _ ↦ (h.x_isBinary r a.1 a.2).nonneg) (mem_erase.mpr ⟨hqp, mem_univ q⟩)
  linarith

/-- For `2 ≤ lam` under nonnegative network costs, every `IsHlplfLambdaFeasible lam` solution
decodes to unique single-arc original paths `orig` and minimum-cost nonempty backup paths
`(kBar, ksBar)` in the surviving backbone `(openHubs z, (activatedEdges y).erase s_r)`. -/
theorem IsHlplfLambdaFeasible.exists_min_backup_comb [Fintype V] [DecidableEq V]
    {N : HubNetwork V R} (hN : N.NonnegCosts) {lam : ℕ} (hlam : 2 ≤ lam)
    {x : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ} (h : IsHlplfLambdaFeasible lam x y z) :
    ∃ (orig : R → V × V) (kBar : R → V) (ksBar : R → List V),
      (∀ r k l, x r k l = if orig r = (k, l) then 1 else 0) ∧
      IsHlplfCombFeasible (openHubs z) (activatedEdges y) orig kBar ksBar ∧
      ∀ (r : R) (k₁' : V) (ks' : List V), ks' ≠ [] →
        IsFeasibleHubPath (openHubs z)
          ((activatedEdges y).erase s((orig r).1, (orig r).2)) k₁' ks' →
        pathRoutingCost N r (kBar r) (ksBar r) ≤ pathRoutingCost N r k₁' ks' := by
  have huniq : ∀ r : R, ∃! p : V × V, x r p.1 p.2 = 1 :=
    fun r ↦ existsUnique_orig_of_lambdaFeasible h r
  let orig : R → V × V := fun r ↦ (huniq r).choose
  have horig1 : ∀ r : R, x r (orig r).1 (orig r).2 = 1 := fun r ↦ (huniq r).choose_spec.1
  have hx_ind : ∀ r k l, x r k l = if orig r = (k, l) then 1 else 0 := fun r k l ↦ by
    split_ifs with heq
    · have h1 := horig1 r; rwa [heq] at h1
    · exact (h.x_isBinary r k l).eq_zero_of_ne_one fun h1 ↦
        heq ((huniq r).choose_spec.2 (k, l) h1).symm
  have horigArc : ∀ r : R,
      IsSingleArcPath (openHubs z) (activatedEdges y) (orig r).1 (orig r).2 := fun r ↦ by
    have hy1 : y s((orig r).1, (orig r).2) = 1 := by
      apply le_antisymm (h.y_isBinary _).le_one
      by_cases heq : (orig r).1 = (orig r).2
      · have hx1 := horig1 r; rw [heq] at hx1 ⊢; exact hx1 ▸ h.x_diag_le_y r (orig r).2
      · linarith [horig1 r, (h.x_isBinary r (orig r).2 (orig r).1).nonneg, h.x_add_x_le_y r heq]
    have he : s((orig r).1, (orig r).2) ∈ activatedEdges y := mem_activatedEdges.mpr hy1
    exact (isSingleArcPath_iff _ _ _ _).mpr
      ⟨h.isBackbone.left_mem he, h.isBackbone.right_mem he, he⟩
  have hexBack : ∀ r : R, ∃ (k₁ : V) (ks : List V), ks ≠ [] ∧
      IsFeasibleHubPath (openHubs z)
        ((activatedEdges y).erase s((orig r).1, (orig r).2)) k₁ ks := fun r ↦ by
    obtain ⟨hubs, hlen, k₁, ks, rfl, hf⟩ := h.exists_backup_path_after_failure hlam (horig1 r)
    exact ⟨k₁, ks, fun hnil ↦ by subst hnil; simp at hlen, hf⟩
  let opt (r : R) := exists_min_nonempty_pathRoutingCost hN r (openHubs z)
    ((activatedEdges y).erase s((orig r).1, (orig r).2)) (hexBack r)
  let kBar : R → V := fun r ↦ (opt r).choose
  let ksBar : R → List V := fun r ↦ (opt r).choose_spec.choose
  have hopt (r : R) := (opt r).choose_spec.choose_spec
  exact ⟨orig, kBar, ksBar, hx_ind,
    (isHlplfCombFeasible_iff _ _ _ _ _).mpr
      ⟨h.isBackbone, fun r ↦ ⟨horigArc r, (hopt r).1, (hopt r).2.1⟩⟩,
    fun r k₁' ks' hne' hf' ↦ (hopt r).2.2 k₁' ks' hne' hf'⟩

/-- **Gomory–Hu argmax separation characterization.** Given a Gomory–Hu cut tree `(T, w)` for
`TauCeti.pairCutCapacity yBar`, a nonempty proper subset `S ⊊ V` violating `IsSingleLambdaCut`
exists if and only if there is an adjacent pair `(u, v)` in `T` and a maximizer
`kBar ∈ T.edgeSide u v` of `k ↦ (lam : ℝ) * zBar k - yBar s(k, k)` on `T.edgeSide u v` such that
`w s(u, v) < (lam : ℝ) * zBar kBar - yBar s(kBar, kBar)`, in which case `T.edgeSide u v` and
`kBar` directly witness a violated single-hub cutset inequality. -/
theorem exists_violated_singleLambdaCut_iff_cutTree_argmax [Fintype V] (lam : ℕ)
    (yBar : Sym2 V → ℝ) (zBar : V → ℝ) (T : SimpleGraph V) (w : Sym2 V → ℝ)
    (hT : TauCeti.TerminalCut.IsCutTree (TauCeti.pairCutCapacity yBar) T w) :
    (∃ S : Finset V, S.Nonempty ∧ S ≠ univ ∧ ¬ IsSingleLambdaCut lam yBar zBar S) ↔
    (∃ u v : V, T.Adj u v ∧ ∃ kBar ∈ T.edgeSide u v,
      (∀ k ∈ T.edgeSide u v,
        (lam : ℝ) * zBar k - yBar s(k, k) ≤ (lam : ℝ) * zBar kBar - yBar s(kBar, kBar)) ∧
      w s(u, v) < (lam : ℝ) * zBar kBar - yBar s(kBar, kBar) ∧
      TauCeti.pairCutCapacity yBar (T.edgeSide u v) <
        (lam : ℝ) * zBar kBar - yBar s(kBar, kBar)) := by
  classical
  have hiff := cutTree_singleLambda_separation_iff lam yBar zBar T w hT
  constructor
  · rintro ⟨S, hSne, hSuniv, hnot⟩
    have hnotTree : ¬ ∀ u v : V, T.Adj u v → ∀ k ∈ T.edgeSide u v,
        (lam : ℝ) * zBar k ≤ w s(u, v) + yBar s(k, k) :=
      fun hall ↦ hnot (hiff.mpr hall S hSne hSuniv)
    push Not at hnotTree
    rcases hnotTree with ⟨u, v, huv, k₀, hk₀, hlt₀⟩
    obtain ⟨kBar, hkBar, hmax⟩ := (T.edgeSide u v).exists_max_image
      (fun k ↦ (lam : ℝ) * zBar k - yBar s(k, k)) ⟨k₀, hk₀⟩
    have hwlt : w s(u, v) < (lam : ℝ) * zBar kBar - yBar s(kBar, kBar) :=
      by linarith [hmax k₀ hk₀]
    exact ⟨u, v, huv, kBar, hkBar, hmax, hwlt, by rwa [hT.apply_edgeSide huv]⟩
  · rintro ⟨u, v, huv, kBar, hkBar, -, -, hcapLt⟩
    have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isTree.isAcyclic huv
    have hne : T.edgeSide u v ≠ univ := fun huniv ↦
      hbr.notMem_edgeSide (huniv ▸ mem_univ v)
    refine ⟨T.edgeSide u v, ⟨u, T.self_mem_edgeSide u v⟩, hne, fun hcut ↦ ?_⟩
    linarith [hcut.apply hkBar]

/-- Single-commodity routing variable on `Fin 8` sending flow across arc `(0, 1)` inside the first
four-vertex clique of the bridged two-clique graph. -/
def twoK4x (_ : Unit) (k l : Fin 8) : ℝ := if k = 0 ∧ l = 1 then 1 else 0

lemma twoK4x_def : twoK4x = fun (_ : Unit) (k l : Fin 8) ↦ if k = 0 ∧ l = 1 then 1 else 0 := by
  funext _ k l; rw [twoK4x]

@[simp, grind =]
lemma twoK4x_apply (r : Unit) (k l : Fin 8) :
    twoK4x r k l = if k = 0 ∧ l = 1 then 1 else 0 := by rw [twoK4x]

/-- The tuple `(twoK4x, twoK4y, fun _ ↦ 1)` on `Fin 8` satisfies every non-cutset constraint,
singleton degree constraint, binary integrality condition, and small-subset single-hub cutset
inequality (`1 ≤ |S| ≤ 2`) for `lam = 3`, while failing `IsHlplfLambdaFeasible 3`. -/
theorem twoK4Bridged_non_cutset_constraints :
    (∀ r : Unit, ∑ k : Fin 8, ∑ l : Fin 8, twoK4x r k l = 1) ∧
    (∀ (r : Unit) (k l : Fin 8), k ≠ l → twoK4x r k l + twoK4x r l k ≤ twoK4y s(k, l)) ∧
    (∀ (r : Unit) (k : Fin 8), twoK4x r k k ≤ twoK4y s(k, k)) ∧
    (∀ e : Sym2 (Fin 8), ∀ k ∈ e, twoK4y e ≤ (fun _ : Fin 8 ↦ (1 : ℝ)) k) ∧
    (∀ k : Fin 8,
      (3 : ℝ) * (fun _ : Fin 8 ↦ (1 : ℝ)) k ≤
        TauCeti.pairCutCapacity twoK4y {k} + twoK4y s(k, k)) ∧
    (∀ S : Finset (Fin 8), S.Nonempty → S.card ≤ 2 →
      IsSingleLambdaCut 3 twoK4y (fun _ ↦ 1) S) ∧
    (∀ (r : Unit) (k l : Fin 8), Optimization.IsBinary (twoK4x r k l)) ∧
    (∀ k : Fin 8, Optimization.IsBinary ((fun _ : Fin 8 ↦ (1 : ℝ)) k)) ∧
    (∀ e : Sym2 (Fin 8), Optimization.IsBinary (twoK4y e)) ∧
    ¬ IsHlplfLambdaFeasible 3 twoK4x twoK4y (fun _ ↦ 1) := by
  have hyBin : ∀ e : Sym2 (Fin 8), Optimization.IsBinary (twoK4y e) := fun e ↦ by
    induction e using Sym2.inductionOn with
    | _ a b => rw [twoK4y_def, Sym2.lift_mk]; exact Optimization.isBinary_ite _
  have hy01 : twoK4y s((0 : Fin 8), (1 : Fin 8)) = 1 := by
    rw [twoK4y_def, Sym2.lift_mk]; dsimp only
    exact ite_eq_left_iff.mpr fun hn ↦ absurd (by decide) hn
  refine ⟨?_, ?_, ?_, fun e _ _ ↦ (hyBin e).le_one, ?_, twoK4Bridged_isSingleLambdaCut,
    fun r k l ↦ by rw [twoK4x_apply]; exact Optimization.isBinary_ite _,
    fun _ ↦ Or.inr rfl, hyBin, twoK4Bridged_not_feasible twoK4x⟩
  · intro r; rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_eq_single ((0 : Fin 8), (1 : Fin 8)) fun p hp ↦ by
      rw [twoK4x_apply]
      exact ite_eq_right_iff.mpr fun ⟨h0, h1⟩ ↦ absurd (Prod.ext h0 h1) hp).trans (by simp)
  · intro r k l _; rw [twoK4x_apply, twoK4x_apply]
    by_cases h1 : k = 0 ∧ l = 1
    · rcases h1 with ⟨rfl, rfl⟩; simp [hy01]
    · by_cases h2 : l = 0 ∧ k = 1
      · rcases h2 with ⟨rfl, rfl⟩; rw [Sym2.eq_swap]; simp [hy01]
      · simp [h1, h2, (hyBin s(k, l)).nonneg]
  · intro r k; rw [twoK4x_apply]
    have hk : ¬ (k = 0 ∧ k = 1) := by omega
    simp [hk, (hyBin s(k, k)).nonneg]
  · exact fun k ↦ (isSingleLambdaCut_singleton_iff 3 twoK4y (fun _ ↦ 1) k).mp
      (twoK4Bridged_isSingleLambdaCut {k} (singleton_nonempty k) (by simp))

end LambdaDecodingAndSharpness

/-! ### Backbone network density indices `I₁` and `I₂` -/

section BackboneDensity

variable {V : Type u}

/-- Subset of activated loop edges `{k, k}` within an activated edge set `E_H`. -/
def activatedLoopEdges [DecidableEq V] (E_H : Finset (Sym2 V)) : Finset (Sym2 V) :=
  E_H.filter Sym2.IsDiag

lemma activatedLoopEdges_def [DecidableEq V] (E_H : Finset (Sym2 V)) :
    activatedLoopEdges E_H = E_H.filter Sym2.IsDiag := by rw [activatedLoopEdges]

@[simp, grind =]
lemma mem_activatedLoopEdges [DecidableEq V] {E_H : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ activatedLoopEdges E_H ↔ e ∈ E_H ∧ e.IsDiag := by rw [activatedLoopEdges_def, mem_filter]

/-- Backbone density index `I₁` including loops: ratio of `|E_H|` to the total number
`|H| (|H| + 1) / 2` of unordered pairs (with loops) on `H`. -/
noncomputable def backboneDensityWithLoops (H : Finset V) (E_H : Finset (Sym2 V)) : ℝ :=
  (2 * (E_H.card : ℝ)) / ((H.card : ℝ) * ((H.card : ℝ) + 1))

lemma backboneDensityWithLoops_def (H : Finset V) (E_H : Finset (Sym2 V)) :
    backboneDensityWithLoops H E_H =
      (2 * (E_H.card : ℝ)) / ((H.card : ℝ) * ((H.card : ℝ) + 1)) := by
  rw [backboneDensityWithLoops]

/-- Backbone density index `I₂` excluding loops: ratio of the number of activated non-loop edges
`|E_H| - |activatedLoopEdges E_H|` to `|H| (|H| - 1) / 2`. -/
noncomputable def backboneDensityNoLoops [DecidableEq V] (H : Finset V)
    (E_H : Finset (Sym2 V)) : ℝ :=
  (2 * ((E_H.card : ℝ) - ((activatedLoopEdges E_H).card : ℝ))) /
    ((H.card : ℝ) * ((H.card : ℝ) - 1))

lemma backboneDensityNoLoops_def [DecidableEq V] (H : Finset V) (E_H : Finset (Sym2 V)) :
    backboneDensityNoLoops H E_H =
      (2 * ((E_H.card : ℝ) - ((activatedLoopEdges E_H).card : ℝ))) /
        ((H.card : ℝ) * ((H.card : ℝ) - 1)) := by rw [backboneDensityNoLoops]

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [mem_filter] at hx1 hx2
      exact hx2.2 hx1.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x
  simp only [mem_union, mem_filter]
  by_cases hp : p x <;> simp [hp]

private lemma two_mul_choose_succ_two : ∀ n : ℕ, 2 * Nat.choose (n + 1) 2 = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
      have ih := two_mul_choose_succ_two n
      rw [show Nat.choose (n + 1 + 1) 2 = Nat.choose (n + 1) 1 + Nat.choose (n + 1) 2 from rfl,
        Nat.choose_one_right, Nat.mul_add, ih]
      ring

private lemma two_mul_card_sym2 (H : Finset V) : 2 * H.sym2.card = H.card * (H.card + 1) := by
  rw [Finset.card_sym2, two_mul_choose_succ_two]

private lemma filter_isDiag_sym2 [DecidableEq V] (H : Finset V) :
    H.sym2.filter Sym2.IsDiag = H.image Sym2.diag := by
  ext e; induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff, mem_image, Sym2.diag,
      Sym2.eq_iff]
    exact ⟨by rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩,
      by rintro ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨⟨hx, hx⟩, rfl⟩⟩

private lemma two_mul_card_sym2_nonloop [DecidableEq V] (H : Finset V) :
    2 * (H.sym2.filter fun e ↦ ¬ e.IsDiag).card = H.card * (H.card - 1) := by
  have hpart := card_filter_add_card_filter_not H.sym2 Sym2.IsDiag
  rw [filter_isDiag_sym2, Finset.card_image_of_injective H Sym2.diag_injective] at hpart
  have hsym := two_mul_card_sym2 H
  rcases Nat.eq_zero_or_pos H.card with h0 | hpos
  · rw [h0] at hpart hsym ⊢; omega
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr hpos
    rw [hn] at hpart hsym ⊢
    have hmul : (n + 1) * (n + 1 + 1) = (n + 1) * n + 2 * (n + 1) := by ring
    have hsub : (n + 1) * (n + 1 - 1) = (n + 1) * n := rfl
    omega

/-- Every valid backbone `(H, E_H)` satisfies `E_H ⊆ H.sym2` and
`2 * |E_H| ≤ |H| * (|H| + 1)`. -/
theorem IsBackbone.subset_sym2 {H : Finset V} {E_H : Finset (Sym2 V)} (hB : IsBackbone H E_H) :
    E_H ⊆ H.sym2 ∧ 2 * E_H.card ≤ H.card * (H.card + 1) := by
  have hsub : E_H ⊆ H.sym2 := fun e he ↦
    Finset.mem_sym2_iff.mpr ((isBackbone_iff H E_H).mp hB e he)
  exact ⟨hsub, two_mul_card_sym2 H ▸ Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)⟩

/-- For any valid backbone `(H, E_H)` with `H` nonempty, the loop-inclusive density index
`backboneDensityWithLoops H E_H` lies in `[0, 1]`. -/
theorem IsBackbone.backboneDensityWithLoops_mem_Icc {H : Finset V} {E_H : Finset (Sym2 V)}
    (hB : IsBackbone H E_H) (hH : H.Nonempty) :
    backboneDensityWithLoops H E_H ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hH)
  have hdenom : (0 : ℝ) < (H.card : ℝ) * ((H.card : ℝ) + 1) := by positivity
  rw [backboneDensityWithLoops_def]
  exact ⟨div_nonneg (by positivity) hdenom.le,
    (div_le_one hdenom).mpr (by exact_mod_cast hB.subset_sym2.2)⟩

/-- Every valid backbone `(H, E_H)` has at most `|H| * (|H| - 1) / 2` non-loop edges:
`2 * (|E_H| - |activatedLoopEdges E_H|) ≤ |H| * (|H| - 1)`. -/
theorem IsBackbone.card_nonloop_edges_le [DecidableEq V] {H : Finset V} {E_H : Finset (Sym2 V)}
    (hB : IsBackbone H E_H) :
    2 * (E_H.card - (activatedLoopEdges E_H).card) ≤ H.card * (H.card - 1) := by
  have hpart := card_filter_add_card_filter_not E_H Sym2.IsDiag
  rw [← activatedLoopEdges_def] at hpart
  have hsub : E_H.filter (fun e ↦ ¬ e.IsDiag) ⊆ H.sym2.filter (fun e ↦ ¬ e.IsDiag) :=
    Finset.filter_subset_filter _ hB.subset_sym2.1
  have hle := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
  rw [two_mul_card_sym2_nonloop] at hle; omega

/-- For any valid backbone `(H, E_H)` with `2 ≤ |H|`, the loop-excluding density index
`backboneDensityNoLoops H E_H` lies in `[0, 1]`. -/
theorem IsBackbone.backboneDensityNoLoops_mem_Icc [DecidableEq V] {H : Finset V}
    {E_H : Finset (Sym2 V)} (hB : IsBackbone H E_H) (hH : 2 ≤ H.card) :
    backboneDensityNoLoops H E_H ∈ Set.Icc (0 : ℝ) 1 := by
  have hle_loops : (activatedLoopEdges E_H).card ≤ E_H.card := by
    rw [activatedLoopEdges_def]; exact Finset.card_filter_le _ _
  have hH2 : (2 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH
  have hdenom : (0 : ℝ) < (H.card : ℝ) * ((H.card : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hnum_nonneg : (0 : ℝ) ≤ 2 * ((E_H.card : ℝ) - ((activatedLoopEdges E_H).card : ℝ)) := by
    have : ((activatedLoopEdges E_H).card : ℝ) ≤ (E_H.card : ℝ) := by exact_mod_cast hle_loops
    linarith
  rw [backboneDensityNoLoops_def]
  refine ⟨div_nonneg hnum_nonneg hdenom.le, (div_le_one hdenom).mpr ?_⟩
  have hbound : ((2 * (E_H.card - (activatedLoopEdges E_H).card) : ℕ) : ℝ) ≤
      ((H.card * (H.card - 1) : ℕ) : ℝ) := by exact_mod_cast hB.card_nonloop_edges_le
  have h1 : 1 ≤ H.card := by omega
  push_cast [hle_loops, h1] at hbound; exact hbound

/-- For a nonempty hub set `H`, a valid backbone `(H, E_H)` achieves loop-inclusive density `1`
if and only if every unordered pair in `H.sym2` (including all loops) is activated. -/
theorem IsBackbone.backboneDensityWithLoops_eq_one_iff {H : Finset V} {E_H : Finset (Sym2 V)}
    (hB : IsBackbone H E_H) (hH : H.Nonempty) :
    backboneDensityWithLoops H E_H = 1 ↔ E_H = H.sym2 := by
  classical
  have hpos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hH)
  have hdenom : (0 : ℝ) < (H.card : ℝ) * ((H.card : ℝ) + 1) := by positivity
  rw [backboneDensityWithLoops_def, div_eq_one_iff_eq hdenom.ne']
  have hsym := two_mul_card_sym2 H
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ by subst hEq; exact_mod_cast hsym⟩
  have hNat : 2 * E_H.card = H.card * (H.card + 1) := by exact_mod_cast hEq
  exact Finset.eq_of_subset_of_card_le hB.subset_sym2.1 (by omega)

/-- For `2 ≤ |H|`, a pair `(H, E_H)` has loop-excluding density `0` if and only if every activated
edge in `E_H` is a loop. -/
theorem backboneDensityNoLoops_eq_zero_iff [DecidableEq V] {H : Finset V}
    {E_H : Finset (Sym2 V)} (hH : 2 ≤ H.card) :
    backboneDensityNoLoops H E_H = 0 ↔ ∀ e ∈ E_H, e.IsDiag := by
  have hpart := card_filter_add_card_filter_not E_H Sym2.IsDiag
  rw [← activatedLoopEdges_def] at hpart
  have hH2 : (2 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH
  have hdenom : (0 : ℝ) < (H.card : ℝ) * ((H.card : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  rw [backboneDensityNoLoops_def, div_eq_zero_iff]
  constructor
  · rintro (hnum | hden0)
    · have hcardEq : E_H.card = (activatedLoopEdges E_H).card := by
        have : (E_H.card : ℝ) = ((activatedLoopEdges E_H).card : ℝ) := by linarith
        exact_mod_cast this
      have hc0 : (E_H.filter fun e ↦ ¬ e.IsDiag).card = 0 := by omega
      have hempty := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hc0)
      exact fun e he ↦ Classical.not_not.mp (hempty he)
    · linarith
  · intro hall; left
    have hnl0 : (E_H.filter fun e ↦ ¬ e.IsDiag).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he hnd ↦ hnd (hall e he))
    have hcardEq : (E_H.card : ℝ) = ((activatedLoopEdges E_H).card : ℝ) := by
      exact_mod_cast (by omega : E_H.card = (activatedLoopEdges E_H).card)
    linarith

/-- For `2 ≤ |H|`, a valid backbone `(H, E_H)` achieves loop-excluding density `1` if and only if
its non-loop edges coincide with all non-loop pairs in `H.sym2`. -/
theorem IsBackbone.backboneDensityNoLoops_eq_one_iff [DecidableEq V] {H : Finset V}
    {E_H : Finset (Sym2 V)} (hB : IsBackbone H E_H) (hH : 2 ≤ H.card) :
    backboneDensityNoLoops H E_H = 1 ↔
      E_H.filter (fun e ↦ ¬ e.IsDiag) = H.sym2.filter (fun e ↦ ¬ e.IsDiag) := by
  have hle_loops : (activatedLoopEdges E_H).card ≤ E_H.card := by
    rw [activatedLoopEdges_def]; exact Finset.card_filter_le _ _
  have hpart := card_filter_add_card_filter_not E_H Sym2.IsDiag
  rw [← activatedLoopEdges_def] at hpart
  have hsub : E_H.filter (fun e ↦ ¬ e.IsDiag) ⊆ H.sym2.filter (fun e ↦ ¬ e.IsDiag) :=
    Finset.filter_subset_filter _ hB.subset_sym2.1
  have hsym := two_mul_card_sym2_nonloop H
  have hH2 : (2 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH
  have hdenom : (0 : ℝ) < (H.card : ℝ) * ((H.card : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have h1 : 1 ≤ H.card := by omega
  rw [backboneDensityNoLoops_def, div_eq_one_iff_eq hdenom.ne']
  constructor
  · intro hEq
    have hEqNat : 2 * (E_H.card - (activatedLoopEdges E_H).card) = H.card * (H.card - 1) := by
      have hcast : ((2 * (E_H.card - (activatedLoopEdges E_H).card) : ℕ) : ℝ) =
          ((H.card * (H.card - 1) : ℕ) : ℝ) := by push_cast [hle_loops, h1]; exact hEq
      exact_mod_cast hcast
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · intro hEqSet
    have hc := congrArg Finset.card hEqSet
    have hcast : ((2 * (E_H.card - (activatedLoopEdges E_H).card) : ℕ) : ℝ) =
        ((H.card * (H.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (E_H.card - (activatedLoopEdges E_H).card) =
        H.card * (H.card - 1))
    push_cast [hle_loops, h1] at hcast; exact hcast

end BackboneDensity

/-! ### Four-hub example network and joint intended-domain non-vacuity -/

section ConcreteNetworksAndNonVacuity

/-- Activated five-edge set `{s(0, 3), s(0, 1), s(3, 2), s(1, 1), s(2, 2)}` of the four-hub
example backbone on `Fin 4`. -/
noncomputable def fig1Edges : Finset (Sym2 (Fin 4)) := activatedEdges fig1y

lemma fig1Edges_def : fig1Edges = activatedEdges fig1y := by rw [fig1Edges]

@[simp, grind =]
lemma mem_fig1Edges {e : Sym2 (Fin 4)} : e ∈ fig1Edges ↔ fig1y e = 1 := by
  rw [fig1Edges_def, mem_activatedEdges]

private lemma mem_fig1Edges_mk (a b : Fin 4)
    (h : s(a, b) = s(0, 3) ∨ s(a, b) = s(0, 1) ∨ s(a, b) = s(3, 2) ∨
         s(a, b) = s(1, 1) ∨ s(a, b) = s(2, 2)) :
    s(a, b) ∈ fig1Edges := by
  rw [mem_fig1Edges, fig1y_def, Sym2.lift_mk]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Concrete four-hub `HubNetwork` instance on `Fin 4` and a single commodity with discounted
inter-hub costs, positive demands, and uniform link failure probabilities `1 / 5`. -/
noncomputable def fig1Network : HubNetwork (Fin 4) Unit :=
  HubNetwork.ofDiscountedCosts (fun _ ↦ 100) (fun _ ↦ 10) (1 / 2) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun i j ↦ if i = j then 0 else 2) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 5) (fun _ ↦ 1 / 5)

lemma fig1Network_def :
    fig1Network =
      HubNetwork.ofDiscountedCosts (fun _ ↦ 100) (fun _ ↦ 10) (1 / 2) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun i j ↦ if i = j then 0 else 2) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 5)
        (fun _ ↦ 1 / 5) := by rw [fig1Network]

/-- `fig1Network` has nonnegative set-up, routing, and demand parameters. -/
theorem fig1Network_nonnegCosts : fig1Network.NonnegCosts := by
  rw [fig1Network_def]
  exact HubNetwork.ofDiscountedCosts_nonnegCosts (fun _ ↦ by norm_num) (by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun i j ↦ by split_ifs <;> norm_num)
    (fun _ ↦ by norm_num)

/-- `fig1Network` has valid failure probabilities in `[0, 1]`. -/
theorem fig1Network_validProbs : fig1Network.ValidProbs := by
  rw [HubNetwork.validProbs_iff, fig1Network_def, HubNetwork.ofDiscountedCosts_p]
  exact fun _ ↦ ⟨by norm_num, by norm_num⟩

private lemma fig1Edges_isBackbone : IsBackbone (univ : Finset (Fin 4)) fig1Edges :=
  (isBackbone_iff _ _).mpr fun _ _ _ _ ↦ mem_univ _

/-- Single-arc backup routing via non-loop arc `(3, 2)` after failure of original arc `(0, 1)` is
combinatorially feasible on `(univ, fig1Edges)` and induces a feasible linearized MILP tuple. -/
theorem fig3b_isComb1bpFeasible :
    IsComb1bpFeasible (univ : Finset (Fin 4)) fig1Edges
      (fun _ : Unit ↦ ((0 : Fin 4), (1 : Fin 4))) (fun _ ↦ (3, 2)) ∧
    ∃ x xBar y z P, IsM1MilpFeasible fig1Network x xBar y z P ∧
      m1MilpObj fig1Network x y z P =
        hlplf1bpCombCost fig1Network univ fig1Edges (fun _ ↦ (0, 1)) (fun _ ↦ (3, 2)) := by
  have hcomb : IsComb1bpFeasible (univ : Finset (Fin 4)) fig1Edges
      (fun _ : Unit ↦ ((0 : Fin 4), (1 : Fin 4))) (fun _ ↦ (3, 2)) :=
    (isComb1bpFeasible_iff _ _ _ _).mpr ⟨fig1Edges_isBackbone, fun _ ↦
      ⟨(isSingleArcPath_iff _ _ _ _).mpr ⟨mem_univ _, mem_univ _, mem_fig1Edges_mk 0 1 (by decide)⟩,
       (isSingleArcPath_iff _ _ _ _).mpr ⟨mem_univ _, mem_univ _, mem_fig1Edges_mk 3 2 (by decide)⟩,
       by decide⟩⟩
  obtain ⟨hinlp, hobj⟩ := hcomb.to_inlp fig1Network
  exact ⟨hcomb, _, _, _, _, canonicalBackupProb fig1Network _ _,
    hinlp.canonicalBackupProb_m1Feasible fig1Network_validProbs,
    (m1MilpObj_canonicalBackupProb fig1Network _ _ _ _).trans hobj⟩

/-- Single-arc loop backup routing via `(1, 1)` after failure of original arc `(0, 1)` is
combinatorially feasible on `(univ, fig1Edges)`. -/
theorem fig3d_isComb1bpFeasible :
    IsComb1bpFeasible (univ : Finset (Fin 4)) fig1Edges
      (fun _ : Unit ↦ ((0 : Fin 4), (1 : Fin 4))) (fun _ ↦ (1, 1)) :=
  (isComb1bpFeasible_iff _ _ _ _).mpr ⟨fig1Edges_isBackbone, fun _ ↦
    ⟨(isSingleArcPath_iff _ _ _ _).mpr ⟨mem_univ _, mem_univ _, mem_fig1Edges_mk 0 1 (by decide)⟩,
     (isSingleArcPath_iff _ _ _ _).mpr ⟨mem_univ _, mem_univ _, mem_fig1Edges_mk 1 1 (by decide)⟩,
     by decide⟩⟩

/-- Two-inter-hub-arc backup routing via hub sequence `0 :: [3, 2]` after failure of `{0, 1}` is
combinatorially feasible on `(univ, fig1Edges)`, even though `fig1y` is infeasible for
`IsHlplfLambdaFeasible 2`. -/
theorem fig3c_isHlplfCombFeasible :
    IsHlplfCombFeasible (univ : Finset (Fin 4)) fig1Edges
      (fun _ : Unit ↦ ((0 : Fin 4), (1 : Fin 4))) (fun _ ↦ 0) (fun _ ↦ [3, 2]) ∧
    (∀ x : Unit → Fin 4 → Fin 4 → ℝ, ¬ IsHlplfLambdaFeasible 2 x fig1y (fun _ ↦ 1)) :=
  ⟨(isHlplfCombFeasible_iff _ _ _ _ _).mpr ⟨fig1Edges_isBackbone, fun _ ↦
    ⟨(isSingleArcPath_iff _ _ _ _).mpr ⟨mem_univ _, mem_univ _, mem_fig1Edges_mk 0 1 (by decide)⟩,
     List.cons_ne_nil _ _, (isFeasibleHubPath_iff _ _ _ _).mpr ⟨mem_univ _, fun _ _ ↦ mem_univ _,
      List.isChain_cons_cons.mpr ⟨mem_erase.mpr ⟨by decide, mem_fig1Edges_mk 0 3 (by decide)⟩,
        List.isChain_cons_cons.mpr ⟨mem_erase.mpr ⟨by decide, mem_fig1Edges_mk 3 2 (by decide)⟩,
          List.isChain_singleton _⟩⟩⟩⟩⟩,
   fig1Network_not_feasible⟩

/-- When the original routing path on `(univ, fig1Edges)` traverses loop `(2, 2)`, all three
alternative backup paths `(3, 2)`, `(1, 1)`, and `0 :: [3, 2]` remain feasible after failure of
`{2, 2}`. -/
theorem fig2_loop_orig_backup_feasible :
    IsComb1bpFeasible (univ : Finset (Fin 4)) fig1Edges
      (fun _ : Unit ↦ ((2 : Fin 4), (2 : Fin 4))) (fun _ ↦ (3, 2)) ∧
    IsComb1bpFeasible (univ : Finset (Fin 4)) fig1Edges
      (fun _ : Unit ↦ ((2 : Fin 4), (2 : Fin 4))) (fun _ ↦ (1, 1)) ∧
    IsHlplfCombFeasible (univ : Finset (Fin 4)) fig1Edges
      (fun _ : Unit ↦ ((2 : Fin 4), (2 : Fin 4))) (fun _ ↦ 0) (fun _ ↦ [3, 2]) :=
  ⟨(isComb1bpFeasible_iff _ _ _ _).mpr ⟨fig1Edges_isBackbone, fun _ ↦
    ⟨(isSingleArcPath_iff _ _ _ _).mpr ⟨mem_univ _, mem_univ _, mem_fig1Edges_mk 2 2 (by decide)⟩,
     (isSingleArcPath_iff _ _ _ _).mpr ⟨mem_univ _, mem_univ _, mem_fig1Edges_mk 3 2 (by decide)⟩,
     by decide⟩⟩,
   (isComb1bpFeasible_iff _ _ _ _).mpr ⟨fig1Edges_isBackbone, fun _ ↦
    ⟨(isSingleArcPath_iff _ _ _ _).mpr ⟨mem_univ _, mem_univ _, mem_fig1Edges_mk 2 2 (by decide)⟩,
     (isSingleArcPath_iff _ _ _ _).mpr ⟨mem_univ _, mem_univ _, mem_fig1Edges_mk 1 1 (by decide)⟩,
     by decide⟩⟩,
   (isHlplfCombFeasible_iff _ _ _ _ _).mpr ⟨fig1Edges_isBackbone, fun _ ↦
    ⟨(isSingleArcPath_iff _ _ _ _).mpr ⟨mem_univ _, mem_univ _, mem_fig1Edges_mk 2 2 (by decide)⟩,
     List.cons_ne_nil _ _, (isFeasibleHubPath_iff _ _ _ _).mpr ⟨mem_univ _, fun _ _ ↦ mem_univ _,
      List.isChain_cons_cons.mpr ⟨mem_erase.mpr ⟨by decide, mem_fig1Edges_mk 0 3 (by decide)⟩,
        List.isChain_cons_cons.mpr ⟨mem_erase.mpr ⟨by decide, mem_fig1Edges_mk 3 2 (by decide)⟩,
          List.isChain_singleton _⟩⟩⟩⟩⟩⟩

/-- Multi-commodity routing variables on `Fin 5` sending commodity `0` across `(0, 1)` and
commodity `1` across `(2, 3)` inside the open `K_4` backbone `{0, 1, 2, 3}`. -/
def k4MultiX (r : Fin 2) (k l : Fin 5) : ℝ :=
  if r = 0 then (if k = 0 ∧ l = 1 then 1 else 0)
  else (if k = 2 ∧ l = 3 then 1 else 0)

lemma k4MultiX_def (r : Fin 2) (k l : Fin 5) :
    k4MultiX r k l =
      if r = 0 then (if k = 0 ∧ l = 1 then 1 else 0)
      else (if k = 2 ∧ l = 3 then 1 else 0) := by
  rw [k4MultiX]

/-- Concrete five-node multi-commodity `HubNetwork` instance with strictly positive demands,
off-diagonal transportation distances, handling costs, discount factor `1 / 2`, and failure
probabilities `1 / 5`. -/
noncomputable def k4Network : HubNetwork (Fin 5) (Fin 2) :=
  HubNetwork.ofDiscountedCosts (fun _ ↦ 100) (fun _ ↦ 10) (1 / 2) (fun _ ↦ 2) (fun _ ↦ 2)
    (fun i j ↦ if i = j then 0 else 2)
    (fun r ↦ if r = 0 then 0 else 2) (fun r ↦ if r = 0 then 4 else 1)
    (fun r ↦ if r = 0 then 10 else 5) (fun _ ↦ 1 / 5)

lemma k4Network_def :
    k4Network =
      HubNetwork.ofDiscountedCosts (fun _ ↦ 100) (fun _ ↦ 10) (1 / 2) (fun _ ↦ 2) (fun _ ↦ 2)
        (fun i j ↦ if i = j then 0 else 2)
        (fun r ↦ if r = 0 then 0 else 2) (fun r ↦ if r = 0 then 4 else 1)
        (fun r ↦ if r = 0 then 10 else 5) (fun _ ↦ 1 / 5) := by rw [k4Network]

private lemma k4Network_nonnegCosts : k4Network.NonnegCosts := by
  rw [k4Network_def]
  exact HubNetwork.ofDiscountedCosts_nonnegCosts (fun _ ↦ by norm_num) (by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun i j ↦ by split_ifs <;> norm_num)
    (fun r ↦ by split_ifs <;> norm_num)

private lemma k4Network_validProbs : k4Network.ValidProbs := by
  rw [HubNetwork.validProbs_iff, k4Network_def, HubNetwork.ofDiscountedCosts_p]
  exact fun _ ↦ ⟨by norm_num, by norm_num⟩

private lemma openHubs_k4z : openHubs k4z = ({0, 1, 2, 3} : Finset (Fin 5)) := by
  ext v; rw [mem_openHubs]; fin_cases v <;> simp [k4z_def]

private lemma k4MultiX_feasible : IsHlplfLambdaFeasible 3 k4MultiX k4y k4z := by
  have hbase := k4InFin5_feasible
  rw [isHlplfLambdaFeasible_iff]
  refine ⟨?_, ?_, ?_, fun e k hk ↦ hbase.y_le_z hk, fun S hS k hk l hl ↦ hbase.cutset hS hk hl,
    fun k ↦ hbase.cutset2 k, ?_, fun k ↦ hbase.z_isBinary k, fun e ↦ hbase.y_isBinary e⟩
  · intro r; fin_cases r <;> simp only [k4MultiX_def, Fin.sum_univ_five] <;> norm_num
  · intro r k l hkl
    fin_cases r <;> fin_cases k <;> fin_cases l <;>
      first | exact absurd rfl hkl | simp [k4MultiX_def, k4y_def]
  · intro r k; fin_cases r <;> fin_cases k <;> simp [k4MultiX_def, k4y_def]
  · intro r k l; fin_cases r <;> fin_cases k <;> fin_cases l <;>
      simp [k4MultiX_def, Optimization.isBinary_iff]

/-- Joint intended-domain non-vacuity on `k4Network`: `(k4MultiX, k4y, k4z)` simultaneously
satisfies cost and probability regularity, `IsHlplfLambdaFeasible 3`, `3`-edge-connectivity with
three pairwise edge-disjoint paths between any two open hubs, Gomory–Hu cut-tree separation,
minimum-cost combinatorial backup path existence, and unit loop-excluding backbone density. -/
theorem k4InFin5_joint_nonvacuity :
    k4Network.NonnegCosts ∧
    k4Network.ValidProbs ∧
    IsHlplfLambdaFeasible 3 k4MultiX k4y k4z ∧
    (backboneSimpleGraph k4y k4z).IsEdgeConnected 3 ∧
    (∀ u v : {v : Fin 5 // k4z v = 1},
      ∃ P : Fin 3 → (backboneSimpleGraph k4y k4z).Walk u v,
        (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges) ∧
    (∃ (T : SimpleGraph (Fin 5)) (w : Sym2 (Fin 5) → ℝ),
      TauCeti.TerminalCut.IsCutTree (TauCeti.pairCutCapacity k4y) T w ∧
      ∀ u v : Fin 5, T.Adj u v → ∀ k ∈ T.edgeSide u v, ∀ l ∉ T.edgeSide u v,
        (3 : ℝ) * (k4z k + k4z l - 1) ≤ w s(u, v) + k4y s(k, k)) ∧
    (∃ (orig : Fin 2 → Fin 5 × Fin 5) (kBar : Fin 2 → Fin 5) (ksBar : Fin 2 → List (Fin 5)),
      (∀ r k l, k4MultiX r k l = if orig r = (k, l) then 1 else 0) ∧
      IsHlplfCombFeasible (openHubs k4z) (activatedEdges k4y) orig kBar ksBar ∧
      ∀ r k₁' ks', ks' ≠ [] →
        IsFeasibleHubPath (openHubs k4z)
          ((activatedEdges k4y).erase s((orig r).1, (orig r).2)) k₁' ks' →
        pathRoutingCost k4Network r (kBar r) (ksBar r) ≤
          pathRoutingCost k4Network r k₁' ks') ∧
    backboneDensityNoLoops (openHubs k4z) (activatedEdges k4y) = 1 := by
  have hfeas := k4MultiX_feasible
  have hnoLoops : ∀ k : Fin 5, k4y s(k, k) = 0 := fun k ↦ by
    rw [k4y_def, Sym2.lift_mk]; simp
  obtain ⟨T, w, hT, hsep⟩ := exists_cutTree_separation 3 k4y k4z
    (fun e ↦ (hfeas.y_isBinary e).nonneg) (fun v ↦ (hfeas.z_isBinary v).le_one)
  have htree := (hsep.mp ⟨fun _ hS _ hk _ hl ↦ hfeas.cutset hS hk hl, hfeas.cutset2⟩).1
  refine ⟨k4Network_nonnegCosts, k4Network_validProbs, hfeas,
    hfeas.isEdgeConnected_of_no_loops hnoLoops,
    hfeas.exists_edgeDisjoint_paths_of_no_loops hnoLoops, ⟨T, w, hT, htree⟩,
    hfeas.exists_min_backup_comb k4Network_nonnegCosts (by decide), ?_⟩
  have hcard : 2 ≤ (openHubs k4z).card := by rw [openHubs_k4z]; decide
  rw [hfeas.isBackbone.backboneDensityNoLoops_eq_one_iff hcard, openHubs_k4z]
  ext e; induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [mem_filter, mem_activatedEdges, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff, k4y_def,
      Sym2.lift_mk]
    have hite : (if a ≠ b ∧ a ≠ 4 ∧ b ≠ 4 then (1 : ℝ) else 0) = 1 ↔ a ≠ b ∧ a ≠ 4 ∧ b ≠ 4 := by
      split_ifs with hp <;> simp [hp]
    rw [hite]
    fin_cases a <;> fin_cases b <;> decide

end ConcreteNetworksAndNonVacuity

end Papers.arxiv_2204_03707

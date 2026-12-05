module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.TreeHeatKernel.SemiHomogeneousBoundary
public import Papers.arxiv_2208_00910.CombinatorialHitting
public import Papers.arxiv_2208_00910.GeneralizedHittingAsymptotics
public import Papers.arxiv_2208_00910.PoissonKernel
public import Papers.arxiv_2208_00910.RadialWalk

import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Generalized Poisson Kernels and Eigenfunction Representation

Formalization of Section 6.3 of Casadio Tarabusi and Picardello
(`arXiv:2208.00910v1`) under standard Lean axioms:
- **Path generalized hitting kernels**: `pathHittingKernel`, `altPathHittingKernel`, path
  multiplicativity, `γ = 1` bridge to `hittingProb`, and exact reciprocal law.
- **Generalized Poisson kernels**: `genPoissonKernel`, `altGenPoissonKernel`, confluence
  quotient formulas, repaired reciprocal and `γ → 0` limit laws, `γ`-eigenfunction theorems for
  kernels and finite-measure boundary integrals, spherical representation `∫ K = ∫ K̃ = φ`,
  and homogeneous `K^{z(γ)}`, `K^{1 - z(γ)}` identifications.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex`:
`eq:mu;toplicativity_along_paths_in_terms_of_F+,F-`, `eq:definition_of_Ftilde`,
`eq:expression_of_Ftilde(v,u)_for_every_v,u`, `eq:generalized_Poisson_kernel`,
`coro:generalized_semi-homogeneous_Poisson_kernel`, `eq:generalized_Poisson_kernel,non-extremal`,
and `cor:semihomogeneous_generalized_Poisson_kernel_is_eigenfunction`.
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph Filter Topology MeasureTheory

private lemma natSucc_cast_ne_zero (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

private lemma natSucc_real_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity

private lemma adj_even_dist_iff {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    {x y : V} (hadj : G.Adj x y) : Even (G.dist o y) ↔ ¬ Even (G.dist o x) := by
  rcases hG.dist_eq_add_one_or_add_one_eq_of_adj o hadj with h | h <;>
    { simp only [h, Nat.even_iff]; omega }

private lemma bandOuter_lt_one_of_one_lt_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hmul : 1 < a * b) : bandOuter a b < 1 := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hs : 1 < Real.sqrt ((a : ℝ) * b) := by
    have hmul' : (1 : ℝ) < (a : ℝ) * b := by exact_mod_cast hmul
    simpa using Real.sqrt_lt_sqrt zero_le_one hmul'
  refine (sq_lt_sq₀ (bandOuter_nonneg a b) zero_le_one).mp ?_
  rw [one_pow, bandOuter_sq, div_lt_one (by positivity),
    show (Real.sqrt a + Real.sqrt b) ^ 2 = (a : ℝ) + b + 2 * Real.sqrt ((a : ℝ) * b) by
      rw [add_sq, Real.sq_sqrt ha0.le, Real.sq_sqrt hb0.le, mul_assoc (2 : ℝ),
        ← Real.sqrt_mul ha0.le]; ring]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hs.ne'), Real.sq_sqrt (mul_pos ha0 hb0).le]

private lemma genHitPlus_one_of_pos {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) :
    genHitPlus qPlus qMinus 1 = ((qMinus : ℂ) + 1) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1)) := by
  rcases eq_or_lt_of_le (show 1 ≤ qPlus * qMinus by nlinarith) with h1 | hgt
  · obtain ⟨rfl, rfl⟩ : qPlus = 1 ∧ qMinus = 1 := ⟨by nlinarith, by nlinarith⟩
    simp [genHitPlus_def, cutRoot_def, gammaSqParam_def]; norm_num
  · have hcut : cutRoot qPlus qMinus 1 = (((qPlus : ℝ) * qMinus - 1 : ℝ) : ℂ) := by
      have h := cutRoot_of_bandOuter_lt
        (by rw [abs_one]; exact bandOuter_lt_one_of_one_lt_mul hp hm hgt)
      rw [Complex.ofReal_one] at h; rw [h]; congr 1
      rw [show discPolyReal qPlus qMinus 1 = ((qPlus : ℝ) * qMinus - 1) ^ 2 by
          rw [discPolyReal_def, gammaSqParamReal_def]; ring,
        Real.sqrt_sq (by nlinarith [show (1 : ℝ) ≤ qPlus from Nat.one_le_cast.mpr hp,
          show (1 : ℝ) ≤ qMinus from Nat.one_le_cast.mpr hm])]
    rw [genHitPlus_def, hcut, gammaSqParam_def]; push_cast
    field_simp [show (qMinus : ℂ) ≠ 0 by exact_mod_cast (by omega : qMinus ≠ 0),
      natSucc_cast_ne_zero qPlus]; ring

private lemma genHitMinus_one_of_pos {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) :
    genHitMinus qPlus qMinus 1 = ((qPlus : ℂ) + 1) / ((qPlus : ℂ) * ((qMinus : ℂ) + 1)) := by
  rw [genHitMinus_eq_genHitPlus_swap, genHitPlus_one_of_pos hm hp]

private lemma laplacianAvg_busemann_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (f : V → ℂ) (v : V) (ω : TreeBoundary G) :
    laplacianAvg G f v = (((h.degAt v + 1 : ℕ) : ℂ))⁻¹ *
        (f (rayFrom G v ω 1) + ∑ w ∈ (G.neighborFinset v).erase (rayFrom G v ω 1), f w) ∧
      treeBusemann G o ω (rayFrom G v ω 1) = treeBusemann G o ω v + 1 ∧
      G.Adj v (rayFrom G v ω 1) ∧
      (∀ w ∈ (G.neighborFinset v).erase (rayFrom G v ω 1),
        G.Adj v w ∧ treeBusemann G o ω w = treeBusemann G o ω v - 1) ∧
      ((G.neighborFinset v).erase (rayFrom G v ω 1)).card = h.degAt v := by
  have hadj₀ : G.Adj v (rayFrom G v ω 1) := by
    simpa [rayFrom_zero h.isTree v ω] using (rayFrom G v ω).adj 0
  have hw₀_mem : rayFrom G v ω 1 ∈ G.neighborFinset v := (mem_neighborFinset G v _).mpr hadj₀
  have hbus₀ : treeBusemann G o ω (rayFrom G v ω 1) = treeBusemann G o ω v + 1 := by
    rcases treeBusemann_adj_eq h.isTree o ω hadj₀ with ⟨_, hp⟩ | ⟨hne, _⟩
    exacts [hp, (hne rfl).elim]
  refine ⟨?_, hbus₀, hadj₀, fun w hw ↦ ?_, ?_⟩
  · rw [laplacianAvg_eq_degAt h, Finset.add_sum_erase _ f hw₀_mem]
  · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
    have hadj : G.Adj v w := (mem_neighborFinset G v w).mp hmem
    rcases treeBusemann_adj_eq h.isTree o ω hadj with ⟨hy, _⟩ | ⟨_, hm⟩
    exacts [(hne hy).elim, ⟨hadj, hm⟩]
  · rw [Finset.card_erase_of_mem hw₀_mem, G.card_neighborFinset_eq_degree v,
      h.degree_eq_degAt_add_one v]; omega

/-! ### Generalized Poisson Kernels & Eigenfunction Representation (Section 6.3) -/

section GeneralizedPoissonKernels

private noncomputable def altProd (fp fm : ℂ) (e : Bool) (n : ℕ) : ℂ :=
  (if e then fp else fm) ^ ((n + 1) / 2) * (if e then fm else fp) ^ (n / 2)

private lemma altProd_add (fp fm : ℂ) (m : ℕ) : ∀ (e : Bool) (n : ℕ),
    altProd fp fm e (m + n) = altProd fp fm e m * altProd fp fm (if Even m then e else !e) n
  | e, n => by
    induction m using Nat.strong_induction_on generalizing e with
    | ind m ih =>
      rcases m with _ | _ | k
      · simp [altProd]
      · cases e <;> simp [altProd, show (1 + n + 1) / 2 = n / 2 + 1 by omega,
          show (1 + n) / 2 = (n + 1) / 2 by omega, pow_succ] <;> ring
      · have hstep : ∀ b : Bool, ∀ t : ℕ,
            altProd fp fm b (t + 2) = fp * fm * altProd fp fm b t := fun b t ↦ by
          cases b <;> simp [altProd, show (t + 2 + 1) / 2 = (t + 1) / 2 + 1 by omega,
            show (t + 2) / 2 = t / 2 + 1 by omega, pow_succ] <;> ring
        have hev : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
        rw [show k + 2 + n = (k + n) + 2 by omega, hstep e (k + n), hstep e k, ih k (by omega) e]
        simp only [hev]; ring

private noncomputable def pathKernel {V : Type*} (G : SimpleGraph V) (o : V) (fp fm : ℂ)
    (u v : V) : ℂ :=
  (@ite _ (Even (G.dist o u)) (Classical.propDecidable _) fp fm) ^ ((G.dist u v + 1) / 2) *
    (@ite _ (Even (G.dist o u)) (Classical.propDecidable _) fm fp) ^ (G.dist u v / 2)

private lemma pathKernel_eq_altProd {V : Type*} (G : SimpleGraph V) (o : V) (fp fm : ℂ)
    (u v : V) :
    pathKernel G o fp fm u v = altProd fp fm (decide (Even (G.dist o u))) (G.dist u v) := by
  by_cases hu : Even (G.dist o u) <;> simp [pathKernel, altProd, hu]

private lemma pathKernel_add_of_dist_add {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) (fp fm : ℂ) {u v w : V} (hd : G.dist u v + G.dist v w = G.dist u w) :
    pathKernel G o fp fm u w = pathKernel G o fp fm u v * pathKernel G o fp fm v w := by
  rw [pathKernel_eq_altProd, pathKernel_eq_altProd, pathKernel_eq_altProd, ← hd, altProd_add]
  congr 2
  have hpar : Even (G.dist o v) ↔ (Even (G.dist o u) ↔ Even (G.dist u v)) := by
    rw [hG.even_dist_iff_parityColoring_eq o u v]
    by_cases hu : Even (G.dist o u) <;> by_cases hv : Even (G.dist o v)
    · simp [hu, hv, (hG.parityColoring_eq_false_iff).mpr hu,
        (hG.parityColoring_eq_false_iff).mpr hv]
    · simp [hu, hv, (hG.parityColoring_eq_false_iff).mpr hu,
        (hG.parityColoring_eq_true_iff).mpr (Nat.not_even_iff_odd.mp hv)]
    · simp [hu, hv, (hG.parityColoring_eq_true_iff).mpr (Nat.not_even_iff_odd.mp hu),
        (hG.parityColoring_eq_false_iff).mpr hv]
    · simp [hu, hv, (hG.parityColoring_eq_true_iff).mpr (Nat.not_even_iff_odd.mp hu),
        (hG.parityColoring_eq_true_iff).mpr (Nat.not_even_iff_odd.mp hv)]
  by_cases huv : Even (G.dist u v) <;> by_cases hu : Even (G.dist o u) <;>
    simp [huv, hu, hpar]

/-- Path generalized hitting probability `F(u, v | γ)` along the unique path `[u, v]`
(`eq:mu;toplicativity_along_paths_in_terms_of_F+,F-`). -/
noncomputable def pathHittingKernel (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V) (o : V)
    (γ : ℂ) (u v : V) : ℂ :=
  pathKernel G o (genHitPlus qPlus qMinus γ) (genHitMinus qPlus qMinus γ) u v

/-- Definitional unfolding of `pathHittingKernel`. -/
theorem pathHittingKernel_def (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V) (o : V)
    (γ : ℂ) (u v : V) :
    pathHittingKernel qPlus qMinus G o γ u v =
      (@ite _ (Even (G.dist o u)) (Classical.propDecidable _)
        (genHitPlus qPlus qMinus γ) (genHitMinus qPlus qMinus γ)) ^ ((G.dist u v + 1) / 2) *
      (@ite _ (Even (G.dist o u)) (Classical.propDecidable _)
        (genHitMinus qPlus qMinus γ) (genHitPlus qPlus qMinus γ)) ^ (G.dist u v / 2) := by rfl

/-- Alternative path generalized hitting kernel `F̃(u, v | γ)` (`eq:definition_of_Ftilde`). -/
noncomputable def altPathHittingKernel (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V)
    (o : V) (γ : ℂ) (u v : V) : ℂ :=
  pathKernel G o (genHitPlusTilde qPlus qMinus γ) (genHitMinusTilde qPlus qMinus γ) u v

/-- Definitional unfolding of `altPathHittingKernel`. -/
theorem altPathHittingKernel_def (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V) (o : V)
    (γ : ℂ) (u v : V) :
    altPathHittingKernel qPlus qMinus G o γ u v =
      (@ite _ (Even (G.dist o u)) (Classical.propDecidable _)
        (genHitPlusTilde qPlus qMinus γ) (genHitMinusTilde qPlus qMinus γ)) ^
          ((G.dist u v + 1) / 2) *
      (@ite _ (Even (G.dist o u)) (Classical.propDecidable _)
        (genHitMinusTilde qPlus qMinus γ) (genHitPlusTilde qPlus qMinus γ)) ^
          (G.dist u v / 2) := by rfl

@[simp]
theorem pathHittingKernel_self (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V) (o : V)
    (γ : ℂ) (u : V) : pathHittingKernel qPlus qMinus G o γ u u = 1 := by
  simp [pathHittingKernel_def]

@[simp]
theorem altPathHittingKernel_self (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V) (o : V)
    (γ : ℂ) (u : V) : altPathHittingKernel qPlus qMinus G o γ u u = 1 := by
  simp [altPathHittingKernel_def]

/-- Path multiplicativity `F(u, w | γ) = F(u, v | γ) F(v, w | γ)` when `dist u v + dist v w =
dist u w`. -/
theorem pathHittingKernel_add_of_dist_add (qPlus qMinus : ℕ) {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (γ : ℂ) {u v w : V} (hd : G.dist u v + G.dist v w = G.dist u w) :
    pathHittingKernel qPlus qMinus G o γ u w =
      pathHittingKernel qPlus qMinus G o γ u v * pathHittingKernel qPlus qMinus G o γ v w :=
  pathKernel_add_of_dist_add hG o _ _ hd

/-- Path multiplicativity for `altPathHittingKernel`. -/
theorem altPathHittingKernel_add_of_dist_add (qPlus qMinus : ℕ) {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (γ : ℂ) {u v w : V} (hd : G.dist u v + G.dist v w = G.dist u w) :
    altPathHittingKernel qPlus qMinus G o γ u w =
      altPathHittingKernel qPlus qMinus G o γ u v *
        altPathHittingKernel qPlus qMinus G o γ v w :=
  pathKernel_add_of_dist_add hG o _ _ hd

/-- Bridge between combinatorial hitting probability at `γ = 1` and `pathHittingKernel · 1`
when `1 ≤ qPlus, 1 ≤ qMinus, 1 < qPlus * qMinus`. -/
theorem pathHittingKernel_one_eq_hittingProb {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) (hmul : 1 < qPlus * qMinus) (u v : V) :
    pathHittingKernel qPlus qMinus G o 1 u v =
      (hittingProb G (isotropicLaplacianKernel h) u v : ℂ) := by
  suffices ∀ d : ℕ, ∀ x : V, G.dist x v = d →
      pathHittingKernel qPlus qMinus G o 1 x v =
        (hittingProb G (isotropicLaplacianKernel h) x v : ℂ) from this (G.dist u v) u rfl
  intro d; induction d with
  | zero => intro x hx; obtain rfl : x = v := h.isTree.connected.dist_eq_zero_iff.mp hx; simp
  | succ k ih =>
    intro x hdx
    have hxv : x ≠ v := fun e ↦ by rw [e, G.dist_self] at hdx; omega
    let x' := h.isTree.treeParent v x
    have hadj : G.Adj x x' := (h.isTree.adj_treeParent hxv).symm
    have hdx' : G.dist v x' + 1 = G.dist v x := h.isTree.vertexLength_treeParent_add_one hxv
    have hd_add : G.dist x x' + G.dist x' v = G.dist x v := by
      rw [dist_eq_one_iff_adj.mpr hadj, G.dist_comm (u := x') (v := v),
        G.dist_comm (u := x) (v := v)]; omega
    have hx'_mem : x' ∈ (h.isTree.uniquePath x v).support :=
      (h.isTree.isAncestor_def x x' v).mpr (h.isTree.isAncestor_iff_dist_add_dist_eq.mpr hd_add)
    rw [pathHittingKernel_add_of_dist_add qPlus qMinus h.isTree o 1 hd_add,
      hittingProb_mul_of_mem_walk h.isTree _ hx'_mem, Complex.ofReal_mul,
      ih x' (by
        rw [G.dist_comm (u := x') (v := v)]
        rw [G.dist_comm (u := x) (v := v)] at hdx
        omega)]
    congr 1
    rw [pathHittingKernel_def, dist_eq_one_iff_adj.mpr hadj,
      hittingProb_isotropic_eq_of_adj h hp hm hmul hadj,
      genHitPlus_one_of_pos hp hm, genHitMinus_one_of_pos hp hm]
    simp only [Nat.reduceAdd, Nat.reduceDiv, pow_one, pow_zero, mul_one]
    by_cases hx : Even (G.dist o x)
    · rw [ite_eq_left hx, ite_eq_left hx]
      simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_natCast, Complex.ofReal_one]
    · rw [ite_eq_right hx, ite_eq_right hx]
      simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_natCast, Complex.ofReal_one]

private lemma dissymmetrizationFactor_eq_qmean_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (dissymmetrizationFactor a b : ℂ) =
      (qmean a b : ℂ) * ((a : ℂ) + 1) / ((a : ℂ) * ((b : ℂ) + 1)) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hr : dissymmetrizationFactor a b =
      qmean a b * ((a : ℝ) + 1) / ((a : ℝ) * ((b : ℝ) + 1)) := by
    rw [dissymmetrizationFactor_def, qmean_def, Real.sqrt_div hb0.le, Real.sqrt_mul ha0.le]
    field_simp [(Real.sqrt_pos.mpr ha0).ne', (natSucc_real_pos b).ne']
    rw [Real.sq_sqrt ha0.le]
  exact_mod_cast hr

private lemma genHitProd_mul_tilde {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) :
    genHitPlusTilde qPlus qMinus γ * genHitMinusTilde qPlus qMinus γ =
      ((qmean qPlus qMinus : ℂ) ^ 2 *
        (genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ))⁻¹ := by
  have hp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := genHitPlus_mul_tilde (qPlus := qPlus) hm hγ
  have h2 := genHitMinus_mul_tilde (qMinus := qMinus) hp hγ
  have hqmsq : (qmean qPlus qMinus : ℂ) ^ 2 = (qPlus : ℂ) * qMinus := by
    exact_mod_cast qmean_sq qPlus qMinus
  refine eq_inv_of_mul_eq_one_right ?_
  calc (qmean qPlus qMinus : ℂ) ^ 2 * (genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) *
        (genHitPlusTilde qPlus qMinus γ * genHitMinusTilde qPlus qMinus γ)
      = (qPlus : ℂ) * qMinus * ((genHitPlus qPlus qMinus γ * genHitPlusTilde qPlus qMinus γ) *
          (genHitMinus qPlus qMinus γ * genHitMinusTilde qPlus qMinus γ)) := by rw [hqmsq]; ring
    _ = 1 := by rw [h1, h2]; field_simp [hp0, hm0, natSucc_cast_ne_zero qPlus,
        natSucc_cast_ne_zero qMinus]

/-- Exact reciprocal relation between `F̃(u, v | γ)` and `F(u, v | γ)`
(`eq:expression_of_Ftilde(v,u)_for_every_v,u`). -/
theorem altPathHittingKernel_eq_inv_mul {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus)
    {V : Type*} (G : SimpleGraph V) (o : V) {γ : ℂ} (hγ : γ ≠ 0) (u v : V) :
    altPathHittingKernel qPlus qMinus G o γ u v =
      ((qmean qPlus qMinus : ℂ) ^ G.dist u v * pathHittingKernel qPlus qMinus G o γ u v)⁻¹ *
        if Even (G.dist u v) then 1
        else if Even (G.dist o u) then (dissymmetrizationFactor qPlus qMinus : ℂ)⁻¹
        else (dissymmetrizationFactor qPlus qMinus : ℂ) := by
  have hp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : (qPlus : ℂ) + 1 ≠ 0 := natSucc_cast_ne_zero qPlus
  have hm1 : (qMinus : ℂ) + 1 ≠ 0 := natSucc_cast_ne_zero qMinus
  have hfp_ne := genHitPlus_ne_zero (qPlus := qPlus) hm hγ
  have hfm_ne := genHitMinus_ne_zero (qMinus := qMinus) hp hγ
  have hqm0 : (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qmean_pos hp hm).ne'
  have hc_inv : (dissymmetrizationFactor qPlus qMinus : ℂ)⁻¹ =
      (qmean qPlus qMinus : ℂ) * ((qMinus : ℂ) + 1) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1)) := by
    have hsw : (dissymmetrizationFactor qPlus qMinus : ℂ) *
        (dissymmetrizationFactor qMinus qPlus : ℂ) = 1 := by
      exact_mod_cast dissymmetrizationFactor_mul_swap hp hm
    rw [← eq_inv_of_mul_eq_one_right hsw, dissymmetrizationFactor_eq_qmean_mul hm hp,
      show qmean qMinus qPlus = qmean qPlus qMinus by simp [qmean_def, mul_comm]]
  have hftP : genHitPlusTilde qPlus qMinus γ = (dissymmetrizationFactor qPlus qMinus : ℂ)⁻¹ *
      ((qmean qPlus qMinus : ℂ)⁻¹ * (genHitPlus qPlus qMinus γ)⁻¹) := by
    have h1 := genHitPlus_mul_tilde (qPlus := qPlus) hm hγ
    rw [hc_inv]; field_simp [hfp_ne, hm0, hp1, hqm0] at h1 ⊢; linear_combination h1
  have hftM : genHitMinusTilde qPlus qMinus γ = (dissymmetrizationFactor qPlus qMinus : ℂ) *
      ((qmean qPlus qMinus : ℂ)⁻¹ * (genHitMinus qPlus qMinus γ)⁻¹) := by
    have h2 := genHitMinus_mul_tilde (qMinus := qMinus) hp hγ
    rw [dissymmetrizationFactor_eq_qmean_mul hp hm]
    field_simp [hfm_ne, hp0, hm1, hqm0] at h2 ⊢; linear_combination h2
  have hprod := genHitProd_mul_tilde hp hm hγ
  rw [altPathHittingKernel_def, pathHittingKernel_def]
  rcases Nat.even_or_odd (G.dist u v) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hd : G.dist u v = 2 * k := by omega
    have h2k : Even (2 * k) := ⟨k, by ring⟩
    rw [hd, show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
    by_cases hu : Even (G.dist o u) <;> split_ifs
    · rw [mul_one, ← mul_pow, ← mul_pow, hprod]
      simp only [inv_pow, mul_pow, pow_mul, mul_inv]
    · rw [mul_one, ← mul_pow, ← mul_pow, mul_comm (genHitMinusTilde _ _ _), hprod,
        mul_comm (genHitMinus _ _ _)]
      simp only [inv_pow, mul_pow, pow_mul, mul_inv]
  · have hd : G.dist u v = 2 * k + 1 := by omega
    have hodd : ¬ Even (2 * k + 1) := by simp
    rw [hd, show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
    by_cases hu : Even (G.dist o u) <;> split_ifs
    · rw [pow_succ' (genHitPlusTilde _ _ _) k, mul_assoc (genHitPlusTilde _ _ _), ← mul_pow,
        hprod, pow_succ' (genHitPlus _ _ _) k, mul_assoc (genHitPlus _ _ _), ← mul_pow,
        pow_succ' (qmean qPlus qMinus : ℂ) (2 * k), pow_mul, hftP]
      simp only [mul_inv]; ring
    · rw [pow_succ' (genHitMinusTilde _ _ _) k, mul_assoc (genHitMinusTilde _ _ _), ← mul_pow,
        mul_comm (genHitMinusTilde _ _ _) (genHitPlusTilde _ _ _), hprod,
        pow_succ' (genHitMinus _ _ _) k, mul_assoc (genHitMinus _ _ _), ← mul_pow,
        mul_comm (genHitMinus _ _ _) (genHitPlus _ _ _),
        pow_succ' (qmean qPlus qMinus : ℂ) (2 * k), pow_mul, hftM]
      simp only [mul_inv]; ring

private noncomputable def besselPoissonKernel (fp fm : ℂ) {V : Type*} (G : SimpleGraph V)
    (o v : V) (ω : TreeBoundary G) : ℂ :=
  @ite _ (Even (G.dist o v)) (Classical.propDecidable _)
    ((fp * fm) ^ (-(treeBusemann G o ω v / 2)))
    ((fp * fm) ^ (-((treeBusemann G o ω v + 1) / 2)) * fm)

/-- Generalized Poisson kernel `K(v, o, ω | γ)`
(`coro:generalized_semi-homogeneous_Poisson_kernel`). -/
noncomputable def genPoissonKernel (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V) (o : V)
    (γ : ℂ) (v : V) (ω : TreeBoundary G) : ℂ :=
  besselPoissonKernel (genHitPlus qPlus qMinus γ) (genHitMinus qPlus qMinus γ) G o v ω

/-- Definitional unfolding of `genPoissonKernel`. -/
theorem genPoissonKernel_def (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V) (o : V)
    (γ : ℂ) (v : V) (ω : TreeBoundary G) :
    genPoissonKernel qPlus qMinus G o γ v ω =
      @ite _ (Even (G.dist o v)) (Classical.propDecidable _)
        ((genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) ^
          (-(treeBusemann G o ω v / 2)))
        ((genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) ^
          (-((treeBusemann G o ω v + 1) / 2)) * genHitMinus qPlus qMinus γ) := by rfl

/-- Alternative generalized Poisson kernel `K̃(v, o, ω | γ)`
(`eq:generalized_Poisson_kernel,non-extremal`). -/
noncomputable def altGenPoissonKernel (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V)
    (o : V) (γ : ℂ) (v : V) (ω : TreeBoundary G) : ℂ :=
  besselPoissonKernel (genHitPlusTilde qPlus qMinus γ) (genHitMinusTilde qPlus qMinus γ) G o v ω

/-- Definitional unfolding of `altGenPoissonKernel`. -/
theorem altGenPoissonKernel_def (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V) (o : V)
    (γ : ℂ) (v : V) (ω : TreeBoundary G) :
    altGenPoissonKernel qPlus qMinus G o γ v ω =
      @ite _ (Even (G.dist o v)) (Classical.propDecidable _)
        ((genHitPlusTilde qPlus qMinus γ * genHitMinusTilde qPlus qMinus γ) ^
          (-(treeBusemann G o ω v / 2)))
        ((genHitPlusTilde qPlus qMinus γ * genHitMinusTilde qPlus qMinus γ) ^
          (-((treeBusemann G o ω v + 1) / 2)) * genHitMinusTilde qPlus qMinus γ) := by rfl

@[simp]
theorem genPoissonKernel_at_root (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V) (o : V)
    (γ : ℂ) (ω : TreeBoundary G) : genPoissonKernel qPlus qMinus G o γ o ω = 1 := by
  simp [genPoissonKernel_def, treeBusemann_self]

@[simp]
theorem altGenPoissonKernel_at_root (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V) (o : V)
    (γ : ℂ) (ω : TreeBoundary G) : altGenPoissonKernel qPlus qMinus G o γ o ω = 1 := by
  simp [altGenPoissonKernel_def, treeBusemann_self]

private lemma even_treeBusemann_iff {V : Type*} {G : SimpleGraph V}
    (o v : V) (ω : TreeBoundary G) : Even (treeBusemann G o ω v) ↔ Even (G.dist o v) := by
  rw [treeBusemann_def]; simp only [Int.even_iff, Nat.even_iff]; omega

private lemma besselPoissonKernel_eq_div_pathKernel {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {o v : V} {fp fm : ℂ} (hfp : fp ≠ 0) (hfm : fm ≠ 0)
    (ω : TreeBoundary G) {m : ℕ} (hm_le : rayConfluence G o ω v ≤ m) (hm_ev : Even m) :
    besselPoissonKernel fp fm G o v ω =
      pathKernel G o fp fm v (rayFrom G o ω m) / pathKernel G o fp fm o (rayFrom G o ω m) := by
  obtain ⟨k, rfl⟩ := hm_ev
  have hprod_ne : fp * fm ≠ 0 := mul_ne_zero hfp hfm
  have hbus := treeBusemann_eq_dist_sub hG o ω v hm_le
  have hconf_dist : G.dist o (rayFrom G o ω (k + k)) = 2 * k := by rw [dist_rayFrom hG]; omega
  have hden : pathKernel G o fp fm o (rayFrom G o ω (k + k)) = (fp * fm) ^ k := by
    dsimp [pathKernel]
    rw [ite_eq_left (by simp), ite_eq_left (by simp), hconf_dist,
      show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega, ← mul_pow]
  rw [hden]
  dsimp [besselPoissonKernel, pathKernel]
  rcases Nat.even_or_odd (G.dist o v) with hv | hv
  · obtain ⟨t, ht⟩ := even_iff_exists_two_mul.mp ((even_treeBusemann_iff o v ω).mpr hv)
    have hd_sub : G.dist v (rayFrom G o ω (k + k)) = 2 * (k - t).toNat := by omega
    rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left hv, ht, hd_sub,
      show (2 * t) / 2 = t by omega, show (2 * (k - t).toNat + 1) / 2 = (k - t).toNat by omega,
      show 2 * (k - t).toNat / 2 = (k - t).toNat by omega, ← mul_pow,
      ← zpow_natCast (fp * fm) (k - t).toNat, ← zpow_natCast (fp * fm) k, ← zpow_sub₀ hprod_ne]
    congr 1; omega
  · have hne_ev : ¬ Even (G.dist o v) := Nat.not_even_iff_odd.mpr hv
    obtain ⟨t, ht⟩ := odd_iff_exists_bit1.mp
      (Int.not_even_iff_odd.mp (mt (even_treeBusemann_iff o v ω).mp hne_ev))
    have hd_sub : G.dist v (rayFrom G o ω (k + k)) = 2 * (k - t - 1).toNat + 1 := by omega
    rw [ite_eq_right hne_ev, ite_eq_right hne_ev, ite_eq_right hne_ev, ht, hd_sub,
      show (2 * t + 1 + 1) / 2 = t + 1 by omega,
      show (2 * (k - t - 1).toNat + 1 + 1) / 2 = (k - t - 1).toNat + 1 by omega,
      show (2 * (k - t - 1).toNat + 1) / 2 = (k - t - 1).toNat by omega, pow_succ fm,
      show fm ^ (k - t - 1).toNat * fm * fp ^ (k - t - 1).toNat =
        (fp * fm) ^ (k - t - 1).toNat * fm by ring,
      mul_div_right_comm, ← zpow_natCast (fp * fm) (k - t - 1).toNat,
      ← zpow_natCast (fp * fm) k, ← zpow_sub₀ hprod_ne]
    congr 2; omega

/-- Quotient representation `K(v, o, ω | γ) = F(v, j | γ) / F(o, j | γ)` for `j = rayFrom o ω m`
with `rayConfluence G o ω v ≤ m` and `Even m` (`eq:generalized_Poisson_kernel`). -/
theorem genPoissonKernel_eq_div_pathHittingKernel {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus)
    (hm : 1 ≤ qMinus) {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o v : V)
    {γ : ℂ} (hγ : γ ≠ 0) (ω : TreeBoundary G) {m : ℕ} (hm_le : rayConfluence G o ω v ≤ m)
    (hm_ev : Even m) :
    genPoissonKernel qPlus qMinus G o γ v ω =
      pathHittingKernel qPlus qMinus G o γ v (rayFrom G o ω m) /
        pathHittingKernel qPlus qMinus G o γ o (rayFrom G o ω m) :=
  besselPoissonKernel_eq_div_pathKernel hG (genHitPlus_ne_zero hm hγ) (genHitMinus_ne_zero hp hγ)
    ω hm_le hm_ev

private lemma genHitPlusTilde_ne_zero {qPlus qMinus : ℕ} (hm : 1 ≤ qMinus) {γ : ℂ} (hγ : γ ≠ 0) :
    genHitPlusTilde qPlus qMinus γ ≠ 0 := fun h0 ↦ by
  have hp := genHitPlus_mul_tilde (qPlus := qPlus) hm hγ
  rw [h0, mul_zero] at hp
  exact div_ne_zero (natSucc_cast_ne_zero qMinus)
    (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (natSucc_cast_ne_zero qPlus)) hp.symm

private lemma genHitMinusTilde_ne_zero {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) {γ : ℂ} (hγ : γ ≠ 0) :
    genHitMinusTilde qPlus qMinus γ ≠ 0 := fun h0 ↦ by
  have hm := genHitMinus_mul_tilde (qMinus := qMinus) hp hγ
  rw [h0, mul_zero] at hm
  exact div_ne_zero (natSucc_cast_ne_zero qPlus)
    (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (natSucc_cast_ne_zero qMinus)) hm.symm

/-- Quotient representation `K̃(v, o, ω | γ) = F̃(v, j | γ) / F̃(o, j | γ)` for `j = rayFrom o ω m`
with `rayConfluence G o ω v ≤ m` and `Even m`. -/
theorem altGenPoissonKernel_eq_div_altPathHittingKernel {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus)
    (hm : 1 ≤ qMinus) {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o v : V)
    {γ : ℂ} (hγ : γ ≠ 0) (ω : TreeBoundary G) {m : ℕ} (hm_le : rayConfluence G o ω v ≤ m)
    (hm_ev : Even m) :
    altGenPoissonKernel qPlus qMinus G o γ v ω =
      altPathHittingKernel qPlus qMinus G o γ v (rayFrom G o ω m) /
        altPathHittingKernel qPlus qMinus G o γ o (rayFrom G o ω m) :=
  besselPoissonKernel_eq_div_pathKernel hG (genHitPlusTilde_ne_zero hm hγ)
    (genHitMinusTilde_ne_zero hp hγ) ω hm_le hm_ev

/-- Repaired reciprocal identity (`eq:generalized_Poisson_kernel,non-extremal`):
`K̃ = 𝔮^h * K⁻¹` for even `|v|`, and `K̃ = 𝔮^h * K⁻¹ * c(q_+, q_-)` for odd `|v|`. -/
theorem altGenPoissonKernel_eq_genPoissonKernel_inv {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus)
    (hm : 1 ≤ qMinus) {V : Type*} (G : SimpleGraph V) (o : V) {γ : ℂ}
    (hγ : γ ≠ 0) (v : V) (ω : TreeBoundary G) :
    altGenPoissonKernel qPlus qMinus G o γ v ω =
      (qmean qPlus qMinus : ℂ) ^ treeBusemann G o ω v *
        (genPoissonKernel qPlus qMinus G o γ v ω)⁻¹ *
        (if Even (G.dist o v) then 1 else (dissymmetrizationFactor qPlus qMinus : ℂ)) := by
  have hp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (qMinus : ℂ) + 1 ≠ 0 := natSucc_cast_ne_zero qMinus
  have hqm0 : (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qmean_pos hp hm).ne'
  have hfm_ne := genHitMinus_ne_zero (qMinus := qMinus) hp hγ
  have hprod_rel := genHitProd_mul_tilde hp hm hγ
  have hqmsq_z : ∀ s : ℤ,
      ((qmean qPlus qMinus : ℂ) ^ 2) ^ s = (qmean qPlus qMinus : ℂ) ^ (2 * s) :=
    fun s ↦ by rw [← zpow_natCast (qmean qPlus qMinus : ℂ) 2, ← zpow_mul]; rfl
  rw [altGenPoissonKernel_def, genPoissonKernel_def]
  change @ite _ (Even (G.dist o v)) (Classical.propDecidable _) _ _ = _
  by_cases hv : Even (G.dist o v)
  · obtain ⟨t, ht⟩ := even_iff_exists_two_mul.mp ((even_treeBusemann_iff o v ω).mpr hv)
    rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left hv, hprod_rel, mul_one, ht,
      show (2 * t) / 2 = t by omega, inv_zpow, zpow_neg, inv_inv, mul_zpow, hqmsq_z,
      zpow_neg, inv_inv]
  · obtain ⟨t, ht⟩ := odd_iff_exists_bit1.mp
      (Int.not_even_iff_odd.mp (mt (even_treeBusemann_iff o v ω).mp hv))
    have hftM : genHitMinusTilde qPlus qMinus γ =
        (qmean qPlus qMinus : ℂ)⁻¹ * (genHitMinus qPlus qMinus γ)⁻¹ *
          (dissymmetrizationFactor qPlus qMinus : ℂ) := by
      have h2 := genHitMinus_mul_tilde (qMinus := qMinus) hp hγ
      rw [dissymmetrizationFactor_eq_qmean_mul hp hm]
      field_simp [hqm0, hfm_ne, hp0, hm1] at h2 ⊢; linear_combination h2
    rw [ite_eq_right hv, ite_eq_right hv, ite_eq_right hv, hprod_rel, hftM, ht,
      show (2 * t + 1 + 1) / 2 = t + 1 by omega, inv_zpow, zpow_neg, inv_inv, mul_zpow, hqmsq_z,
      mul_inv, show (qmean qPlus qMinus : ℂ) ^ (2 * (t + 1)) =
        (qmean qPlus qMinus : ℂ) ^ (2 * t + 1) * (qmean qPlus qMinus : ℂ) by
        rw [show (2 * (t + 1) : ℤ) = (2 * t + 1) + 1 by ring, zpow_add₀ hqm0, zpow_one]]
    field_simp [hqm0]
    rw [zpow_neg, div_inv_eq_mul, mul_comm]

/-- Specialization `K(v, o, ω | 1) = K(v, o, ω)` for all `1 ≤ qPlus, 1 ≤ qMinus`. -/
theorem genPoissonKernel_one {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus)
    {V : Type*} (G : SimpleGraph V) (o v : V) (ω : TreeBoundary G) :
    genPoissonKernel qPlus qMinus G o 1 v ω =
      (semiHomogeneousPoissonKernel qPlus qMinus G o v ω : ℂ) := by
  have hp0 : (0 : ℝ) < qPlus := Nat.cast_pos.mpr hp
  have hq_pos := qmean_pos hp hm
  have hqm0 : (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hprod : genHitPlus qPlus qMinus 1 * genHitMinus qPlus qMinus 1 =
      ((qmean qPlus qMinus : ℂ) ^ 2)⁻¹ := by
    rw [genHitPlus_one_of_pos hp hm, genHitMinus_one_of_pos hp hm,
      show (qmean qPlus qMinus : ℂ) ^ 2 = (qPlus : ℂ) * qMinus by
        exact_mod_cast qmean_sq qPlus qMinus]
    field_simp [(Nat.cast_pos.mpr hp).ne', (Nat.cast_pos.mpr hm).ne',
      natSucc_cast_ne_zero qPlus, natSucc_cast_ne_zero qMinus]
  have hfm_c : genHitMinus qPlus qMinus 1 =
      (dissymmetrizationFactor qPlus qMinus : ℂ) * (qmean qPlus qMinus : ℂ)⁻¹ := by
    rw [genHitMinus_one_of_pos hp hm, dissymmetrizationFactor_eq_qmean_mul hp hm]
    field_simp [hqm0, Complex.ofReal_ne_zero.mpr hp0.ne', natSucc_cast_ne_zero qMinus]
  have hpow_c : ((qmean qPlus qMinus ^ (treeBusemann G o ω v : ℝ) : ℝ) : ℂ) =
      (qmean qPlus qMinus : ℂ) ^ treeBusemann G o ω v := by
    rw [Real.rpow_intCast (qmean qPlus qMinus), Complex.ofReal_zpow]
  rw [genPoissonKernel_def, semiHomogeneousPoissonKernel_eq_qmean_rpow hp hm]
  by_cases hv : Even (G.dist o v)
  · obtain ⟨t, ht⟩ := even_iff_exists_two_mul.mp ((even_treeBusemann_iff o v ω).mpr hv)
    rw [ite_eq_left hv, ite_eq_left hv, one_mul, hpow_c, hprod, ht,
      show (2 * t) / 2 = t by omega, inv_zpow, zpow_neg, inv_inv,
      ← zpow_natCast (qmean qPlus qMinus : ℂ) 2, ← zpow_mul,
      show ((2 : ℕ) : ℤ) * t = 2 * t by ring]
  · obtain ⟨t, ht⟩ := odd_iff_exists_bit1.mp
      (Int.not_even_iff_odd.mp (mt (even_treeBusemann_iff o v ω).mp hv))
    rw [ite_eq_right hv, ite_eq_right hv, Complex.ofReal_mul, hpow_c, hprod, hfm_c, ht,
      show (2 * t + 1 + 1) / 2 = t + 1 by omega, inv_zpow, zpow_neg, inv_inv,
      ← zpow_natCast (qmean qPlus qMinus : ℂ) 2, ← zpow_mul,
      show ((2 : ℕ) : ℤ) * (t + 1) = (2 * t + 1) + 1 by ring, zpow_add₀ hqm0, zpow_one]
    field_simp [hqm0]

/-- Specialization `K̃(v, o, ω | 1) = 1` for all `1 ≤ qPlus, 1 ≤ qMinus`. -/
@[simp]
theorem altGenPoissonKernel_one {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus)
    {V : Type*} (G : SimpleGraph V) (o v : V) (ω : TreeBoundary G) :
    altGenPoissonKernel qPlus qMinus G o 1 v ω = 1 := by
  have hq_pos := qmean_pos hp hm
  have hpow_c : ((qmean qPlus qMinus ^ (treeBusemann G o ω v : ℝ) : ℝ) : ℂ) =
      (qmean qPlus qMinus : ℂ) ^ treeBusemann G o ω v := by
    rw [Real.rpow_intCast (qmean qPlus qMinus), Complex.ofReal_zpow]
  have hqp0 : (qmean qPlus qMinus : ℂ) ^ treeBusemann G o ω v ≠ 0 :=
    zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq_pos.ne')
  rw [altGenPoissonKernel_eq_genPoissonKernel_inv hp hm G o one_ne_zero v ω,
    genPoissonKernel_one hp hm G o v ω, semiHomogeneousPoissonKernel_eq_qmean_rpow hp hm]
  by_cases hv : Even (G.dist o v)
  · rw [ite_eq_left hv, ite_eq_left hv, one_mul, hpow_c, mul_one, mul_inv_cancel₀ hqp0]
  · have hc0 : (dissymmetrizationFactor qPlus qMinus : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (dissymmetrizationFactor_pos hp hm).ne'
    rw [ite_eq_right hv, ite_eq_right hv, Complex.ofReal_mul, hpow_c, mul_inv]
    field_simp [hqp0, hc0]

/-- Repaired `γ → 0` limit at even vertices:
`K(v, o, ω | γ) → (-max q_+ q_-)^{h/2}` (`coro:generalized_semi-homogeneous_Poisson_kernel`). -/
theorem tendsto_genPoissonKernel_zero_even {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus)
    {V : Type*} (G : SimpleGraph V) {o v : V} (hv : Even (G.dist o v)) (ω : TreeBoundary G) :
    Tendsto (fun γ : ℂ ↦ genPoissonKernel qPlus qMinus G o γ v ω) (𝓝[≠] 0)
      (𝓝 ((-((max qPlus qMinus : ℕ) : ℂ)) ^ (treeBusemann G o ω v / 2))) := by
  have hm_ne : (-((max qPlus qMinus : ℕ) : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hlim : Tendsto (fun γ : ℂ ↦ genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ)
      (𝓝[≠] 0) (𝓝 (-((max qPlus qMinus : ℕ) : ℂ))⁻¹) := by
    simpa [neg_div, one_div] using tendsto_genHitPlus_mul_genHitMinus_zero hp hm
  have hcont := (continuousAt_zpow₀ ((-((max qPlus qMinus : ℕ) : ℂ))⁻¹)
    (-(treeBusemann G o ω v / 2)) (Or.inl (inv_ne_zero hm_ne))).tendsto
  have heq : (fun γ : ℂ ↦ genPoissonKernel qPlus qMinus G o γ v ω) = fun γ ↦
      (genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) ^
        (-(treeBusemann G o ω v / 2)) := by
    ext γ; rw [genPoissonKernel_def, ite_eq_left hv]
  rw [heq, show (-((max qPlus qMinus : ℕ) : ℂ)) ^ (treeBusemann G o ω v / 2) =
      ((-((max qPlus qMinus : ℕ) : ℂ))⁻¹) ^ (-(treeBusemann G o ω v / 2)) by
    rw [inv_zpow, zpow_neg, inv_inv]]
  exact hcont.comp hlim

/-- Repaired `γ → 0` limit at odd vertices for `q_+ < q_-`: `K(v, o, ω | γ) → 0`. -/
theorem tendsto_genPoissonKernel_zero_odd_of_lt {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus)
    (hlt : qPlus < qMinus) {V : Type*} (G : SimpleGraph V) {o v : V} (hv : Odd (G.dist o v))
    (ω : TreeBoundary G) :
    Tendsto (fun γ : ℂ ↦ genPoissonKernel qPlus qMinus G o γ v ω) (𝓝[≠] 0) (𝓝 0) := by
  have hm : 1 ≤ qMinus := by omega
  have hm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod : Tendsto (fun γ : ℂ ↦ genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ)
      (𝓝[≠] 0) (𝓝 (-1 / (qMinus : ℂ))) := by
    simpa [max_eq_right hlt.le] using tendsto_genHitPlus_mul_genHitMinus_zero hp hm
  have hpref : Tendsto (fun γ : ℂ ↦
      (genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) ^
        (-((treeBusemann G o ω v + 1) / 2))) (𝓝[≠] 0)
      (𝓝 ((-1 / (qMinus : ℂ)) ^ (-((treeBusemann G o ω v + 1) / 2)))) :=
    (continuousAt_zpow₀ (-1 / (qMinus : ℂ)) (-((treeBusemann G o ω v + 1) / 2))
      (Or.inl (div_ne_zero (by norm_num) hm0))).tendsto.comp hprod
  have hL_ne : (((qMinus : ℂ) - qPlus) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1))) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (fun h ↦ by have : qMinus = qPlus := Nat.cast_injective h; omega))
      (mul_ne_zero hm0 (natSucc_cast_ne_zero qPlus))
  have hgp_lim : Tendsto (fun γ : ℂ ↦ γ * genHitPlus qPlus qMinus γ) (𝓝[≠] 0)
      (𝓝 (((qMinus : ℂ) - qPlus) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1)))) := by
    have hev : (fun γ : ℂ ↦ γ * genHitPlus qPlus qMinus γ) =ᶠ[𝓝[≠] 0] fun γ ↦
        (1 + (qPlus : ℂ) * (genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ)) /
          ((qPlus : ℂ) + 1) := by
      filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ ≠ 0)
      rw [genHitPlus_quadratic_eq hp hm hγ, mul_assoc]
    refine Tendsto.congr' hev.symm ?_
    rw [show (((qMinus : ℂ) - qPlus) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1))) =
        (1 + (qPlus : ℂ) * (-1 / (qMinus : ℂ))) / ((qPlus : ℂ) + 1) by
      field_simp [hm0, natSucc_cast_ne_zero qPlus]; ring]
    exact (((tendsto_const_nhds.mul hprod).const_add 1).div_const _)
  have hfm_lim : Tendsto (fun γ : ℂ ↦ genHitMinus qPlus qMinus γ) (𝓝[≠] 0) (𝓝 0) := by
    have hev : (fun γ : ℂ ↦ genHitMinus qPlus qMinus γ) =ᶠ[𝓝[≠] 0] fun γ ↦
        (genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) * γ /
          (γ * genHitPlus qPlus qMinus γ) := by
      filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ ≠ 0)
      have hfp0 : genHitPlus qPlus qMinus γ ≠ 0 := genHitPlus_ne_zero hm hγ
      field_simp [hγ, hfp0]
    refine Tendsto.congr' hev.symm ?_
    simpa [Pi.div_def] using
      (hprod.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).div hgp_lim hL_ne
  have heq : (fun γ : ℂ ↦ genPoissonKernel qPlus qMinus G o γ v ω) = fun γ ↦
      (genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) ^
        (-((treeBusemann G o ω v + 1) / 2)) * genHitMinus qPlus qMinus γ := by
    ext γ; rw [genPoissonKernel_def, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
  rw [heq]; simpa using hpref.mul hfm_lim

/-- Repaired `γ → 0` limit at odd vertices for `q_- < q_+`: `‖K(v, o, ω | γ)‖ → ∞`. -/
theorem tendsto_norm_genPoissonKernel_zero_odd_of_gt {qPlus qMinus : ℕ} (hm : 1 ≤ qMinus)
    (hgt : qMinus < qPlus) {V : Type*} (G : SimpleGraph V) {o v : V} (hv : Odd (G.dist o v))
    (ω : TreeBoundary G) :
    Tendsto (fun γ : ℂ ↦ ‖genPoissonKernel qPlus qMinus G o γ v ω‖) (𝓝[≠] 0) atTop := by
  have hp : 1 ≤ qPlus := by omega
  have hp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod : Tendsto (fun γ : ℂ ↦ genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ)
      (𝓝[≠] 0) (𝓝 (-1 / (qPlus : ℂ))) := by
    simpa [max_eq_left hgt.le] using tendsto_genHitPlus_mul_genHitMinus_zero hp hm
  have hpref_ne : (-1 / (qPlus : ℂ)) ^ (-((treeBusemann G o ω v + 1) / 2)) ≠ 0 :=
    zpow_ne_zero _ (div_ne_zero (by norm_num) hp0)
  have hpref_norm : Tendsto (fun γ : ℂ ↦
      ‖(genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) ^
        (-((treeBusemann G o ω v + 1) / 2))‖) (𝓝[≠] 0)
      (𝓝 ‖(-1 / (qPlus : ℂ)) ^ (-((treeBusemann G o ω v + 1) / 2))‖) :=
    ((continuousAt_zpow₀ (-1 / (qPlus : ℂ)) (-((treeBusemann G o ω v + 1) / 2))
      (Or.inl (div_ne_zero (by norm_num) hp0))).tendsto.comp hprod).norm
  have hL_ne : (((qPlus : ℂ) - qMinus) / ((qPlus : ℂ) * ((qMinus : ℂ) + 1))) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (fun h ↦ by have : qPlus = qMinus := Nat.cast_injective h; omega))
      (mul_ne_zero hp0 (natSucc_cast_ne_zero qMinus))
  have hgm_lim : Tendsto (fun γ : ℂ ↦ ‖γ * genHitMinus qPlus qMinus γ‖) (𝓝[≠] 0)
      (𝓝 ‖((qPlus : ℂ) - qMinus) / ((qPlus : ℂ) * ((qMinus : ℂ) + 1))‖) := by
    have hev : (fun γ : ℂ ↦ γ * genHitMinus qPlus qMinus γ) =ᶠ[𝓝[≠] 0] fun γ ↦
        (1 + (qMinus : ℂ) * (genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ)) /
          ((qMinus : ℂ) + 1) := by
      filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ ≠ 0)
      rw [genHitMinus_quadratic_eq hp hm hγ, mul_assoc]
    refine (Tendsto.congr' hev.symm ?_).norm
    rw [show (((qPlus : ℂ) - qMinus) / ((qPlus : ℂ) * ((qMinus : ℂ) + 1))) =
        (1 + (qMinus : ℂ) * (-1 / (qPlus : ℂ))) / ((qMinus : ℂ) + 1) by
      field_simp [hp0, natSucc_cast_ne_zero qMinus]; ring]
    exact (((tendsto_const_nhds.mul hprod).const_add 1).div_const _)
  have hinv_norm : Tendsto (fun γ : ℂ ↦ ‖γ‖⁻¹) (𝓝[≠] 0) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa [norm_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 (0 : ℂ)) (𝓝 0))).norm
    · filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ ≠ 0); exact norm_pos_iff.mpr hγ
  have hnorm_fm : Tendsto (fun γ : ℂ ↦ ‖genHitMinus qPlus qMinus γ‖) (𝓝[≠] 0) atTop := by
    have hev : (fun γ : ℂ ↦ ‖genHitMinus qPlus qMinus γ‖) =ᶠ[𝓝[≠] 0] fun γ ↦
        ‖γ * genHitMinus qPlus qMinus γ‖ * ‖γ‖⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ ≠ 0)
      rw [norm_mul, mul_comm ‖γ‖, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hγ), mul_one]
    exact Tendsto.congr' hev.symm (hgm_lim.pos_mul_atTop (norm_pos_iff.mpr hL_ne) hinv_norm)
  have heq : (fun γ : ℂ ↦ ‖genPoissonKernel qPlus qMinus G o γ v ω‖) = fun γ ↦
      ‖(genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) ^
        (-((treeBusemann G o ω v + 1) / 2))‖ * ‖genHitMinus qPlus qMinus γ‖ := by
    ext γ; rw [genPoissonKernel_def, ite_eq_right (Nat.not_even_iff_odd.mpr hv), norm_mul]
  rw [heq]; exact hpref_norm.pos_mul_atTop (norm_pos_iff.mpr hpref_ne) hnorm_fm

private lemma genHitPlusTilde_quadratic_eq {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) :
    γ * genHitPlusTilde qPlus qMinus γ =
      (1 + (qPlus : ℂ) * genHitPlusTilde qPlus qMinus γ * genHitMinusTilde qPlus qMinus γ) /
        ((qPlus : ℂ) + 1) := by
  have hp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfp := genHitPlus_ne_zero (qPlus := qPlus) hm hγ
  have hfm := genHitMinus_ne_zero (qMinus := qMinus) hp hγ
  have h1 := genHitPlus_mul_tilde (qPlus := qPlus) hm hγ
  have hqm := genHitMinus_quadratic_eq hp hm hγ
  have hpt : genHitPlusTilde qPlus qMinus γ * genHitMinusTilde qPlus qMinus γ =
      ((qPlus : ℂ) * qMinus * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ)⁻¹ := by
    rw [genHitProd_mul_tilde hp hm hγ,
      show (qmean qPlus qMinus : ℂ) ^ 2 = (qPlus : ℂ) * qMinus by
        exact_mod_cast qmean_sq qPlus qMinus]
    ring_nf
  have hm_ne : (qMinus : ℂ) * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm0 hfp) hfm
  rw [eq_div_iff (natSucc_cast_ne_zero qPlus)]
  apply mul_right_cancel₀ hm_ne
  calc γ * genHitPlusTilde qPlus qMinus γ * ((qPlus : ℂ) + 1) *
        ((qMinus : ℂ) * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ)
      = γ * genHitMinus qPlus qMinus γ *
          ((qMinus : ℂ) * ((qPlus : ℂ) + 1) *
            (genHitPlus qPlus qMinus γ * genHitPlusTilde qPlus qMinus γ)) := by ring
    _ = ((qMinus : ℂ) + 1) * γ * genHitMinus qPlus qMinus γ := by
        rw [h1]; field_simp [hm0, natSucc_cast_ne_zero qPlus]
    _ = 1 + (qMinus : ℂ) * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ := by
        rw [mul_assoc, hqm]; field_simp [natSucc_cast_ne_zero qMinus]
    _ = (1 + (qPlus : ℂ) * genHitPlusTilde qPlus qMinus γ * genHitMinusTilde qPlus qMinus γ) *
          ((qMinus : ℂ) * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) := by
        rw [mul_assoc (qPlus : ℂ), hpt]
        field_simp [hp0, hm0, hfp, hfm]; ring

private lemma genHitMinusTilde_quadratic_eq {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) :
    γ * genHitMinusTilde qPlus qMinus γ =
      (1 + (qMinus : ℂ) * genHitPlusTilde qPlus qMinus γ * genHitMinusTilde qPlus qMinus γ) /
        ((qMinus : ℂ) + 1) := by
  have hp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfp := genHitPlus_ne_zero (qPlus := qPlus) hm hγ
  have hfm := genHitMinus_ne_zero (qMinus := qMinus) hp hγ
  have h2 := genHitMinus_mul_tilde (qMinus := qMinus) hp hγ
  have hqp := genHitPlus_quadratic_eq hp hm hγ
  have hpt : genHitPlusTilde qPlus qMinus γ * genHitMinusTilde qPlus qMinus γ =
      ((qPlus : ℂ) * qMinus * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ)⁻¹ := by
    rw [genHitProd_mul_tilde hp hm hγ, show (qmean qPlus qMinus : ℂ) ^ 2 = (qPlus : ℂ) * qMinus by
      exact_mod_cast qmean_sq qPlus qMinus]; ring_nf
  have hp_ne : (qPlus : ℂ) * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp0 hfp) hfm
  rw [eq_div_iff (natSucc_cast_ne_zero qMinus)]
  apply mul_right_cancel₀ hp_ne
  calc γ * genHitMinusTilde qPlus qMinus γ * ((qMinus : ℂ) + 1) *
        ((qPlus : ℂ) * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ)
      = γ * genHitPlus qPlus qMinus γ *
          ((qPlus : ℂ) * ((qMinus : ℂ) + 1) *
            (genHitMinus qPlus qMinus γ * genHitMinusTilde qPlus qMinus γ)) := by ring
    _ = ((qPlus : ℂ) + 1) * γ * genHitPlus qPlus qMinus γ := by
        rw [h2]; field_simp [hp0, natSucc_cast_ne_zero qMinus]
    _ = 1 + (qPlus : ℂ) * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ := by
        rw [mul_assoc, hqp]; field_simp [natSucc_cast_ne_zero qPlus]
    _ = (1 + (qMinus : ℂ) * genHitPlusTilde qPlus qMinus γ * genHitMinusTilde qPlus qMinus γ) *
          ((qPlus : ℂ) * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) := by
        rw [mul_assoc (qMinus : ℂ), hpt]
        field_simp [hp0, hm0, hfp, hfm]; ring

private lemma besselPoissonKernel_isEigenfunction {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    {fp fm γ : ℂ} (hfp : fp ≠ 0) (hfm : fm ≠ 0)
    (hqp : γ * fp = (1 + (qPlus : ℂ) * fp * fm) / ((qPlus : ℂ) + 1))
    (hqm : γ * fm = (1 + (qMinus : ℂ) * fp * fm) / ((qMinus : ℂ) + 1))
    (v : V) (ω : TreeBoundary G) :
    laplacianAvg G (fun u ↦ besselPoissonKernel fp fm G o u ω) v =
      γ * besselPoissonKernel fp fm G o v ω := by
  classical
  have hprod_ne : fp * fm ≠ 0 := mul_ne_zero hfp hfm
  obtain ⟨hsplit, hbus₀, hadj₀, hother, hcard⟩ :=
    laplacianAvg_busemann_split h (fun u ↦ besselPoissonKernel fp fm G o u ω) v ω
  have hratio : ∀ u : V, G.Adj v u →
      besselPoissonKernel fp fm G o u ω =
        (if Even (G.dist o v) then
          (if treeBusemann G o ω u = treeBusemann G o ω v + 1 then fp⁻¹ else fm)
         else (if treeBusemann G o ω u = treeBusemann G o ω v + 1 then fm⁻¹ else fp)) *
        besselPoissonKernel fp fm G o v ω := fun u hadj ↦ by
    have hpar := adj_even_dist_iff h.isTree o hadj
    dsimp [besselPoissonKernel]
    rcases Nat.even_or_odd (G.dist o v) with hv | hv
    · have hu_ne : ¬ Even (G.dist o u) := mt hpar.mp (not_not.mpr hv)
      obtain ⟨t, ht⟩ := even_iff_exists_two_mul.mp ((even_treeBusemann_iff o v ω).mpr hv)
      rw [ite_eq_left hv, ite_eq_left hv, ite_eq_right hu_ne]
      rcases treeBusemann_adj_eq h.isTree o ω hadj with ⟨_, h1⟩ | ⟨_, h2⟩
      · rw [ite_eq_left h1, h1, ht, show (2 * t) / 2 = t by omega,
          show (2 * t + 1 + 1) / 2 = t + 1 by omega, show -(t + 1) = -t - 1 by ring,
          zpow_sub₀ hprod_ne, zpow_one]; field_simp [hfp, hfm]
      · rw [ite_eq_right (by omega), show treeBusemann G o ω u = treeBusemann G o ω v - 1 by omega,
          ht, show (2 * t - 1 + 1) / 2 = t by omega, show (2 * t) / 2 = t by omega]; ring
    · have hv_ne : ¬ Even (G.dist o v) := Nat.not_even_iff_odd.mpr hv
      have hu_ev : Even (G.dist o u) := hpar.mpr hv_ne
      obtain ⟨t, ht⟩ := odd_iff_exists_bit1.mp
        (Int.not_even_iff_odd.mp (mt (even_treeBusemann_iff o v ω).mp hv_ne))
      rw [ite_eq_right hv_ne, ite_eq_right hv_ne, ite_eq_left hu_ev]
      rcases treeBusemann_adj_eq h.isTree o ω hadj with ⟨_, h1⟩ | ⟨_, h2⟩
      · rw [ite_eq_left h1, h1, ht, show (2 * t + 1 + 1) / 2 = t + 1 by omega]
        field_simp [hfm]
      · rw [ite_eq_right (by omega), show treeBusemann G o ω u = treeBusemann G o ω v - 1 by omega,
          ht, show (2 * t + 1 - 1) / 2 = t by omega, show (2 * t + 1 + 1) / 2 = t + 1 by omega,
          show -t = -(t + 1) + 1 by ring, zpow_add₀ hprod_ne, zpow_one]; ring
  rw [hsplit]
  rcases Nat.even_or_odd (G.dist o v) with hv | hv
  · have hr₀ := hratio (rayFrom G v ω 1) hadj₀
    rw [ite_eq_left hv, ite_eq_left hbus₀] at hr₀
    have hsum : ∀ w ∈ (G.neighborFinset v).erase (rayFrom G v ω 1),
        besselPoissonKernel fp fm G o w ω = fm * besselPoissonKernel fp fm G o v ω := fun w hw ↦ by
      obtain ⟨hadj, hb⟩ := hother w hw
      have hr := hratio w hadj
      rwa [ite_eq_left hv, ite_eq_right (by omega)] at hr
    rw [hr₀, Finset.sum_congr rfl hsum, Finset.sum_const, hcard, nsmul_eq_mul, h.degAt_of_even hv]
    push_cast
    rw [show ((qPlus : ℂ) + 1)⁻¹ * (fp⁻¹ * besselPoissonKernel fp fm G o v ω +
        (qPlus : ℂ) * (fm * besselPoissonKernel fp fm G o v ω)) =
        ((1 + (qPlus : ℂ) * fp * fm) / ((qPlus : ℂ) + 1) / fp) *
          besselPoissonKernel fp fm G o v ω by field_simp [hfp, natSucc_cast_ne_zero qPlus],
      ← hqp, mul_div_cancel_right₀ _ hfp]
  · have hv_ne : ¬ Even (G.dist o v) := Nat.not_even_iff_odd.mpr hv
    have hr₀ := hratio (rayFrom G v ω 1) hadj₀
    rw [ite_eq_right hv_ne, ite_eq_left hbus₀] at hr₀
    have hsum : ∀ w ∈ (G.neighborFinset v).erase (rayFrom G v ω 1),
        besselPoissonKernel fp fm G o w ω = fp * besselPoissonKernel fp fm G o v ω := fun w hw ↦ by
      obtain ⟨hadj, hb⟩ := hother w hw
      have hr := hratio w hadj
      rwa [ite_eq_right hv_ne, ite_eq_right (by omega)] at hr
    rw [hr₀, Finset.sum_congr rfl hsum, Finset.sum_const, hcard, nsmul_eq_mul, h.degAt_of_odd hv]
    push_cast
    rw [show ((qMinus : ℂ) + 1)⁻¹ * (fm⁻¹ * besselPoissonKernel fp fm G o v ω +
        (qMinus : ℂ) * (fp * besselPoissonKernel fp fm G o v ω)) =
        ((1 + (qMinus : ℂ) * fp * fm) / ((qMinus : ℂ) + 1) / fm) *
          besselPoissonKernel fp fm G o v ω by field_simp [hfm, natSucc_cast_ne_zero qMinus],
      ← hqm, mul_div_cancel_right₀ _ hfm]

/-- For every `γ ≠ 0`, `v ↦ genPoissonKernel qPlus qMinus G o γ v ω` is a `γ`-eigenfunction of
`laplacianAvg G` (`cor:semihomogeneous_generalized_Poisson_kernel_is_eigenfunction`). -/
theorem isEigenfunction_genPoissonKernel {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) {γ : ℂ} (hγ : γ ≠ 0) (v : V) (ω : TreeBoundary G) :
    laplacianAvg G (fun u ↦ genPoissonKernel qPlus qMinus G o γ u ω) v =
      γ * genPoissonKernel qPlus qMinus G o γ v ω :=
  besselPoissonKernel_isEigenfunction h (genHitPlus_ne_zero hm hγ) (genHitMinus_ne_zero hp hγ)
    (genHitPlus_quadratic_eq hp hm hγ) (genHitMinus_quadratic_eq hp hm hγ) v ω

/-- For every `γ ≠ 0`, `v ↦ altGenPoissonKernel qPlus qMinus G o γ v ω` is a `γ`-eigenfunction of
`laplacianAvg G`. -/
theorem isEigenfunction_altGenPoissonKernel {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) {γ : ℂ} (hγ : γ ≠ 0) (v : V) (ω : TreeBoundary G) :
    laplacianAvg G (fun u ↦ altGenPoissonKernel qPlus qMinus G o γ u ω) v =
      γ * altGenPoissonKernel qPlus qMinus G o γ v ω :=
  besselPoissonKernel_isEigenfunction h (genHitPlusTilde_ne_zero hm hγ)
    (genHitMinusTilde_ne_zero hp hγ) (genHitPlusTilde_quadratic_eq hp hm hγ)
    (genHitMinusTilde_quadratic_eq hp hm hγ) v ω

private lemma integrable_besselPoissonKernel {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) (fp fm : ℂ) (μ : Measure (TreeBoundary G)) [IsFiniteMeasure μ] (v : V) :
    Integrable (fun ω ↦ besselPoissonKernel fp fm G o v ω) μ := by
  let g : ℤ → ℂ := fun k ↦ if Even (G.dist o v) then (fp * fm) ^ (-(k / 2))
    else (fp * fm) ^ (-((k + 1) / 2)) * fm
  have hm : Measurable (fun ω ↦ besselPoissonKernel fp fm G o v ω) := by
    have hcomp : (fun ω ↦ besselPoissonKernel fp fm G o v ω) =
        fun ω ↦ g (treeBusemann G o ω v) := by
      ext ω; simp only [besselPoissonKernel, g]; split_ifs <;> rfl
    rw [hcomp]
    exact (measurable_of_countable g).comp (measurable_treeBusemann hG o v)
  let s := Finset.Icc (-(G.dist o v : ℤ)) (G.dist o v : ℤ)
  have hsne : s.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  refine Integrable.of_bound hm.aestronglyMeasurable (s.sup' hsne fun k ↦ ‖g k‖)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hmem : treeBusemann G o ω v ∈ s := by
    have habs := abs_treeBusemann_le G o ω v
    rw [abs_le] at habs; exact Finset.mem_Icc.mpr habs
  have hval : besselPoissonKernel fp fm G o v ω = g (treeBusemann G o ω v) := by
    simp only [besselPoissonKernel, g]; split_ifs <;> rfl
  rw [hval]; exact Finset.le_sup' (fun k ↦ ‖g k‖) hmem

/-- Integrability of `ω ↦ genPoissonKernel qPlus qMinus G o γ v ω` against any finite measure. -/
theorem integrable_genPoissonKernel {qPlus qMinus : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (γ : ℂ) (μ : Measure (TreeBoundary G)) [IsFiniteMeasure μ]
    (v : V) : Integrable (fun ω ↦ genPoissonKernel qPlus qMinus G o γ v ω) μ :=
  integrable_besselPoissonKernel hG o _ _ μ v

/-- Integrability of `ω ↦ altGenPoissonKernel qPlus qMinus G o γ v ω` against any finite
measure. -/
theorem integrable_altGenPoissonKernel {qPlus qMinus : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (γ : ℂ) (μ : Measure (TreeBoundary G)) [IsFiniteMeasure μ]
    (v : V) : Integrable (fun ω ↦ altGenPoissonKernel qPlus qMinus G o γ v ω) μ :=
  integrable_besselPoissonKernel hG o _ _ μ v

private lemma isEigenfunction_integral_besselPoissonKernel {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (fp fm γ : ℂ) (μ : Measure (TreeBoundary G)) [IsFiniteMeasure μ]
    (heig : ∀ u ω, laplacianAvg G (fun x ↦ besselPoissonKernel fp fm G o x ω) u =
      γ * besselPoissonKernel fp fm G o u ω)
    (v : V) :
    laplacianAvg G (fun u ↦ ∫ ω, besselPoissonKernel fp fm G o u ω ∂μ) v =
      γ * ∫ ω, besselPoissonKernel fp fm G o v ω ∂μ := by
  rw [laplacianAvg_def, ← MeasureTheory.integral_finsetSum _ fun w _ ↦
      integrable_besselPoissonKernel h.isTree o fp fm μ w,
    ← integral_const_mul]
  have hpt : (fun ω ↦ (G.degree v : ℂ)⁻¹ * ∑ w ∈ G.neighborFinset v,
      besselPoissonKernel fp fm G o w ω) =
      fun ω ↦ γ * besselPoissonKernel fp fm G o v ω := by
    ext ω; rw [← laplacianAvg_def, heig v ω]
  rw [hpt, integral_const_mul]

/-- Every finite-measure boundary integral of `genPoissonKernel` is a `γ`-eigenfunction of
`laplacianAvg G`. -/
theorem isEigenfunction_integral_genPoissonKernel {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) {γ : ℂ} (hγ : γ ≠ 0)
    (μ : Measure (TreeBoundary G)) [IsFiniteMeasure μ] (v : V) :
    laplacianAvg G (fun u ↦ ∫ ω, genPoissonKernel qPlus qMinus G o γ u ω ∂μ) v =
      γ * ∫ ω, genPoissonKernel qPlus qMinus G o γ v ω ∂μ :=
  isEigenfunction_integral_besselPoissonKernel h _ _ γ μ
    (isEigenfunction_genPoissonKernel h hp hm hγ) v

/-- Every finite-measure boundary integral of `altGenPoissonKernel` is a `γ`-eigenfunction of
`laplacianAvg G`. -/
theorem isEigenfunction_integral_altGenPoissonKernel {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) {γ : ℂ} (hγ : γ ≠ 0)
    (μ : Measure (TreeBoundary G)) [IsFiniteMeasure μ] (v : V) :
    laplacianAvg G (fun u ↦ ∫ ω, altGenPoissonKernel qPlus qMinus G o γ u ω ∂μ) v =
      γ * ∫ ω, altGenPoissonKernel qPlus qMinus G o γ v ω ∂μ :=
  isEigenfunction_integral_besselPoissonKernel h _ _ γ μ
    (isEigenfunction_altGenPoissonKernel h hp hm hγ) v

private lemma isRadialAround_integral_besselPoissonKernel {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) (fp fm : ℂ) : IsRadialAround G o
      (fun v ↦ ∫ ω, besselPoissonKernel fp fm G o v ω ∂(semiHomogeneousMeasure G o)) := by
  rw [isRadialAround_iff]
  intro u v huv
  obtain ⟨ψ, hψ⟩ := h.exists_rootedAut_map_eq huv
  have hinv := semiHomogeneousMeasure_map_rootedAut h hp hm ψ
  have hmap : ∀ ω : TreeBoundary G,
      besselPoissonKernel fp fm G o v (TreeBoundary.measurableEquiv h.isTree ψ.1 ω) =
        besselPoissonKernel fp fm G o u ω := fun ω ↦ by
    have hbus : treeBusemann G o (TreeBoundary.map ψ.1 ω) v = treeBusemann G o ω u := by
      have hbm := treeBusemann_map h.isTree ψ.1 o ω u
      rw [ψ.2, hψ] at hbm; exact hbm
    have hpar : Even (G.dist o v) ↔ Even (G.dist o u) := by rw [huv]
    dsimp [besselPoissonKernel]; rw [hbus]
    by_cases hu : Even (G.dist o u)
    · rw [ite_eq_left (hpar.mpr hu), ite_eq_left hu]
    · rw [ite_eq_right (mt hpar.mp hu), ite_eq_right hu]
  symm
  calc ∫ ω, besselPoissonKernel fp fm G o v ω ∂(semiHomogeneousMeasure G o)
      = ∫ ω, besselPoissonKernel fp fm G o v ω
          ∂((semiHomogeneousMeasure G o).map (TreeBoundary.measurableEquiv h.isTree ψ.1)) := by
        rw [hinv]
    _ = ∫ ω, besselPoissonKernel fp fm G o v (TreeBoundary.measurableEquiv h.isTree ψ.1 ω)
          ∂(semiHomogeneousMeasure G o) := integral_map_equiv _ _
    _ = ∫ ω, besselPoissonKernel fp fm G o u ω ∂(semiHomogeneousMeasure G o) := by
        simp_rw [hmap]

/-- Spherical function representation `∫_Ω K(v, o, ω | γ) dν_o(ω) = φ(v, o | γ)` for all `γ ≠ 0`
(`cor:semihomogeneous_generalized_Poisson_kernel_is_eigenfunction`). -/
theorem integral_genPoissonKernel_eq_sphericalFunc {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) {γ : ℂ} (hγ : γ ≠ 0) (v : V) :
    ∫ ω, genPoissonKernel qPlus qMinus G o γ v ω ∂(semiHomogeneousMeasure G o) =
      sphericalFunc h γ v := by
  have hprob := isProbabilityMeasure_semiHomogeneousMeasure h hp hm
  have hrad := isRadialAround_integral_besselPoissonKernel h hp hm
    (genHitPlus qPlus qMinus γ) (genHitMinus qPlus qMinus γ)
  have heig := isEigenfunction_integral_genPoissonKernel h hp hm hγ (semiHomogeneousMeasure G o)
  have hroot : ∫ ω, genPoissonKernel qPlus qMinus G o γ o ω ∂(semiHomogeneousMeasure G o) = 1 := by
    simp
  exact congrFun (eq_sphericalFunc_of_isRadialAround h hp hm hrad heig hroot) v

/-- Alternative spherical function representation `∫_Ω K̃(v, o, ω | γ) dν_o(ω) = φ(v, o | γ)` for
all `γ ≠ 0`. -/
theorem integral_altGenPoissonKernel_eq_sphericalFunc {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) {γ : ℂ} (hγ : γ ≠ 0) (v : V) :
    ∫ ω, altGenPoissonKernel qPlus qMinus G o γ v ω ∂(semiHomogeneousMeasure G o) =
      sphericalFunc h γ v := by
  have hprob := isProbabilityMeasure_semiHomogeneousMeasure h hp hm
  have hrad := isRadialAround_integral_besselPoissonKernel h hp hm
    (genHitPlusTilde qPlus qMinus γ) (genHitMinusTilde qPlus qMinus γ)
  have heig := isEigenfunction_integral_altGenPoissonKernel h hp hm hγ (semiHomogeneousMeasure G o)
  have hroot :
      ∫ ω, altGenPoissonKernel qPlus qMinus G o γ o ω ∂(semiHomogeneousMeasure G o) = 1 := by
    simp
  exact congrFun (eq_sphericalFunc_of_isRadialAround h hp hm hrad heig hroot) v

private lemma poissonKernelPow_hom_eq_exp {q : ℕ} (hq : 1 < q) {V : Type*} (G : SimpleGraph V)
    (o : V) (z : ℂ) (v : V) (ω : TreeBoundary G) :
    poissonKernelPow q q G o z v ω =
      Complex.exp ((treeBusemann G o ω v : ℂ) * Real.log (q : ℝ) * z) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hk : semiHomogeneousPoissonKernel q q G o v ω =
      (q : ℝ) ^ (treeBusemann G o ω v : ℝ) := by
    rw [semiHomogeneousPoissonKernel_eq_qmean_rpow (by omega) (by omega),
      dissymmetrizationFactor_self (by omega), qmean_diag]; simp
  have hk_pos : 0 < (q : ℝ) ^ (treeBusemann G o ω v : ℝ) := Real.rpow_pos_of_pos hq_pos _
  rw [poissonKernelPow_def, hk,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hk_pos.ne'),
    ← Complex.ofReal_log hk_pos.le, Real.log_rpow hq_pos, Complex.ofReal_mul]
  push_cast; ring

/-- Homogeneous identification `K(v, o, ω | γ) = K(v, o, ω)^{z(γ)}`. -/
theorem genPoissonKernel_hom_eq_pow {q : ℕ} (hq : 1 < q) {V : Type*} {G : SimpleGraph V}
    (_hG : G.IsTree) (o : V) {γ : ℂ} (hγ : γ ≠ 0) (v : V) (ω : TreeBoundary G) :
    genPoissonKernel q q G o γ v ω =
      poissonKernelPow q q G o (homInvEigenvalueMap q γ) v ω := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  set z := homInvEigenvalueMap q γ
  have hfp : genHitPlus q q γ = Complex.exp (-z * Real.log (q : ℝ)) := by
    rw [← cpow_neg_homInvEigenvalueMap_eq hq hγ, show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
      ← Complex.ofReal_log hq_pos.le, mul_comm]
  have hfm : genHitMinus q q γ = genHitPlus q q γ := genHitMinus_eq_genHitPlus_swap q q γ
  have hk : genPoissonKernel q q G o γ v ω = (genHitPlus q q γ) ^ (-treeBusemann G o ω v) := by
    rw [genPoissonKernel_def, hfm]
    by_cases hv : Even (G.dist o v)
    · obtain ⟨t, ht⟩ := even_iff_exists_two_mul.mp ((even_treeBusemann_iff o v ω).mpr hv)
      rw [ite_eq_left hv, ht, show (2 * t) / 2 = t by omega, ← sq,
        ← zpow_natCast (genHitPlus q q γ) 2, ← zpow_mul]; congr 1; ring
    · obtain ⟨t, ht⟩ := odd_iff_exists_bit1.mp
        (Int.not_even_iff_odd.mp (mt (even_treeBusemann_iff o v ω).mp hv))
      have hfp0 : genHitPlus q q γ ≠ 0 := genHitPlus_ne_zero (by omega) hγ
      rw [ite_eq_right hv, ht, show (2 * t + 1 + 1) / 2 = t + 1 by omega, ← sq,
        ← zpow_natCast (genHitPlus q q γ) 2, ← zpow_mul,
        show ((2 : ℕ) : ℤ) * -(t + 1) = -(2 * t + 1) - 1 by ring, zpow_sub₀ hfp0, zpow_one,
        div_mul_cancel₀ _ hfp0]
  rw [hk, hfp, ← Complex.exp_int_mul, poissonKernelPow_hom_eq_exp hq]
  congr 1; push_cast; ring

/-- Homogeneous identification `K̃(v, o, ω | γ) = K(v, o, ω)^{1 - z(γ)}`. -/
theorem altGenPoissonKernel_hom_eq_pow {q : ℕ} (hq : 1 < q) {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) {γ : ℂ} (hγ : γ ≠ 0) (v : V) (ω : TreeBoundary G) :
    altGenPoissonKernel q q G o γ v ω =
      poissonKernelPow q q G o (1 - homInvEigenvalueMap q γ) v ω := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq0 : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  rw [altGenPoissonKernel_eq_genPoissonKernel_inv (by omega) (by omega) G o hγ v ω,
    genPoissonKernel_hom_eq_pow hq hG o hγ v ω, poissonKernelPow_hom_eq_exp hq,
    poissonKernelPow_hom_eq_exp hq, qmean_diag, dissymmetrizationFactor_self (by omega)]
  have hqh : ((q : ℝ) : ℂ) ^ treeBusemann G o ω v =
      Complex.exp ((treeBusemann G o ω v : ℂ) * Real.log (q : ℝ)) := by
    conv_lhs => rw [← Complex.exp_log hq0]
    rw [← Complex.exp_int_mul, ← Complex.ofReal_log hq_pos.le]
  rw [show (if Even (G.dist o v) then (1 : ℂ) else (1 : ℝ)) = 1 by split_ifs <;> simp, mul_one,
    hqh, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; ring

end GeneralizedPoissonKernels

end Papers.arxiv_2208_00910

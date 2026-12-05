module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Michael Tait, Vu
   Thi Huong Thu, "Geometric structures in pseudo-random graphs", arXiv:2208.04399,
   https://arxiv.org/abs/2208.04399, DOI: https://doi.org/10.4153/s0008414x24000245. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LegendreSymbol.PaleyClique
public import Papers.arxiv_2208_04399.Pseudorandom

import PaperLib.NumberTheory.LegendreSymbol.PaleySeidel

/-!
# `(n, d, λ)`-Colored Graphs and Paley Edge-Coloring Families

This module defines `(n, d, λ)`-colored graphs (`IsNdlColored`) for `SimpleGraph.EdgeLabeling`
and verifies that `FiniteField.paleyGraph`, its complement, and the canonical `Bool` Paley
edge-labeling `paleyEdgeLabeling` over finite fields (and `ZMod p`) with `q % 4 = 1` form
explicit `(q, (q - 1) / 2, (√q + 1) / 2)`-(colored) graph families.

## Main declarations

* `Papers.arxiv_2208_04399.IsNdlColored`, `isNdlColored_def`, `isNdlColored_iff`,
  `isNdlColored_iff_forall`, `IsNdlColored.card_eq`, `IsNdlColored.lam_nonneg`,
  `IsNdlColored.labelGraph`, `IsNdlColored.mono`: `(n, d, λ)`-colored graph API.
* `Papers.arxiv_2208_04399.paleyEdgeLabeling`, `paleyEdgeLabeling_def`,
  `paleyEdgeLabeling_labelGraph_true`, `paleyEdgeLabeling_labelGraph_false`,
  `isNdlGraph_paleyGraph`, `isNdlGraph_paleyGraph_compl`, `isNdlColored_paleyEdgeLabeling`,
  `isNdlGraph_paleyGraph_zmod`, `isNdlColored_paleyEdgeLabeling_zmod`,
  `isNdlColored_paleyEdgeLabeling_zmod_five`: Paley edge-coloring families and `ZMod 5` witness.

## Source correspondence

* `main.tex`:
  * Line 108: `IsNdlColored`, `isNdlColored_iff_forall`.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset SimpleGraph FiniteField
open scoped Matrix RealInnerProductSpace

/-! ### 1. `(n, d, λ)`-Colored Graphs (`IsNdlColored`) -/

section EdgeColored

/-- An edge-labeling `C : G.EdgeLabeling D` of a finite simple graph `G` with color type `D` is an
`(n, d, λ)`-colored graph if `Fintype.card V = n`, `0 ≤ lam`, and every color class
`C.labelGraph c` (`c : D`) is an `(n, d, λ)`-graph. -/
def IsNdlColored {V D : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling D) (n d : ℕ) (lam : ℝ) : Prop :=
  Fintype.card V = n ∧ 0 ≤ lam ∧ ∀ c : D, IsNdlGraph (C.labelGraph c) n d lam

/-- Definitional expansion of `IsNdlColored`. -/
theorem isNdlColored_def {V D : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling D) (n d : ℕ) (lam : ℝ) :
    IsNdlColored C n d lam =
      (Fintype.card V = n ∧ 0 ≤ lam ∧ ∀ c : D, IsNdlGraph (C.labelGraph c) n d lam) := by rfl

/-- Characterization of `IsNdlColored`. -/
@[simp, grind =]
theorem isNdlColored_iff {V D : Type*} [Fintype V] {G : SimpleGraph V}
    {C : G.EdgeLabeling D} {n d : ℕ} {lam : ℝ} :
    IsNdlColored C n d lam ↔
      Fintype.card V = n ∧ 0 ≤ lam ∧ ∀ c : D, IsNdlGraph (C.labelGraph c) n d lam := by rfl

/-- Over a nonempty color type `D`, `IsNdlColored C n d lam` is equivalent to every color class
`C.labelGraph c` being an `(n, d, λ)`-graph. -/
theorem isNdlColored_iff_forall {V D : Type*} [Fintype V] [Nonempty D] {G : SimpleGraph V}
    {C : G.EdgeLabeling D} {n d : ℕ} {lam : ℝ} :
    IsNdlColored C n d lam ↔ ∀ c : D, IsNdlGraph (C.labelGraph c) n d lam := by
  obtain ⟨c₀⟩ := ‹Nonempty D›
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨(h c₀).card_eq, (h c₀).lam_nonneg, h⟩⟩

section ColoredAccessors

variable {V D : Type*} [Fintype V] {G : SimpleGraph V}
  {C : G.EdgeLabeling D} {n d : ℕ} {lam : ℝ}

/-- The vertex cardinality of an `(n, d, λ)`-colored graph equals `n`. -/
theorem IsNdlColored.card_eq (h : IsNdlColored C n d lam) : Fintype.card V = n := h.1

/-- The spectral bound `lam` of an `(n, d, λ)`-colored graph is nonnegative. -/
theorem IsNdlColored.lam_nonneg (h : IsNdlColored C n d lam) : 0 ≤ lam := h.2.1

/-- Every monochromatic subgraph `C.labelGraph c` of an `(n, d, λ)`-colored graph is an
`(n, d, λ)`-graph. -/
theorem IsNdlColored.labelGraph (h : IsNdlColored C n d lam) (c : D) :
    IsNdlGraph (C.labelGraph c) n d lam := h.2.2 c

/-- Monotonicity of `IsNdlColored` in `lam`. -/
theorem IsNdlColored.mono {lam' : ℝ} (h : IsNdlColored C n d lam) (hle : lam ≤ lam') :
    IsNdlColored C n d lam' :=
  ⟨h.card_eq, h.lam_nonneg.trans hle, fun c ↦ (h.labelGraph c).mono hle⟩

end ColoredAccessors

end EdgeColored

/-! ### 2. Paley Graphs and Paley Edge-Coloring Families -/

section PaleyFamily

private lemma dotProduct_self_eq_norm_sq_paley {V : Type*} [Fintype V] (f : V → ℝ) :
    f ⬝ᵥ f = ‖(WithLp.toLp 2 f : EuclideanSpace ℝ V)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

/-- Canonical `Bool` edge-labeling of the complete graph `⊤ : SimpleGraph F` on a finite field `F`
with `Fintype.card F % 4 = 1`, assigning `true` to quadratic-residue edges (edges of
`FiniteField.paleyGraph F hF`) and `false` to quadratic-nonresidue edges. -/
noncomputable def paleyEdgeLabeling (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F % 4 = 1) : (⊤ : SimpleGraph F).EdgeLabeling Bool :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦ by classical exact decide ((paleyGraph F hF).Adj x y))
    (fun x y _ ↦ by classical simp [SimpleGraph.adj_comm])

/-- Definitional expansion of `paleyEdgeLabeling`. -/
theorem paleyEdgeLabeling_def (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F % 4 = 1) :
    paleyEdgeLabeling F hF =
      SimpleGraph.EdgeLabeling.mk
        (fun x y _ ↦ by classical exact decide ((paleyGraph F hF).Adj x y))
        (fun x y _ ↦ by classical simp [SimpleGraph.adj_comm]) := by rfl

/-- The `true` color class of `paleyEdgeLabeling` is `FiniteField.paleyGraph F hF`. -/
@[simp, grind =]
theorem paleyEdgeLabeling_labelGraph_true {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F % 4 = 1) :
    (paleyEdgeLabeling F hF).labelGraph true = paleyGraph F hF := by
  ext x y; rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
  simp only [paleyEdgeLabeling, SimpleGraph.EdgeLabeling.get_mk]; classical
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨(paleyGraph F hF).ne_of_adj hadj, hadj⟩⟩

/-- The `false` color class of `paleyEdgeLabeling` is the complement Paley graph
`(FiniteField.paleyGraph F hF)ᶜ`. -/
@[simp, grind =]
theorem paleyEdgeLabeling_labelGraph_false {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F % 4 = 1) :
    (paleyEdgeLabeling F hF).labelGraph false = (paleyGraph F hF)ᶜ := by
  ext x y; rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj, SimpleGraph.compl_adj]
  simp only [paleyEdgeLabeling, SimpleGraph.EdgeLabeling.get_mk]; classical
  simp only [decide_eq_false_iff_not]
  exact ⟨fun ⟨hne, hnadj⟩ ↦ ⟨hne, hnadj⟩, fun ⟨hne, hnadj⟩ ↦ ⟨hne, hnadj⟩⟩

private lemma isRegularOfDegree_paleyGraph {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F % 4 = 1) [DecidableRel (paleyGraph F hF).Adj] :
    (paleyGraph F hF).IsRegularOfDegree ((Fintype.card F - 1) / 2) := by
  classical
  intro x
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
  have hzero := congrFun (paleySeidelMatrix_mulVec_one hodd) x
  rw [paleySeidelMatrix_eq_sub_adjMatrix hF] at hzero
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hzero
  have hJ : (Matrix.of (fun _ _ : F ↦ (1 : ℝ)) *ᵥ fun _ ↦ (1 : ℝ)) x = Fintype.card F := by
    simp [Matrix.mulVec, dotProduct]
  have hA : ((paleyGraph F hF).adjMatrix ℝ *ᵥ fun _ ↦ (1 : ℝ)) x =
      (paleyGraph F hF).degree x := by
    simpa only [Function.const_def, mul_one] using
      SimpleGraph.adjMatrix_mulVec_const_apply (G := paleyGraph F hF) (α := ℝ) (a := 1) (v := x)
  rw [hJ, hA] at hzero
  have hreal : (2 : ℝ) * ((paleyGraph F hF).degree x : ℝ) =
      ((Fintype.card F - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]; linarith
  have hnat : 2 * (paleyGraph F hF).degree x = Fintype.card F - 1 := by exact_mod_cast hreal
  omega

private lemma paley_zero_sum_mulVec_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) {A : Matrix F F ℝ} (s : ℝ) (hs : s ^ 2 = 1)
    (hA : (2 : ℝ) • A = Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1 + s • paleySeidelMatrix F)
    {g : F → ℝ} (hg : ∑ v : F, g v = 0) :
    (A *ᵥ g) ⬝ᵥ (A *ᵥ g) ≤
      ((Real.sqrt (Fintype.card F) + 1) / 2) ^ 2 * (g ⬝ᵥ g) := by
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
  let gE : EuclideanSpace ℝ F := WithLp.toLp 2 g
  let TA := A.toEuclideanLin
  let TC := (paleySeidelMatrix F).toEuclideanLin
  have h2A : (2 : ℝ) • TA gE = -gE + s • TC gE := by
    apply WithLp.ofLp_injective 2
    have hJg : Matrix.of (fun _ _ : F ↦ (1 : ℝ)) *ᵥ g = 0 := by
      ext x; simp [Matrix.mulVec, dotProduct, hg]
    have hact := congrArg (· *ᵥ g) hA
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, hJg, zero_sub,
      Matrix.one_mulVec, Matrix.smul_mulVec] at hact
    simpa [TA, TC, Matrix.toLpLin_apply, gE] using hact
  have hs_abs : |s| = 1 := (sq_eq_one_iff.mp hs).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  have hC_le := norm_toEuclideanLin_paleySeidelMatrix_apply_le hodd gE
  have h1 : 2 * ‖TA gE‖ ≤ ‖gE‖ + ‖TC gE‖ := by
    calc 2 * ‖TA gE‖
        = ‖-gE + s • TC gE‖ := by rw [← h2A, norm_smul, Real.norm_ofNat]
      _ ≤ ‖-gE‖ + ‖s • TC gE‖ := norm_add_le _ _
      _ = ‖gE‖ + ‖TC gE‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs, hs_abs, one_mul]
  have hdiv : ‖TA gE‖ ≤ (Real.sqrt (Fintype.card F) + 1) / 2 * ‖gE‖ := by linarith
  rw [dotProduct_self_eq_norm_sq_paley (A *ᵥ g), dotProduct_self_eq_norm_sq_paley g]
  simpa only [TA, Matrix.toLpLin_apply, gE, mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) hdiv 2

/-- For any finite field `F` with `Fintype.card F % 4 = 1`, the Paley graph
`FiniteField.paleyGraph F hF` is a `(|F|, (|F| - 1) / 2, (√|F| + 1) / 2)`-graph. -/
theorem isNdlGraph_paleyGraph {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F % 4 = 1) :
    IsNdlGraph (paleyGraph F hF) (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Real.sqrt (Fintype.card F) + 1) / 2) := by
  classical
  rw [isNdlGraph_iff_toDigraph_isSpectralExpander]
  refine ⟨rfl, Digraph.isSpectralExpander_iff_mulVec.mpr ⟨by positivity,
    toDigraph_isRegularOfDegree_iff.mpr (isRegularOfDegree_paleyGraph hF),
    fun g hg ↦ ?_⟩⟩
  rw [toDigraph_adjMatrix_eq]
  refine paley_zero_sum_mulVec_le hF (-1) (by norm_num) ?_ hg
  rw [paleySeidelMatrix_eq_sub_adjMatrix hF]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring

/-- For any finite field `F` with `Fintype.card F % 4 = 1`, the complement Paley graph
`(FiniteField.paleyGraph F hF)ᶜ` is a `(|F|, (|F| - 1) / 2, (√|F| + 1) / 2)`-graph. -/
theorem isNdlGraph_paleyGraph_compl {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F % 4 = 1) :
    IsNdlGraph (paleyGraph F hF)ᶜ (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Real.sqrt (Fintype.card F) + 1) / 2) := by
  classical
  rw [isNdlGraph_iff_toDigraph_isSpectralExpander]
  refine ⟨rfl, Digraph.isSpectralExpander_iff_mulVec.mpr ⟨by positivity, ?_, fun g hg ↦ ?_⟩⟩
  · have hsub : Fintype.card F - 1 - (Fintype.card F - 1) / 2 = (Fintype.card F - 1) / 2 := by
      omega
    have hreg : (paleyGraph F hF)ᶜ.IsRegularOfDegree ((Fintype.card F - 1) / 2) := by
      simpa only [hsub] using (isRegularOfDegree_paleyGraph hF).compl
    exact toDigraph_isRegularOfDegree_iff.mpr hreg
  · rw [toDigraph_adjMatrix_eq]
    refine paley_zero_sum_mulVec_le hF 1 (by norm_num) ?_ hg
    rw [one_smul, paleySeidelMatrix_eq_sub_adjMatrix hF]
    ext x y
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.one_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hsq : IsSquare (x - y) <;> simp [hxy, hsq] <;> norm_num

/-- For any finite field `F` with `Fintype.card F % 4 = 1`, the canonical `Bool` Paley
edge-labeling of `⊤ : SimpleGraph F` is a `(|F|, (|F| - 1) / 2, (√|F| + 1) / 2)`-colored graph. -/
theorem isNdlColored_paleyEdgeLabeling {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F % 4 = 1) :
    IsNdlColored (paleyEdgeLabeling F hF) (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Real.sqrt (Fintype.card F) + 1) / 2) := by
  rw [isNdlColored_iff_forall]
  rintro (_ | _) <;> [simpa using isNdlGraph_paleyGraph_compl hF;
    simpa using isNdlGraph_paleyGraph hF]

/-- For every prime `p` with `p % 4 = 1`, `paleyGraph (ZMod p)` is a
`(p, (p - 1) / 2, (√p + 1) / 2)`-graph. -/
theorem isNdlGraph_paleyGraph_zmod {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    IsNdlGraph (paleyGraph (ZMod p) (by rwa [ZMod.card])) p ((p - 1) / 2)
      ((Real.sqrt p + 1) / 2) := by
  simpa only [ZMod.card] using isNdlGraph_paleyGraph (F := ZMod p) (by rwa [ZMod.card])

/-- For every prime `p` with `p % 4 = 1`, `paleyEdgeLabeling (ZMod p)` is a
`(p, (p - 1) / 2, (√p + 1) / 2)`-colored complete graph. -/
theorem isNdlColored_paleyEdgeLabeling_zmod {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    IsNdlColored (paleyEdgeLabeling (ZMod p) (by rwa [ZMod.card])) p ((p - 1) / 2)
      ((Real.sqrt p + 1) / 2) := by
  simpa only [ZMod.card] using isNdlColored_paleyEdgeLabeling (F := ZMod p) (by rwa [ZMod.card])

/-- Concrete positive witness on `ZMod 5`: `paleyEdgeLabeling (ZMod 5)` is a
`(5, 2, (√5 + 1) / 2)`-colored complete graph. -/
theorem isNdlColored_paleyEdgeLabeling_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    IsNdlColored (paleyEdgeLabeling (ZMod 5) (by simp)) 5 2 ((Real.sqrt 5 + 1) / 2) :=
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  isNdlColored_paleyEdgeLabeling_zmod (p := 5) rfl

end PaleyFamily

end Papers.arxiv_2208_04399

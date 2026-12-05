module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Non-Geometric
   Cospectral Mates of Line Graphs with a Linear Representation", arXiv:2204.09355,
   https://arxiv.org/abs/2204.09355. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09355.Defs
public import PaperLib.LinearAlgebra.IntegralLattice.RootLatticeDecomp

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Geometry and Spectral Lattice Embedding for the `n = 3, q = 2` Counterexample `T_3^*(K_n3)`

This module sets up the `5`-point projective set `K_n3 ⊆ PG(3, 2)` and establishes the algebraic
spectrum and Euclidean even-root-lattice embedding needed to refute the un-repaired Proposition
`prop:switching` of Ferdinand Ihringer, *"Non-Geometric Cospectral Mates of Line Graphs with a
Linear Representation"* (`arXiv:2204.09355`) at `n = 3, q = 2`, proved under standard Lean axioms:

1. **The `n = 3, q = 2` linear representation `T_3^*(K_n3)`**: over `F = ZMod 2` and
   `V = Fin 4 → ZMod 2`, `K_n3 = {[e₀], [e₁], [e₂], [e₀ + e₁ + e₂], [e₃]}` defines a `40`-line
   incomplete `(1, 4, 1)`-geometry `TStarLine K_n3`.
2. **Edge-degree variance identity**: if a `40`-vertex `8`-regular graph `Γ'` is isomorphic to the
   line graph of a simple graph `H₀` on `m` vertices, then `∑ i, (H₀.degree i - 5) ^ 2 = 25 * m -
   400`.
3. **Walsh–Hadamard spectrum & root-lattice embedding**: computing the spectrum of `lineGraph V
   (TStarLine K_n3)` via incidence-matrix Walsh–Hadamard diagonalization and Weinstein–Aronszajn,
   every graph `Γ'` cospectral with `lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)` is `8`-regular
   and connected and embeds via norm-`2` roots into an irreducible `15`-dimensional even root
   lattice (`Submodule.IsEvenRootLattice`).

## Main declarations

- `Papers.«arxiv-2204.09355».K_n3`, `Papers.«arxiv-2204.09355».K_n3_def`,
  `Papers.«arxiv-2204.09355».mk_mem_K_n3_iff`,
  `Papers.«arxiv-2204.09355».sum_eq_one_of_mem_K_n3`,
  `Papers.«arxiv-2204.09355».card_K_n3`,
  `Papers.«arxiv-2204.09355».natCard_TStarLine_K_n3`,
  `Papers.«arxiv-2204.09355».fintypeCard_TStarLine_K_n3`,
  `Papers.«arxiv-2204.09355».instIsIncompleteGeometry_n3`.
- `Papers.«arxiv-2204.09355».edge_degree_variance_of_lineGraph_iso`.
- `Papers.«arxiv-2204.09355».cospectral_K_n3_rootLattice_embedding`.
- `Papers.«arxiv-2204.09355».not_reducible_of_embedding`.

## Source correspondence

Supports the `n = 3, q = 2` counterexample to Proposition `prop:switching` (`main.tex`, lines
139–149).

## Formalization notes

Constructs the linear representation `T_3^*(K_n3)` and its spectral root-lattice embedding used in
`Papers/arxiv-2204.09355/ErrataCounterexample.lean` to refute the un-repaired `prop:switching`.
-/

@[expose] public section

namespace Papers.arxiv_2204_09355

open scoped LinearAlgebra.Projectivization Matrix Polynomial InnerProductSpace

/-! ### 1. The `n = 3, q = 2` Linear Representation `T_3^*(K_n3)` -/

section CounterexampleGeometry

/-- The `5`-point set `K_n3 ⊆ PG(3, 2)`: the four coordinate points `[e₀], [e₁], [e₂], [e₃]`
together with `[e₀ + e₁ + e₂]`. -/
def K_n3 : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2)) :=
  { Projectivization.mk (ZMod 2) ![1, 0, 0, 0] (by decide),
    Projectivization.mk (ZMod 2) ![0, 1, 0, 0] (by decide),
    Projectivization.mk (ZMod 2) ![0, 0, 1, 0] (by decide),
    Projectivization.mk (ZMod 2) ![1, 1, 1, 0] (by decide),
    Projectivization.mk (ZMod 2) ![0, 0, 0, 1] (by decide) }

/-- Definitional unfolding of `K_n3`. -/
theorem K_n3_def :
    K_n3 =
      { Projectivization.mk (ZMod 2) ![1, 0, 0, 0] (by decide),
        Projectivization.mk (ZMod 2) ![0, 1, 0, 0] (by decide),
        Projectivization.mk (ZMod 2) ![0, 0, 1, 0] (by decide),
        Projectivization.mk (ZMod 2) ![1, 1, 1, 0] (by decide),
        Projectivization.mk (ZMod 2) ![0, 0, 0, 1] (by decide) } := rfl

private def kn3Vecs : Finset (Fin 4 → ZMod 2) :=
  {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 1]}

private lemma units_zmod2_eq_one (a : (ZMod 2)ˣ) : (a : ZMod 2) = 1 := by revert a; decide

private lemma mk_zmod2_eq_mk_iff {v w : Fin 4 → ZMod 2} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk (ZMod 2) v hv = Projectivization.mk (ZMod 2) w hw ↔ v = w := by
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨1, by simp [h]⟩⟩
  rw [Units.smul_def, units_zmod2_eq_one a, one_smul] at ha
  exact ha.symm

private lemma mk_mem_K_n3_iff_kn3Vecs {v : Fin 4 → ZMod 2} (hv : v ≠ 0) :
    Projectivization.mk (ZMod 2) v hv ∈ K_n3 ↔ v ∈ kn3Vecs := by
  simp only [K_n3_def, kn3Vecs, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
    Finset.mem_singleton, mk_zmod2_eq_mk_iff]

/-- Membership characterization for `Projectivization.mk (ZMod 2) v hv ∈ K_n3`. -/
@[simp, grind =]
theorem mk_mem_K_n3_iff {v : Fin 4 → ZMod 2} (hv : v ≠ 0) :
    Projectivization.mk (ZMod 2) v hv ∈ K_n3 ↔
      v = ![1, 0, 0, 0] ∨ v = ![0, 1, 0, 0] ∨ v = ![0, 0, 1, 0] ∨
        v = ![1, 1, 1, 0] ∨ v = ![0, 0, 0, 1] := by
  simp only [mk_mem_K_n3_iff_kn3Vecs, kn3Vecs, Finset.mem_insert, Finset.mem_singleton]

private lemma sum_eq_one_of_mem_kn3Vecs {v : Fin 4 → ZMod 2} (hv : v ∈ kn3Vecs) :
    v 0 + v 1 + v 2 + v 3 = 1 := by
  revert v hv; decide

/-- Every point `P ∈ K_n3` has representative coordinate sum `1` over `ZMod 2`. -/
theorem sum_eq_one_of_mem_K_n3 {P : ℙ (ZMod 2) (Fin 4 → ZMod 2)} (hP : P ∈ K_n3) :
    P.rep 0 + P.rep 1 + P.rep 2 + P.rep 3 = 1 := by
  have hP' : Projectivization.mk (ZMod 2) P.rep P.rep_ne_zero ∈ K_n3 := by
    simpa only [Projectivization.mk_rep] using hP
  exact sum_eq_one_of_mem_kn3Vecs ((mk_mem_K_n3_iff_kn3Vecs _).mp hP')

/-- The point `[e₂]` lies in `K_n3`. -/
theorem e2_mem_K_n3 :
    Projectivization.mk (ZMod 2) (![0, 0, 1, 0] : Fin 4 → ZMod 2) (by decide) ∈ K_n3 := by
  rw [mk_mem_K_n3_iff_kn3Vecs]; decide

/-- The point `[e₃]` lies in `K_n3`. -/
theorem e3_mem_K_n3 :
    Projectivization.mk (ZMod 2) (![0, 0, 0, 1] : Fin 4 → ZMod 2) (by decide) ∈ K_n3 := by
  rw [mk_mem_K_n3_iff_kn3Vecs]; decide

private lemma ne_zero_of_mem_kn3Vecs {v : Fin 4 → ZMod 2} (hv : v ∈ kn3Vecs) : v ≠ 0 := by
  revert v hv; decide

private lemma parity_xor_zmod2_four (p q₀ d : Fin 4 → ZMod 2) (hd : d 0 + d 1 + d 2 + d 3 = 1) :
    ((p - q₀) 0 + (p - q₀) 1 + (p - q₀) 2 + (p - q₀) 3 = 1 ∧
        (p - (q₀ + d)) 0 + (p - (q₀ + d)) 1 + (p - (q₀ + d)) 2 + (p - (q₀ + d)) 3 ≠ 1) ∨
      ((p - q₀) 0 + (p - q₀) 1 + (p - q₀) 2 + (p - q₀) 3 ≠ 1 ∧
        (p - (q₀ + d)) 0 + (p - (q₀ + d)) 1 + (p - (q₀ + d)) 2 + (p - (q₀ + d)) 3 = 1) := by
  revert p q₀ d; decide

/-- The projective point set `K_n3` has cardinality `5`. -/
theorem card_K_n3 : Nat.card K_n3 = 5 := by
  let e : {v : Fin 4 → ZMod 2 // v ∈ kn3Vecs} ≃ K_n3 :=
    ⟨fun v ↦ ⟨Projectivization.mk (ZMod 2) v.1 (ne_zero_of_mem_kn3Vecs v.2),
        (mk_mem_K_n3_iff_kn3Vecs (ne_zero_of_mem_kn3Vecs v.2)).mpr v.2⟩,
      fun Q ↦ ⟨Q.1.rep, (mk_mem_K_n3_iff_kn3Vecs Q.1.rep_ne_zero).mp
        (by simpa only [Projectivization.mk_rep] using Q.2)⟩,
      fun v ↦ Subtype.ext <| (mk_zmod2_eq_mk_iff _ _).mp
        (Projectivization.mk_rep (Projectivization.mk (ZMod 2) v.1 (ne_zero_of_mem_kn3Vecs v.2))),
      fun Q ↦ Subtype.ext (Projectivization.mk_rep Q.1)⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- The linear representation `TStarLine K_n3` has `40` lines (`5 * 2 ^ 3`). -/
theorem natCard_TStarLine_K_n3 : Nat.card (TStarLine K_n3) = 40 := by
  rw [TStarLine.natCard_eq, card_K_n3, Nat.card_eq_fintype_card, ZMod.card,
    Module.finrank_fin_fun]
  norm_num

/-- Finite type instance on `TStarLine K_n3`. -/
noncomputable instance instFintypeTStarLineKn3 : Fintype (TStarLine K_n3) :=
  Fintype.ofFinite _

/-- `Fintype.card` version of `natCard_TStarLine_K_n3`. -/
theorem fintypeCard_TStarLine_K_n3 : Fintype.card (TStarLine K_n3) = 40 := by
  rw [← Nat.card_eq_fintype_card, natCard_TStarLine_K_n3]

/-- `(Fin 4 → ZMod 2, TStarLine K_n3)` is an incomplete `(1, 4, 1)`-geometry. -/
instance instIsIncompleteGeometry_n3 :
    IsIncompleteGeometry (Fin 4 → ZMod 2) (TStarLine K_n3) 1 4 1 where
  toPartialLinear := TStarLine.instPartialLinear
  toIsTactical := TStarLine.isTactical_of_eq card_K_n3 (by simp)
  card_collinear_on_line_le p l hp := by
    classical
    obtain ⟨q₀, hq₀⟩ := l.exists_mem
    have hpq₀ : p ≠ q₀ := fun h ↦ hp (h ▸ hq₀)
    let d := l.directionPoint.rep
    have hd0 : d ≠ 0 := l.directionPoint.rep_ne_zero
    have hd_mem : d ∈ kn3Vecs := (mk_mem_K_n3_iff_kn3Vecs hd0).mp
      (by simpa only [d, Projectivization.mk_rep] using l.directionPoint_mem)
    have hd_par : d 0 + d 1 + d 2 + d 3 = 1 := sum_eq_one_of_mem_kn3Vecs hd_mem
    have hq₁ : q₀ + d ∈ l := by
      have hdir : d ∈ l.toAffineSubspace.direction := by
        rw [← TStarLine.submodule_directionPoint, Projectivization.submodule_eq]
        exact Submodule.subset_span (Set.mem_singleton d)
      rw [TStarLine.mem_iff]
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hdir hq₀
    have hpq₁ : p ≠ q₀ + d := fun h ↦ hp (h ▸ hq₁)
    have hmem_iff : ∀ q : Fin 4 → ZMod 2, q ∈ l ↔ q = q₀ ∨ q = q₀ + d := fun q ↦ by
      rw [← TStarLine.mkLineProj_directionPoint hq₀, TStarLine.mem_mkLineProj_iff,
        Projectivization.submodule_eq, Submodule.mem_span_singleton]
      change (∃ c : ZMod 2, c • d = q - q₀) ↔ q = q₀ ∨ q = q₀ + d
      refine ⟨fun ⟨c, hc⟩ ↦ ?_, by rintro (rfl | rfl); exacts [⟨0, by simp⟩, ⟨1, by simp⟩]⟩
      have hc01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hc01 c with rfl | rfl
      · left; simpa [sub_eq_zero] using hc.symm
      · right; rw [one_smul] at hc; exact eq_add_of_sub_eq' hc.symm
    have hpar_imp : ∀ q : Fin 4 → ZMod 2, p ≠ q →
        Configuration.Collinear (TStarLine K_n3) p q →
          (p - q) 0 + (p - q) 1 + (p - q) 2 + (p - q) 3 = 1 := fun q hpq hcol ↦ by
      rw [TStarLine.collinear_iff] at hcol
      rcases hcol with h | ⟨_, hmem⟩
      · exact False.elim (hpq h.1)
      · exact sum_eq_one_of_mem_kn3Vecs ((mk_mem_K_n3_iff_kn3Vecs _).mp hmem)
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
    refine ⟨fun ⟨q₁, hq₁l, hcol₁⟩ ⟨q₂, hq₂l, hcol₂⟩ ↦ Subtype.ext ?_⟩
    rcases parity_xor_zmod2_four p q₀ d hd_par with ⟨_, hn1⟩ | ⟨hn0, _⟩
    · have hnc₁ : ¬ Configuration.Collinear (TStarLine K_n3) p (q₀ + d) :=
        fun hc ↦ hn1 (hpar_imp (q₀ + d) hpq₁ hc)
      rcases (hmem_iff q₁).mp hq₁l with rfl | rfl
      · rcases (hmem_iff q₂).mp hq₂l with rfl | rfl
        · rfl
        · exact absurd hcol₂ hnc₁
      · exact absurd hcol₁ hnc₁
    · have hnc₀ : ¬ Configuration.Collinear (TStarLine K_n3) p q₀ :=
        fun hc ↦ hn0 (hpar_imp q₀ hpq₀ hc)
      rcases (hmem_iff q₁).mp hq₁l with rfl | rfl
      · exact absurd hcol₁ hnc₀
      · rcases (hmem_iff q₂).mp hq₂l with rfl | rfl
        · exact absurd hcol₂ hnc₀
        · rfl

end CounterexampleGeometry

/-! ### 2. Incidence Spectrum, Edge-Degree Variance, and Root-Lattice Embedding -/

section SpectralAndLattice

private noncomputable def incMat : Matrix (Fin 4 → ZMod 2) (TStarLine K_n3) ℝ :=
  fun p l ↦ by classical exact if p ∈ l then 1 else 0

private lemma incMat_transpose_mul
    [DecidableEq (TStarLine K_n3)]
    [DecidableRel (lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).Adj] :
    incMatᵀ * incMat =
      (lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).adjMatrix ℝ +
        (2 : ℝ) • (1 : Matrix (TStarLine K_n3) (TStarLine K_n3) ℝ) := by
  classical
  ext l₁ l₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply, lineGraph_adj]
  by_cases h12 : l₁ = l₂
  · subst h12
    have hsq : ∀ p : Fin 4 → ZMod 2, incMat p l₁ * incMat p l₁ = if p ∈ l₁ then 1 else 0 :=
      fun p ↦ by simp only [incMat]; split_ifs <;> norm_num
    simp_rw [hsq, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun p : Fin 4 → ZMod 2 ↦ p ∈ l₁).card = 2 := by
      have hp := TStarLine.pointCount_eq l₁
      rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Nat.card_eq_fintype_card, ZMod.card] at hp
      simpa using hp
    rw [hcard]; norm_num
  · simp only [h12, ↓reduceIte, mul_zero, add_zero]
    by_cases hadj : ∃ p : Fin 4 → ZMod 2, p ∈ l₁ ∧ p ∈ l₂
    · simp only [ne_eq, h12, not_false_eq_true, hadj, and_self, ↓reduceIte]
      obtain ⟨p, hp₁, hp₂⟩ := hadj
      rw [Finset.sum_eq_single p]
      · simp [incMat, hp₁, hp₂]
      · intro q _ hqp
        by_cases hq₁ : q ∈ l₁
        · by_cases hq₂ : q ∈ l₂
          · exact absurd (Configuration.PartialLinear.eq_of_ne_line h12 hq₁ hp₁ hq₂ hp₂) hqp
          · simp [incMat, hq₂]
        · simp [incMat, hq₁]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · simp only [hadj, and_false, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro q _
      by_cases hq₁ : q ∈ l₁
      · by_cases hq₂ : q ∈ l₂
        · exact absurd ⟨q, hq₁, hq₂⟩ hadj
        · simp [incMat, hq₂]
      · simp [incMat, hq₁]

private lemma incMat_mul_transpose_apply (p q : Fin 4 → ZMod 2) :
    (incMat * incMatᵀ) p q =
      if p = q then 5 else if q - p ∈ kn3Vecs then 1 else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  by_cases hpq : p = q
  · subst hpq
    have hsq : ∀ l : TStarLine K_n3, incMat p l * incMat p l = if p ∈ l then 1 else 0 :=
      fun l ↦ by simp only [incMat]; split_ifs <;> norm_num
    simp_rw [hsq, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun l : TStarLine K_n3 ↦ p ∈ l).card = 5 := by
      have hl := TStarLine.lineCount_eq (K := K_n3) p
      rw [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
        card_K_n3] at hl
      simpa using hl
    rw [hcard]; norm_num
  · simp only [hpq, ↓reduceIte]
    have hsub_eq : q - p = p - q := by
      ext i; have h : ∀ a b : ZMod 2, b - a = a - b := by decide
      exact h (p i) (q i)
    by_cases hmem : q - p ∈ kn3Vecs
    · simp only [hmem, ↓reduceIte]
      have hcol : Configuration.Collinear (TStarLine K_n3) p q := by
        rw [TStarLine.collinear_iff]
        exact Or.inr ⟨hpq, (mk_mem_K_n3_iff_kn3Vecs (sub_ne_zero.mpr hpq)).mpr (hsub_eq ▸ hmem)⟩
      obtain ⟨l, hpl, hql⟩ := hcol
      rw [Finset.sum_eq_single l]
      · simp [incMat, hpl, hql]
      · intro l' _ hl'l
        by_cases hp' : p ∈ l'
        · by_cases hq' : q ∈ l'
          · exact absurd (Configuration.PartialLinear.eq_of_ne_point hpq hp' hq' hpl hql) hl'l
          · simp [incMat, hq']
        · simp [incMat, hp']
      · intro hl; exact absurd (Finset.mem_univ l) hl
    · simp only [hmem, ↓reduceIte]
      have hncol : ¬ Configuration.Collinear (TStarLine K_n3) p q := by
        rw [TStarLine.collinear_iff]
        rintro (⟨rfl, _⟩ | ⟨_, hK⟩)
        · exact hpq rfl
        · rw [mk_mem_K_n3_iff_kn3Vecs, ← hsub_eq] at hK
          exact hmem hK
      apply Finset.sum_eq_zero
      intro l _
      by_cases hp' : p ∈ l
      · by_cases hq' : q ∈ l
        · exact absurd ⟨l, hp', hq'⟩ hncol
        · simp [incMat, hq']
      · simp [incMat, hp']

private lemma incMat_mul_transpose_mulVec (f : (Fin 4 → ZMod 2) → ℝ) (p : Fin 4 → ZMod 2) :
    ((incMat * incMatᵀ) *ᵥ f) p =
      5 * f p + f (p + ![1, 0, 0, 0]) + f (p + ![0, 1, 0, 0]) +
        f (p + ![0, 0, 1, 0]) + f (p + ![1, 1, 1, 0]) + f (p + ![0, 0, 0, 1]) := by
  simp only [Matrix.mulVec, dotProduct, incMat_mul_transpose_apply]
  rw [← Fintype.sum_equiv (Equiv.addLeft p)
    (fun d ↦ (if d = 0 then (5 : ℝ) else if d ∈ kn3Vecs then 1 else 0) * f (p + d)) _
    fun d ↦ by
      change (if d = 0 then (5 : ℝ) else if d ∈ kn3Vecs then 1 else 0) * f (p + d) =
        (if p = p + d then (5 : ℝ) else if p + d - p ∈ kn3Vecs then 1 else 0) * f (p + d)
      rw [add_sub_cancel_left]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hne : p ≠ p + d := fun h ↦ hd0 (add_eq_left.mp h.symm)
        simp [hne, hd0]]
  have hsplit : ∀ d : Fin 4 → ZMod 2,
      (if d = 0 then (5 : ℝ) else if d ∈ kn3Vecs then 1 else 0) * f (p + d) =
        (if d = 0 then 5 * f (p + d) else 0) + (if d ∈ kn3Vecs then f (p + d) else 0) :=
    fun d ↦ by
      by_cases hd0 : d = 0
      · subst hd0
        have hn : (0 : Fin 4 → ZMod 2) ∉ kn3Vecs := by decide
        simp [hn]
      · simp [hd0]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    add_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsumK : ∑ d ∈ kn3Vecs, f (p + d) =
      f (p + ![1, 0, 0, 0]) + f (p + ![0, 1, 0, 0]) + f (p + ![0, 0, 1, 0]) +
        f (p + ![1, 1, 1, 0]) + f (p + ![0, 0, 0, 1]) := by
    rw [kn3Vecs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsumK]; ring

private def whCharInt (a v : Fin 4 → ZMod 2) : ℤ :=
  if ∑ i : Fin 4, a i * v i = 0 then 1 else -1

private def whChar (a v : Fin 4 → ZMod 2) : ℝ :=
  (whCharInt a v : ℝ)

private def lamNNTInt (a : Fin 4 → ZMod 2) : ℤ :=
  5 + whCharInt a ![1, 0, 0, 0] + whCharInt a ![0, 1, 0, 0] +
    whCharInt a ![0, 0, 1, 0] + whCharInt a ![1, 1, 1, 0] + whCharInt a ![0, 0, 0, 1]

private def lamNNT (a : Fin 4 → ZMod 2) : ℝ :=
  (lamNNTInt a : ℝ)

private lemma whChar_add (a p d : Fin 4 → ZMod 2) :
    whChar a (p + d) = whChar a d * whChar a p := by
  have hsum : ∑ i : Fin 4, a i * (p + d) i =
      (∑ i : Fin 4, a i * p i) + ∑ i : Fin 4, a i * d i := by
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hmul : ∀ x y : ZMod 2,
      (if x + y = 0 then (1 : ℤ) else -1) = (if y = 0 then 1 else -1) * (if x = 0 then 1 else -1) :=
    by decide
  simp only [whChar, whCharInt, hsum]
  exact_mod_cast hmul _ _

private lemma whChar_mul_whChar (a b v : Fin 4 → ZMod 2) :
    whChar a v * whChar b v = whChar (a + b) v := by
  have hsum : ∑ i : Fin 4, (a + b) i * v i =
      (∑ i : Fin 4, a i * v i) + ∑ i : Fin 4, b i * v i := by
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hmul : ∀ x y : ZMod 2,
      (if x = 0 then (1 : ℤ) else -1) * (if y = 0 then 1 else -1) =
        if x + y = 0 then 1 else -1 := by decide
  simp only [whChar, whCharInt, hsum]
  exact_mod_cast hmul _ _

private lemma incMat_mul_transpose_mulVec_whChar (a : Fin 4 → ZMod 2) :
    (incMat * incMatᵀ) *ᵥ whChar a = lamNNT a • whChar a := by
  funext p
  rw [incMat_mul_transpose_mulVec, whChar_add a p ![1, 0, 0, 0],
    whChar_add a p ![0, 1, 0, 0], whChar_add a p ![0, 0, 1, 0],
    whChar_add a p ![1, 1, 1, 0], whChar_add a p ![0, 0, 0, 1]]
  simp only [Pi.smul_apply, smul_eq_mul, lamNNT, lamNNTInt, whChar, Int.cast_add, Int.cast_ofNat]
  ring

private lemma whChar_dotProduct (a b : Fin 4 → ZMod 2) :
    whChar a ⬝ᵥ whChar b = if a = b then 16 else 0 := by
  simp only [dotProduct, whChar_mul_whChar]
  by_cases hab : a = b
  · subst hab
    have h2 : a + a = 0 := by
      ext i
      have h : ∀ x : ZMod 2, x + x = 0 := by decide
      exact h (a i)
    simp only [h2, ↓reduceIte, whChar, whCharInt, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      Int.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : Fintype.card (Fin 4 → ZMod 2) = 16 := by decide
    rw [hcard]; norm_num
  · simp only [hab, ↓reduceIte]
    have hne : ∃ i : Fin 4, (a + b) i = 1 := by
      by_contra hnone
      push Not at hnone
      apply hab; ext i
      have h0 := hnone i
      have hz : ∀ x y : ZMod 2, x + y ≠ 1 → x = y := by decide
      exact hz (a i) (b i) h0
    obtain ⟨i, hi⟩ := hne
    let δ : Fin 4 → ZMod 2 := Pi.single i 1
    have hδ : whChar (a + b) δ = -1 := by
      have hs : ∑ j : Fin 4, (a + b) j * δ j = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [δ, hi]
        · intro j _ hji; simp [δ, hji]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      rw [whChar, whCharInt, hs]
      norm_num
    have hS : ∑ v : Fin 4 → ZMod 2, whChar (a + b) v =
        ∑ v : Fin 4 → ZMod 2, whChar (a + b) (v + δ) :=
      (Fintype.sum_equiv (Equiv.addRight δ) _ _ fun _ ↦ rfl).symm
    have hneg : ∑ v : Fin 4 → ZMod 2, whChar (a + b) (v + δ) =
        - ∑ v : Fin 4 → ZMod 2, whChar (a + b) v := by
      simp_rw [whChar_add _ _ δ, hδ, neg_one_mul, Finset.sum_neg_distrib]
    linarith

private lemma incMat_mul_transpose_charpoly :
    (incMat * incMatᵀ).charpoly =
      ∏ a : Fin 4 → ZMod 2, (Polynomial.X - Polynomial.C (lamNNT a)) := by
  let H : Matrix (Fin 4 → ZMod 2) (Fin 4 → ZMod 2) ℝ := fun v a ↦ whChar a v
  have hHtH : Hᵀ * H = (16 : ℝ) • 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hdot : ∑ i : Fin 4 → ZMod 2, Hᵀ a i * H i b = whChar a ⬝ᵥ whChar b := rfl
    rw [hdot, whChar_dotProduct a b]
    split_ifs <;> norm_num
  have hHdet_sq : H.det * H.det = (16 : ℝ) ^ 16 := by
    have hdet := congrArg Matrix.det hHtH
    have hcard : Fintype.card (Fin 4 → ZMod 2) = 16 := by decide
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      hcard] at hdet
    exact hdet
  have hHdet : H.det ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hHdet_sq; norm_num at hHdet_sq
  have hmul : (incMat * incMatᵀ) * H = H * Matrix.diagonal lamNNT := by
    ext v b
    have hcol : ((incMat * incMatᵀ) * H) v b = ((incMat * incMatᵀ) *ᵥ whChar b) v := rfl
    rw [hcol, incMat_mul_transpose_mulVec_whChar, Matrix.mul_diagonal]
    simp [H, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [Matrix.charpoly_eq_of_mul_eq_mul hHdet hmul, Matrix.charpoly_diagonal]

private lemma lamNNT_all_one : lamNNT ![1, 1, 1, 1] = 0 := by
  have h0 : lamNNTInt ![1, 1, 1, 1] = 0 := by decide
  rw [lamNNT, h0, Int.cast_zero]

private lemma lamNNT_zero : lamNNT 0 = 10 := by
  have h10 : lamNNTInt 0 = 10 := by decide
  rw [lamNNT, h10]; norm_num

private lemma two_le_lamNNT_of_ne {a : Fin 4 → ZMod 2} (ha : a ≠ ![1, 1, 1, 1]) :
    2 ≤ lamNNT a := by
  have h : 2 ≤ lamNNTInt a := by revert a ha; decide
  unfold lamNNT
  exact_mod_cast h

private lemma lamNNT_le_eight_of_ne {a : Fin 4 → ZMod 2} (ha : a ≠ 0) :
    lamNNT a ≤ 8 := by
  have h : lamNNTInt a ≤ 8 := by revert a ha; decide
  unfold lamNNT
  exact_mod_cast h

private lemma lamNNT_le_ten (a : Fin 4 → ZMod 2) : lamNNT a ≤ 10 := by
  have h : lamNNTInt a ≤ 10 := by revert a; decide
  unfold lamNNT
  exact_mod_cast h

private lemma charpoly_lineGraph_K_n3
    [DecidableEq (TStarLine K_n3)]
    [DecidableRel (lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).Adj] :
    ((lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).adjMatrix ℝ).charpoly =
      (Polynomial.X + Polynomial.C 2) ^ 25 *
        ∏ a ∈ Finset.univ.erase (![1, 1, 1, 1] : Fin 4 → ZMod 2),
          (Polynomial.X - Polynomial.C (lamNNT a - 2)) := by
  let a₁ : Fin 4 → ZMod 2 := ![1, 1, 1, 1]
  have hcomm := Matrix.charpoly_mul_comm' incMat incMatᵀ
  have hcardL : Fintype.card (TStarLine K_n3) = 40 := fintypeCard_TStarLine_K_n3
  have hcardV : Fintype.card (Fin 4 → ZMod 2) = 16 := by decide
  rw [hcardL, hcardV, incMat_mul_transpose_charpoly] at hcomm
  have hprod : ∏ a : Fin 4 → ZMod 2, (Polynomial.X - Polynomial.C (lamNNT a)) =
      Polynomial.X * ∏ a ∈ Finset.univ.erase a₁, (Polynomial.X - Polynomial.C (lamNNT a)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ Polynomial.X - Polynomial.C (lamNNT a))
      (Finset.mem_univ a₁), lamNNT_all_one, map_zero, sub_zero]
  rw [hprod, ← mul_assoc, ← pow_succ, show 40 + 1 = 16 + 25 by norm_num, pow_add,
    mul_assoc] at hcomm
  have hNN : (incMatᵀ * incMat).charpoly =
      Polynomial.X ^ 25 *
        ∏ a ∈ Finset.univ.erase a₁, (Polynomial.X - Polynomial.C (lamNNT a)) :=
    (mul_left_cancel₀ (pow_ne_zero 16 Polynomial.X_ne_zero) hcomm).symm
  have hadj : (lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).adjMatrix ℝ =
      incMatᵀ * incMat - Matrix.scalar (TStarLine K_n3) 2 := by
    rw [incMat_transpose_mul]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
  rw [hadj, Matrix.charpoly_sub_scalar, hNN, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_assoc]
  have hc : Polynomial.C (2 : ℝ) - Polynomial.C (lamNNT a) =
      -Polynomial.C (lamNNT a - 2) := by
    rw [← map_sub, ← map_neg, neg_sub]
  rw [hc, ← sub_eq_add_neg]

private lemma lineGraph_K_n3_isRegular
    [DecidableRel (lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).Adj] :
    (lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).IsRegularOfDegree 8 := by
  have hreg := TStarLine.isRegularOfDegree_lineGraph (F := ZMod 2) (V := Fin 4 → ZMod 2)
    (K := K_n3)
  rw [Nat.card_eq_fintype_card, ZMod.card, card_K_n3] at hreg
  simpa using hreg

private lemma sum_deg_sub_five_sq {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (he : H.edgeFinset.card = 40)
    (hdeg_sum : ∀ i j : Fin m, H.Adj i j → H.degree i + H.degree j = 10) :
    ∑ i : Fin m, ((H.degree i : ℤ) - 5) ^ 2 = 25 * (m : ℤ) - 400 := by
  have hsum_deg : ∑ i : Fin m, (H.degree i : ℤ) = 80 := by
    have h := H.sum_degrees_eq_twice_card_edges
    rw [he] at h
    exact_mod_cast h
  have hdouble : 2 * ∑ i : Fin m, (H.degree i : ℤ) ^ 2 =
      ∑ i : Fin m, ∑ j ∈ H.neighborFinset i, ((H.degree i : ℤ) + (H.degree j : ℤ)) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      H.card_neighborFinset_eq_degree, ← sq]
    have hsym : ∑ i : Fin m, ∑ j ∈ H.neighborFinset i, (H.degree j : ℤ) =
        ∑ j : Fin m, (H.degree j : ℤ) ^ 2 := by
      have hrew : ∀ i : Fin m, ∑ j ∈ H.neighborFinset i, (H.degree j : ℤ) =
          ∑ j : Fin m, if H.Adj i j then (H.degree j : ℤ) else 0 := fun i ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym' : (∑ i : Fin m, if H.Adj i j then (H.degree j : ℤ) else 0) =
          ∑ i : Fin m, if H.Adj j i then (H.degree j : ℤ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [H.adj_comm]
      have hfilt : (Finset.univ.filter fun i : Fin m ↦ H.Adj j i) = H.neighborFinset j := by
        ext i; simp
      rw [hsym', ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
        H.card_neighborFinset_eq_degree, sq]
    rw [hsym]; ring
  have hsum10 : ∑ i : Fin m, ∑ j ∈ H.neighborFinset i, ((H.degree i : ℤ) + (H.degree j : ℤ)) =
      800 := by
    have hcon : ∀ i : Fin m,
        ∑ j ∈ H.neighborFinset i, ((H.degree i : ℤ) + (H.degree j : ℤ)) =
          10 * (H.degree i : ℤ) := fun i ↦ by
      calc ∑ j ∈ H.neighborFinset i, ((H.degree i : ℤ) + (H.degree j : ℤ))
          = ∑ _j ∈ H.neighborFinset i, (10 : ℤ) := Finset.sum_congr rfl fun j hj ↦ by
              exact_mod_cast hdeg_sum i j ((H.mem_neighborFinset i j).mp hj)
        _ = (H.degree i : ℤ) * 10 := by
              rw [Finset.sum_const, nsmul_eq_mul, H.card_neighborFinset_eq_degree]
        _ = 10 * (H.degree i : ℤ) := mul_comm _ _
    simp_rw [hcon, ← Finset.mul_sum, hsum_deg]; norm_num
  have hsum_sq : ∑ i : Fin m, (H.degree i : ℤ) ^ 2 = 400 := by linarith
  have hexp : ∀ i : Fin m, ((H.degree i : ℤ) - 5) ^ 2 =
      (H.degree i : ℤ) ^ 2 - 10 * (H.degree i : ℤ) + 25 := fun i ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_sq, hsum_deg]
  ring

/-- Edge-degree variance identity: if a `40`-vertex `8`-regular graph `Γ'` is realized via a
bijection `e : W ≃ H.edgeSet` as the line graph of a simple graph `H` on `Fin m`, then `H` has
`40` edges and `∑ i, (H.degree i - 5) ^ 2 = 25 * m - 400`. -/
theorem edge_degree_variance_of_lineGraph_iso {W : Type} [Fintype W]
    {Γ' : SimpleGraph W} [DecidableRel Γ'.Adj]
    (hcardW : Fintype.card W = 40) (hregΓ' : Γ'.IsRegularOfDegree 8)
    {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (e : W ≃ H.edgeSet)
    (hadj : ∀ u v : W, Γ'.Adj u v ↔ u ≠ v ∧ ∃ k : Fin m, k ∈ (e u).1 ∧ k ∈ (e v).1) :
    H.edgeFinset.card = 40 ∧
      ∑ i : Fin m, ((H.degree i : ℤ) - 5) ^ 2 = 25 * (m : ℤ) - 400 := by
  have hecard : H.edgeFinset.card = 40 := by
    rw [← Fintype.card_coe,
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ H.mem_edgeFinset),
      ← Fintype.card_congr e, hcardW]
  refine ⟨hecard, sum_deg_sub_five_sq H hecard fun i j hij ↦ ?_⟩
  have hmem : s(i, j) ∈ H.edgeSet := hij
  obtain ⟨u, hu⟩ := e.surjective ⟨s(i, j), hmem⟩
  have hue : (e u).1 = s(i, j) := congrArg Subtype.val hu
  have hne : i ≠ j := H.ne_of_adj hij
  let fi : ↑((H.neighborFinset i).erase j) ≃ {x : H.edgeSet // i ∈ x.1 ∧ x.1 ≠ s(i, j)} :=
    ⟨fun k ↦ ⟨⟨s(i, k.1), (H.mem_neighborFinset i k.1).mp (Finset.mem_erase.mp k.2).2⟩,
        Sym2.mem_mk_left i k.1, fun h ↦ (Finset.mem_erase.mp k.2).1
          ((Sym2.congr_right.mp (by simpa [hue] using h)))⟩,
      fun x ↦ ⟨Sym2.Mem.other x.2.1, Finset.mem_erase.mpr
        ⟨fun hkj ↦ x.2.2 (by rw [← Sym2.other_spec x.2.1, hkj]),
          (H.mem_neighborFinset i _).mpr <| by
            change s(i, Sym2.Mem.other x.2.1) ∈ H.edgeSet
            rw [Sym2.other_spec x.2.1]; exact x.1.2⟩⟩,
      fun k ↦ Subtype.ext <| Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left i k.1)),
      fun x ↦ Subtype.ext (Subtype.ext (Sym2.other_spec x.2.1))⟩
  let fj : ↑((H.neighborFinset j).erase i) ≃ {x : H.edgeSet // j ∈ x.1 ∧ x.1 ≠ s(i, j)} :=
    ⟨fun k ↦ ⟨⟨s(j, k.1), (H.mem_neighborFinset j k.1).mp (Finset.mem_erase.mp k.2).2⟩,
        Sym2.mem_mk_left j k.1, fun h ↦ (Finset.mem_erase.mp k.2).1
          (Sym2.congr_right.mp (h.trans Sym2.eq_swap))⟩,
      fun x ↦ ⟨Sym2.Mem.other x.2.1, Finset.mem_erase.mpr
        ⟨fun hki ↦ x.2.2 (by rw [← Sym2.other_spec x.2.1, hki, Sym2.eq_swap]),
          (H.mem_neighborFinset j _).mpr <| by
            change s(j, Sym2.Mem.other x.2.1) ∈ H.edgeSet
            rw [Sym2.other_spec x.2.1]; exact x.1.2⟩⟩,
      fun k ↦ Subtype.ext <| Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left j k.1)),
      fun x ↦ Subtype.ext (Subtype.ext (Sym2.other_spec x.2.1))⟩
  let fsum : ↑(Γ'.neighborFinset u) ≃
      {x : H.edgeSet // i ∈ x.1 ∧ x.1 ≠ s(i, j)} ⊕
        {x : H.edgeSet // j ∈ x.1 ∧ x.1 ≠ s(i, j)} := by
    classical
    refine ⟨fun v ↦ ?_, ?_, ?_, ?_⟩
    · have hadjv := (hadj u v.1).mp ((Γ'.mem_neighborFinset u v.1).mp v.2)
      have hne_uv : (e v.1).1 ≠ s(i, j) := fun heq ↦
        hadjv.1 (e.injective (Subtype.ext (heq.trans hue.symm))).symm
      exact if hik : i ∈ (e v.1).1 then Sum.inl ⟨e v.1, hik, hne_uv⟩
        else Sum.inr ⟨e v.1, by
          obtain ⟨k, hku, hkv⟩ := hadjv.2
          rw [hue, Sym2.mem_iff] at hku
          rcases hku with rfl | rfl
          · exact absurd hkv hik
          · exact hkv, hne_uv⟩
    · rintro (x | x)
      · have hne_ux : u ≠ e.symm x.1 := fun h ↦ x.2.2 (by
          have h1 : (e u).1 = (e (e.symm x.1)).1 := by rw [← h]
          rw [hue, e.apply_symm_apply] at h1
          exact h1.symm)
        refine ⟨e.symm x.1, (Γ'.mem_neighborFinset u _).mpr
          ((hadj u (e.symm x.1)).mpr ⟨hne_ux, i, ?_, ?_⟩)⟩
        · rw [hue]; exact Sym2.mem_mk_left i j
        · rw [e.apply_symm_apply]; exact x.2.1
      · have hne_ux : u ≠ e.symm x.1 := fun h ↦ x.2.2 (by
          have h1 : (e u).1 = (e (e.symm x.1)).1 := by rw [← h]
          rw [hue, e.apply_symm_apply] at h1
          exact h1.symm)
        refine ⟨e.symm x.1, (Γ'.mem_neighborFinset u _).mpr
          ((hadj u (e.symm x.1)).mpr ⟨hne_ux, j, ?_, ?_⟩)⟩
        · rw [hue]; exact Sym2.mem_mk_right i j
        · rw [e.apply_symm_apply]; exact x.2.1
    · intro v
      ext
      dsimp only
      by_cases hik : i ∈ (e v.1).1 <;> simp [hik]
    · rintro (x | x)
      · dsimp only
        have hi' : i ∈ (e (e.symm x.1)).1 := by simpa using x.2.1
        rw [dite_eq_left hi']
        exact congrArg Sum.inl (Subtype.ext (e.apply_symm_apply x.1))
      · dsimp only
        have hnoti : i ∉ (e (e.symm x.1)).1 := by
          rw [e.apply_symm_apply]
          exact fun hi ↦ x.2.2 (Sym2.eq_of_ne_mem hne hi x.2.1
            (Sym2.mem_mk_left i j) (Sym2.mem_mk_right i j))
        rw [dite_eq_right hnoti]
        exact congrArg Sum.inr (Subtype.ext (e.apply_symm_apply x.1))
  have hdeg_eq : Γ'.degree u =
      ((H.neighborFinset i).erase j).card + ((H.neighborFinset j).erase i).card := by
    rw [← Γ'.card_neighborFinset_eq_degree, ← Fintype.card_coe, Fintype.card_congr fsum,
      Fintype.card_sum, ← Fintype.card_congr fi, ← Fintype.card_congr fj,
      Fintype.card_coe, Fintype.card_coe]
  rw [hregΓ' u] at hdeg_eq
  have hij_mem : j ∈ H.neighborFinset i := (H.mem_neighborFinset i j).mpr hij
  have hji_mem : i ∈ H.neighborFinset j := (H.mem_neighborFinset j i).mpr hij.symm
  rw [Finset.card_erase_of_mem hij_mem, Finset.card_erase_of_mem hji_mem,
    H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at hdeg_eq
  have hi1 : 1 ≤ H.degree i := by
    rw [← H.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨j, hij_mem⟩
  have hj1 : 1 ≤ H.degree j := by
    rw [← H.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨i, hji_mem⟩
  omega

private lemma cospectral_lineGraph_K_n3_spectrum
    [DecidableEq (TStarLine K_n3)]
    [DecidableRel (lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).Adj]
    {W : Type} [Fintype W] [DecidableEq W] (Γ' : SimpleGraph W) [DecidableRel Γ'.Adj]
    (hcos : (lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).AreCospectral Γ') :
    Fintype.card W = 40 ∧ Nonempty W ∧
    ((Γ'.adjMatrix ℝ).charpoly).roots.count (8 : ℝ) = 1 ∧
    Γ'.IsRegularOfDegree 8 ∧ Γ'.Connected ∧
    (Γ'.adjMatrix ℝ + (2 : ℝ) • 1).charpoly =
      Polynomial.X ^ 25 *
        ∏ a ∈ Finset.univ.erase (![1, 1, 1, 1] : Fin 4 → ZMod 2),
          (Polynomial.X - Polynomial.C (lamNNT a)) := by
  let Γ := lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)
  let a₁ : Fin 4 → ZMod 2 := ![1, 1, 1, 1]
  have hcardW : Fintype.card W = 40 := hcos.card_eq.symm.trans fintypeCard_TStarLine_K_n3
  have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hchar : (Γ'.adjMatrix ℝ).charpoly = (Γ.adjMatrix ℝ).charpoly :=
    ((SimpleGraph.areCospectral_def Γ Γ').mp hcos).symm
  have hchar_fac : (Γ'.adjMatrix ℝ).charpoly =
      (Polynomial.X + Polynomial.C 2) ^ 25 *
        ∏ a ∈ Finset.univ.erase a₁, (Polynomial.X - Polynomial.C (lamNNT a - 2)) :=
    hchar.trans charpoly_lineGraph_K_n3
  have hprod_ne : ∏ a ∈ Finset.univ.erase a₁,
      (Polynomial.X - Polynomial.C (lamNNT a - 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Polynomial.X_sub_C_ne_zero _
  have hpow_ne : (Polynomial.X + Polynomial.C (2 : ℝ)) ^ 25 ≠ 0 :=
    pow_ne_zero 25 (Polynomial.X_add_C_ne_zero 2)
  have hroots : ((Γ'.adjMatrix ℝ).charpoly).roots =
      25 • {(-2 : ℝ)} +
        (Finset.univ.erase a₁).val.map (fun a ↦ lamNNT a - 2) := by
    rw [hchar_fac, Polynomial.roots_mul (mul_ne_zero hpow_ne hprod_ne),
      Polynomial.roots_pow, Polynomial.roots_X_add_C,
      Polynomial.roots_prod _ _ hprod_ne]
    congr 1
    simp_rw [Polynomial.roots_X_sub_C]
    rw [Multiset.bind_singleton]
  have hcnt8 : ((Γ'.adjMatrix ℝ).charpoly).roots.count (8 : ℝ) = 1 := by
    rw [hroots, Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton]
    have hne_neg2 : (8 : ℝ) ≠ -2 := by norm_num
    rw [ite_eq_right hne_neg2, mul_zero, zero_add]
    have h0_mem : (0 : Fin 4 → ZMod 2) ∈ Finset.univ.erase a₁ :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 0⟩
    rw [← Finset.insert_erase h0_mem, Finset.insert_val_of_notMem (Finset.notMem_erase _ _)]
    have hmap : Multiset.map (fun a ↦ lamNNT a - 2)
        ((0 : Fin 4 → ZMod 2) ::ₘ ((Finset.univ.erase a₁).erase 0).val) =
        (8 : ℝ) ::ₘ Multiset.map (fun a ↦ lamNNT a - 2) ((Finset.univ.erase a₁).erase 0).val := by
      rw [Multiset.map_cons, lamNNT_zero, show (10 : ℝ) - 2 = 8 by norm_num]
    rw [hmap, Multiset.count_cons_self]
    have hnot8 : (8 : ℝ) ∉ Multiset.map (fun a ↦ lamNNT a - 2)
        ((Finset.univ.erase a₁).erase 0).val := by
      rw [Multiset.mem_map]
      rintro ⟨a, ha, hlam⟩
      have hne0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_val.mp ha)).1
      have hle8 := lamNNT_le_eight_of_ne hne0
      linarith
    rw [Multiset.count_eq_zero.mpr hnot8, zero_add]
  have hmem8 : (8 : ℝ) ∈ ((Γ'.adjMatrix ℝ).charpoly).roots := by
    rw [← Multiset.count_pos, hcnt8]; decide
  have hroot_le8 : ∀ μ ∈ ((Γ'.adjMatrix ℝ).charpoly).roots, μ ≤ 8 := by
    intro μ hμ
    rw [hroots, Multiset.mem_add] at hμ
    rcases hμ with h | h
    · have hmem := Multiset.mem_of_mem_nsmul h
      rw [Multiset.mem_singleton] at hmem; linarith
    · rw [Multiset.mem_map] at h
      obtain ⟨a, _, rfl⟩ := h
      linarith [lamNNT_le_ten a]
  have hmax_eq8 : (Γ'.isSymm_adjMatrix (α := ℝ)).maxEigenvalue = 8 := by
    rw [← Γ'.adjSpectralRadius_eq_maxEigenvalue, Γ'.adjSpectralRadius_eq_adjEigenvalues_zero]
    have hlist := Γ'.roots_charpoly_adjMatrix_real
    have hge8 : (8 : ℝ) ≤ Γ'.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
      have h8' := hmem8
      rw [hlist, Multiset.mem_map] at h8'
      obtain ⟨i, _, hi⟩ := h8'
      simpa [hi] using Γ'.adjEigenvalues_antitone (Fin.zero_le i)
    have hle8 : Γ'.adjEigenvalues ⟨0, Fintype.card_pos⟩ ≤ 8 := by
      apply hroot_le8
      rw [hlist]
      exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _))
    linarith
  let ones : W → ℝ := Function.const W 1
  have hones_dot : ones ⬝ᵥ ones = (40 : ℝ) := by simp [ones, dotProduct, hcardW]
  have hedgeΓ : 2 * Γ.edgeFinset.card = 40 * 8 := by
    rw [← Γ.sum_degrees_eq_twice_card_edges]
    have hdeg : ∀ v : TStarLine K_n3, Γ.degree v = 8 := lineGraph_K_n3_isRegular
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, fintypeCard_TStarLine_K_n3]
  have hedgeΓ' : 2 * Γ'.edgeFinset.card = 320 := by
    rw [← hcos.card_edgeFinset_eq, hedgeΓ]
  have hquad_ones : ones ⬝ᵥ (Γ'.adjMatrix ℝ *ᵥ ones) =
      (Γ'.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (ones ⬝ᵥ ones) := by
    have h1 := Γ'.adjWalkCount_cast_eq_dotProduct ℝ 1
    rw [SimpleGraph.adjWalkCount_one, hedgeΓ', pow_one, Nat.cast_ofNat] at h1
    change (320 : ℝ) = ones ⬝ᵥ (Γ'.adjMatrix ℝ *ᵥ ones) at h1
    rw [← h1, hmax_eq8, hones_dot]; norm_num
  have hones_eig : Γ'.adjMatrix ℝ *ᵥ ones = (8 : ℝ) • ones := by
    simpa only [hmax_eq8] using
      (Γ'.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hquad_ones
  have hregΓ' : Γ'.IsRegularOfDegree 8 := fun w ↦ by
    have hw := congrFun hones_eig w
    have hrow : (Γ'.adjMatrix ℝ *ᵥ ones) w = (Γ'.degree w : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, ones, Function.const_apply, mul_one,
        ← Γ'.card_neighborFinset_eq_degree]
      rw [show (Γ'.neighborFinset w).card = (Finset.univ.filter fun y ↦ Γ'.Adj w y).card from
        congrArg Finset.card (by ext y; simp), ← Finset.sum_boole]
      simp [SimpleGraph.adjMatrix_apply]
    rw [hrow, Pi.smul_apply, smul_eq_mul] at hw
    simp only [ones, Function.const_apply, mul_one] at hw
    exact Nat.cast_injective hw
  have hconn : Γ'.Connected := by
    by_contra hnc
    obtain ⟨w₀⟩ := hneW
    let S : Set W := {w : W | Γ'.Reachable w₀ w}
    have hw₀ : w₀ ∈ S := SimpleGraph.Reachable.refl w₀
    have hw₁_ex : ∃ w₁ : W, w₁ ∉ S := by
      by_contra hall
      push Not at hall
      apply hnc
      exact { preconnected := fun u v ↦ (hall u).symm.trans (hall v), nonempty := ⟨w₀⟩ }
    obtain ⟨w₁, hw₁⟩ := hw₁_ex
    classical
    let χS : W → ℝ := fun w ↦ if w ∈ S then 1 else 0
    have hχS_eig : χS ∈ Γ'.eigenspace 8 := by
      rw [SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
      intro u
      by_cases hu : u ∈ S
      · have hsub : ∀ v ∈ Γ'.neighborFinset u, χS v = 1 := fun v hv ↦ by
          have hvS : v ∈ S := hu.trans ((Γ'.mem_neighborFinset u v).mp hv).reachable
          simp [χS, hvS]
        rw [Finset.sum_congr rfl hsub, Finset.sum_const, nsmul_eq_mul, mul_one,
          Γ'.card_neighborFinset_eq_degree, hregΓ' u]
        simp [χS, hu]
      · have hsub : ∀ v ∈ Γ'.neighborFinset u, χS v = 0 := fun v hv ↦ by
          have hvS : v ∉ S := fun hv' ↦
            hu (hv'.trans ((Γ'.mem_neighborFinset u v).mp hv).symm.reachable)
          simp [χS, hvS]
        rw [Finset.sum_congr rfl hsub, Finset.sum_const_zero]
        simp [χS, hu]
    have hones_eig' : ones ∈ Γ'.eigenspace 8 :=
      (Γ'.mem_eigenspace_iff 8 ones).mpr hones_eig
    have hli : LinearIndependent ℝ ![ (⟨χS, hχS_eig⟩ : Γ'.eigenspace 8), ⟨ones, hones_eig'⟩ ] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : (∑ j : Fin 2, c j • ![ (⟨χS, hχS_eig⟩ : Γ'.eigenspace 8),
          ⟨ones, hones_eig'⟩ ] j : W → ℝ) = 0 := congrArg Subtype.val hc
      have hval1 := congrFun h0 w₁
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        χS, ones, Function.const_apply, hw₁, ↓reduceIte, mul_zero, zero_add, mul_one] at hval1
      have hval0 := congrFun h0 w₀
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        χS, ones, Function.const_apply, hw₀, ↓reduceIte, mul_one, hval1, add_zero] at hval0
      fin_cases i <;> [exact hval0; exact hval1]
    have hfr := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, SimpleGraph.finrank_eigenspace_eq_eigenvalueMultiplicity,
      SimpleGraph.eigenvalueMultiplicity_def, SimpleGraph.spectrumMultiset_def, hcnt8] at hfr
    omega
  have hM' : (Γ'.adjMatrix ℝ + (2 : ℝ) • 1).charpoly =
      Polynomial.X ^ 25 *
        ∏ a ∈ Finset.univ.erase a₁, (Polynomial.X - Polynomial.C (lamNNT a)) := by
    have hsub : Γ'.adjMatrix ℝ + (2 : ℝ) • (1 : Matrix W W ℝ) =
        Γ'.adjMatrix ℝ - Matrix.scalar W (-2) := by
      ext u v
      by_cases huv : u = v <;> simp [Matrix.scalar_apply, Matrix.smul_apply, huv]
    rw [hsub, Matrix.charpoly_sub_scalar, hchar_fac, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.prod_comp]
    have hX : Polynomial.X + Polynomial.C (-2 : ℝ) + Polynomial.C (2 : ℝ) = Polynomial.X := by
      rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
    rw [hX]
    congr 1
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hc : Polynomial.C (-2 : ℝ) - Polynomial.C (lamNNT a - 2) =
        -Polynomial.C (lamNNT a) := by
      rw [← map_sub, ← map_neg]; congr 1; ring
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_assoc, hc,
      ← sub_eq_add_neg]
  exact ⟨hcardW, hneW, hcnt8, hregΓ', hconn, hM'⟩

private lemma exists_evenRootLattice_of_cospectral {W : Type} [Fintype W] [DecidableEq W]
    (Γ' : SimpleGraph W) [DecidableRel Γ'.Adj]
    (hcardW : Fintype.card W = 40)
    (hM'char : (Γ'.adjMatrix ℝ + (2 : ℝ) • 1).charpoly =
      Polynomial.X ^ 25 *
        ∏ a ∈ Finset.univ.erase (![1, 1, 1, 1] : Fin 4 → ZMod 2),
          (Polynomial.X - Polynomial.C (lamNNT a))) :
    ∃ (Ipos : Type) (_ : Fintype Ipos) (_ : DecidableEq Ipos)
      (x : W → EuclideanSpace ℝ Ipos),
      Fintype.card Ipos = 15 ∧
      (Submodule.span ℤ (Set.range x)).IsEvenRootLattice ∧
      Submodule.span ℝ (Set.range x) = ⊤ ∧
      (∀ u : W, ‖x u‖ ^ 2 = 2) ∧
      (∀ u v : W, u ≠ v → ⟪x u, x v⟫_ℝ = if Γ'.Adj u v then 1 else 0) := by
  let a₁ : Fin 4 → ZMod 2 := ![1, 1, 1, 1]
  let M' : Matrix W W ℝ := Γ'.adjMatrix ℝ + (2 : ℝ) • 1
  have hM'_symm : M'.IsSymm := by
    ext u v
    simp [M', Matrix.one_apply, eq_comm, Γ'.adj_comm]
  have hM'_herm : M'.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM'_symm
  have hprod_ne : ∏ a ∈ Finset.univ.erase a₁,
      (Polynomial.X - Polynomial.C (lamNNT a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Polynomial.X_sub_C_ne_zero _
  have hM'_roots : M'.charpoly.roots =
      25 • {(0 : ℝ)} + (Finset.univ.erase a₁).val.map lamNNT := by
    rw [hM'char, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 25 Polynomial.X_ne_zero) hprod_ne),
      Polynomial.roots_X_pow, Polynomial.roots_prod _ _ hprod_ne]
    congr 1
    simp_rw [Polynomial.roots_X_sub_C]
    rw [Multiset.bind_singleton]
  have heig_nonneg : ∀ i : W, 0 ≤ hM'_herm.eigenvalues i := by
    intro i
    have hmem : hM'_herm.eigenvalues i ∈ M'.charpoly.roots := by
      rw [hM'_herm.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ i))
    rw [hM'_roots, Multiset.mem_add] at hmem
    rcases hmem with h | h
    · rw [Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul h)]
    · rw [Multiset.mem_map] at h
      obtain ⟨a, ha, ha_eq⟩ := h
      rw [← ha_eq]
      linarith [two_le_lamNNT_of_ne (Finset.mem_erase.mp (Finset.mem_val.mp ha)).1]
  have hcnt0 : M'.charpoly.roots.count (0 : ℝ) = 25 := by
    rw [hM'_roots, Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self,
      mul_one]
    have hnot0 : (0 : ℝ) ∉ (Finset.univ.erase a₁).val.map lamNNT := by
      rw [Multiset.mem_map]
      rintro ⟨a, ha, h0⟩
      linarith [two_le_lamNNT_of_ne (Finset.mem_erase.mp (Finset.mem_val.mp ha)).1]
    rw [Multiset.count_eq_zero.mpr hnot0, add_zero]
  have hcard_zero : (Finset.univ.filter fun i : W ↦ hM'_herm.eigenvalues i = 0).card = 25 := by
    have hmap := hM'_herm.roots_charpoly_eq_eigenvalues
    have hc := congrArg (Multiset.count (0 : ℝ)) hmap
    rw [hcnt0, Multiset.count_map] at hc
    simpa [Finset.card_def, Finset.filter_val, eq_comm] using hc.symm
  let Ipos := {i : W // 0 < hM'_herm.eigenvalues i}
  have hcard_Ipos : Fintype.card Ipos = 15 := by
    rw [Fintype.card_subtype]
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : W ↦ hM'_herm.eigenvalues i = 0)
    rw [Finset.card_univ, hcardW, hcard_zero] at hsplit
    have hfilt : (Finset.univ.filter fun i : W ↦ 0 < hM'_herm.eigenvalues i) =
        Finset.univ.filter fun i : W ↦ ¬ hM'_herm.eigenvalues i = 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (heig_nonneg i) (Ne.symm hne)⟩
    rw [hfilt]; omega
  let b := hM'_herm.eigenvectorBasis
  let x : W → EuclideanSpace ℝ Ipos := fun u ↦
    WithLp.toLp 2 fun i : Ipos ↦ Real.sqrt (hM'_herm.eigenvalues i.1) * (b i.1 : W → ℝ) u
  have hspec : ∀ u v : W,
      M' u v = ∑ i : W, hM'_herm.eigenvalues i * (b i : W → ℝ) u * (b i : W → ℝ) v := by
    intro u v
    have hs := hM'_herm.spectral_theorem
    have hM'uv := congrArg (fun M : Matrix W W ℝ ↦ M u v) hs
    rw [Unitary.conjStarAlgAut_apply] at hM'uv
    simp only [Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq] at hM'uv
    rw [hM'uv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_comm]; ring
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hinner_eq : ∀ u v : W, ⟪x u, x v⟫_ℝ = M' u v := fun u v ↦ by
    rw [PiLp.inner_apply, hspec u v]
    simp only [RCLike.inner_apply, conj_trivial, x]
    have hterm : ∀ i : Ipos,
        Real.sqrt (hM'_herm.eigenvalues i.1) * (b i.1 : W → ℝ) v *
          (Real.sqrt (hM'_herm.eigenvalues i.1) * (b i.1 : W → ℝ) u) =
          hM'_herm.eigenvalues i.1 * (b i.1 : W → ℝ) u * (b i.1 : W → ℝ) v := fun i ↦ by
      calc Real.sqrt (hM'_herm.eigenvalues i.1) * (b i.1 : W → ℝ) v *
              (Real.sqrt (hM'_herm.eigenvalues i.1) * (b i.1 : W → ℝ) u)
          = (Real.sqrt (hM'_herm.eigenvalues i.1) * Real.sqrt (hM'_herm.eigenvalues i.1)) *
              (b i.1 : W → ℝ) u * (b i.1 : W → ℝ) v := by ring
        _ = hM'_herm.eigenvalues i.1 * (b i.1 : W → ℝ) u * (b i.1 : W → ℝ) v := by
            rw [Real.mul_self_sqrt (heig_nonneg i.1)]
    simp_rw [hterm]
    rw [← Fintype.sum_subtype_add_sum_subtype
      (fun i : W ↦ 0 < hM'_herm.eigenvalues i)
      (fun i ↦ hM'_herm.eigenvalues i * (b i : W → ℝ) u * (b i : W → ℝ) v)]
    have hzero_sum : (∑ i : {i : W // ¬ 0 < hM'_herm.eigenvalues i},
        hM'_herm.eigenvalues i.1 * (b i.1 : W → ℝ) u * (b i.1 : W → ℝ) v) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have h0 : hM'_herm.eigenvalues i.1 = 0 := le_antisymm (not_lt.mp i.2) (heig_nonneg i.1)
        simp [h0]
    rw [hzero_sum, add_zero]
  have hnorm2 : ∀ u : W, ‖x u‖ ^ 2 = 2 := fun u ↦ by
    rw [← real_inner_self_eq_norm_sq, hinner_eq]
    simp [M', SimpleGraph.adjMatrix_apply]
  have hinner_ne : ∀ u v : W, u ≠ v → ⟪x u, x v⟫_ℝ = if Γ'.Adj u v then 1 else 0 :=
    fun u v huv ↦ by
      rw [hinner_eq]
      simp [M', Matrix.one_apply_ne huv, SimpleGraph.adjMatrix_apply]
  have hspan_top : Submodule.span ℝ (Set.range x) = ⊤ := by
    rw [eq_top_iff, ← (EuclideanSpace.basisFun Ipos ℝ).toBasis.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hsingle : (EuclideanSpace.basisFun Ipos ℝ).toBasis i =
        ∑ u : W, ((b i.1 : W → ℝ) u / Real.sqrt (hM'_herm.eigenvalues i.1)) • x u := by
      ext j
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
        WithLp.ofLp_sum, Finset.sum_apply]
      simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      dsimp only [x]
      have hfactor : (∑ u : W, (b i.1 : W → ℝ) u / Real.sqrt (hM'_herm.eigenvalues i.1) *
            (Real.sqrt (hM'_herm.eigenvalues j.1) * (b j.1 : W → ℝ) u)) =
          (Real.sqrt (hM'_herm.eigenvalues j.1) / Real.sqrt (hM'_herm.eigenvalues i.1)) *
            ⟪b i.1, b j.1⟫_ℝ := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]
        ring
      rw [hfactor]
      by_cases hij : i = j
      · subst hij
        have hsqrt : Real.sqrt (hM'_herm.eigenvalues i.1) ≠ 0 :=
          (Real.sqrt_pos.mpr i.2).ne'
        have h1 : ⟪b i.1, b i.1⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i.1, one_pow]
        rw [div_self hsqrt, h1, mul_one, Pi.single_eq_same]
      · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
        have h0 : ⟪b i.1, b j.1⟫_ℝ = 0 := b.orthonormal.2 hij'
        rw [h0, mul_zero, Pi.single_eq_of_ne (Ne.symm hij)]
    rw [SetLike.mem_coe, hsingle]
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  have hlat : (Submodule.span ℤ (Set.range x)).IsEvenRootLattice := by
    refine Submodule.isEvenRootLattice_span_of_norm_sq_eq_two hspan_top ?_ ?_
    · rintro _ ⟨u, rfl⟩; exact hnorm2 u
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      by_cases huv : u = v
      · subst huv; exact ⟨2, by rw [real_inner_self_eq_norm_sq, hnorm2 u]; norm_num⟩
      · rw [hinner_ne u v huv]
        split_ifs
        · exact ⟨1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
  exact ⟨Ipos, inferInstance, inferInstance, x, hcard_Ipos, hlat, hspan_top, hnorm2, hinner_ne⟩

/-- Any finite simple graph `Γ'` cospectral with `lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)`
has `40` vertices, is `8`-regular and connected, and embeds via norm-`2` vectors into a
`15`-dimensional even root lattice. -/
theorem cospectral_K_n3_rootLattice_embedding
    [DecidableEq (TStarLine K_n3)]
    [DecidableRel (lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).Adj]
    {W : Type} [Fintype W] [DecidableEq W] (Γ' : SimpleGraph W) [DecidableRel Γ'.Adj]
    (hcos : (lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).AreCospectral Γ') :
    Fintype.card W = 40 ∧ Γ'.IsRegularOfDegree 8 ∧ Γ'.Connected ∧
      ∃ (Ipos : Type) (_ : Fintype Ipos) (_ : DecidableEq Ipos)
        (x : W → EuclideanSpace ℝ Ipos),
        Fintype.card Ipos = 15 ∧
        (Submodule.span ℤ (Set.range x)).IsEvenRootLattice ∧
        Submodule.span ℝ (Set.range x) = ⊤ ∧
        (∀ u : W, ‖x u‖ ^ 2 = 2) ∧
        (∀ u v : W, u ≠ v → ⟪x u, x v⟫_ℝ = if Γ'.Adj u v then 1 else 0) := by
  obtain ⟨hcardW, _, _, hregΓ', hconn, hM'char⟩ := cospectral_lineGraph_K_n3_spectrum Γ' hcos
  exact ⟨hcardW, hregΓ', hconn, exists_evenRootLattice_of_cospectral Γ' hcardW hM'char⟩

/-- Any root-lattice embedding of a connected graph `Γ'` whose adjacency matches unit inner
products of norm-`2` roots cannot orthogonally decompose into two positive-dimensional sublattices.
-/
theorem not_reducible_of_embedding {W E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ' : SimpleGraph W} [DecidableRel Γ'.Adj] (hconn : Γ'.Connected)
    {x : W → E} (hx_span : Submodule.span ℝ (Set.range x) = ⊤)
    (hx2 : ∀ u : W, ‖x u‖ ^ 2 = 2)
    (hx_adj : ∀ u v : W, u ≠ v → ⟪x u, x v⟫_ℝ = if Γ'.Adj u v then 1 else 0)
    (hL : (Submodule.span ℤ (Set.range x)).IsEvenRootLattice)
    (hred : ∃ (E₁ E₂ : Submodule ℝ E), E₁ ⟂ E₂ ∧ E₁ ⊔ E₂ = ⊤ ∧
      1 ≤ Module.finrank ℝ E₁ ∧ 1 ≤ Module.finrank ℝ E₂ ∧
      ∀ z ∈ Submodule.span ℤ (Set.range x),
        ∃ u ∈ Submodule.span ℤ (Set.range x), ∃ v ∈ Submodule.span ℤ (Set.range x),
          u ∈ E₁ ∧ v ∈ E₂ ∧ z = u + v) :
    False := by
  obtain ⟨E₁, E₂, horth, _, hfin1, hfin2, hsplit⟩ := hred
  rw [Submodule.isOrtho_iff_inner_eq] at horth
  have hmem_or : ∀ w : W, x w ∈ E₁ ∨ x w ∈ E₂ := fun w ↦ by
    obtain ⟨u, huL, v, hvL, hu₁, hv₂, huv⟩ := hsplit (x w) (Submodule.subset_span ⟨w, rfl⟩)
    have h0 : ⟪u, v⟫_ℝ = 0 := horth _ hu₁ _ hv₂
    have hsq : ‖x w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [huv, norm_add_sq_real, h0, mul_zero, add_zero]
    rw [hx2 w] at hsq
    obtain ⟨m₁, hm₁⟩ := hL.exists_two_mul_norm_sq huL
    obtain ⟨m₂, hm₂⟩ := hL.exists_two_mul_norm_sq hvL
    have hm1_nonneg : (0 : ℤ) ≤ m₁ := by
      have : (0 : ℝ) ≤ 2 * (m₁ : ℝ) := hm₁ ▸ sq_nonneg _
      exact_mod_cast (by linarith : (0 : ℝ) ≤ m₁)
    have hm2_nonneg : (0 : ℤ) ≤ m₂ := by
      have : (0 : ℝ) ≤ 2 * (m₂ : ℝ) := hm₂ ▸ sq_nonneg _
      exact_mod_cast (by linarith : (0 : ℝ) ≤ m₂)
    have hsum_m : m₁ + m₂ = 1 := by
      have : (2 : ℝ) * ((m₁ + m₂ : ℤ) : ℝ) = 2 := by push_cast; linarith
      exact_mod_cast (by linarith : ((m₁ + m₂ : ℤ) : ℝ) = 1)
    have hcases : m₁ = 0 ∨ m₂ = 0 := by omega
    rcases hcases with rfl | rfl
    · right
      have hu0_sq : ‖u‖ ^ 2 = 0 := by simpa using hm₁
      have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hu0_sq)
      simpa [huv, hu0] using hv₂
    · left
      have hv0_sq : ‖v‖ ^ 2 = 0 := by simpa using hm₂
      have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv0_sq)
      simpa [huv, hv0] using hu₁
  have hstep : ∀ {w₁ w₂ : W}, Γ'.Adj w₁ w₂ → (x w₁ ∈ E₁ ↔ x w₂ ∈ E₁) := fun {w₁ w₂} hadj ↦ by
    have hne : w₁ ≠ w₂ := Γ'.ne_of_adj hadj
    have h1 : ⟪x w₁, x w₂⟫_ℝ = 1 := by rw [hx_adj w₁ w₂ hne]; simp [hadj]
    constructor <;> intro hmem
    · rcases hmem_or w₂ with h₂ | h₂
      · exact h₂
      · have := horth _ hmem _ h₂; linarith
    · rcases hmem_or w₁ with h₁ | h₁
      · exact h₁
      · have h0 := horth _ hmem _ h₁; rw [real_inner_comm] at h0; linarith
  have hwalk : ∀ {w₁ w₂ : W}, Γ'.Walk w₁ w₂ → (x w₁ ∈ E₁ ↔ x w₂ ∈ E₁) := by
    intro w₁ w₂ p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hstep hadj).trans ih
  obtain ⟨w₀⟩ := hconn.nonempty
  rcases hmem_or w₀ with hw₀₁ | hw₀₂
  · have hall : ∀ w : W, x w ∈ E₁ := fun w ↦ by
      obtain ⟨p⟩ := hconn w₀ w
      exact (hwalk p).mp hw₀₁
    have hE₁_top : E₁ = ⊤ := eq_top_iff.mpr <| by
      rw [← hx_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩; exact hall w
    have hE₂_bot : E₂ = ⊥ := (Submodule.eq_bot_iff _).mpr fun y hy ↦ by
      have hy₁ : y ∈ E₁ := hE₁_top ▸ Submodule.mem_top
      have h0 : ⟪y, y⟫_ℝ = 0 := horth _ hy₁ _ hy
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← real_inner_self_eq_norm_sq, h0]))
    rw [hE₂_bot, finrank_bot] at hfin2
    omega
  · have hnot₁ : ∀ w : W, x w ∉ E₁ := fun w hw₁ ↦ by
      obtain ⟨p⟩ := hconn w w₀
      have := (hwalk p).mp hw₁
      have h0 := horth _ this _ hw₀₂
      rw [real_inner_self_eq_norm_sq, hx2 w₀] at h0
      norm_num at h0
    have hall₂ : ∀ w : W, x w ∈ E₂ := fun w ↦ (hmem_or w).resolve_left (hnot₁ w)
    have hE₂_top : E₂ = ⊤ := eq_top_iff.mpr <| by
      rw [← hx_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩; exact hall₂ w
    have hE₁_bot : E₁ = ⊥ := (Submodule.eq_bot_iff _).mpr fun y hy ↦ by
      have hy₂ : y ∈ E₂ := hE₂_top ▸ Submodule.mem_top
      have h0 : ⟪y, y⟫_ℝ = 0 := horth _ hy _ hy₂
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← real_inner_self_eq_norm_sq, h0]))
    rw [hE₁_bot, finrank_bot] at hfin1
    omega

end SpectralAndLattice

end Papers.arxiv_2204_09355
end
